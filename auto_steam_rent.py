# -*- coding: utf-8 -*-
from __future__ import annotations

import json
import logging
import os
import time
import asyncio
import threading
import secrets
import string
import base64
import hmac
import struct
import sys
import socket
import select
import subprocess
import importlib
import tempfile
import urllib.parse
import html as _html
import re
import unicodedata
from collections import defaultdict
from dataclasses import dataclass, field
from datetime import datetime, timedelta
from hashlib import sha1
from typing import Any, ClassVar, Dict, List, Optional, Set, Tuple

for pkg, imp in [("aiohttp", "aiohttp"), ("pytz", "pytz"), ("pysteamauth", "pysteamauth"),
                 ("rsa", "rsa"), ("requests", "requests"), ("yarl", "yarl"),
                 ("playwright", "playwright"), ("aiohttp-socks", "aiohttp_socks"),
                 ("pysocks", "socks")]:
    try:
        importlib.import_module(imp)
    except ImportError:
        try:
            subprocess.check_call([sys.executable, "-m", "pip", "install", pkg, "-q"],
                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                  timeout=120)
        except Exception:
            pass

try:
    from playwright.sync_api import sync_playwright as _sync_pw
    _pw_check_needed = False
    try:
        with _sync_pw() as _p:
            _cb = _p.chromium.executable_path
            if not os.path.exists(_cb):
                _pw_check_needed = True
    except Exception:
        _pw_check_needed = True
    if _pw_check_needed:
        subprocess.check_call(
            [sys.executable, "-m", "playwright", "install", "chromium"],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            timeout=300
        )
except Exception:
    pass

import aiohttp
import rsa
from pytz import timezone
from pydantic import BaseModel, Field
from pysteamauth.auth import Steam as _BaseSteam
from pysteamauth.base import BaseRequestStrategy
from pysteamauth.errors import check_steam_error
from yarl import URL as YarlURL
from cardinal import Cardinal
from FunPayAPI.common.enums import OrderStatuses, MessageTypes
from FunPayAPI.updater.events import NewOrderEvent, NewMessageEvent, OrderStatusChangedEvent
from tg_bot import CBT as _CBT
from telebot.types import InlineKeyboardMarkup as K, InlineKeyboardButton as B

NAME = "👨‍💻 Auto Steam Rent"
VERSION = "1.0.23"
CREDITS = "@leidcool"
DESCRIPTION = "Плагин для автоматической аренды Steam аккаунтов на площадке FunPay"
UUID = "c0aeed54-cddd-45fe-8c37-966d042dde2d"
SETTINGS_PAGE = True
PAGE_SIZE = 8
MAX_ORDERS_STORED = 500
MAX_PROCESSED_IDS = 1000
ORDERS_MAX_AGE_DAYS = 14

logger = logging.getLogger("FPC.AutoSteamRent")

try:
    MOSCOW_TZ = timezone('Europe/Moscow')
except Exception:
    MOSCOW_TZ = timezone('UTC')

_PERIOD_LABELS = {
    1: "1 час", 2: "2 часа", 3: "3 часа", 4: "4 часа", 6: "6 часов",
    8: "8 часов", 10: "10 часов", 12: "12 часов", 18: "18 часов",
    24: "1 день", 36: "1.5 дня", 48: "2 дня", 72: "3 дня", 168: "7 дней",
    720: "1 месяц",
}

_HOURS_WORD_ALIASES = {
    "неделя": 168, "week": 168, "7дней": 168, "7д": 168,
    "месяц": 720, "month": 720, "30дней": 720, "30д": 720,
    "день": 24, "day": 24, "сутки": 24,
    "час": 1, "hour": 1, "hr": 1,
}

REVIEW_THRESH_PRESETS = [1, 6, 12, 24, 72, 168, 720]
REVIEW_BONUS_PRESETS = [1, 2, 3, 4, 6, 12, 24, 48]

ALL_PERIODS: List[int] = list(_PERIOD_LABELS)

MIN_CUSTOM_HOURS = 1
MAX_CUSTOM_HOURS = 8760

ICON_STATUS = {"FREE": "🟢", "ACTIVE": "👤", "BUSY": "⏳", "ERROR": "❌", "NO_GUARD": "🔓"}

STEAM_GUARD_SCHEME_EMAIL = 1
STEAM_GUARD_SCHEME_NONE = 2


def _steam_guard_scheme_label(scheme: int) -> str:
    return "Отключён полностью" if int(scheme) == STEAM_GUARD_SCHEME_NONE else "Email (почта)"

LOGIN_COOLDOWN = 90.0
DEFAULT_CODE_MAX_PER_RENT = 5
DEFAULT_CODE_REQUEST_COOLDOWN = 5.0
DEFAULT_CODE_LIMIT_BAN_COOLDOWN = 600.0
PENDING_EXTEND_TTL_SEC = 3600.0

PASSWORD_CHANGE_TIMEOUT = 600
_STEAM_HTTP_TIMEOUT = aiohttp.ClientTimeout(total=60, connect=35, sock_connect=35, sock_read=40)
_HTTP_PROXY_PORTS = {80, 81, 443, 8080, 8000, 3128, 8888, 8443, 8008}
_SOCKS_PROXY_PORTS = {1080, 10808, 9050, 4145, 1085, 4153, 444}
_STEAM_MOBILE_UA = (
    "Mozilla/5.0 (Linux; Android 13; Pixel 7 Build/TQ3A.230805.001) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.6099.144 Mobile Safari/537.36"
)
_dead_proxy_until: Dict[str, float] = {}
_proxy_connect_fail_until: Dict[str, float] = {}
_getlist_burned_until: Dict[str, float] = {}
_getlist_account_until: Dict[str, float] = {}
_getlist_global_until = 0.0
_getlist_gate = threading.Lock()
_getlist_next_ok = 0.0

class SteamEmailVerificationRequired(Exception):
    pass

class SteamRateLimitError(Exception):
    pass

class SteamProxyError(Exception):
    """Прокси не открывает Steam — брать следующий адрес."""
    pass

class SteamConfirmError(Exception):
    """Мобильное подтверждение не пришло — пробуем другой прокси."""
    pass


class SteamAuthFatalError(Exception):
    """Фатальная ошибка авторизации Steam (пароль, Email Guard, отсутствие секрета) — без перебора прокси."""
    pass


class SteamGuardRemoveError(SteamAuthFatalError):
    """Фатальная ошибка удаления Steam Guard (пароль, R-код или отказ Steam) — без перебора прокси."""
    pass


class SteamGamesError(SteamAuthFatalError):
    """Фатальная ошибка получения списка игр Steam — без перебора прокси."""
    pass


REMOVE_GUARD_TIMEOUT = 120
FETCH_GAMES_TIMEOUT = 90

FUNPAY_LOT_URL = "https://funpay.com/lots/offer?id={lot_id}"
FUNPAY_ORDER_URL = "https://funpay.com/orders/{}/"
FUNPAY_CHAT_URL = "https://funpay.com/chat/?node={}"

_CMD_CODE = frozenset((
    "!steamguard", "!code", "/code", "/steamguard", "!код", "/код",
))
_CMD_TIME = frozenset(("!time", "/time", "!время", "/время"))
_CMD_EXTEND = frozenset((
    "!extend", "/extend", "!продлить", "/продлить", "!продление", "/продление",
))
_CMD_STOCK = frozenset(("!stock", "/stock", "!наличие", "/наличие"))
_CMD_HELP = frozenset((
    "!help", "/help", "!помощь", "/помощь", "!команды", "/команды",
    "!menu", "/menu", "!меню", "/меню",
))
_CMD_LOGIN = frozenset((
    "!login", "/login", "!логин", "/логин", "!данные", "/данные",
    "!аккаунт", "/аккаунт",
))
_CMD_GAMES = frozenset(("!games", "/games", "!игры", "/игры"))
_CMD_RULES = frozenset(("!rules", "/rules", "!правила", "/правила"))
_CMD_HELP_EXTEND = frozenset((
    "!help-extend", "/help-extend", "!helpextend", "/helpextend",
))

_CMD_ALIASES: Dict[str, str] = {}
for _a in _CMD_CODE:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "code"
_CMD_ALIASES["steamguard"] = "code"
for _a in _CMD_TIME:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "time"
for _a in _CMD_EXTEND:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "extend"
for _a in _CMD_STOCK:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "stock"
for _a in _CMD_HELP:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "help"
for _a in _CMD_LOGIN:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "login"
for _a in _CMD_GAMES:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "games"
for _a in _CMD_RULES:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "rules"
for _a in _CMD_HELP_EXTEND:
    _CMD_ALIASES[_a.lstrip("!/").lower()] = "help_extend"
_CMD_ALIASES["help_extend"] = "help_extend"
_CMD_ALIASES.update({
    "guard": "code", "steamguard": "code",
    "timeleft": "time", "осталось": "time",
    "остаток": "stock", "склад": "stock",
    "accounts": "accounts", "аккаунты": "accounts",
})

_INVISIBLE_CHARS = ("\ufeff", "\u200b", "\u200c", "\u200d", "\u200e", "\u200f", "\u2060",
                    "\ufe0f", "\ufffc", "\u00ad")

def _normalize_chat_text(text: str) -> str:
    if not text:
        return ""
    s = str(text)
    for ch in _INVISIBLE_CHARS:
        s = s.replace(ch, "")
    s = re.sub(r"[\u200b-\u200f\ufe00-\ufe0f\ufffc\u00ad]+", "", s)
    return s.strip()

def _parse_chat_command(text: str) -> Tuple[Optional[str], Optional[str]]:
    """Распознаёт команду в чате FunPay. Только с префиксом ! или /."""
    if not text:
        return None, None
    line = _normalize_chat_text(text).split("\n", 1)[0]
    line = line.replace("！", "!").replace("／", "/")
    if not line or line[0] not in "!/":
        return None, None
    body = line.lstrip("!/").strip()
    if not body:
        return None, None
    low = body.lower()
    if low in ("help-extend", "helpextend", "help_extend", "помощь продление"):
        return "help_extend", None
    if low.replace(" ", "") in ("help-extend", "helpextend", "help_extend"):
        return "help_extend", None
    m = re.match(r"^(?:accounts|аккаунты)(?:\s+(\S+))?\s*$", low, re.I)
    if m:
        return "accounts", m.group(1)
    parts = low.split(None, 1)
    word = parts[0]
    arg = parts[1].strip() if len(parts) > 1 else None
    if word in ("help-extend", "helpextend", "help_extend"):
        return "help_extend", None
    cmd = _CMD_ALIASES.get(word)
    if not cmd:
        return None, None
    if cmd == "accounts":
        return "accounts", arg
    if cmd in ("extend", "code", "time", "login"):
        return cmd, arg
    return cmd, None

def _display_game_tag(tag: str) -> str:
    return (tag or "").strip().upper() or "?"

def _game_emoji(tag: str) -> str:
    t = _ntag(tag).replace(" ", "")
    if "repo" in t:
        return "🤖"
    if "peak" in t:
        return "👽"
    if "human" in t or "hff" in t or "fallflat" in t.replace("_", ""):
        return "👾"
    return "🎮"

def _chat_sep() -> str:
    return "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈"

def _multi_cmd_hint(cmd: str) -> str:
    return (
        f"💡 <b>Одна аренда:</b> <code>!{cmd} ID</code> "
        f"или <code>!{cmd} логин</code>"
    )

def _safe_err(e: Exception) -> str:
    text = (str(e) or "").strip() or repr(e)
    if not text or text in ("''", '""', "()"):
        text = type(e).__name__
    else:
        text = f"{type(e).__name__}: {text}"
    text = re.sub(r'<[^>]+>', '', text)
    text = _html.escape(text)
    return text[:400]

def _period_label(h: int) -> str:
    return _PERIOD_LABELS.get(h, f"{h}ч")

def _format_periods(hours: List[int]) -> str:
    uniq = sorted({int(h) for h in hours if h})
    return ", ".join(_period_label(h) for h in uniq) if uniq else "—"

def _parse_hours_input(text: str) -> Optional[int]:
    """Число часов: 5, 5ч, неделя, месяц, 720, 1.5 → 2."""
    if not text:
        return None
    s = _normalize_chat_text(str(text)).lower().replace(",", ".")
    compact = re.sub(r"\s+", "", s)
    for word, hours in _HOURS_WORD_ALIASES.items():
        if word in compact:
            return hours if MIN_CUSTOM_HOURS <= hours <= MAX_CUSTOM_HOURS else None
    m = re.search(r"(\d+(?:\.\d+)?)\s*(ч|час|часа|часов|h|hr|hour|hours)?", s)
    if not m:
        return None
    try:
        v = float(m.group(1))
    except (TypeError, ValueError):
        return None
    unit = (m.group(2) or "").strip()
    if unit in ("д", "дн", "день", "дня", "дней", "day", "days"):
        v *= 24
    elif unit in ("н", "нед", "неделя", "week"):
        v = 168
    elif unit in ("м", "мес", "месяц", "month"):
        v = 720
    h = int(round(v))
    if h < MIN_CUSTOM_HOURS or h > MAX_CUSTOM_HOURS:
        return None
    return h

def _order_package_hours(order: "RentOrder") -> int:
    """Часы пакета лота (1 шт. = 1 пакет), не итог заказа."""
    pkg = getattr(order, "package_hours", None)
    if pkg is not None and float(pkg) > 0:
        return int(pkg)
    if order.lot_id and SETTINGS:
        lc = SETTINGS.get_lot(str(order.lot_id))
        if lc and not lc.is_extend():
            return int(lc.rent_package_hours())
    return int(float(order.hours or 0))

def _review_rule_label(rule: "ReviewRule") -> str:
    return (
        f"пакет ≥ {_period_label(int(rule.rent_hours))} "
        f"→ +{_period_label(int(rule.bonus_hours)) if rule.bonus_hours == int(rule.bonus_hours) else f'{rule.bonus_hours}ч'}"
    )

def _review_threshold_keyboard(back_cb: str) -> K:
    kb = K(row_width=3)
    for h in REVIEW_THRESH_PRESETS:
        kb.add(B(_period_label(h), None, f"{CBT.REV_HRS}:{h}"))
    kb.row(B(f"✏️ Свой порог ({MIN_CUSTOM_HOURS}–{MAX_CUSTOM_HOURS} ч)",
             None, CBT.REV_THRESH_CUSTOM))
    kb.add(B("⬅️ Назад", None, back_cb))
    return kb

def _review_bonus_keyboard(threshold: int, back_cb: str) -> K:
    kb = K(row_width=3)
    for bh in REVIEW_BONUS_PRESETS:
        bl = _period_label(int(bh)) if bh == int(bh) else f"{bh}ч"
        kb.add(B(f"+{bl}", None, f"{CBT.REV_BON}:{threshold}:{int(bh)}"))
    kb.row(B(f"✏️ Свой бонус ({MIN_CUSTOM_HOURS}–{MAX_CUSTOM_HOURS} ч)",
             None, f"{CBT.REV_BONUS_CUSTOM}:{threshold}"))
    kb.add(B("⬅️ Назад", None, CBT.REV_ADD))
    return kb

def _hours_selection_hint(selected: List[int]) -> str:
    if not selected:
        return ""
    return f"\n\n✅ <b>Выбрано:</b> <code>{_format_periods(selected)}</code>"

def _package_hours_keyboard(
    current: int, set_cb_prefix: str, custom_cb: str, back_cb: str,
) -> K:
    """Кнопки пресетов + свой период. set_cb_prefix + :H → callback."""
    kb = K(row_width=3)
    for h in ALL_PERIODS:
        kb.add(B(_period_label(h), None, f"{set_cb_prefix}:{h}"))
    kb.row(B(f"✏️ Свой период ({MIN_CUSTOM_HOURS}–{MAX_CUSTOM_HOURS} ч)",
             None, custom_cb))
    kb.add(B("⬅️ Назад", None, back_cb))
    return kb

def _now() -> datetime:
    return datetime.now(MOSCOW_TZ)

def _fmt(dt: datetime) -> str:
    return dt.strftime("%Y-%m-%d %H:%M:%S")

_DT_FMT = "%Y-%m-%d %H:%M:%S"

def _parse(s: str) -> datetime:
    try:
        return MOSCOW_TZ.localize(datetime.strptime(s, _DT_FMT))
    except Exception:
        return _now()

def _ntag(tag: str) -> str:
    return tag.strip().lower()

def _extract_lot_id(text: str) -> Optional[str]:
    if not text:
        return None
    s = text.strip()
    m = re.search(r"[?&]id=(\d+)", s)
    if m:
        return m.group(1)
    m = re.search(r"/offer/?(\d+)", s)
    if m:
        return m.group(1)
    m = re.search(r"\b(\d{5,})\b", s)
    if m:
        return m.group(1)
    return None

def _remaining_str(end: str) -> str:
    rem = (_parse(end) - _now()).total_seconds()
    if rem <= 0:
        return "Истекло"
    h, m = divmod(int(rem), 3600)
    return f"{h}ч {m // 60}м"

def _gen_password(length: int = 20) -> str:
    alpha = string.ascii_letters + string.digits
    while True:
        pwd = ''.join(secrets.choice(alpha) for _ in range(length))
        if (any(c.isupper() for c in pwd) and any(c.islower() for c in pwd)
                and any(c.isdigit() for c in pwd)):
            return pwd

def _is_on(v: bool) -> str:
    return "🟢" if v else "🔴"

def _get_path(filename: str) -> str:
    return os.path.join(os.path.dirname(__file__), "..", "storage", "plugins",
                        "auto_steam_rent", f"{filename}.json" if "." not in filename else filename)

os.makedirs(os.path.dirname(_get_path("x")), exist_ok=True)

def _load_json(filename: str) -> Any:
    p = _get_path(filename)
    if not os.path.exists(p):
        return {}
    try:
        with open(p, encoding="utf-8") as f:
            content = f.read().strip()
        if not content:
            return {}
        return json.loads(content)
    except (json.JSONDecodeError, OSError) as e:
        logger.warning(f"[AutoSteamRent] Не удалось прочитать {filename}: {e} — используем пустой объект")
        return {}

_file_lock = threading.Lock()

def _save_json(filename: str, data: Any):
    p = _get_path(filename)
    with _file_lock:
        dir_name = os.path.dirname(p)
        try:
            fd, tmp_path = tempfile.mkstemp(dir=dir_name, suffix=".tmp")
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump(data, f, indent=4, ensure_ascii=False, default=str)
            if os.path.exists(p):
                os.replace(tmp_path, p)
            else:
                os.rename(tmp_path, p)
        except Exception as _e:
            try:
                if os.path.exists(tmp_path):
                    os.unlink(tmp_path)
            except Exception:
                pass
            try:
                with open(p, "w", encoding="utf-8") as f:
                    json.dump(data, f, indent=4, ensure_ascii=False, default=str)
            except Exception as _e2:
                logger.error(f"[AutoSteamRent] Не удалось сохранить {filename}: {_e2}")

_LOTS_STATUS_CACHE_TTL = 180.0

_fp_lot_active_cache: Dict[str, Optional[bool]] = {}

_fp_lot_active_cache_at: float = 0

def _short_fp_lot_err(e: BaseException) -> str:
    t = str(e)
    if "Предложение не найдено" in t or "Offer not found" in t:
        return "лот удалён или ID неверный (FunPay: «Предложение не найдено»)"
    return t[:400]

def _get_fp_lot_active(c, lot_id: str) -> Optional[bool]:
    """Статус своего лота на FunPay (вкл/выкл) через offerEdit — у LotShortcut нет .active."""
    try:
        return c.account.get_lot_fields(int(lot_id)).active
    except Exception as e:
        logger.debug(f"[AutoSteamRent] get_lot_fields({lot_id}): {e}")
        return None

def _get_fp_lots_active_map(c, *, prefer_cache: bool = False) -> Dict[str, Optional[bool]]:
    global _fp_lot_active_cache, _fp_lot_active_cache_at
    if not SETTINGS or not SETTINGS.lots:
        return {}
    now = time.time()
    cache_ok = (
        _fp_lot_active_cache_at
        and (now - _fp_lot_active_cache_at) < _LOTS_STATUS_CACHE_TTL
        and all(str(lid) in _fp_lot_active_cache for lid in SETTINGS.lots)
    )
    if cache_ok or (prefer_cache and _fp_lot_active_cache):
        return dict(_fp_lot_active_cache)
    result: Dict[str, Optional[bool]] = {}
    for lid in SETTINGS.lots:
        result[str(lid)] = _get_fp_lot_active(c, str(lid))
    _fp_lot_active_cache = result
    _fp_lot_active_cache_at = now
    logger.debug(f"[AutoSteamRent] статусы лотов FunPay: {result}")
    return result

def _fp_lot_icon(fp_active: Dict[str, Optional[bool]], lid: str) -> str:
    st = fp_active.get(str(lid)) if fp_active else None
    return "🟢" if st is True else ("🔴" if st is False else "⚪")

LOTS_TAGS_PER_PAGE = 8
LOTS_FOLDER_PER_PAGE = 10
LOTS_EXT_PER_PAGE = 10

def _lots_paginate(items: List, page: int, per_page: int) -> Tuple[List, int, int]:
    if not items:
        return [], 0, 1
    total_pages = max(1, (len(items) + per_page - 1) // per_page)
    page = max(0, min(int(page), total_pages - 1))
    start = page * per_page
    return items[start:start + per_page], page, total_pages

def _lots_append_pages(kb: K, page: int, total_pages: int, cb_prefix: str) -> None:
    if total_pages <= 1:
        return
    nav = []
    if page > 0:
        nav.append(B("◀️", None, f"{cb_prefix}:{page - 1}"))
    nav.append(B(f"· {page + 1}/{total_pages} ·", None, f"{cb_prefix}:{page}"))
    if page < total_pages - 1:
        nav.append(B("▶️", None, f"{cb_prefix}:{page + 1}"))
    kb.row(*nav)

def _get_fp_lots_active_for_lids(c, lot_ids: List[str]) -> Dict[str, Optional[bool]]:
    """Статусы только для указанных лотов (не тянем весь список)."""
    global _fp_lot_active_cache, _fp_lot_active_cache_at
    result: Dict[str, Optional[bool]] = {}
    for lid in lot_ids:
        key = str(lid)
        result[key] = _get_fp_lot_active(c, key)
    _fp_lot_active_cache.update(result)
    _fp_lot_active_cache_at = time.time()
    return result

def _tag_lots_summary(tag: str, lids: List[str]) -> str:
    free = AccountRepo.count_free(tag).get(_ntag(tag), 0)
    pkgs: Set[int] = set()
    for lid in lids:
        lc = SETTINGS.get_lot(lid)
        if lc:
            pkgs.add(int(lc.hours))
    if pkgs:
        pkg_s = "/".join(_period_label(h) for h in sorted(pkgs)[:4])
        if len(pkgs) > 4:
            pkg_s += "…"
    else:
        pkg_s = "—"
    return f"{len(lids)} лот. · {free} акк. · {pkg_s}"

def _lots_menu_layout() -> Tuple[Dict[str, List[str]], List[str]]:
    """Тег → [lot_id,…] (аренда); отдельно лоты продления."""
    by_tag: Dict[str, List[str]] = defaultdict(list)
    extend_ids: List[str] = []
    for lid in SETTINGS.lots:
        lc = SETTINGS.get_lot(lid)
        if not lc:
            continue
        if lc.is_extend():
            extend_ids.append(str(lid))
        else:
            by_tag[_ntag(lc.tag)].append(str(lid))
    return dict(by_tag), extend_ids

def _invalidate_lots_cache():
    global _fp_lot_active_cache, _fp_lot_active_cache_at
    _fp_lot_active_cache.clear()
    _fp_lot_active_cache_at = 0

def _toggle_fp_lots_for_tag(c, tag: str, enable: bool) -> List[str]:
    tag = _ntag(tag)
    with _toggling_lock:
        if tag in _toggling_tags:
            return []
        _toggling_tags.add(tag)
    try:
        lot_ids = [lid for lid in SETTINGS.lots
                   if _ntag((SETTINGS.get_lot(lid) or LotConfig(tag="default", hours=24)).tag) == tag
                   and not (SETTINGS.get_lot(lid) or LotConfig(tag="default")).is_extend()]
        toggled = []
        for lid in lot_ids:
            try:
                lf = c.account.get_lot_fields(int(lid))
                if lf.active != enable:
                    lf.active = enable
                    c.account.save_lot(lf)
                    toggled.append(lid)
                    logger.debug(f"[AutoSteamRent] Лот #{lid} {'включён' if enable else 'выключен'} на FunPay")
            except Exception as e:
                logger.warning(f"[AutoSteamRent] Ошибка переключения лота #{lid}: {_short_fp_lot_err(e)}")
        _invalidate_lots_cache()
        return toggled
    finally:
        with _toggling_lock:
            _toggling_tags.discard(tag)

class RentStatus:
    FREE = "FREE"
    BUSY = "BUSY"
    ACTIVE = "ACTIVE"
    ERROR = "ERROR"
    NO_GUARD = "NO_GUARD"
    FINISHED = "FINISHED"
    REFUND = "REFUND"

class SteamGuard:
    _time_offset: int = 0
    _last_sync: float = 0
    SYNC_INTERVAL: int = 300
    SYMBOLS = "23456789BCDFGHJKMNPQRTVWXY"
    _QUERY_TIME_URL = "https://api.steampowered.com/ITwoFactorService/QueryTime/v0001"

    @classmethod
    def _decode_secret(cls, secret: str) -> bytes:
        s = (secret or "").strip().replace(" ", "").replace("\n", "").replace("\r", "")
        if not s:
            raise ValueError("empty shared_secret")
        pad = (4 - len(s) % 4) % 4
        if pad:
            s += "=" * pad
        try:
            return base64.b64decode(s, validate=False)
        except Exception:
            return base64.urlsafe_b64decode(s)

    @classmethod
    def _parse_server_time(cls, data: dict) -> int:
        st = (data.get("response") or {}).get("server_time")
        if st is None:
            raise ValueError("server_time missing in QueryTime response")
        return int(st)

    @classmethod
    def _querytime_tries(cls) -> List[Tuple[Optional[Dict[str, Any]], str]]:
        tries: List[Tuple[Optional[Dict[str, Any]], str]] = [(None, "напрямую")]
        seen = set()
        for raw in _steam_proxy_list()[:4]:
            for url in _proxy_protocol_urls(raw):
                p = _parse_steam_proxy(url)
                if not p:
                    continue
                key = (p["scheme"], p["host"], p["port"])
                if key in seen:
                    continue
                seen.add(key)
                tries.append((p, f"{p['scheme']}://{p['host']}:{p['port']}"))
        return tries

    @classmethod
    def sync_time_sync(cls) -> int:
        import requests as req
        last_err = None
        for parsed, how in cls._querytime_tries():
            proxies = None
            if parsed:
                proxies = {"http": parsed["aiohttp_url"], "https": parsed["aiohttp_url"]}
            try:
                resp = req.post(cls._QUERY_TIME_URL, data={"steamid": "0"}, timeout=8,
                                proxies=proxies)
                if resp.status_code == 200:
                    cls._time_offset = cls._parse_server_time(resp.json()) - int(time.time())
                    cls._last_sync = time.time()
                    if how != "напрямую":
                        logger.debug(f"[AutoSteamRent] QueryTime OK ({how})")
                    return cls._time_offset
                last_err = f"HTTP {resp.status_code}"
            except Exception as e:
                last_err = e
                logger.debug(f"[AutoSteamRent] QueryTime {how}: {e}")
        logger.warning(
            "[AutoSteamRent] Не удалось синхронизировать время Steam — "
            f"коды могут быть неверными ({last_err})"
        )
        return cls._time_offset

    @classmethod
    async def sync_time_async(cls) -> int:
        last_err = None
        for parsed_try, how in cls._querytime_tries():
            try:
                session_kw: Dict[str, Any] = {
                    "timeout": aiohttp.ClientTimeout(total=12, connect=8, sock_connect=8),
                    "connector": aiohttp.TCPConnector(ssl=False),
                    "trust_env": False,
                }
                post_kw: Dict[str, Any] = {"data": {"steamid": "0"}}
                if parsed_try and parsed_try.get("is_socks"):
                    from aiohttp_socks import ProxyConnector
                    session_kw["connector"] = ProxyConnector.from_url(
                        parsed_try["aiohttp_url"], ssl=False, rdns=True)
                elif parsed_try:
                    post_kw["proxy"] = parsed_try["aiohttp_url"]
                async with aiohttp.ClientSession(**session_kw) as s:
                    async with s.post(cls._QUERY_TIME_URL, **post_kw) as resp:
                        if resp.status == 200:
                            d = await resp.json()
                            cls._time_offset = cls._parse_server_time(d) - int(time.time())
                            cls._last_sync = time.time()
                            return cls._time_offset
                        last_err = f"HTTP {resp.status}"
            except Exception as e:
                last_err = e
                logger.debug(f"[AutoSteamRent] QueryTime {how}: {e}")
        logger.warning(f"[AutoSteamRent] Не удалось синхронизировать время Steam (async): {last_err}")
        return cls._time_offset

    @classmethod
    def _steam_time(cls) -> int:
        return int(time.time()) + cls._time_offset

    @classmethod
    def _seconds_until_next_window(cls) -> int:
        return 30 - (cls._steam_time() % 30)

    @classmethod
    def _generate(cls, shared_secret: str) -> str:
        ts = cls._steam_time()
        tw = ts // 30
        sb = cls._decode_secret(shared_secret)
        hr = hmac.new(sb, struct.pack(">Q", tw), sha1).digest()
        o = hr[19] & 0x0F
        v = struct.unpack(">I", hr[o:o + 4])[0] & 0x7FFFFFFF
        c = ""
        for _ in range(5):
            c += cls.SYMBOLS[v % len(cls.SYMBOLS)]
            v //= len(cls.SYMBOLS)
        return c

    @classmethod
    def _ensure_time_synced(cls, force: bool = False):
        if force or cls._last_sync == 0 or time.time() - cls._last_sync > cls.SYNC_INTERVAL:
            cls.sync_time_sync()

    @classmethod
    def code_sync(cls, shared_secret: str, *, force_sync: bool = False) -> str:
        if not shared_secret:
            return "NO_SECRET"
        cls._ensure_time_synced(force=force_sync)
        try:
            return cls._generate(shared_secret)
        except Exception as e:
            logger.warning(f"[AutoSteamRent] Ошибка генерации Steam Guard: {e}")
            return "ERROR"

    @classmethod
    async def code_async(cls, shared_secret: str, *, force_sync: bool = False) -> str:
        if not shared_secret:
            return "NO_SECRET"
        if force_sync or cls._last_sync == 0 or time.time() - cls._last_sync > cls.SYNC_INTERVAL:
            await cls.sync_time_async()
        try:
            return cls._generate(shared_secret)
        except Exception as e:
            logger.warning(f"[AutoSteamRent] Ошибка генерации Steam Guard (async): {e}")
            return "ERROR"

def _generate_confirmation_key(identity_secret: str, timestamp: int, tag: str) -> str:
    sb = SteamGuard._decode_secret(identity_secret)
    data = struct.pack(">Q", timestamp) + tag.encode("utf-8")
    return base64.b64encode(hmac.new(sb, data, sha1).digest()).decode("utf-8")

_proxy_rr_lock = threading.Lock()
_proxy_rr_index = 0

def _steam_proxy_list() -> List[str]:
    if not SETTINGS:
        return []
    items: List[str] = []
    raw_list = getattr(SETTINGS, "steam_proxies", None)
    if isinstance(raw_list, list):
        items.extend(str(x).strip() for x in raw_list if str(x).strip())
    old = str(getattr(SETTINGS, "steam_proxy", "") or "").strip()
    if old and old not in items:
        items.insert(0, old)
    out: List[str] = []
    seen = set()
    for s in items:
        if not _parse_steam_proxy(s):
            continue
        key = s.lower()
        if key in seen:
            continue
        seen.add(key)
        out.append(s)
    return out

def _steam_proxy_raw() -> str:
    lst = _steam_proxy_list()
    return lst[0] if lst else ""

def _save_steam_proxies(items: List[str]):
    SETTINGS.steam_proxies = list(items)
    SETTINGS.steam_proxy = items[0] if items else ""
    _save_settings()

def _pick_steam_proxy() -> str:
    """Следующий прокси по кругу. Один адрес на всю смену пароля."""
    global _proxy_rr_index
    proxies = _steam_proxy_list()
    if not proxies:
        return ""
    with _proxy_rr_lock:
        i = _proxy_rr_index % len(proxies)
        _proxy_rr_index += 1
        chosen = proxies[i]
    parsed = _parse_steam_proxy(chosen)
    if parsed:
        logger.info(
            f"[AutoSteamRent] Прокси {i + 1}/{len(proxies)}: "
            f"{parsed['scheme']}://{parsed['host']}:{parsed['port']}"
        )
    return chosen

def _looks_ipv4(s: str) -> bool:
    parts = (s or "").split(".")
    if len(parts) != 4:
        return False
    try:
        return all(p.isdigit() and 0 <= int(p) <= 255 for p in parts)
    except ValueError:
        return False

def _looks_host(s: str) -> bool:
    s = (s or "").strip().strip("[]")
    if not s or " " in s:
        return False
    if _looks_ipv4(s) or s.lower() == "localhost":
        return True
    return "." in s or all(c.isalnum() or c in "-_" for c in s)

def _looks_port(s: str) -> bool:
    try:
        n = int(s)
        return 1 <= n <= 65535
    except (TypeError, ValueError):
        return False

def _split_proxy_lines(text: str) -> List[str]:
    s = (text or "").replace("\r\n", "\n").replace("\r", "\n")
    s = s.replace(";", "\n").replace("|", "\n")
    s = re.sub(r"(:(?:\d{2,5}))\s*,\s*", r"\1\n", s)
    s = re.sub(
        r"\s*,\s*(?=(?:\d{1,3}\.){3}\d{1,3}:|(?:https?|socks5h?|socks4)://)",
        "\n",
        s,
        flags=re.I,
    )
    parts: List[str] = []
    for chunk in s.splitlines():
        line = chunk.strip().strip(",;")
        if not line or line.startswith("#") or line.startswith("//"):
            continue
        if line.lower() in ("proxy", "proxies", "ip:port", "ip:port:user:pass",
                            "user:pass@ip:port", "host:port:user:pass"):
            continue
        line = line.strip("\"'")
        if "," in line:
            bits = [b.strip().strip("\"'") for b in line.split(",") if b.strip()]
            parsed_ok = [b for b in bits if _parse_steam_proxy(b)]
            if len(parsed_ok) >= 2:
                parts.extend(bits)
                continue
        parts.append(line)
    return parts

def _normalize_proxy_line(raw: str) -> Optional[str]:
    s = (raw or "").strip().strip("\"'")
    if not s:
        return None
    scheme_prefix = "socks5"
    low = s.lower()
    for sch in ("socks5h", "socks5", "socks4", "https", "http"):
        if low.startswith(sch + "://"):
            return s
        if low.startswith(sch + " "):
            scheme_prefix = "socks5" if sch.startswith("socks") else sch
            s = s[len(sch):].strip()
            low = s.lower()
            break
    if "://" in s:
        return s
    if "@" in s:
        left, right = s.rsplit("@", 1)
        rhost = right.split(":")[0]
        if _looks_host(rhost) and ":" in right and _looks_port(right.split(":")[-1]):
            return f"{scheme_prefix}://{s}"
        hp = left.split(":")
        if len(hp) >= 2 and _looks_host(hp[0]) and _looks_port(hp[1]):
            user, _, pw = right.partition(":")
            return (
                f"{scheme_prefix}://{urllib.parse.quote(user, safe='')}:"
                f"{urllib.parse.quote(pw, safe='')}@{hp[0]}:{hp[1]}"
            )
        return None
    bits = s.split()
    if len(bits) in (2, 4) and _looks_port(bits[1]):
        if len(bits) == 2:
            return f"{scheme_prefix}://{bits[0]}:{bits[1]}"
        return (
            f"{scheme_prefix}://{urllib.parse.quote(bits[2], safe='')}:"
            f"{urllib.parse.quote(bits[3], safe='')}@{bits[0]}:{bits[1]}"
        )
    parts = s.split(":")
    if len(parts) == 2 and _looks_port(parts[1]):
        return f"{scheme_prefix}://{s}"
    if len(parts) >= 3 and _looks_host(parts[0]) and _looks_port(parts[1]):
        user = parts[2] if len(parts) >= 3 else ""
        pw = ":".join(parts[3:]) if len(parts) >= 4 else ""
        sch = "http" if int(parts[1]) in _HTTP_PROXY_PORTS else scheme_prefix
        if user:
            return (
                f"{sch}://{urllib.parse.quote(user, safe='')}:"
                f"{urllib.parse.quote(pw, safe='')}@{parts[0]}:{parts[1]}"
            )
        return f"{sch}://{parts[0]}:{parts[1]}"
    if len(parts) >= 4 and _looks_port(parts[-1]) and _looks_host(parts[-2]):
        host, port = parts[-2], parts[-1]
        user, pw = parts[0], ":".join(parts[1:-2])
        return (
            f"{scheme_prefix}://{urllib.parse.quote(user, safe='')}:"
            f"{urllib.parse.quote(pw, safe='')}@{host}:{port}"
        )
    return None

def _parse_steam_proxy(raw: str) -> Optional[Dict[str, Any]]:
    s = _normalize_proxy_line(raw)
    if not s:
        return None
    if "://" not in s:
        s = "http://" + s
    u = urllib.parse.urlparse(s)
    scheme = (u.scheme or "").lower()
    if scheme == "socks5h":
        scheme = "socks5"
    if scheme not in ("http", "https", "socks4", "socks5"):
        return None
    host = u.hostname
    port = u.port
    if not host or not port:
        return None
    username = urllib.parse.unquote(u.username) if u.username else None
    password = urllib.parse.unquote(u.password) if u.password else None
    netloc_host = f"{host}:{port}"
    if username:
        userinfo = urllib.parse.quote(username, safe="")
        if password is not None:
            userinfo += ":" + urllib.parse.quote(password, safe="")
        netloc = f"{userinfo}@{netloc_host}"
    else:
        netloc = netloc_host
    aiohttp_url = f"{scheme}://{netloc}"
    if scheme == "socks5":
        aiohttp_url = f"socks5://{netloc}"
    pw: Dict[str, Any] = {"server": f"{scheme}://{netloc_host}"}
    if username:
        pw["username"] = username
        pw["password"] = password or ""
    return {
        "scheme": scheme,
        "host": host,
        "port": int(port),
        "username": username,
        "password": password,
        "aiohttp_url": aiohttp_url,
        "playwright": pw,
        "is_socks": scheme.startswith("socks"),
    }

def _rebuild_proxy_url(parsed: Dict[str, Any], scheme: str) -> str:
    host, port = parsed["host"], parsed["port"]
    user, pw = parsed.get("username"), parsed.get("password")
    if user:
        return (
            f"{scheme}://{urllib.parse.quote(str(user), safe='')}:"
            f"{urllib.parse.quote(str(pw or ''), safe='')}@{host}:{port}"
        )
    return f"{scheme}://{host}:{port}"

def _flipped_proxy_url(parsed: Optional[Dict[str, Any]]) -> Optional[str]:
    if not parsed:
        return None
    new_scheme = "http" if parsed.get("is_socks") else "socks5"
    return _rebuild_proxy_url(parsed, new_scheme)

def _proxy_protocol_urls(raw: str) -> List[str]:
    """Не дублируем HTTP на SOCKS-порты."""
    parsed = _parse_steam_proxy(raw)
    if not parsed:
        return [raw] if (raw or "").strip() else []
    port = int(parsed["port"])
    user_scheme = parsed["scheme"]
    if user_scheme.startswith("socks") or parsed.get("is_socks") or port not in _HTTP_PROXY_PORTS:
        order = ["socks5"]
    elif user_scheme == "https":
        order = ["https"]
    else:
        order = ["http"]
    urls: List[str] = []
    seen = set()
    for sch in order:
        u = _rebuild_proxy_url(parsed, sch)
        if u not in seen:
            seen.add(u)
            urls.append(u)
    return urls

def _proxy_ep_key(parsed: Optional[Dict[str, Any]]) -> str:
    if not parsed:
        return "direct"
    return f"{parsed['host']}:{int(parsed['port'])}"

def _proxy_session_key(parsed: Optional[Dict[str, Any]]) -> str:
    """Уникальный выход: логин@хост:порт (разные сессии на одном прокси-шлюзе)."""
    if not parsed:
        return "direct"
    user = parsed.get("username") or ""
    return f"{user}@{parsed['host']}:{int(parsed['port'])}"

def _mark_proxy_dead(parsed: Optional[Dict[str, Any]], ttl: float = 2400):
    if not parsed:
        return
    key = _proxy_ep_key(parsed)
    _dead_proxy_until[key] = time.time() + ttl
    logger.info(f"[AutoSteamRent] {key} не пускает Steam — пропускаем {int(ttl / 60)} мин")

def _is_proxy_dead_raw(raw: str) -> bool:
    p = _parse_steam_proxy(raw)
    if not p:
        return False
    return time.time() < _dead_proxy_until.get(_proxy_ep_key(p), 0)

def _mark_proxy_connect_fail(parsed: Optional[Dict[str, Any]], ttl: float = 180):
    if not parsed:
        return
    key = _proxy_session_key(parsed)
    _proxy_connect_fail_until[key] = time.time() + ttl

def _is_proxy_connect_fail_raw(raw: str) -> bool:
    p = _parse_steam_proxy(raw)
    if not p:
        return False
    return time.time() < _proxy_connect_fail_until.get(_proxy_session_key(p), 0)

def _mark_getlist_burned(key: str, ttl: float = 1800):
    _getlist_burned_until[key] = time.time() + ttl

def _is_getlist_burned(key: str) -> bool:
    return time.time() < _getlist_burned_until.get(key, 0)

def _mark_getlist_account(login: str, ttl: float = 2400):
    _getlist_account_until[(login or "").lower()] = time.time() + ttl

def _getlist_account_left(login: str) -> int:
    until = _getlist_account_until.get((login or "").lower(), 0)
    return max(0, int(until - time.time()))

def _is_getlist_account_burned(login: str) -> bool:
    return _getlist_account_left(login) > 0

def _mark_getlist_global(ttl: float = 10800):
    global _getlist_global_until
    until = time.time() + ttl
    _getlist_global_until = max(_getlist_global_until, until)
    if SETTINGS is not None:
        try:
            SETTINGS.getlist_cooldown_until = _getlist_global_until
            _save_settings()
        except Exception:
            pass

def _getlist_global_left() -> int:
    stored = 0.0
    if SETTINGS is not None:
        try:
            stored = float(getattr(SETTINGS, "getlist_cooldown_until", 0) or 0)
        except (TypeError, ValueError):
            stored = 0.0
    until = max(_getlist_global_until, stored)
    return max(0, int(until - time.time()))

def _is_getlist_global_burned() -> bool:
    return _getlist_global_left() > 0

def _proxy_log_label(parsed: Optional[Dict[str, Any]]) -> str:
    """Хост:порт + обрезанный логин сессии (без пароля), чтобы различать выходы прокси."""
    if not parsed:
        return "напрямую"
    user = str(parsed.get("username") or "")
    hostport = f"{parsed['scheme']}://{parsed['host']}:{parsed['port']}"
    if not user:
        return hostport
    shown = user if len(user) <= 12 else f"{user[:10]}…"
    return f"{parsed['scheme']}://{shown}@{parsed['host']}:{parsed['port']}"

async def _exit_ip_via_proxy(raw: str) -> str:
    p = _parse_steam_proxy(raw)
    if not p:
        return "bad-proxy"
    timeout = aiohttp.ClientTimeout(total=12, connect=8, sock_connect=8)
    session_kw: Dict[str, Any] = {"timeout": timeout, "trust_env": False}
    req_kw: Dict[str, Any] = {}
    try:
        if p.get("is_socks"):
            from aiohttp_socks import ProxyConnector
            session_kw["connector"] = ProxyConnector.from_url(
                p["aiohttp_url"], ssl=False, rdns=True,
                force_close=True, family=socket.AF_INET)
        else:
            session_kw["connector"] = aiohttp.TCPConnector(ssl=False, family=socket.AF_INET)
            req_kw["proxy"] = p["aiohttp_url"]
        async with aiohttp.ClientSession(**session_kw) as sess:
            async with sess.get("https://api.ipify.org", **req_kw) as resp:
                ip = (await resp.text()).strip()
                return ip or f"HTTP {resp.status}"
    except Exception as e:
        return f"{type(e).__name__}"

async def _log_all_proxy_exit_ips():
    proxies = _steam_proxy_list()
    if not proxies:
        return
    rows = []
    for x in proxies:
        rows.append(await _exit_ip_via_proxy(x))
    seen: List[str] = []
    for raw, ip in zip(proxies, rows):
        if isinstance(ip, Exception):
            ip = type(ip).__name__
        label = _proxy_log_label(_parse_steam_proxy(raw))
        logger.info(f"[AutoSteamRent] Exit IP {label} → {ip}")
        if ip and "Error" not in str(ip) and str(ip)[0].isdigit():
            seen.append(str(ip))
    uniq = set(seen)
    if len(seen) >= 2 and len(uniq) == 1:
        logger.warning(
            f"[AutoSteamRent] Все прокси выходят в один IP {next(iter(uniq))} — "
            "Steam getlist их не различит, ротация логинов прокси бесполезна"
        )

def _spawn_proxy_ip_probe():
    def _run():
        try:
            asyncio.run(_log_all_proxy_exit_ips())
        except Exception as e:
            logger.debug(f"[AutoSteamRent] Exit IP probe: {e}")
    threading.Thread(target=_run, name="asr-exit-ip", daemon=True).start()

def _is_getlist_burned_raw(raw: str) -> bool:
    p = _parse_steam_proxy(raw)
    return _is_getlist_burned(_proxy_session_key(p) if p else "direct")

def _iter_login_proxies() -> List[str]:
    """Живые SOCKS первыми; каждая смена пароля стартует со следующего по кругу."""
    items = _steam_proxy_list()

    def rank(s: str):
        p = _parse_steam_proxy(s)
        burned = 1 if _is_getlist_burned_raw(s) else 0
        dead = 1 if _is_proxy_dead_raw(s) else 0
        connfail = 1 if _is_proxy_connect_fail_raw(s) else 0
        if not p:
            return (burned, dead, connfail, 9, 0)
        port = int(p["port"])
        if port in _SOCKS_PROXY_PORTS or (
            p.get("is_socks") and port not in _HTTP_PROXY_PORTS
        ):
            prefer = 0
        elif port in _HTTP_PROXY_PORTS:
            prefer = 2
        else:
            prefer = 1
        return (burned, dead, connfail, prefer, port)

    ranked = sorted(items, key=rank)
    if len(ranked) <= 1:
        return ranked
    global _proxy_rr_index
    with _proxy_rr_lock:
        start = _proxy_rr_index % len(ranked)
        _proxy_rr_index += 1
    return ranked[start:] + ranked[:start]

def _is_proxy_transport_error(e: BaseException) -> bool:
    name = type(e).__name__
    blob = f"{name} {e!r} {e}".lower()
    keys = (
        "connectionreset", "connectiontimeout", "connecttimeout",
        "clientproxyconnection", "clientconnector", "clientoserror",
        "proxyerror", "serverdisconnected", "clienthttpproxyerror",
        "socksconnectionerror", "oserror", "timeouterror",
        "cannot connect to host", "connection refused", "connection reset",
        "connection timeout", "proxy connection", "timed out",
    )
    if any(k in name.lower() for k in (
        "connectionreset", "connectiontimeout", "connecttimeout",
        "clientproxy", "clientconnector", "proxyerror", "oserror", "timeout",
    )):
        return True
    return any(k in blob for k in keys)

def _mask_proxy(raw: str) -> str:
    p = _parse_steam_proxy(raw)
    if not p:
        return (raw or "").strip() or "—"
    if p["username"]:
        return f'{p["scheme"]}://{p["username"]}:***@{p["host"]}:{p["port"]}'
    return f'{p["scheme"]}://{p["host"]}:{p["port"]}'

class _LocalHttpToSocks:
    """Локальный HTTP-прокси без пароля → SOCKS5 с логином (Chromium не умеет SOCKS5 auth)."""

    def __init__(self, parsed: Dict[str, Any]):
        self._parsed = parsed
        self._sock: Optional[socket.socket] = None
        self._stop = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self.port = 0

    def start(self) -> Dict[str, str]:
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))
        srv.listen(64)
        srv.settimeout(0.5)
        self._sock = srv
        self.port = srv.getsockname()[1]
        self._thread = threading.Thread(target=self._loop, name="asr-socks-bridge", daemon=True)
        self._thread.start()
        logger.info(
            f"[AutoSteamRent] Мост Chromium 127.0.0.1:{self.port} → "
            f"{self._parsed['scheme']}://{self._parsed['host']}:{self._parsed['port']}"
        )
        return {"server": f"http://127.0.0.1:{self.port}"}

    def stop(self):
        self._stop.set()
        if self._sock:
            try:
                self._sock.close()
            except Exception:
                pass
            self._sock = None

    def _loop(self):
        while not self._stop.is_set() and self._sock:
            try:
                conn, _ = self._sock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._handle, args=(conn,), daemon=True).start()

    def _open_upstream(self, host: str, port: int) -> socket.socket:
        import socks
        scheme = (self._parsed.get("scheme") or "socks5").lower()
        ptype = socks.SOCKS4 if scheme.startswith("socks4") else socks.SOCKS5
        s = socks.socksocket()
        s.set_proxy(
            ptype,
            self._parsed["host"],
            int(self._parsed["port"]),
            username=self._parsed.get("username") or None,
            password=self._parsed.get("password") or None,
        )
        s.settimeout(30)
        s.connect((host, int(port)))
        return s

    def _handle(self, conn: socket.socket):
        remote = None
        try:
            conn.settimeout(30)
            buf = b""
            while b"\r\n\r\n" not in buf and len(buf) < 65536:
                chunk = conn.recv(4096)
                if not chunk:
                    return
                buf += chunk
            head = buf.split(b"\r\n", 1)[0].decode("latin-1", errors="replace")
            parts = head.split()
            if len(parts) < 2:
                return
            if parts[0].upper() == "CONNECT":
                host, port_s = parts[1].rsplit(":", 1)
                remote = self._open_upstream(host, int(port_s))
                conn.sendall(b"HTTP/1.1 200 Connection Established\r\n\r\n")
                self._pipe(conn, remote)
                return
            conn.sendall(b"HTTP/1.1 405 Method Not Allowed\r\nConnection: close\r\n\r\n")
        except Exception as e:
            logger.debug(f"[AutoSteamRent] SOCKS-мост: {e}")
        finally:
            for s in (conn, remote):
                if s:
                    try:
                        s.close()
                    except Exception:
                        pass

    @staticmethod
    def _pipe(a: socket.socket, b: socket.socket):
        try:
            while True:
                ready, _, _ = select.select([a, b], [], [], 60)
                if not ready:
                    return
                for src in ready:
                    dst = b if src is a else a
                    try:
                        data = src.recv(65536)
                    except OSError:
                        return
                    if not data:
                        return
                    dst.sendall(data)
        except Exception:
            pass

def _playwright_proxy_spec(parsed: Optional[Dict[str, Any]]):
    """(proxy_dict, bridge_or_None) для Playwright."""
    if not parsed:
        return None, None
    if parsed.get("is_socks") and parsed.get("username"):
        bridge = _LocalHttpToSocks(parsed)
        return bridge.start(), bridge
    return parsed.get("playwright"), None

class SteamProxyRequestStrategy(BaseRequestStrategy):

    def __init__(self, parsed: Optional[Dict[str, Any]] = None, socks_rdns: bool = True):
        super().__init__()
        self._parsed = parsed
        self._socks_rdns = socks_rdns

    def _create_session(self) -> aiohttp.ClientSession:
        timeout = _STEAM_HTTP_TIMEOUT
        conn_kw: Dict[str, Any] = {
            "ssl": False,
            "force_close": False,
            "enable_cleanup_closed": True,
            "family": socket.AF_INET,
            "limit": 4,
        }
        if self._parsed and self._parsed.get("is_socks"):
            try:
                from aiohttp_socks import ProxyConnector
                connector = ProxyConnector.from_url(
                    self._parsed["aiohttp_url"],
                    rdns=self._socks_rdns,
                    **conn_kw,
                )
                logger.debug(
                    f"[AutoSteamRent] SOCKS session rdns={self._socks_rdns} "
                    f"{self._parsed.get('host')}:{self._parsed.get('port')}"
                )
                return aiohttp.ClientSession(
                    connector=connector, timeout=timeout, trust_env=False)
            except Exception as e:
                logger.warning(f"[AutoSteamRent] SOCKS-прокси недоступен: {e}")
        return aiohttp.ClientSession(
            connector=aiohttp.TCPConnector(**conn_kw),
            timeout=timeout,
            trust_env=False,
        )

    async def request(self, url: str, method: str, **kwargs: Any):
        if self._session is None:
            self._session = self._create_session()
        if self._parsed and not self._parsed.get("is_socks"):
            kwargs.setdefault("proxy", self._parsed["aiohttp_url"])
        kwargs.setdefault("timeout", _STEAM_HTTP_TIMEOUT)
        response = await self._session.request(method, url, **kwargs)
        error = response.headers.get("X-eresult")
        if error:
            check_steam_error(int(error))
        return response

class CustomSteam(_BaseSteam):

    def __init__(self, login, password, shared_secret, identity_secret, device_id, steamid,
                 proxy: Optional[str] = None, socks_rdns: bool = True):
        parsed = _parse_steam_proxy(proxy) if proxy else None
        super().__init__(login=login, password=password, steamid=steamid,
                         shared_secret=shared_secret, identity_secret=identity_secret,
                         device_id=device_id,
                         request_strategy=SteamProxyRequestStrategy(parsed, socks_rdns=socks_rdns))
        self._login = login
        self._pwd = password
        self._proxy_parsed = parsed
        self._socks_rdns = socks_rdns

    async def is_authorized(self) -> bool:
        # pysteamauth дергает /chat/clientjstoken до логина; через резидент
        # это часто таймаутится, хотя вход ещё не начинался.
        return False

    async def login_to_steam(self) -> None:
        await self._requests.bytes(
            method="GET",
            url="https://steamcommunity.com",
            headers={
                "User-Agent": (
                    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                    "AppleWebKit/537.36 (KHTML, like Gecko) "
                    "Chrome/120.0.0.0 Safari/537.36"
                )
            },
        )
        await super().login_to_steam()

    @property
    def login(self):
        return self._login

    @property
    def password(self):
        return self._pwd

    async def raw_request(self, method: str, url: str, **kw):
        from urllib3.util import parse_url
        parsed = parse_url(url)
        host = parsed.host or "steamcommunity.com"
        try:
            cookies = await self.cookies(host)
        except Exception:
            cookies = {}
        return await self._requests.request(method=method, url=url, cookies=cookies, **kw)

    async def login_mobile_access_token(self) -> Tuple[str, int]:
        """Логин в Steam с типом клиента MobileApp ради OAuth access_token для ITwoFactorService."""
        from aiohttp import FormData
        from pysteamauth.pb2.enums_pb2 import ESessionPersistence
        from pysteamauth.pb2.steammessages_auth.steamclient_pb2 import (
            CAuthentication_BeginAuthSessionViaCredentials_Request,
            CAuthentication_BeginAuthSessionViaCredentials_Response,
            EAuthSessionGuardType,
            EAuthTokenPlatformType,
        )

        keys = await self._getrsakey()
        encrypted_password = self._encrypt_password(keys)
        req_msg = CAuthentication_BeginAuthSessionViaCredentials_Request(
            account_name=self._login,
            encrypted_password=encrypted_password,
            encryption_timestamp=keys.timestamp,
            remember_login=True,
            platform_type=EAuthTokenPlatformType.k_EAuthTokenPlatformType_MobileApp,
            website_id="Mobile",
            persistence=ESessionPersistence.k_ESessionPersistence_Persistent,
            device_friendly_name="Android",
        )
        raw_begin = await self._requests.bytes(
            method="POST",
            url="https://api.steampowered.com/IAuthenticationService/BeginAuthSessionViaCredentials/v1",
            data=FormData(
                fields=[
                    ("input_protobuf_encoded", base64.b64encode(req_msg.SerializeToString()).decode("utf-8")),
                ],
            ),
        )
        auth_session = CAuthentication_BeginAuthSessionViaCredentials_Response.FromString(raw_begin)
        if auth_session.allowed_confirmations:
            conf_types = {c.confirmation_type for c in auth_session.allowed_confirmations}
            if EAuthSessionGuardType.k_EAuthSessionGuardType_DeviceCode in conf_types:
                if not (self._shared_secret or "").strip():
                    raise SteamAuthFatalError(
                        f"Steam требует код мобильного аутентификатора для {self._login}, но shared_secret отсутствует"
                    )
                server_time = await self.get_server_time()
                code = await _BaseSteam.get_steam_guard(self.shared_secret, server_time)
                await self._update_auth_session(
                    client_id=auth_session.client_id,
                    steamid=auth_session.steamid,
                    code=code,
                    code_type=EAuthSessionGuardType.k_EAuthSessionGuardType_DeviceCode,
                )
            elif (
                EAuthSessionGuardType.k_EAuthSessionGuardType_EmailCode in conf_types
                and EAuthSessionGuardType.k_EAuthSessionGuardType_None not in conf_types
            ):
                raise SteamAuthFatalError(
                    f"Аккаунт {self._login} защищён Email Guard — вход без кода с почты невозможен"
                )
        access_token = ""
        for poll_try in range(3):
            session = await self._poll_auth_session_status(
                client_id=auth_session.client_id,
                request_id=auth_session.request_id,
            )
            access_token = (getattr(session, "access_token", "") or "").strip()
            if access_token:
                break
            if poll_try < 2:
                await asyncio.sleep(1.5)
        if not access_token:
            raise SteamAuthFatalError(
                f"Steam не выдал MobileApp access_token для {self._login}"
            )
        sid = int(auth_session.steamid or self._steamid or 0)
        if sid and not self._steamid:
            self._steamid = sid
        return access_token, sid

class PasswordChangeParams:

    def __init__(self, s, account, reset, issueid, lost=0, **kwargs):
        self.s = int(s)
        self.account = int(account)
        self.reset = int(reset)
        self.issueid = int(issueid)
        self.lost = int(lost)

_MAFILE_SECRET_ALIASES = {
    "shared_secret": ("shared_secret", "SharedSecret", "sharedSecret"),
    "identity_secret": ("identity_secret", "IdentitySecret", "identitySecret"),
    "account_name": ("account_name", "AccountName", "accountName"),
    "revocation_code": ("revocation_code", "RevocationCode", "revocationCode"),
}

def _normalize_mafile(mf: dict) -> dict:
    out = dict(mf)
    for canonical, keys in _MAFILE_SECRET_ALIASES.items():
        if out.get(canonical):
            continue
        for k in keys:
            if out.get(k):
                out[canonical] = out[k]
                break
    return out

def _validate_mafile(mf: dict) -> List[str]:
    mf = _normalize_mafile(mf)
    missing = []
    for f in ("shared_secret", "identity_secret", "account_name"):
        if not mf.get(f):
            missing.append(f)
        elif f.endswith("_secret"):
            try:
                SteamGuard._decode_secret(str(mf[f]))
            except Exception:
                missing.append(f"{f} (невалидный base64)")
    return missing

def _warn_mafile(mf: dict) -> List[str]:
    warn = []
    if not mf.get("device_id"):
        warn.append("device_id")
    if not (mf.get("Session") or {}).get("SteamID"):
        warn.append("Session.SteamID")
    return warn

_acc_pwd_locks: Dict[int, threading.Lock] = {}

_acc_pwd_locks_mutex = threading.Lock()

_pwd_change_lock = threading.Lock()
_steam_pwd_serial = threading.Lock()

def _get_acc_lock(acc_id: int) -> threading.Lock:
    with _acc_pwd_locks_mutex:
        if acc_id not in _acc_pwd_locks:
            _acc_pwd_locks[acc_id] = threading.Lock()
        return _acc_pwd_locks[acc_id]

class SteamPasswordChanger:
    UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
          "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36")
    HELP = "https://help.steampowered.com"

    def __init__(self, mafile: dict, current_password: str):
        self.mafile = mafile
        self.current_password = current_password
        self.login = mafile.get("account_name", "")
        self.shared_secret = mafile.get("shared_secret", "")
        self.identity_secret = mafile.get("identity_secret", "")
        self.device_id = mafile.get("device_id", "")
        self.steamid = int((mafile.get("Session") or {}).get("SteamID", 0))
        self._steam: Optional[CustomSteam] = None
        missing = _validate_mafile(mafile)
        if missing:
            raise ValueError(f"Отсутствует в maFile: {', '.join(missing)}")
        full_check = _warn_mafile(mafile)
        if full_check:
            raise ValueError(f"Отсутствует в maFile (нужно для смены пароля): {', '.join(full_check)}")

    async def change_password(self) -> str:
        last_err: Optional[Exception] = None
        if _is_getlist_global_burned():
            left = _getlist_global_left()
            raise SteamRateLimitError(
                f"Steam getlist в глобальном лимите (~{max(1, left // 60)} мин). "
                "Смена пароля на любом аккаунте сейчас только продлит бан"
            )
        if _is_getlist_account_burned(self.login):
            left = _getlist_account_left(self.login)
            raise SteamRateLimitError(
                f"Steam getlist ещё в лимите для {self.login} "
                f"(аккаунт, не только IP). Подожди ~{max(1, left // 60)} мин"
            )
        proxies = _iter_login_proxies()
        if not proxies:
            return await self._change_password_once("")
        if not any(not _is_getlist_burned_raw(x) for x in proxies):
            raise SteamRateLimitError(
                "Все Steam-прокси в getlist-бане. Подожди 1–2 часа, "
                "не открывай wizard — каждый getlist продлевает лимит"
            )
        if not any(not _is_proxy_connect_fail_raw(x) for x in proxies):
            raise SteamProxyError(
                "Все Steam-прокси сейчас не открывают SOCKS. "
                "Подожди 2–3 мин и проверь доступность прокси-сервера"
            )
        used = set()
        for attempt, proxy in enumerate(proxies):
            if proxy in used:
                continue
            used.add(proxy)
            p0 = _parse_steam_proxy(proxy)
            if p0 and _is_getlist_burned(_proxy_session_key(p0)):
                logger.info(
                    f"[AutoSteamRent] Пропуск {_proxy_log_label(p0)} — "
                    "getlist на этом выходе уже в лимите"
                )
                continue
            if p0 and _is_proxy_connect_fail_raw(proxy):
                logger.info(
                    f"[AutoSteamRent] Пропуск {_proxy_log_label(p0)} — "
                    "недавно не открывал SOCKS"
                )
                continue
            if p0:
                listed = _steam_proxy_list()
                try:
                    slot = listed.index(proxy) + 1
                except ValueError:
                    slot = attempt + 1
                logger.info(
                    f"[AutoSteamRent] Прокси {slot}/{len(listed)}: "
                    f"{_proxy_log_label(p0)}"
                )
            try:
                return await self._change_password_once(proxy)
            except SteamRateLimitError as e:
                last_err = e
                _mark_getlist_global()
                try:
                    await self._close_steam()
                except Exception:
                    pass
                logger.error(
                    f"[AutoSteamRent] getlist Rate limit для {self.login} — "
                    "Steam режет mobileconf на всех аккаунтах. "
                    "Пауза ~3 ч, следующие прокси и логины не трогаем"
                )
                break
            except SteamProxyError as e:
                last_err = e
                if p0:
                    _mark_proxy_connect_fail(p0, ttl=180)
                if p0 and int(p0["port"]) in _HTTP_PROXY_PORTS:
                    _mark_proxy_dead(p0)
                if len(proxies) == 1:
                    logger.warning(
                        f"[AutoSteamRent] Единственный прокси, повтор смены пароля "
                        f"{self.login} через 8с"
                    )
                    await asyncio.sleep(8)
                    try:
                        return await self._change_password_once(proxy)
                    except SteamProxyError as e2:
                        last_err = e2
                        break
                logger.warning(
                    f"[AutoSteamRent] Прокси не пускает Steam для {self.login}: {e} "
                    "— следующий адрес"
                )
                if "семафор" in str(e).lower() or "semaphore" in str(e).lower():
                    await asyncio.sleep(8)
                continue
            except SteamConfirmError as e:
                last_err = e
                try:
                    await self._close_steam()
                except Exception:
                    pass
                logger.warning(
                    f"[AutoSteamRent] {e} — следующий прокси"
                )
                continue
        raise last_err or Exception(f"Mobile confirmation не принята для {self.login}")

    async def _change_password_once(self, proxy: str) -> str:
        new_password = _gen_password(20)
        urls = _proxy_protocol_urls(proxy) if proxy else []
        use_proxy = urls[0] if urls else proxy
        parsed_proxy = _parse_steam_proxy(use_proxy)
        if parsed_proxy:
            logger.info(
                f"[AutoSteamRent] Смена пароля {self.login} через прокси "
                f"{_proxy_log_label(parsed_proxy)}"
            )
        elif proxy:
            raise Exception(f"Некорректный Steam-прокси: {proxy}")
        self._steam = CustomSteam(
            login=self.login, password=self.current_password,
            shared_secret=self.shared_secret, identity_secret=self.identity_secret,
            device_id=self.device_id, steamid=self.steamid, proxy=use_proxy)
        self._current_proxy = use_proxy
        await self._login_steam(protocol_urls=urls)
        params = await self._get_wizard_params()
        logger.info(f"[AutoSteamRent] Wizard params: s={params.s} issueid={params.issueid}")
        await self._open_wizard_http(params)
        await asyncio.sleep(5)
        confirmed = await self._confirm_recovery(params)
        if not confirmed:
            raise SteamConfirmError(
                f"Mobile confirmation не принята для {self.login}"
            )
        logger.info(f"[AutoSteamRent] Мобильное подтверждение: {self.login} — OK")
        await self._poll_recovery(params)
        await self._verify_recovery_code(params)
        await self._get_next_step(params)
        key = await self._get_rsa_key()
        enc_old = self._encrypt(self.current_password, key["publickey_mod"], key["publickey_exp"])
        await self._verify_old_password(params, enc_old, key["timestamp"])
        logger.info(f"[AutoSteamRent] Старый пароль подтверждён: {self.login}")
        await self._check_password_available(new_password)
        key2 = await self._get_rsa_key()
        enc_new = self._encrypt(new_password, key2["publickey_mod"], key2["publickey_exp"])
        await self._do_change_password(params, enc_new, key2["timestamp"])
        logger.info(f"[AutoSteamRent] Пароль изменён: {self.login}")
        return new_password

    async def _close_steam(self):
        old = self._steam
        if old is None:
            return
        try:
            strat = getattr(old, "_requests", None)
            sess = getattr(strat, "_session", None) if strat else None
            if sess is not None:
                try:
                    if not sess.closed:
                        await sess.close()
                except Exception:
                    pass
                try:
                    strat._session = None
                except Exception:
                    pass
        except Exception:
            pass
        self._steam = None

    async def _recreate_steam(self, proxy: str, socks_rdns: bool = True):
        await self._close_steam()
        self._current_proxy = proxy
        self._steam = CustomSteam(
            login=self.login, password=self.current_password,
            shared_secret=self.shared_secret, identity_secret=self.identity_secret,
            device_id=self.device_id, steamid=self.steamid, proxy=proxy,
            socks_rdns=socks_rdns)

    async def _login_steam(self, protocol_urls: Optional[List[str]] = None):
        parsed0 = getattr(self._steam, "_proxy_parsed", None) if self._steam else None
        if protocol_urls:
            candidates = list(protocol_urls)
        elif parsed0:
            candidates = _proxy_protocol_urls(
                _rebuild_proxy_url(parsed0, parsed0["scheme"]))
        else:
            candidates = [""]
        last_err: Optional[BaseException] = None
        for cand in candidates:
            p = _parse_steam_proxy(cand) if cand else None
            cur = getattr(self._steam, "_proxy_parsed", None) if self._steam else None
            need_new = bool(
                p and (
                    not cur
                    or cur.get("scheme") != p.get("scheme")
                    or cur.get("host") != p.get("host")
                    or cur.get("port") != p.get("port")
                )
            )
            if need_new:
                logger.warning(
                    f"[AutoSteamRent] Пробуем {p['scheme']}://{p['host']}:{p['port']}"
                )
                await self._recreate_steam(cand)
            totp_retries = 0
            socks_rdns = True
            skip_totp_wait = False
            for attempt in range(3):
                try:
                    await SteamGuard.sync_time_async()
                    secs_left = SteamGuard._seconds_until_next_window()
                    if secs_left < 10 and not skip_totp_wait:
                        wait = secs_left + 3
                        logger.info(
                            f"[AutoSteamRent] Смена пароля: {self.login} — ожидание TOTP ({wait}с)"
                        )
                        await asyncio.sleep(wait)
                        await SteamGuard.sync_time_async()
                    skip_totp_wait = False
                    logger.info(f"[AutoSteamRent] Авторизация: {self.login} — вход в Steam...")
                    await self._steam.login_to_steam()
                    logger.info(f"[AutoSteamRent] Авторизация: {self.login} — OK")
                    await asyncio.sleep(2)
                    for wu in (f"{self.HELP}/en/", "https://steamcommunity.com/my/"):
                        try:
                            await self._steam.raw_request("GET", wu, headers={"User-Agent": self.UA})
                            logger.debug(f"[AutoSteamRent] Warmup OK: {wu}")
                        except Exception as e:
                            logger.debug(f"[AutoSteamRent] Warmup failed {wu}: {e}")
                    return
                except Exception as e:
                    last_err = e
                    err = f"{type(e).__name__}: {e!r}"
                    logger.warning(
                        f"[AutoSteamRent] Авторизация {p['scheme'] if p else 'direct'} "
                        f"попытка {attempt + 1}/3: {err[:250]}"
                    )
                    logger.debug("[AutoSteamRent] login traceback", exc_info=True)
                    if "InvalidPassword" in err:
                        raise Exception(f"Неверный пароль для {self.login}")
                    if "TwoFactorCodeMismatch" in err and totp_retries < 2:
                        totp_retries += 1
                        wait = SteamGuard._seconds_until_next_window() + 3
                        await asyncio.sleep(wait)
                        await SteamGuard.sync_time_async()
                        continue
                    if "RateLimitExceeded" in err:
                        await asyncio.sleep(20)
                        continue
                    if _is_proxy_transport_error(e):
                        skip_totp_wait = True
                        blob = f"{type(e).__name__} {e}".lower()
                        if any(x in blob for x in ("семафор", "semaphore", "couldn't connect to proxy")):
                            break
                        if p and p.get("is_socks") and socks_rdns and cand:
                            socks_rdns = False
                            logger.warning(
                                "[AutoSteamRent] SOCKS remote-DNS сброшен — "
                                "повторяем с локальным DNS (rdns=False)"
                            )
                            await self._recreate_steam(cand, socks_rdns=False)
                            await asyncio.sleep(2)
                            continue
                        if attempt < 2:
                            logger.warning(
                                f"[AutoSteamRent] Сброс соединения — повтор "
                                f"{p['scheme'] if p else 'direct'} через 5с"
                            )
                            await asyncio.sleep(5)
                            if cand:
                                await self._recreate_steam(
                                    cand, socks_rdns=socks_rdns)
                            continue
                        break
                    if attempt < 2:
                        await asyncio.sleep(3)
        how = f"{type(last_err).__name__}: {last_err!r}" if last_err else "unknown"
        raise SteamProxyError(f"{self.login}: {how[:240]}")

    async def _get_wizard_params(self) -> PasswordChangeParams:
        urls = [
            f"{self.HELP}/wizard/HelpChangePassword?redir=store/account/",
            f"{self.HELP}/en/wizard/HelpChangePassword",
        ]
        for url in urls:
            try:
                resp = await self._steam.raw_request(
                    "GET", url,
                    headers={
                        "Accept": "text/html,*/*",
                        "Referer": "https://store.steampowered.com/",
                        "User-Agent": self.UA,
                    },
                    allow_redirects=True
                )
                final_url = ""
                if hasattr(resp, 'url'):
                    final_url = str(resp.url)
                elif hasattr(resp, 'real_url'):
                    final_url = str(resp.real_url)
                history = getattr(resp, "history", []) or []
                logger.debug(f"[AutoSteamRent] WizardParams {url[:55]} -> {final_url[:100]} history={len(history)}")
                all_urls = [final_url] + [str(getattr(h, "url", "")) for h in history]
                for src in all_urls:
                    if "s=" in src and "issueid=" in src:
                        try:
                            q = dict(YarlURL(src).query)
                            if all(k in q for k in ("s", "account", "reset", "issueid")):
                                logger.debug(f"[AutoSteamRent] Params from URL: {q}")
                                return PasswordChangeParams(**q)
                        except Exception as e:
                            logger.debug(f"[AutoSteamRent] URL parse error: {e}")
                try:
                    if hasattr(resp, 'text') and callable(resp.text):
                        html_body = await resp.text()
                    elif isinstance(resp, bytes):
                        html_body = resp.decode("utf-8", errors="replace")
                    elif isinstance(resp, str):
                        html_body = resp
                    else:
                        html_body = ""
                except Exception as e:
                    logger.debug(f"[AutoSteamRent] Read body error: {e}")
                    html_body = ""
                found = {}
                patterns = {
                    "s": [r'[?&]s=(\d+)', r'"s"\s*:\s*(\d+)'],
                    "account": [r'[?&]account=(\d+)', r'"account"\s*:\s*(\d+)'],
                    "reset": [r'[?&]reset=(\d+)', r'"reset"\s*:\s*(\d+)'],
                    "issueid": [r'[?&]issueid=(\d+)', r'"issueid"\s*:\s*(\d+)'],
                }
                for key_name, pats in patterns.items():
                    for pat in pats:
                        m = re.search(pat, html_body)
                        if m:
                            found[key_name] = m.group(1)
                            break
                if all(k in found for k in ("s", "account", "reset", "issueid")):
                    logger.debug(f"[AutoSteamRent] Params from HTML: {found}")
                    return PasswordChangeParams(**found)
            except Exception as e:
                logger.warning(f"[AutoSteamRent] WizardParams URL failed {url}: {e}")
        raise Exception(f"Не удалось получить wizard params для {self.login}")

    def _wizard_enter_code_url(self, params: PasswordChangeParams) -> str:
        return (
            f"{self.HELP}/en/wizard/HelpWithLoginInfoEnterCode"
            f"?s={params.s}&account={params.account}&reset={params.reset}"
            f"&lost={params.lost}&issueid={params.issueid}"
        )

    async def _open_wizard_http(self, params: PasswordChangeParams):
        url = self._wizard_enter_code_url(params)
        try:
            await self._steam.raw_request(
                "GET", url,
                headers={
                    "Accept": "text/html,*/*",
                    "Referer": f"{self.HELP}/en/wizard/HelpChangePassword",
                    "User-Agent": self.UA,
                },
                allow_redirects=True,
            )
            logger.info(f"[AutoSteamRent] Wizard страница открыта (HTTP) для {self.login}")
        except Exception as e:
            logger.warning(f"[AutoSteamRent] Wizard HTTP для {self.login}: {e}")

    async def _playwright_open_wizard(self, params: PasswordChangeParams):
        wizard_url = (
            f"{self.HELP}/en/wizard/HelpWithLoginInfoEnterCode"
            f"?s={params.s}&account={params.account}&reset={params.reset}"
            f"&lost={params.lost}&issueid={params.issueid}"
        )
        try:
            from playwright.async_api import async_playwright
        except ImportError:
            logger.warning("[AutoSteamRent] Playwright не установлен — продолжаем без браузера")
            return
        cookies_for_pw = []
        for domain in ["help.steampowered.com", "store.steampowered.com", "steamcommunity.com"]:
            try:
                dc = await self._steam.cookies(domain)
                if isinstance(dc, dict):
                    for name, value in dc.items():
                        cookies_for_pw.append({
                            "name": name,
                            "value": str(value),
                            "domain": f".{domain}",
                            "path": "/"
                        })
            except Exception as e:
                logger.debug(f"[AutoSteamRent] cookies {domain}: {e}")
        pw = None
        browser = None
        bridge = None
        try:
            pw = await async_playwright().start()
            try:
                launch_kw: Dict[str, Any] = {
                    "headless": True,
                    "args": [
                        "--no-sandbox",
                        "--disable-setuid-sandbox",
                        "--disable-dev-shm-usage",
                        "--disable-gpu",
                        "--disable-extensions",
                        "--disable-software-rasterizer",
                        "--disable-background-networking",
                    ],
                }
                parsed_proxy = getattr(self._steam, "_proxy_parsed", None)
                pw_proxy, bridge = _playwright_proxy_spec(parsed_proxy)
                if pw_proxy:
                    launch_kw["proxy"] = pw_proxy
                browser = await pw.chromium.launch(**launch_kw)
            except Exception as e:
                logger.warning(f"[AutoSteamRent] Chromium не запустился: {e} — продолжаем без браузера")
                return
            context = await browser.new_context(
                user_agent=self.UA,
                locale="en-US",
                viewport={"width": 1280, "height": 720}
            )
            if cookies_for_pw:
                await context.add_cookies(cookies_for_pw)
            page = await context.new_page()
            try:
                await page.goto(wizard_url, wait_until="domcontentloaded", timeout=45000)
                logger.info(f"[AutoSteamRent] Playwright: wizard загружен")
            except Exception as e:
                logger.warning(
                    f"[AutoSteamRent] Playwright wizard goto: {type(e).__name__}: {e}"
                )
            await asyncio.sleep(3)
        except Exception as e:
            logger.warning(f"[AutoSteamRent] Playwright ошибка (non-critical): {e} — продолжаем без браузера")
        finally:
            if browser:
                try:
                    await browser.close()
                except Exception:
                    pass
            if pw:
                try:
                    await pw.stop()
                except Exception:
                    pass
            if bridge:
                try:
                    bridge.stop()
                except Exception:
                    pass

    async def _community_cookies(self) -> Dict[str, str]:
        cookies: Dict[str, str] = {}
        try:
            raw = await self._steam.cookies("steamcommunity.com")
            if isinstance(raw, dict):
                cookies.update({str(k): str(v) for k, v in raw.items() if v is not None})
        except Exception:
            pass
        if not cookies:
            try:
                raw = self._steam._requests.cookies("steamcommunity.com")
                cookies.update({str(k): str(v) for k, v in dict(raw).items()})
            except Exception:
                pass
        return cookies

    async def _mobileconf_get(self, url: str, proxy: str) -> Optional[str]:
        parsed = _parse_steam_proxy(proxy) if proxy else None
        cookies = await self._community_cookies()
        timeout = aiohttp.ClientTimeout(total=20, connect=8, sock_connect=8, sock_read=12)
        headers = {
            "Accept": "application/json, text/plain, */*",
            "User-Agent": _STEAM_MOBILE_UA,
            "X-Requested-With": "com.valvesoftware.android.steam.community",
            "Referer": "https://steamcommunity.com/mobileconf/conf",
        }
        session_kw: Dict[str, Any] = {
            "timeout": timeout,
            "trust_env": False,
            "connector": aiohttp.TCPConnector(ssl=False),
        }
        req_kw: Dict[str, Any] = {"headers": headers, "cookies": cookies}
        try:
            if parsed and parsed.get("is_socks"):
                from aiohttp_socks import ProxyConnector
                session_kw["connector"] = ProxyConnector.from_url(
                    parsed["aiohttp_url"], ssl=False, rdns=False,
                    force_close=True, family=socket.AF_INET)
            elif parsed:
                req_kw["proxy"] = parsed["aiohttp_url"]
            async with aiohttp.ClientSession(**session_kw) as sess:
                async with sess.get(url, **req_kw) as resp:
                    return await resp.text()
        except Exception as e:
            how = f"{parsed['scheme']}" if parsed else "direct"
            logger.warning(
                "[AutoSteamRent] mobileconf transport (%s): %s: %r",
                how, type(e).__name__, e,
            )
            return None

    def _mobileconf_url(self, endpoint: str, tag: str, extra: str = "") -> str:
        ts = int(time.time()) + SteamGuard._time_offset
        key = _generate_confirmation_key(self.identity_secret, ts, tag)
        return (
            f"https://steamcommunity.com/mobileconf/{endpoint}"
            f"?p={urllib.parse.quote(self.device_id)}"
            f"&a={self.steamid}"
            f"&k={urllib.parse.quote(key)}"
            f"&t={ts}&m=android&tag={tag}{extra}"
        )

    def _getlist_candidate_proxies(self) -> List[str]:
        # getlist только с того же IP, с которого логинились: иначе Steam даёт needauth.
        return [getattr(self, "_current_proxy", "") or ""]

    async def _steam_mobileconf(self, url: str):
        return await self._steam.raw_request(
            "GET", url,
            headers={
                "Accept": "application/json, text/plain, */*",
                "User-Agent": _STEAM_MOBILE_UA,
                "X-Requested-With": "com.valvesoftware.android.steam.community",
                "Referer": "https://steamcommunity.com/mobileconf/conf",
            },
        )

    async def _log_session_exit_ip(self):
        try:
            raw = await self._steam.raw_request(
                "GET", "https://api.ipify.org",
                headers={"User-Agent": self.UA},
            )
            if hasattr(raw, "text") and callable(raw.text):
                ip = (await raw.text()).strip()
            elif isinstance(raw, bytes):
                ip = raw.decode("utf-8", errors="replace").strip()
            else:
                ip = str(raw or "").strip()
            if ip:
                logger.info(f"[AutoSteamRent] Exit IP сессии {self.login}: {ip}")
        except Exception as e:
            logger.info(
                f"[AutoSteamRent] Exit IP сессии {self.login}: ? ({type(e).__name__})"
            )

    def _pick_recovery_conf(self, confs: List[dict], cid_str: str) -> Optional[dict]:
        target = next((ci for ci in confs if str(ci.get("creator_id", "")) == cid_str), None)
        if target is None:
            for ci in confs:
                type_id = int(ci.get("type", 0) or 0)
                type_name = str(ci.get("type_name", "")).lower()
                summary = str(ci.get("summary", "")).lower()
                if type_id == 6 or any(x in type_name for x in ("recovery", "password", "account")) \
                        or any(x in summary for x in ("recovery", "password", "change")):
                    return ci
        if target is None and len(confs) == 1:
            return confs[0]
        return target

    async def _allow_confirmation(self, confs: List[dict], cid_str: str, proxy: str) -> bool:
        target = self._pick_recovery_conf(confs, cid_str)
        if target is None:
            logger.info(
                f"[AutoSteamRent] {self.login}: creator_id {cid_str} нет среди "
                f"{[ci.get('creator_id') for ci in confs]}"
            )
            return False
        extra = f"&op=allow&cid={target['id']}&ck={target['nonce']}"
        ajaxop_url = self._mobileconf_url("ajaxop", "allow", extra)
        try:
            raw = await self._steam_mobileconf(ajaxop_url)
            result = await self._parse_response(raw, ajaxop_url)
        except Exception as e:
            logger.warning(f"[AutoSteamRent] ajaxop error: {e}")
            return False
        logger.info(f"[AutoSteamRent] ajaxop result for {self.login}: {result}")
        if result.get("success"):
            return True
        logger.error(f"[AutoSteamRent] Подтверждение отклонено: {result}")
        return False

    async def _getlist_once(self, proxy: str) -> Optional[dict]:
        global _getlist_next_ok
        with _getlist_gate:
            now = time.time()
            wait = max(0.0, _getlist_next_ok - now)
            _getlist_next_ok = now + wait + 3
        if wait > 0.2:
            await asyncio.sleep(wait)
        await SteamGuard.sync_time_async()
        url = self._mobileconf_url("getlist", "conf")
        try:
            raw = await self._steam_mobileconf(url)
            return await self._parse_response(raw, url)
        except Exception as e:
            logger.warning(f"[AutoSteamRent] getlist parse: {e}")
            return {"success": False, "message": str(e)}

    async def _confirm_recovery(self, params: PasswordChangeParams) -> bool:
        cid_str = str(params.s)
        candidates = self._getlist_candidate_proxies()
        empty_ok_proxy: Optional[str] = None
        for proxy in candidates:
            p = _parse_steam_proxy(proxy) if proxy else None
            key = _proxy_session_key(p)
            if _is_getlist_burned(key):
                continue
            how = _proxy_log_label(p)
            logger.info(f"[AutoSteamRent] getlist {self.login} через {how}")
            await self._log_session_exit_ip()
            data = await self._getlist_once(proxy)
            if data is None:
                if p:
                    _mark_proxy_dead(p, ttl=600)
                continue
            if not data.get("success"):
                msg = str(data.get("message") or data)
                logger.warning(
                    f"[AutoSteamRent] getlist not success "
                    f"(login={self.login}, sid={self.steamid}, via={how}): {data}"
                )
                if data.get("needauth"):
                    logger.warning(
                        f"[AutoSteamRent] getlist needauth для {self.login} — "
                        "обновляю сессию Steam и открываю wizard в браузере"
                    )
                    try:
                        await self._steam.raw_request(
                            "GET", "https://steamcommunity.com/",
                            headers={"User-Agent": self.UA},
                        )
                    except Exception:
                        pass
                    await self._playwright_open_wizard(params)
                    await asyncio.sleep(4)
                    data = await self._getlist_once(proxy)
                    if data and data.get("success"):
                        confs = data.get("conf") or []
                        if confs and await self._allow_confirmation(confs, cid_str, proxy):
                            return True
                    continue
                if "rate limit" in msg.lower():
                    _mark_getlist_burned(key)
                    how = _proxy_log_label(p)
                    logger.warning(
                        f"[AutoSteamRent] Rate limit на {how} — этот выход для getlist "
                        "не трогаем, логин на следующем прокси"
                    )
                    raise SteamRateLimitError(
                        f"getlist rate limit на {how} для {self.login}"
                    )
                continue
            confs = data.get("conf") or []
            logger.info(
                f"[AutoSteamRent] getlist OK ({how}): {len(confs)} confirmation(s) "
                f"для {self.login}"
            )
            if confs:
                if await self._allow_confirmation(confs, cid_str, proxy):
                    return True
                continue
            empty_ok_proxy = proxy
        if empty_ok_proxy is not None:
            logger.info(
                f"[AutoSteamRent] {self.login}: getlist пустой — Playwright, затем ещё запросы"
            )
            await self._playwright_open_wizard(params)
            for attempt in range(4):
                await asyncio.sleep(5 if attempt == 0 else 4)
                data = await self._getlist_once(empty_ok_proxy)
                how = _proxy_log_label(_parse_steam_proxy(empty_ok_proxy) if empty_ok_proxy else None)
                if not data or not data.get("success"):
                    logger.warning(
                        f"[AutoSteamRent] getlist после Playwright "
                        f"({attempt + 1}/4, {how}): {data}"
                    )
                    continue
                confs = data.get("conf") or []
                logger.info(
                    f"[AutoSteamRent] getlist после Playwright ({attempt + 1}/4, {how}): "
                    f"{len(confs)} confirmation(s) для {self.login}"
                )
                if confs and await self._allow_confirmation(confs, cid_str, empty_ok_proxy):
                    return True
            logger.error(
                f"[AutoSteamRent] {self.login}: после Playwright подтверждение "
                "так и не появилось в getlist"
            )
        return False

    async def _get_sessionid(self) -> str:
        try:
            cookies = await self._steam.cookies("help.steampowered.com")
            if isinstance(cookies, dict) and "sessionid" in cookies:
                return cookies["sessionid"]
        except Exception:
            pass
        try:
            return await self._steam.sessionid("help.steampowered.com")
        except Exception:
            pass
        raise Exception("Не удалось получить sessionid для help.steampowered.com")

    async def _parse_response(self, resp, url: str) -> dict:
        if isinstance(resp, bytes):
            text = resp.decode("utf-8", errors="replace")
        elif isinstance(resp, str):
            text = resp
        elif hasattr(resp, 'text') and callable(resp.text):
            text = await resp.text()
        else:
            text = str(resp) if resp is not None else ""
        text = text.strip()
        if not text:
            raise Exception(f"Empty response from {url}")
        if text.startswith("<"):
            low = text.lower()
            if any(s in low for s in ("verify by email", "check your email", "email verification",
                                      "подтвердите по почте", "проверьте почту", "ссылку из письма")):
                raise SteamEmailVerificationRequired(
                    f"Steam требует email-подтверждение для recovery (URL: {url}). "
                    "Залогинься в Steam с этого IP и подтверди вход письмом, затем повтори."
                )
            m = re.search(r'<div[^>]*id=["\']error_description["\'][^>]*>([^<]+)<', text)
            err = m.group(1).strip() if m else text[:150]
            raise Exception(f"HTML response from {url}: {err}")
        try:
            return json.loads(text)
        except json.JSONDecodeError as e:
            raise Exception(f"JSONDecodeError from {url}: {e} | raw: {text[:200]}")

    async def _help_post(self, endpoint: str, data: dict, referer: Optional[str] = None) -> dict:
        url = f"{self.HELP}{endpoint}"
        sid = await self._get_sessionid()
        data["sessionid"] = sid
        try:
            resp = await self._steam.raw_request(
                "POST", url,
                data=data,
                headers={
                    "Accept": "*/*",
                    "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
                    "Origin": self.HELP,
                    "Referer": referer or f"{self.HELP}/en/",
                    "User-Agent": self.UA,
                    "X-Requested-With": "XMLHttpRequest",
                }
            )
        except Exception as e:
            if _is_proxy_transport_error(e):
                raise SteamProxyError(f"POST {endpoint} failed: {e}")
            raise Exception(f"POST {endpoint} failed: {e}")
        return await self._parse_response(resp, url)

    async def _help_get(self, endpoint: str, params: dict) -> dict:
        sid = await self._get_sessionid()
        params["sessionid"] = sid
        qs = urllib.parse.urlencode(params)
        url = f"{self.HELP}{endpoint}?{qs}"
        try:
            resp = await self._steam.raw_request(
                "GET", url,
                headers={
                    "Accept": "*/*",
                    "User-Agent": self.UA,
                    "X-Requested-With": "XMLHttpRequest",
                }
            )
        except Exception as e:
            if _is_proxy_transport_error(e):
                raise SteamProxyError(f"GET {endpoint} failed: {e}")
            raise Exception(f"GET {endpoint} failed: {e}")
        return await self._parse_response(resp, url)

    @staticmethod
    def _steam_flag(v) -> bool:
        return v in (True, 1, "1", "true", "True")

    async def _poll_recovery(self, params: PasswordChangeParams):
        wizard_url = self._wizard_enter_code_url(params)
        try:
            await self._open_wizard_http(params)
        except Exception:
            pass
        last: dict = {}
        for i in range(40):
            r = await self._help_post(
                "/en/wizard/AjaxPollAccountRecoveryConfirmation",
                {
                    "wizard_ajax": "1",
                    "s": str(params.s),
                    "reset": str(params.reset),
                    "lost": str(params.lost),
                    "method": "8",
                    "issueid": str(params.issueid),
                    "gamepad": "0",
                },
                referer=wizard_url,
            )
            last = r if isinstance(r, dict) else {"raw": r}
            ok = self._steam_flag(last.get("success")) or bool(last.get("hash"))
            keep = self._steam_flag(last.get("continue"))
            logger.info(
                f"[AutoSteamRent] PollRecovery {i + 1}/40 {self.login}: {last}"
            )
            if ok:
                return
            err = str(last.get("errorMsg") or last.get("error") or "").strip()
            if err and not keep:
                low = err.lower()
                if not any(x in low for x in ("wait", "pending", "not yet", "try again")):
                    raise Exception(f"PollRecovery: {err}")
            await asyncio.sleep(3)
        raise SteamConfirmError(
            f"Poll confirmation timed out для {self.login}: {last}"
        )

    async def _verify_recovery_code(self, params: PasswordChangeParams):
        r = await self._help_get(
            "/en/wizard/AjaxVerifyAccountRecoveryCode",
            {
                "code": "",
                "s": str(params.s),
                "reset": str(params.reset),
                "lost": str(params.lost),
                "method": "8",
                "issueid": str(params.issueid),
                "wizard_ajax": "1",
                "gamepad": "0",
            }
        )
        logger.debug(f"[AutoSteamRent] VerifyCode: {r}")
        if r.get("errorMsg"):
            raise Exception(f"VerifyCode: {r['errorMsg']}")

    async def _get_next_step(self, params: PasswordChangeParams):
        r = await self._help_post(
            "/en/wizard/AjaxAccountRecoveryGetNextStep",
            {
                "wizard_ajax": "1",
                "s": str(params.s),
                "account": str(params.account),
                "reset": str(params.reset),
                "issueid": str(params.issueid),
                "lost": "2",
            }
        )
        logger.debug(f"[AutoSteamRent] GetNextStep: {r}")
        if r.get("errorMsg"):
            raise Exception(f"GetNextStep: {r['errorMsg']}")

    async def _get_rsa_key(self) -> dict:
        last_err: Optional[BaseException] = None
        for attempt in range(3):
            try:
                r = await self._help_post(
                    "/en/login/getrsakey/",
                    {"username": self.login}
                )
                logger.debug(f"[AutoSteamRent] RSA: has_mod={bool(r.get('publickey_mod'))}")
                if not r.get("publickey_mod"):
                    raise Exception(f"RSA key missing: {r}")
                return r
            except SteamProxyError as e:
                last_err = e
                logger.warning(
                    f"[AutoSteamRent] getrsakey {self.login} попытка {attempt + 1}/3: {e}"
                )
                await asyncio.sleep(2)
        raise last_err or Exception("RSA key missing")

    async def _verify_old_password(self, params: PasswordChangeParams, enc_pwd: str, ts: str):
        r = await self._help_post(
            "/en/wizard/AjaxAccountRecoveryVerifyPassword/",
            {
                "s": str(params.s),
                "lost": "2",
                "reset": "1",
                "password": enc_pwd,
                "rsatimestamp": ts,
            }
        )
        logger.debug(f"[AutoSteamRent] VerifyOldPwd: {r}")
        if r.get("errorMsg"):
            raise Exception(f"VerifyOldPassword: {r['errorMsg']}")

    async def _check_password_available(self, password: str):
        r = await self._help_post(
            "/en/wizard/AjaxCheckPasswordAvailable/",
            {
                "wizard_ajax": "1",
                "password": password,
            }
        )
        logger.debug(f"[AutoSteamRent] CheckNewPwd: {r}")
        if not r.get("available"):
            raise Exception(f"Password not available: {r}")

    async def _do_change_password(self, params: PasswordChangeParams, enc_pwd: str, ts: str):
        r = await self._help_post(
            "/en/wizard/AjaxAccountRecoveryChangePassword/",
            {
                "wizard_ajax": "1",
                "s": str(params.s),
                "account": str(params.account),
                "password": enc_pwd,
                "rsatimestamp": ts,
            }
        )
        logger.debug(f"[AutoSteamRent] DoChangePassword: {r}")
        if r.get("errorMsg"):
            raise Exception(f"ChangePassword error: {r['errorMsg']}")
        if not r.get("success") and not r.get("hash"):
            raise Exception(f"ChangePassword no success: {r}")

    @staticmethod
    def _encrypt(password: str, mod: str, exp: str) -> str:
        pk = rsa.PublicKey(n=int(mod, 16), e=int(exp, 16))
        return base64.b64encode(rsa.encrypt(password.encode("ascii"), pk)).decode()

async def change_password_async(mafile: dict, current_password: str) -> str:
    return await SteamPasswordChanger(mafile, current_password).change_password()

def change_password_sync(mafile: dict, current_password: str, acc_id: int = 0) -> str:
    lock = _get_acc_lock(acc_id) if acc_id else _pwd_change_lock
    with lock:
        got = _steam_pwd_serial.acquire(blocking=False)
        if not got:
            logger.info(
                "[AutoSteamRent] Очередь смены пароля — ждём завершения предыдущей SOCKS-сессии"
            )
            _steam_pwd_serial.acquire()
        try:
            return _change_password_sync_run(mafile, current_password)
        finally:
            _steam_pwd_serial.release()

def _change_password_sync_run(mafile: dict, current_password: str) -> str:
        result = [None]
        error = [None]
        loop_ref = [None]
        main_task_ref = [None]
        done_evt = threading.Event()
        async def _runner():
            main_task_ref[0] = asyncio.current_task()
            return await change_password_async(mafile, current_password)
        def _run():
            loop = asyncio.new_event_loop()
            loop_ref[0] = loop
            asyncio.set_event_loop(loop)
            try:
                result[0] = loop.run_until_complete(_runner())
            except asyncio.CancelledError as e:
                error[0] = Exception("Password change cancelled (timeout)")
            except Exception as e:
                error[0] = e
            finally:
                try:
                    pending = asyncio.all_tasks(loop)
                    for task in pending:
                        task.cancel()
                    if pending:
                        loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
                except Exception:
                    pass
                try:
                    loop.run_until_complete(loop.shutdown_asyncgens())
                except Exception:
                    pass
                try:
                    loop.close()
                except Exception:
                    pass
                done_evt.set()
        t = threading.Thread(target=_run, daemon=True)
        t.start()
        if not done_evt.wait(timeout=PASSWORD_CHANGE_TIMEOUT):
            loop = loop_ref[0]
            task = main_task_ref[0]
            if loop and task:
                try:
                    loop.call_soon_threadsafe(task.cancel)
                except Exception:
                    pass
            done_evt.wait(timeout=15)
            if t.is_alive():
                raise Exception("Password change timed out (worker did not stop)")
            raise Exception("Password change timed out")
        if error[0]:
            raise error[0]
        if result[0] is None:
            raise Exception("Password change returned no result")
        return result[0]


class SteamGuardRemover:
    REMOVE_URL = "https://api.steampowered.com/ITwoFactorService/RemoveAuthenticator/v1"

    def __init__(self, mafile: dict, current_password: str, scheme: int = STEAM_GUARD_SCHEME_EMAIL):
        self.mafile = _normalize_mafile(mafile if isinstance(mafile, dict) else {})
        self.current_password = current_password
        self.scheme = int(scheme)
        if self.scheme not in (STEAM_GUARD_SCHEME_EMAIL, STEAM_GUARD_SCHEME_NONE):
            raise SteamGuardRemoveError(f"Некорректный режим Steam Guard: {scheme}")
        self.login = (self.mafile.get("account_name") or "").strip()
        self.shared_secret = (self.mafile.get("shared_secret") or "").strip()
        self.identity_secret = (self.mafile.get("identity_secret") or "").strip()
        self.device_id = (self.mafile.get("device_id") or "").strip()
        self.revocation_code = (self.mafile.get("revocation_code") or "").strip()
        raw_sid = (self.mafile.get("Session") or {}).get("SteamID") or self.mafile.get("steamid") or 0
        try:
            self.steamid = int(raw_sid)
        except (TypeError, ValueError):
            self.steamid = 0
        self._steam: Optional[CustomSteam] = None
        if not self.login:
            raise SteamGuardRemoveError("В maFile отсутствует account_name")
        if not self.shared_secret:
            raise SteamGuardRemoveError("В maFile отсутствует shared_secret")
        try:
            SteamGuard._decode_secret(self.shared_secret)
        except Exception:
            raise SteamGuardRemoveError("Невалидный shared_secret в maFile")
        if not self.revocation_code:
            raise SteamGuardRemoveError(
                f"В maFile отсутствует revocation_code (R-код) для {self.login}"
            )
        if not self.current_password:
            raise SteamGuardRemoveError(f"Пустой пароль для {self.login}")

    async def _close_steam(self):
        old = self._steam
        if old is None:
            return
        try:
            strat = getattr(old, "_requests", None)
            sess = getattr(strat, "_session", None) if strat else None
            if sess is not None:
                try:
                    if not sess.closed:
                        await sess.close()
                except Exception:
                    pass
                try:
                    strat._session = None
                except Exception:
                    pass
        except Exception:
            pass
        self._steam = None

    async def _recreate_steam(self, proxy: str, socks_rdns: bool = True):
        await self._close_steam()
        self._steam = CustomSteam(
            login=self.login,
            password=self.current_password,
            shared_secret=self.shared_secret,
            identity_secret=self.identity_secret,
            device_id=self.device_id,
            steamid=self.steamid,
            proxy=proxy,
            socks_rdns=socks_rdns,
        )

    async def _login_mobile(self, protocol_urls: Optional[List[str]] = None) -> Tuple[str, int]:
        candidates = list(protocol_urls) if protocol_urls else [""]
        last_err: Optional[BaseException] = None
        for cand in candidates:
            p = _parse_steam_proxy(cand) if cand else None
            await self._recreate_steam(cand, socks_rdns=True)
            totp_retries = 0
            socks_rdns = True
            for attempt in range(3):
                try:
                    await SteamGuard.sync_time_async()
                    secs_left = SteamGuard._seconds_until_next_window()
                    if secs_left < 8:
                        await asyncio.sleep(secs_left + 2)
                        await SteamGuard.sync_time_async()
                    return await self._steam.login_mobile_access_token()
                except SteamGuardRemoveError:
                    raise
                except SteamAuthFatalError as e:
                    raise SteamGuardRemoveError(str(e))
                except Exception as e:
                    last_err = e
                    err_code = getattr(e, "error_code", None)
                    err = f"{type(e).__name__}: {e}"
                    logger.warning(
                        f"[AutoSteamRent] RemoveGuard login {self.login} "
                        f"({p['scheme'] if p else 'direct'}) попытка {attempt + 1}/3: {err[:220]}"
                    )
                    if err_code == 5 or "InvalidPassword" in err:
                        raise SteamGuardRemoveError(f"Неверный пароль для {self.login}")
                    if err_code in (15, 63, 71, 73):
                        raise SteamGuardRemoveError(f"Steam отказал во входе ({self.login}): {err[:160]}")
                    if err_code == 88 or "TwoFactorCodeMismatch" in err:
                        if totp_retries < 2:
                            totp_retries += 1
                            wait = SteamGuard._seconds_until_next_window() + 3
                            await asyncio.sleep(wait)
                            await SteamGuard.sync_time_async()
                            continue
                        raise SteamGuardRemoveError(f"Не совпал код Steam Guard (TOTP) для {self.login}")
                    if err_code == 84 or "RateLimitExceeded" in err:
                        if attempt < 1:
                            await asyncio.sleep(15)
                            continue
                        raise SteamGuardRemoveError(f"RateLimitExceeded при входе в {self.login}")
                    if _is_proxy_transport_error(e):
                        if p and p.get("is_socks") and socks_rdns and cand:
                            socks_rdns = False
                            await self._recreate_steam(cand, socks_rdns=False)
                            await asyncio.sleep(1)
                            continue
                        break
                    if attempt < 2:
                        await asyncio.sleep(2)
        how = f"{type(last_err).__name__}: {last_err}" if last_err else "unknown"
        raise SteamProxyError(f"{self.login}: {how[:220]}")

    async def _remove_once(self, proxy: str) -> dict:
        urls = _proxy_protocol_urls(proxy) if proxy else []
        try:
            access_token, sid = await self._login_mobile(protocol_urls=urls)
            payload: Dict[str, str] = {
                "revocation_code": self.revocation_code,
                "revocation_reason": "1",
                "steamguard_scheme": str(self.scheme),
                "remove_all_steamguard_cookies": "1",
            }
            if sid:
                payload["steamid"] = str(sid)
            try:
                resp = await self._steam.raw_request(
                    "POST",
                    self.REMOVE_URL,
                    params={"access_token": access_token},
                    data=payload,
                    headers={
                        "Accept": "application/json, text/plain, */*",
                        "User-Agent": _STEAM_MOBILE_UA,
                    },
                )
            except Exception as e:
                if _is_proxy_transport_error(e):
                    raise SteamProxyError(f"RemoveAuthenticator transport: {e}")
                raise SteamGuardRemoveError(f"RemoveAuthenticator error: {e}")
            if isinstance(resp, bytes):
                raw_text = resp.decode("utf-8", errors="replace")
            elif isinstance(resp, str):
                raw_text = resp
            elif hasattr(resp, "text") and callable(resp.text):
                raw_text = await resp.text()
            else:
                raw_text = str(resp or "")
            try:
                parsed = json.loads(raw_text.strip())
            except json.JSONDecodeError as e:
                raise SteamGuardRemoveError(
                    f"Неожиданный ответ Steam ({self.login}): {raw_text[:160]} ({e})"
                )
            inner = parsed.get("response") if isinstance(parsed, dict) and isinstance(parsed.get("response"), dict) else parsed
            if not isinstance(inner, dict):
                raise SteamGuardRemoveError(f"Пустой ответ RemoveAuthenticator для {self.login}")
            ok = inner.get("success") in (True, 1, "1", "true", "True")
            if ok:
                logger.info(
                    f"[AutoSteamRent] Steam Guard удалён для {self.login} "
                    f"(scheme={self.scheme}: {_steam_guard_scheme_label(self.scheme)})"
                )
                return inner
            attempts = inner.get("revocation_attempts_remaining")
            status_code = inner.get("status")
            extra = []
            if attempts is not None:
                extra.append(f"осталось попыток R-кода: {attempts}")
            if status_code is not None:
                extra.append(f"status={status_code}")
            suffix = f" ({', '.join(extra)})" if extra else ""
            raise SteamGuardRemoveError(
                f"Steam отклонил удаление Guard для {self.login}{suffix}"
            )
        finally:
            await self._close_steam()

    async def remove(self) -> dict:
        proxies = _iter_login_proxies()
        if not proxies:
            return await self._remove_once("")
        last_err: Optional[Exception] = None
        used = set()
        for proxy in proxies:
            if proxy in used:
                continue
            used.add(proxy)
            p0 = _parse_steam_proxy(proxy)
            if p0 and _is_proxy_connect_fail_raw(proxy):
                continue
            try:
                return await self._remove_once(proxy)
            except SteamGuardRemoveError:
                raise
            except SteamProxyError as e:
                last_err = e
                if p0:
                    _mark_proxy_connect_fail(p0, ttl=180)
                logger.warning(
                    f"[AutoSteamRent] RemoveGuard proxy error ({self.login}): {e} — следующий прокси"
                )
                continue
        raise last_err or SteamProxyError(f"Не удалось подключиться к Steam для {self.login}")


async def remove_steam_guard_async(
    mafile: dict, current_password: str, scheme: int = STEAM_GUARD_SCHEME_EMAIL,
) -> dict:
    return await SteamGuardRemover(mafile, current_password, scheme=scheme).remove()


def remove_steam_guard_sync(
    mafile: dict,
    current_password: str,
    scheme: int = STEAM_GUARD_SCHEME_EMAIL,
    acc_id: int = 0,
) -> dict:
    lock = _get_acc_lock(acc_id) if acc_id else _pwd_change_lock
    with lock:
        _steam_pwd_serial.acquire()
        try:
            result = [None]
            error = [None]
            loop_ref = [None]
            main_task_ref = [None]
            done_evt = threading.Event()

            async def _runner():
                main_task_ref[0] = asyncio.current_task()
                return await remove_steam_guard_async(mafile, current_password, scheme=scheme)

            def _run():
                loop = asyncio.new_event_loop()
                loop_ref[0] = loop
                asyncio.set_event_loop(loop)
                try:
                    result[0] = loop.run_until_complete(_runner())
                except asyncio.CancelledError:
                    error[0] = SteamGuardRemoveError("Remove Steam Guard cancelled (timeout)")
                except Exception as e:
                    error[0] = e
                finally:
                    try:
                        pending = asyncio.all_tasks(loop)
                        for task in pending:
                            task.cancel()
                        if pending:
                            loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
                    except Exception:
                        pass
                    try:
                        loop.run_until_complete(loop.shutdown_asyncgens())
                    except Exception:
                        pass
                    try:
                        loop.close()
                    except Exception:
                        pass
                    done_evt.set()

            t = threading.Thread(target=_run, daemon=True)
            t.start()
            if not done_evt.wait(timeout=REMOVE_GUARD_TIMEOUT):
                loop = loop_ref[0]
                task = main_task_ref[0]
                if loop and task:
                    try:
                        loop.call_soon_threadsafe(task.cancel)
                    except Exception:
                        pass
                done_evt.wait(timeout=15)
                raise SteamGuardRemoveError("Таймаут удаления Steam Guard")
            if error[0]:
                raise error[0]
            if result[0] is None:
                raise SteamGuardRemoveError("RemoveAuthenticator не вернул результат")
            return result[0]
        finally:
            _steam_pwd_serial.release()


class SteamGamesFetcher:
    OWNED_GAMES_URL = "https://api.steampowered.com/IPlayerService/GetOwnedGames/v1"

    def __init__(self, mafile: dict, current_password: str, login: str = ""):
        self.mafile = _normalize_mafile(mafile if isinstance(mafile, dict) else {})
        self.current_password = current_password
        self.login = (self.mafile.get("account_name") or login or "").strip()
        self.shared_secret = (self.mafile.get("shared_secret") or "").strip()
        self.identity_secret = (self.mafile.get("identity_secret") or "").strip()
        self.device_id = (self.mafile.get("device_id") or "").strip()
        raw_sid = (self.mafile.get("Session") or {}).get("SteamID") or self.mafile.get("steamid") or 0
        try:
            self.steamid = int(raw_sid)
        except (TypeError, ValueError):
            self.steamid = 0
        self._steam: Optional[CustomSteam] = None
        if not self.login:
            raise SteamGamesError("Отсутствует логин аккаунта")
        if not self.current_password:
            raise SteamGamesError(f"Пустой пароль для {self.login}")

    async def _close_steam(self):
        old = self._steam
        if old is None:
            return
        try:
            strat = getattr(old, "_requests", None)
            sess = getattr(strat, "_session", None) if strat else None
            if sess is not None:
                try:
                    if not sess.closed:
                        await sess.close()
                except Exception:
                    pass
                try:
                    strat._session = None
                except Exception:
                    pass
        except Exception:
            pass
        self._steam = None

    async def _recreate_steam(self, proxy: str, socks_rdns: bool = True):
        await self._close_steam()
        self._steam = CustomSteam(
            login=self.login,
            password=self.current_password,
            shared_secret=self.shared_secret,
            identity_secret=self.identity_secret,
            device_id=self.device_id,
            steamid=self.steamid,
            proxy=proxy,
            socks_rdns=socks_rdns,
        )

    async def _login_mobile(self, protocol_urls: Optional[List[str]] = None) -> Tuple[str, int]:
        candidates = list(protocol_urls) if protocol_urls else [""]
        last_err: Optional[BaseException] = None
        for cand in candidates:
            p = _parse_steam_proxy(cand) if cand else None
            await self._recreate_steam(cand, socks_rdns=True)
            totp_retries = 0
            socks_rdns = True
            for attempt in range(3):
                try:
                    if self.shared_secret:
                        await SteamGuard.sync_time_async()
                        secs_left = SteamGuard._seconds_until_next_window()
                        if secs_left < 8:
                            await asyncio.sleep(secs_left + 2)
                            await SteamGuard.sync_time_async()
                    return await self._steam.login_mobile_access_token()
                except SteamGamesError:
                    raise
                except SteamAuthFatalError as e:
                    raise SteamGamesError(str(e))
                except Exception as e:
                    last_err = e
                    err_code = getattr(e, "error_code", None)
                    err = f"{type(e).__name__}: {e}"
                    logger.warning(
                        f"[AutoSteamRent] FetchGames login {self.login} "
                        f"({p['scheme'] if p else 'direct'}) попытка {attempt + 1}/3: {err[:220]}"
                    )
                    if err_code == 5 or "InvalidPassword" in err:
                        raise SteamGamesError(f"Неверный пароль для {self.login}")
                    if err_code in (15, 63, 71, 73):
                        raise SteamGamesError(f"Steam отказал во входе ({self.login}): {err[:160]}")
                    if err_code == 88 or "TwoFactorCodeMismatch" in err:
                        if totp_retries < 2 and attempt < 2:
                            totp_retries += 1
                            wait = SteamGuard._seconds_until_next_window() + 3
                            await asyncio.sleep(wait)
                            await SteamGuard.sync_time_async()
                            continue
                        raise SteamGamesError(f"Не совпал код Steam Guard (TOTP) для {self.login}")
                    if err_code == 84 or "RateLimitExceeded" in err:
                        if attempt < 1:
                            await asyncio.sleep(15)
                            continue
                        raise SteamGamesError(f"RateLimitExceeded при входе в {self.login}")
                    if _is_proxy_transport_error(e):
                        if p and p.get("is_socks") and socks_rdns and cand:
                            socks_rdns = False
                            await self._recreate_steam(cand, socks_rdns=False)
                            await asyncio.sleep(1)
                            continue
                        break
                    if attempt < 2:
                        await asyncio.sleep(2)
        how = f"{type(last_err).__name__}: {last_err}" if last_err else "unknown"
        raise SteamProxyError(f"{self.login}: {how[:220]}")

    async def _fetch_once(self, proxy: str) -> List[Dict[str, Any]]:
        urls = _proxy_protocol_urls(proxy) if proxy else []
        try:
            access_token, sid = await self._login_mobile(protocol_urls=urls)
            target_sid = sid or self.steamid
            if not target_sid:
                raise SteamGamesError(f"Не удалось определить SteamID для {self.login}")
            try:
                resp = await self._steam.raw_request(
                    "GET",
                    self.OWNED_GAMES_URL,
                    params={
                        "access_token": access_token,
                        "steamid": str(target_sid),
                        "include_appinfo": "1",
                        "include_played_free_games": "1",
                    },
                    headers={
                        "Accept": "application/json, text/plain, */*",
                        "User-Agent": _STEAM_MOBILE_UA,
                    },
                )
                resp_status = getattr(resp, "status", None)
                if resp_status in (502, 503, 504):
                    raise SteamProxyError(f"GetOwnedGames HTTP {resp_status}")
                if resp_status in (401, 403):
                    raise SteamGamesError(
                        f"Steam отказал в доступе к списку игр ({self.login}, HTTP {resp_status})"
                    )
                if isinstance(resp, bytes):
                    raw_text = resp.decode("utf-8", errors="replace")
                elif isinstance(resp, str):
                    raw_text = resp
                elif hasattr(resp, "text") and callable(resp.text):
                    raw_text = await resp.text()
                else:
                    raw_text = str(resp or "")
            except (SteamProxyError, SteamGamesError):
                raise
            except Exception as e:
                if isinstance(e, aiohttp.ClientPayloadError) or _is_proxy_transport_error(e):
                    raise SteamProxyError(f"GetOwnedGames transport: {e}")
                raise SteamGamesError(f"GetOwnedGames error: {e}")
            try:
                parsed = json.loads(raw_text.strip())
            except json.JSONDecodeError as e:
                raise SteamGamesError(
                    f"Неожиданный ответ Steam ({self.login}): {raw_text[:160]} ({e})"
                )
            inner = parsed.get("response") if isinstance(parsed, dict) else None
            if not isinstance(inner, dict):
                raise SteamGamesError(f"Пустой ответ GetOwnedGames для {self.login}")
            raw_games = inner.get("games") or []
            out: List[Dict[str, Any]] = []
            for g in raw_games:
                if not isinstance(g, dict):
                    continue
                try:
                    appid = int(g.get("appid", 0))
                except (TypeError, ValueError):
                    appid = 0
                name = str(g.get("name") or f"App {appid}").strip()
                try:
                    playtime = int(g.get("playtime_forever", 0) or 0)
                except (TypeError, ValueError):
                    playtime = 0
                out.append({"appid": appid, "name": name, "playtime_forever": playtime})
            out.sort(key=lambda x: (-x["playtime_forever"], x["name"].lower()))
            logger.info(f"[AutoSteamRent] Список игр для {self.login}: {len(out)} шт.")
            return out
        finally:
            await self._close_steam()

    async def fetch(self) -> List[Dict[str, Any]]:
        proxies = _iter_login_proxies()
        if not proxies:
            return await self._fetch_once("")
        last_err: Optional[Exception] = None
        used = set()
        for proxy in proxies:
            if proxy in used:
                continue
            used.add(proxy)
            p0 = _parse_steam_proxy(proxy)
            if p0 and _is_proxy_connect_fail_raw(proxy):
                continue
            try:
                return await self._fetch_once(proxy)
            except SteamGamesError:
                raise
            except SteamProxyError as e:
                last_err = e
                if p0:
                    _mark_proxy_connect_fail(p0, ttl=180)
                logger.warning(
                    f"[AutoSteamRent] FetchGames proxy error ({self.login}): {e} — следующий прокси"
                )
                continue
        raise last_err or SteamProxyError(f"Не удалось подключиться к Steam для {self.login}")


async def fetch_account_games_async(
    mafile: dict, current_password: str, login: str = "",
) -> List[Dict[str, Any]]:
    return await SteamGamesFetcher(mafile, current_password, login=login).fetch()


def fetch_account_games_sync(
    mafile: dict, current_password: str, login: str = "", acc_id: int = 0,
) -> List[Dict[str, Any]]:
    lock = _get_acc_lock(acc_id) if acc_id else _pwd_change_lock
    with lock:
        _steam_pwd_serial.acquire()
        try:
            result = [None]
            error = [None]
            loop_ref = [None]
            main_task_ref = [None]
            done_evt = threading.Event()

            async def _runner():
                main_task_ref[0] = asyncio.current_task()
                return await fetch_account_games_async(mafile, current_password, login=login)

            def _run():
                loop = asyncio.new_event_loop()
                loop_ref[0] = loop
                asyncio.set_event_loop(loop)
                try:
                    result[0] = loop.run_until_complete(_runner())
                except asyncio.CancelledError:
                    error[0] = SteamGamesError("Fetch games cancelled (timeout)")
                except Exception as e:
                    error[0] = e
                finally:
                    try:
                        pending = asyncio.all_tasks(loop)
                        for task in pending:
                            task.cancel()
                        if pending:
                            loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
                    except Exception:
                        pass
                    try:
                        loop.run_until_complete(loop.shutdown_asyncgens())
                    except Exception:
                        pass
                    try:
                        loop.close()
                    except Exception:
                        pass
                    done_evt.set()

            t = threading.Thread(target=_run, daemon=True)
            t.start()
            if not done_evt.wait(timeout=FETCH_GAMES_TIMEOUT):
                loop = loop_ref[0]
                task = main_task_ref[0]
                if loop and task:
                    try:
                        loop.call_soon_threadsafe(task.cancel)
                    except Exception:
                        pass
                done_evt.wait(timeout=15)
                raise SteamGamesError("Таймаут загрузки списка игр")
            if error[0]:
                raise error[0]
            if result[0] is None:
                raise SteamGamesError("GetOwnedGames не вернул результат")
            return result[0]
        finally:
            _steam_pwd_serial.release()

LOT_KIND_RENT = "rent"
LOT_KIND_EXTEND = "extend"

def _parse_rent_lot_ids_from_raw(raw: dict) -> List[str]:
    """Список привязанных лотов аренды (extend → rent), без дублей."""
    ids: List[str] = []
    rids = raw.get("rent_lot_ids")
    if isinstance(rids, list):
        for x in rids:
            s = str(x).strip()
            if s and s not in ids:
                ids.append(s)
    rid = raw.get("rent_lot_id")
    if rid:
        s = str(rid).strip()
        if s and s not in ids:
            ids.insert(0, s)
    return ids

def _lot_rent_lot_ids(lc: Optional[LotConfig]) -> List[str]:
    if not lc:
        return []
    ids: List[str] = []
    for x in (getattr(lc, "rent_lot_ids", None) or []):
        s = str(x).strip()
        if s and s not in ids:
            ids.append(s)
    if lc.rent_lot_id:
        s = str(lc.rent_lot_id).strip()
        if s and s not in ids:
            ids.insert(0, s)
    return ids

class LotConfig(BaseModel):
    tag: str
    hours: int = 24
    kind: str = LOT_KIND_RENT
    rent_lot_id: Optional[str] = None
    rent_lot_ids: List[str] = Field(default_factory=list)
    class Config:
        extra = "allow"

    def is_extend(self) -> bool:
        return _ntag(self.kind) == LOT_KIND_EXTEND

    def linked_rent_lot_ids(self) -> List[str]:
        return _lot_rent_lot_ids(self)

    def rent_package_hours(self) -> int:
        """Пакет аренды на лот (1 шт. в заказе = 1 пакет)."""
        return max(1, int(self.hours or 1))

def _get_lot_title_text(c, lot_id: str) -> str:
    parts = []
    try:
        lf = c.account.get_lot_fields(int(lot_id))
        for attr in ("title_ru", "title_en", "description_ru", "description_en"):
            v = getattr(lf, attr, None)
            if v:
                parts.append(str(v))
    except Exception as e:
        logger.debug(f"[AutoSteamRent] get_lot_fields({lot_id}): {e}")
    return " ".join(parts)

def _lot_is_extend_offer(c, lot_id: str, lc: Optional[LotConfig]) -> bool:
    """Только тип лота в настройках плагина (не текст на FunPay и не описание заказа)."""
    return bool(lc and lc.is_extend())

def _rent_lot_ids_for_extend(extend_lot_id: str, extend_cfg: LotConfig) -> List[str]:
    ids = _lot_rent_lot_ids(extend_cfg)
    if ids:
        return ids
    ext_tag = (extend_cfg.tag or "").strip()
    if not ext_tag:
        return []
    for lid in SETTINGS.lots:
        lc = SETTINGS.get_lot(lid)
        if not lc or lc.is_extend():
            continue
        if _ntag(lc.tag) == _ntag(ext_tag):
            return [str(lid)]
    return []

def _extend_effective_tags(lot_cfg: LotConfig) -> List[str]:
    """Теги из привязанных лотов аренды (у лота продления тег не обязателен)."""
    tags: List[str] = []
    for rid in _lot_rent_lot_ids(lot_cfg):
        rlc = SETTINGS.get_lot(rid)
        if rlc and (rlc.tag or "").strip():
            t = _ntag(rlc.tag)
            if t and t not in tags:
                tags.append(t)
    if (lot_cfg.tag or "").strip():
        t = _ntag(lot_cfg.tag)
        if t and t not in tags:
            tags.append(t)
    return tags

def _lot_ids_from_order_texts(texts: List[str]) -> List[str]:
    seen: List[str] = []
    for raw in texts:
        for m in re.finditer(
                r"(?:lots/offer\?id=|/offer\?id=|offer\?id=)(\d+)", str(raw), re.I):
            lid = m.group(1)
            if SETTINGS.has_lot(lid) and lid not in seen:
                seen.append(lid)
    return seen

def _primary_order_lot_id(order, full_order=None, texts: List[str] = None) -> Optional[str]:
    """ID оплаченного лота: offer_id / lot_id из API FunPay."""
    for src in (full_order, order):
        if not src:
            continue
        for attr in ("offer_id", "lot_id"):
            v = getattr(src, attr, None)
            if v is not None:
                return str(v)
    if texts:
        for lid in _lot_ids_from_order_texts(texts):
            if SETTINGS.has_lot(lid):
                return lid
    return None

def _lot_kind_label(kind: str) -> str:
    return "Продление" if _ntag(kind) == LOT_KIND_EXTEND else "Аренда"

def _account_supports_rent_hours(acc: AccountModel, hours: float) -> bool:
    """1 лот = 1 акк; длительность из пакета лота × шт."""
    if hours is None:
        return True
    try:
        h = int(hours)
    except (TypeError, ValueError):
        return False
    if h in acc.allowed_hours:
        return True
    if 1 in acc.allowed_hours:
        return MIN_CUSTOM_HOURS <= h <= MAX_CUSTOM_HOURS
    return False

def _count_free_for_hours(tag: str, hours: float) -> Tuple[int, int]:
    """(подходят по периоду, всего свободных по тегу)."""
    tag_n = _ntag(tag)
    total = matching = 0
    with _data_lock:
        snapshot = list(ACCOUNTS)
    for a in snapshot:
        if _ntag(a.tag) != tag_n or a.status != RentStatus.FREE:
            continue
        total += 1
        if _account_supports_rent_hours(a, hours):
            matching += 1
    return matching, total

class MessagesConfig(BaseModel):
    order_completed: str  = ("✅ <b>Данные от аккаунта</b>\n"
                             "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                             "🆔 ID аренды: <code>#$rent_id</code> (для <code>!продлить</code>)\n"
                             "👤 Логин: <code>$login</code>\n"
                             "🔐 Пароль: <code>$password</code>\n"
                             "⏱ Аренда на: <b>$rent_period</b>\n"
                             "📅 Окончание: <code>$end_time</code>\n\n"
                             "⚠️ Таймер с момента оплаты.\n"
                             "🔑 Steam Guard: <code>!code</code> · 📋 Справка: <code>!help</code>")
    guard_code: str       = ("🔑 <b>Steam Guard</b>\n"
                             "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                             "✅ Код: <code>$code</code>\n"
                             "⏳ Действителен ~30 секунд\n"
                             "📅 Аренда до: <code>$end_time</code>")
    rent_over: str        = "⛔ Аренда завершена!\n∟ Пароль изменён"
    warning: str          = ("⚠️ Аренда заканчивается через 10 минут!\n"
                             "∟ Осталось: $remaining\n\n"
                             "🔄 Продлить — оплатите лот (1 шт. = +1 ч):\n$link")
    extended: str         = ("✅ <b>Аренда продлена</b>: <b>+$hours ч.</b>\n"
                             "📅 Окончание: <code>$end_time</code>")
    bonus: str            = "✅ Бонус за отзыв: +$hours ч."
    bonus_revoked: str    = ("⛔ Бонус за отзыв отменён: −$hours ч.\n"
                             "∟ Осталось: $remaining\n∟ Окончание: $end_time")
    time_info: str        = ("⏱ <b>Время аренды</b>\n"
                             "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                             "⏳ Осталось: <b>$remaining</b>\n"
                             "📅 Окончание: <code>$end_time</code>")
    error_msg: str        = "❌ Произошла ошибка! Ожидайте ответа продавца"
    no_accounts: str      = "❌ Нет свободных аккаунтов! Средства будут возвращены"
    refunded: str         = "✅ Средства возвращены"
    rent_expired: str     = "⛔ Время аренды истекло!"
    no_order: str         = "❌ Активный заказ не найден"
    no_account: str       = "❌ Аккаунт не найден"
    code_error: str       = "❌ Ошибка генерации кода, попробуйте через 30 сек"
    config_error: str     = "❌ Ошибка конфигурации, обратитесь к продавцу"
    rent_not_started: str = "⚠️ Напишите !code чтобы начать аренду"
    extend_link: str      = ("🔄 <b>Продление аренды</b>\n"
                             "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                             "🔗 Оплатите лот:\n$link\n\n"
                             "⏳ Осталось сейчас: <b>$remaining</b>")
    extend_no_lot: str    = "❌ Лот для продления не найден, обратитесь к продавцу"
    extend_no_active: str = ("❌ Нет активной аренды для продления.\n"
                             "Сначала арендуйте аккаунт, затем оплатите лот продления (1 шт. = +1 ч).")
    extend_no_rent: str     = ("❌ Сначала оплатите лот аренды (выдача аккаунта).\n\n"
                               "🎮 Лот аренды:\n$rent_link\n\n"
                               "После этого можно продлевать (1 шт. = +1 ч):\n$extend_link")
    extend_ask_target: str  = (
        "✅ <b>Оплата продления</b>: <b>+$hours ч.</b>\n"
        "🆔 Заказ: <code>#$extend_id</code>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        "⏱ Часы считаются <b>с момента оплаты</b>.\n\n"
        "📌 Укажите аренду:\n"
        "👤 <code>!продлить логин</code> — из сообщения с данными\n"
        "🆔 <code>!продлить ID</code> — ID аренды при выдаче\n\n"
        "📖 Подробнее: <code>!help-extend</code>"
    )
    cmd_help_extend: str  = (
        "📋 <b>Продление аренды</b> (HFF · PEAK · REPO)\n\n"
        "<b>1.</b> Нужна <b>активная аренда</b> (лот «Аренда», не этот лот).\n"
        "<b>2.</b> Оплатите этот лот: <b>1 шт. = +1 ч.</b>\n"
        "<b>3.</b> В чат отправьте одну команду:\n"
        "∟ <code>!продлить ID_аренды</code> — ID из сообщения с логином\n"
        "∟ <code>!продлить логин_steam</code> — логин выданного аккаунта\n\n"
        "Примеры:\n"
        "<code>!продлить ABCD1234</code>\n"
        "<code>!продлить mylogin</code>\n\n"
        "⏱ Оплаченные часы идут <b>с момента оплаты</b> продления — "
        "отправьте <code>!продлить</code> как можно раньше.\n\n"
        "⚠️ Продлевается только <b>ваша</b> аренда по HFF / PEAK / REPO.\n"
        "Если все аренды закончились, а команда не отправлена — возможен <b>возврат</b>.\n\n"
        "Во время игры: <code>!code</code> <code>!time</code> <code>!login</code> <code>!help</code>"
    )
    extend_applied: str     = (
        "✅ <b>Продление применено</b>: <b>+$hours ч.</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        "🆔 Аренда: <code>#$rent_id</code>\n"
        "👤 Аккаунт: <code>$login</code>\n"
        "📅 Окончание: <code>$end_time</code>"
    )
    extend_target_not_found: str = (
        "❌ Аренда не найдена по <code>$target</code>.\n\n"
        "Проверьте ID или логин. Команда: <code>!продлить ID</code> или <code>!продлить логин</code>."
    )
    extend_hours_depleted: str = (
        "⏰ Оплаченное время продления (заказ #$extend_id) уже истекло — "
        "часы считаются с момента оплаты.\n"
        "Оформите продление снова при необходимости."
    )
    extend_target_not_yours: str = "❌ Заказ <code>#$rent_id</code> не ваш — продление невозможно."
    extend_target_expired: str   = (
        "❌ Аренда <code>#$rent_id</code> уже завершена.\n"
        "Продление невозможно. Оформите новую аренду."
    )
    extend_target_wrong_game: str = (
        "❌ Заказ <code>#$rent_id</code> не подходит к этому лоту продления "
        "(другая игра/лот)."
    )
    extend_no_pending: str = (
        "ℹ️ Нет ожидающего продления.\n"
        "Сначала оплатите лот продления, затем: <code>!продлить ID</code> или <code>!продлить логин</code>."
    )
    extend_pending_expired: str = (
        "⏰ Продление #$extend_id не применено (время истекло или аренды завершились).\n"
        "Оформлен возврат. При необходимости оплатите продление снова."
    )
    stock_info: str       = "📦 <b>Наличие аккаунтов</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n$stock_list"
    stock_empty: str      = "❌ Сейчас нет доступных аккаунтов"
    cmd_help: str         = (
        "📋 <b>Команды аренды Steam</b>\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n\n"
        "🔑 <code>!code</code> — код Steam Guard (~30 сек)\n"
        "⏱ <code>!time</code> — сколько осталось\n"
        "👤 <code>!login</code> — логин и пароль повторно\n"
        "🔄 <code>!extend</code> — ссылка на продление\n"
        "📖 <code>!help-extend</code> — как продлить (+ <code>!продлить ID</code>)\n"
        "🎮 <code>!games</code> — список игр\n"
        "📦 <code>!accounts [игра]</code> — склад (напр. <code>!accounts REPO</code>)\n"
        "📜 <code>!rules</code> — правила\n"
        "❓ <code>!help</code> — эта справка\n\n"
        "👥 <b>Несколько аренд:</b> сводка по всем;\n"
        "уточнить: <code>!code ID</code> · <code>!time ID</code> · <code>!login ID</code>\n\n"
        "⛔ После окончания срока пароль меняется — <code>!code</code> недоступен."
    )
    games_list: str       = "🎮 <b>СПИСОК ИГР</b>\n┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n$games_list"
    games_empty: str      = "❌ Список игр пуст. Аккаунты ещё не добавлены."
    accounts_info: str    = (
        "🎮 АККАУНТЫ В ИГРЕ $game:\n"
        "🟢 Свободных — $free\n"
        "🔴 Занятых — $busy\n"
        "🟣 Всего — $total"
    )
    accounts_usage: str   = "⚠️ Укажите игру: !accounts REPO\nСписок игр: !games"
    game_not_found: str   = "❌ Игра $game не найдена.\nСписок: !games"
    rules_text: str       = (
        "📜 Правила аренды:\n\n"
        "∟ 1 лот = 1 пакет часов (4 ч, 6 ч, 12 ч и т.д. — как настроено на лоте)\n"
        "∟ 1 шт. в заказе = 1 пакет; 2 шт. = 2 пакета (часы суммируются)\n"
        "∟ Таймер аренды — с момента оплаты заказа\n"
        "∟ Код Steam Guard: команда !code (обновляется ~каждые 30 сек)\n"
        "∟ Продление: лот продления → <code>!продлить ID</code> или <code>!продлить логин</code> (1 шт. = +1 ч)\n"
        "∟ Часы продления тоже с момента оплаты; если аренды закончились — возврат\n"
        "∟ По окончании срока пароль меняется — повторный вход невозможен\n"
        "∟ Не меняйте данные аккаунта и не выходите из Steam до конца аренды"
    )
    login_repeat: str     = (
        "🔁 <b>Данные аккаунта</b> (повтор)\n"
        "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
        "🆔 ID: <code>#$rent_id</code>\n"
        "👤 Логин: <code>$login</code>\n"
        "🔐 Пароль: <code>$password</code>\n"
        "⏱ Срок: <b>$rent_period</b>\n"
        "📅 До: <code>$end_time</code>\n\n"
        "🔑 Код входа: <code>!code</code>"
    )
    login_expired: str    = "⛔ Время аренды истекло! Данные аккаунта недоступны."
    login_wait: str       = "⏳ Подождите $wait сек. перед повторным запросом логина."
    code_limit_wait: str  = "⏳ Подождите $wait сек. перед следующим запросом кода."
    code_limit_ban: str   = (
        "⛔ Лимит запросов !code за эту аренду исчерпан.\n"
        "Повторите через $minutes мин. ($wait сек.)"
    )
    DESCRIPTIONS: ClassVar[Dict[str, str]] = {
        "order_completed":  "📋 Выдача данных",
        "guard_code":       "🔑 Steam Guard код",
        "rent_over":        "⛔ Конец аренды",
        "warning":          "⚠️ Предупреждение 10 мин",
        "extended":         "✅ Продление",
        "bonus":            "🎁 Бонус за отзыв",
        "bonus_revoked":    "⛔ Отмена бонуса за отзыв",
        "time_info":        "⏱ Команда !time",
        "rent_expired":     "⏰ Время истекло",
        "error_msg":        "❌ Общая ошибка",
        "no_accounts":      "📭 Нет аккаунтов",
        "refunded":         "💰 Возврат",
        "no_order":         "🔍 Заказ не найден",
        "no_account":       "👤 Аккаунт не найден",
        "code_error":       "❌ Ошибка кода",
        "config_error":     "⚙️ Ошибка конфигурации",
        "rent_not_started": "⏳ Аренда не начата",
        "extend_link":      "🔗 Ссылка на продление",
        "extend_no_lot":    "❌ Лот не найден",
        "extend_no_active": "❌ Нет активной аренды",
        "extend_no_rent":       "❌ Нужна аренда (ссылки)",
        "extend_ask_target":    "❓ Запрос ID/логина",
        "extend_applied":       "✅ Продление OK",
        "extend_target_not_found": "❌ Не найдено",
        "extend_target_not_yours": "❌ Чужой заказ",
        "extend_target_expired":   "❌ Аренда истекла",
        "extend_target_wrong_game": "❌ Другой лот",
        "extend_hours_depleted":  "⏰ Время продления вышло",
        "extend_no_pending":    "ℹ️ Нет ожидания",
        "extend_pending_expired": "⏰ Таймаут/возврат",
        "stock_info":       "📦 Наличие",
        "stock_empty":      "📭 Нет аккаунтов (склад)",
        "cmd_help":         "📋 Команда !help",
        "cmd_help_extend":  "📋 Команда !help-extend",
        "games_list":       "🎮 Команда !games",
        "games_empty":      "🎮 !games (пусто)",
        "accounts_info":    "📊 Команда !accounts",
        "accounts_usage":   "📊 !accounts (без игры)",
        "game_not_found":   "❌ Игра не найдена",
        "rules_text":       "📜 Команда !rules",
        "login_repeat":     "🔁 Команда !login",
        "login_expired":    "🔁 !login (истекло)",
        "login_wait":       "🔁 !login (ожидание)",
        "code_limit_wait":  "⏳ !code (пауза)",
        "code_limit_ban":   "⛔ !code (лимит)",
    }
    class Config:
        extra = "allow"

class ReviewRule(BaseModel):
    rent_hours: int
    bonus_hours: float
    class Config:
        extra = "allow"

class AccountModel(BaseModel):
    id: int
    login: str
    password: str
    mafile: Dict[str, Any]
    tag: str = "default"
    allowed_hours: List[int] = [24]
    status: str = RentStatus.FREE
    current_order: Optional[str] = None
    rental_end: Optional[str] = None
    owner: Optional[str] = None
    owner_id: Optional[int] = None
    owner_chat_id: Optional[Any] = None
    rental_start: Optional[str] = None
    rent_hours: int = 24
    access_count: int = 0
    games_cache: List[Dict[str, Any]] = Field(default_factory=list)
    games_updated_at: Optional[str] = None
    class Config:
        extra = "allow"

def _chat_keys(chat_id) -> Set[str]:
    """Ключи чата: 123456789 и users-1111111-2222222 могут быть одним диалогом."""
    keys: Set[str] = set()
    if chat_id is None:
        return keys
    raw = str(chat_id).strip()
    if not raw or raw in ("0", "None"):
        return keys
    keys.add(raw)
    if raw.isdigit():
        keys.add(raw)
    m = re.search(r"users-\d+-(\d+)", raw, re.I)
    if m:
        keys.add(m.group(1))
    for part in re.findall(r"\d{5,}", raw):
        keys.add(part)
    return keys

def _chats_match(chat_a, chat_b) -> bool:
    if chat_a is None or chat_b is None:
        return False
    ka, kb = _chat_keys(chat_a), _chat_keys(chat_b)
    if ka and kb and (ka & kb):
        return True
    try:
        return str(int(chat_a)) == str(int(chat_b))
    except (TypeError, ValueError):
        return False

@dataclass
class RentOrder:
    id: str
    buyer: str
    buyer_id: int
    acc_id: int
    acc_login: str
    acc_tag: str
    hours: float
    chat_id: Optional[Any] = None
    status: str = RentStatus.BUSY
    warned: bool = False
    review_claimed: bool = False
    review_bonus_hours: float = 0.0
    review_stars_at_grant: Optional[int] = None
    created_at: str = field(default_factory=lambda: _fmt(_now()))
    is_extension: bool = False
    lot_id: Optional[str] = None
    package_hours: float = 0.0
    price_rub: float = 0.0
    revenue_gross: float = 0.0
    revenue_refunded: float = 0.0

    def __post_init__(self):
        if self.chat_id is not None:
            try:
                self.chat_id = int(self.chat_id)
            except (TypeError, ValueError):
                pass

    def update(self, **kwargs):
        with _data_lock:
            for k, v in kwargs.items():
                setattr(self, k, v)
            try:
                _save_orders()
            except Exception as _e:
                logger.debug(f"[AutoSteamRent] RentOrder.update save failed: {_e}")

    def to_dict(self) -> dict:
        return {k: getattr(self, k) for k in (
            "id", "chat_id", "buyer", "buyer_id", "acc_id", "acc_login", "acc_tag",
            "hours", "status", "warned", "review_claimed", "review_bonus_hours",
            "review_stars_at_grant", "created_at", "is_extension", "lot_id", "package_hours",
            "price_rub", "revenue_gross", "revenue_refunded")}

@dataclass
class PendingExtend:
    extend_order_id: str
    extend_lot_id: str
    hours: float
    tag: str
    buyer_id: int
    buyer: str
    chat_id: Any
    created_at: float
    rent_lot_ids: List[str] = field(default_factory=list)

_pending_extends: Dict[str, PendingExtend] = {}
_pending_extend_lock = threading.Lock()

class Settings(BaseModel):
    enabled: bool = False
    autoback_on_error: bool = False
    auto_disable_lots: bool = False
    auto_enable_lots: bool = False
    lots: Dict[str, Any] = {}
    review_rules: List[Dict[str, Any]] = [
        {"rent_hours": 1, "bonus_hours": 1.0},
        {"rent_hours": 12, "bonus_hours": 4.0},
        {"rent_hours": 168, "bonus_hours": 24.0},
        {"rent_hours": 720, "bonus_hours": 48.0},
    ]
    messages: MessagesConfig = MessagesConfig()
    notification_order_completed: bool = True
    notification_error: bool = True
    notification_refund: bool = True
    notification_rent_expired: bool = True
    code_max_per_rent: int = DEFAULT_CODE_MAX_PER_RENT
    code_request_cooldown: float = DEFAULT_CODE_REQUEST_COOLDOWN
    code_limit_ban_cooldown: float = DEFAULT_CODE_LIMIT_BAN_COOLDOWN
    steam_proxy: str = ""
    steam_proxies: List[str] = []
    getlist_cooldown_until: float = 0.0
    class Config:
        extra = "allow"

    def toggle(self, p):
        setattr(self, p, not getattr(self, p))
        _save_settings()

    def set_message(self, k, v):
        setattr(self.messages, k, v)
        _save_settings()

    def has_lot(self, lot_id) -> bool:
        return str(lot_id) in self.lots

    def get_lot(self, lot_id: str) -> Optional[LotConfig]:
        raw = self.lots.get(str(lot_id))
        if raw is None:
            return None
        if isinstance(raw, str):
            return LotConfig(tag=_ntag(raw), hours=24)
        if isinstance(raw, dict):
            kind = _ntag(raw.get("kind", LOT_KIND_RENT))
            if kind not in (LOT_KIND_RENT, LOT_KIND_EXTEND):
                kind = LOT_KIND_RENT
            rids = _parse_rent_lot_ids_from_raw(raw)
            return LotConfig(
                tag=_ntag(raw.get("tag", "default")),
                hours=raw.get("hours", 24),
                kind=kind,
                rent_lot_id=rids[0] if rids else None,
                rent_lot_ids=rids,
            )
        return None

    def get_rent_lot_ids(self, lot_id: str) -> List[str]:
        lc = self.get_lot(lot_id)
        return _lot_rent_lot_ids(lc) if lc else []

    def set_extend_rent_links(self, extend_lot_id: str, rent_lot_ids: List[str]) -> bool:
        lc = self.get_lot(extend_lot_id)
        if not lc or not lc.is_extend():
            return False
        ids = []
        for x in rent_lot_ids:
            s = str(x).strip()
            if s and s not in ids:
                ids.append(s)
        self.set_lot(extend_lot_id, "", 1, kind=LOT_KIND_EXTEND, rent_lot_ids=ids)
        return True

    def add_extend_rent_link(self, extend_lot_id: str, rent_lot_id: str) -> bool:
        lc = self.get_lot(extend_lot_id)
        if not lc or not lc.is_extend():
            return False
        rid = str(rent_lot_id).strip()
        if not rid:
            return False
        ids = _lot_rent_lot_ids(lc)
        if rid in ids:
            return False
        ids.append(rid)
        self.set_lot(extend_lot_id, "", 1, kind=LOT_KIND_EXTEND, rent_lot_ids=ids)
        return True

    def remove_extend_rent_link(self, extend_lot_id: str, rent_lot_id: str) -> bool:
        lc = self.get_lot(extend_lot_id)
        if not lc or not lc.is_extend():
            return False
        rid = str(rent_lot_id).strip()
        ids = [x for x in _lot_rent_lot_ids(lc) if x != rid]
        if len(ids) == len(_lot_rent_lot_ids(lc)):
            return False
        self.set_lot(extend_lot_id, "", 1, kind=LOT_KIND_EXTEND, rent_lot_ids=ids)
        return True

    def set_lot(self, lot_id: str, tag: str, hours: int, kind: str = LOT_KIND_RENT,
                rent_lot_id: str = None, rent_lot_ids: List[str] = None):
        k = _ntag(kind)
        if k not in (LOT_KIND_RENT, LOT_KIND_EXTEND):
            k = LOT_KIND_RENT
        tag_val = _ntag(tag) if k == LOT_KIND_RENT else ""
        hrs = int(hours) if k == LOT_KIND_RENT else 1
        data = {"tag": tag_val, "hours": hrs, "kind": k}
        old = self.lots.get(str(lot_id))
        old_ids = _parse_rent_lot_ids_from_raw(old) if isinstance(old, dict) else []
        if rent_lot_ids is not None:
            ids = []
            for x in rent_lot_ids:
                s = str(x).strip()
                if s and s not in ids:
                    ids.append(s)
        elif rent_lot_id:
            rid = str(rent_lot_id).strip()
            ids = list(old_ids)
            if rid and rid not in ids:
                ids.append(rid)
        elif k == LOT_KIND_EXTEND:
            ids = list(old_ids)
        else:
            ids = []
        if k == LOT_KIND_EXTEND and ids:
            data["rent_lot_ids"] = ids
            data["rent_lot_id"] = ids[0]
        self.lots[str(lot_id)] = data
        _save_settings()

    def del_lot(self, lot_id: str):
        self.lots.pop(str(lot_id), None)
        _save_settings()

    def rename_lot(self, old_id: str, new_id: str) -> bool:
        old_id, new_id = str(old_id), str(new_id)
        if old_id not in self.lots or new_id == old_id:
            return False
        self.lots[new_id] = self.lots.pop(old_id)
        _save_settings()
        return True

    def find_lot_id_by_tag(self, tag: str, kind: str = None) -> Optional[str]:
        tag = _ntag(tag)
        want = _ntag(kind) if kind else None
        for lid in self.lots:
            lc = self.get_lot(lid)
            if not lc or _ntag(lc.tag) != tag:
                continue
            if want and _ntag(lc.kind) != want:
                continue
            return str(lid)
        return None

    def get_review_rules(self) -> List[ReviewRule]:
        return sorted([ReviewRule(**r) for r in self.review_rules if isinstance(r, dict)],
                      key=lambda x: x.rent_hours)

    def add_review_rule(self, rent_hours: int, bonus_hours: float):
        self.review_rules = [r for r in self.review_rules
                             if not (isinstance(r, dict) and r.get("rent_hours") == rent_hours)]
        self.review_rules.append({"rent_hours": rent_hours, "bonus_hours": bonus_hours})
        _save_settings()

    def del_review_rule(self, rent_hours: int):
        self.review_rules = [r for r in self.review_rules
                             if not (isinstance(r, dict) and r.get("rent_hours") == rent_hours)]
        _save_settings()

    def get_bonus_for_hours(self, package_hours: float) -> float:
        """Бонус за отзыв по пакету лота (порог rent_hours = мин. пакет в ч.)."""
        bonus = 0.0
        try:
            pkg = int(package_hours)
        except (TypeError, ValueError):
            return 0.0
        for rule in self.get_review_rules():
            if pkg >= rule.rent_hours:
                bonus = max(bonus, float(rule.bonus_hours))
        return bonus

SETTINGS: Optional[Settings] = None

ACCOUNTS: List[AccountModel] = []

ORDERS: Dict[str, RentOrder] = {}

cardinal_ref: Optional[Cardinal] = None

tg_logs: Optional[Any] = None

_login_cooldowns: Dict[str, float] = {}

_code_rent_usage: Dict[str, Dict[str, float]] = {}

_cooldowns_lock = threading.Lock()

_processed_orders: Set[str] = set()

class _TTLDict(dict):
    TTL_SECONDS = 1800

    def __init__(self):
        super().__init__()
        self._ts: Dict[int, float] = {}
        self._lock = threading.Lock()

    def _touch(self, key):
        self._ts[key] = time.time()

    def _expire(self):
        now = time.time()
        with self._lock:
            stale = [k for k, ts in list(self._ts.items()) if now - ts > self.TTL_SECONDS]
            for k in stale:
                self._ts.pop(k, None)
                dict.pop(self, k, None)

    def __getitem__(self, key):
        with self._lock:
            v = dict.__getitem__(self, key)
            self._touch(key)
        return v

    def __setitem__(self, key, value):
        self._expire()
        with self._lock:
            dict.__setitem__(self, key, value)
            self._touch(key)

    def get(self, key, default=None):
        with self._lock:
            if key in self:
                self._touch(key)
                return dict.__getitem__(self, key)
        return default

    def setdefault(self, key, default=None):
        self._expire()
        with self._lock:
            if key not in self:
                dict.__setitem__(self, key, default)
            self._touch(key)
            return dict.__getitem__(self, key)

    def pop(self, key, *args):
        with self._lock:
            self._ts.pop(key, None)
            return dict.pop(self, key, *args)

_temp_storage: Dict[int, dict] = _TTLDict()

_last_assigned: Dict[str, int] = {}

_data_lock = threading.Lock()

_processed_lock = threading.Lock()

_toggling_tags: Set[str] = set()
_toggling_lock = threading.Lock()

_stop_event = threading.Event()

def _save_settings():
    _save_json("settings", SETTINGS.dict())

def _save_accounts():
    _save_json("accounts", [a.dict() for a in ACCOUNTS])

def _save_orders():
    _save_json("orders", {k: v.to_dict() for k, v in ORDERS.items()})

def _cleanup_orders():
    removed = []
    with _data_lock:
        if len(ORDERS) <= MAX_ORDERS_STORED:
            return
        cutoff_dt = _now() - timedelta(days=ORDERS_MAX_AGE_DAYS)
        cutoff = _fmt(cutoff_dt)
        to_remove = [k for k, o in ORDERS.items()
                     if o.status in (RentStatus.FINISHED, RentStatus.REFUND) and o.created_at < cutoff]
        for k in to_remove:
            del ORDERS[k]
            removed.append(k)
        if len(ORDERS) > MAX_ORDERS_STORED:
            finished = sorted(
                [(k, o) for k, o in ORDERS.items() if o.status in (RentStatus.FINISHED, RentStatus.REFUND)],
                key=lambda x: x[1].created_at)
            while len(ORDERS) > MAX_ORDERS_STORED and finished:
                k, _ = finished.pop(0)
                del ORDERS[k]
                removed.append(k)
        _save_orders()
    if removed:
        with _processed_lock:
            for k in removed:
                _processed_orders.discard(k)

def _cleanup_processed():
    with _processed_lock:
        if len(_processed_orders) > MAX_PROCESSED_IDS:
            _processed_orders.clear()
            _processed_orders.update(ORDERS.keys())

def _cleanup_cooldowns():
    now_ts = time.time()
    with _cooldowns_lock:
        stale_login = [k for k, v in _login_cooldowns.items() if now_ts - v > LOGIN_COOLDOWN * 6]
        for k in stale_login:
            del _login_cooldowns[k]
        stale_code = [
            k for k, v in _code_rent_usage.items()
            if now_ts - max(v.get("last_req", 0), v.get("ban_until", 0)) > 86400
        ]
        for k in stale_code:
            del _code_rent_usage[k]

def _code_limit_reset(order_id: str):
    if not order_id:
        return
    with _cooldowns_lock:
        _code_rent_usage.pop(str(order_id), None)

def _code_limit_check(order_id: str) -> Optional[str]:
    max_n = int(getattr(SETTINGS, "code_max_per_rent", DEFAULT_CODE_MAX_PER_RENT) or 5)
    req_cd = float(getattr(SETTINGS, "code_request_cooldown", DEFAULT_CODE_REQUEST_COOLDOWN) or 5)
    ban_cd = float(getattr(SETTINGS, "code_limit_ban_cooldown", DEFAULT_CODE_LIMIT_BAN_COOLDOWN) or 600)
    max_n = max(1, max_n)
    req_cd = max(1.0, req_cd)
    ban_cd = max(60.0, ban_cd)
    now = time.time()
    with _cooldowns_lock:
        u = _code_rent_usage.setdefault(str(order_id), {"count": 0.0, "last_req": 0.0, "ban_until": 0.0})
        if now < u.get("ban_until", 0):
            wait = int(u["ban_until"] - now) + 1
            return _tmpl(SETTINGS.messages.code_limit_ban, wait=str(wait),
                         minutes=str(max(1, (wait + 59) // 60)))
        if u.get("count", 0) >= max_n:
            u["ban_until"] = now + ban_cd
            wait = int(ban_cd)
            return _tmpl(SETTINGS.messages.code_limit_ban, wait=str(wait),
                         minutes=str(max(1, (wait + 59) // 60)))
        last = u.get("last_req", 0)
        if last and now - last < req_cd:
            wait = int(req_cd - (now - last)) + 1
            return _tmpl(SETTINGS.messages.code_limit_wait, wait=str(wait))
    return None

def _code_limit_record(order_id: str):
    if not order_id:
        return
    with _cooldowns_lock:
        u = _code_rent_usage.setdefault(str(order_id), {"count": 0.0, "last_req": 0.0, "ban_until": 0.0})
        u["count"] = u.get("count", 0) + 1
        u["last_req"] = time.time()

def _cleanup_temp():
    _temp_storage._expire()
    if len(_temp_storage) > 200:
        _temp_storage.clear()

def _load_all():
    global SETTINGS, ACCOUNTS, ORDERS
    raw = _load_json("settings")
    if "review_rules" in raw and isinstance(raw["review_rules"], dict):
        raw["review_rules"] = [{"rent_hours": int(k), "bonus_hours": v}
                                for k, v in raw["review_rules"].items()]
    SETTINGS = Settings(**raw)
    changed = False
    for lid, val in list(SETTINGS.lots.items()):
        if isinstance(val, str):
            SETTINGS.lots[lid] = {"tag": _ntag(val), "hours": 24}
            changed = True
        elif isinstance(val, dict):
            val.pop("count", None)
            if "tag" not in val:
                val["tag"] = "default"
            if "hours" not in val:
                val["hours"] = 24
            if "kind" not in val:
                val["kind"] = LOT_KIND_RENT
            if _ntag(val.get("kind", LOT_KIND_RENT)) == LOT_KIND_EXTEND:
                if (val.get("tag") or "").strip():
                    val["tag"] = ""
                    changed = True
                if val.get("hours", 1) != 1:
                    val["hours"] = 1
                    changed = True
            changed = True
    for attr, default in (
        ("notification_rent_expired", True),
        ("code_max_per_rent", DEFAULT_CODE_MAX_PER_RENT),
        ("code_request_cooldown", DEFAULT_CODE_REQUEST_COOLDOWN),
        ("code_limit_ban_cooldown", DEFAULT_CODE_LIMIT_BAN_COOLDOWN),
        ("steam_proxy", ""),
        ("steam_proxies", []),
    ):
        if getattr(SETTINGS, attr, None) is None:
            setattr(SETTINGS, attr, default)
            changed = True
    migrated = _steam_proxy_list()
    if list(getattr(SETTINGS, "steam_proxies", None) or []) != migrated:
        SETTINGS.steam_proxies = migrated
        SETTINGS.steam_proxy = migrated[0] if migrated else ""
        changed = True
    if changed:
        _save_settings()
    d = _load_json("accounts")
    if isinstance(d, list):
        for a in d:
            if "rent_hours" in a and "allowed_hours" not in a:
                a["allowed_hours"] = [a["rent_hours"]]
            if isinstance(a.get("mafile"), dict):
                a["mafile"] = _normalize_mafile(a["mafile"])
        ACCOUNTS = [AccountModel(**a) for a in d]
    else:
        ACCOUNTS = []
    d = _load_json("orders")
    if isinstance(d, dict):
        for k, v in d.items():
            v.pop("acc_ids", None)
            v.pop("is_multi", None)
            v.setdefault("is_extension", False)
            v.setdefault("lot_id", None)
            v.setdefault("acc_login", "")
            v.setdefault("acc_tag", "")
            v.setdefault("review_bonus_hours", 0.0)
            v.setdefault("review_stars_at_grant", None)
            v.setdefault("price_rub", 0.0)
            v.setdefault("revenue_gross", 0.0)
            v.setdefault("revenue_refunded", 0.0)
            v.setdefault("package_hours", 0.0)
            if not float(v.get("package_hours") or 0) and v.get("lot_id") and SETTINGS:
                lc = SETTINGS.get_lot(str(v.get("lot_id")))
                if lc and not lc.is_extend():
                    v["package_hours"] = float(lc.rent_package_hours())
            if v.get("review_claimed") and not v.get("review_bonus_hours") and SETTINGS:
                pkg = float(v.get("package_hours") or 0) or float(v.get("hours", 0))
                v["review_bonus_hours"] = SETTINGS.get_bonus_for_hours(pkg)
        ORDERS = {k: RentOrder(**v) for k, v in d.items()}
    else:
        ORDERS = {}
    with _processed_lock:
        _processed_orders.update(ORDERS.keys())
    _cleanup_orders()

_load_all()

class AccountRepo:

    @staticmethod
    def get(acc_id: int) -> Optional[AccountModel]:
        return next((a for a in ACCOUNTS if a.id == acc_id), None)

    @staticmethod
    def by_order(order_id: str) -> Optional[AccountModel]:
        return next((a for a in ACCOUNTS if a.current_order == order_id), None)

    @staticmethod
    def count_free(tag: str = None) -> Dict[str, int]:
        result = {}
        with _data_lock:
            snapshot = list(ACCOUNTS)
        for a in snapshot:
            if a.status != RentStatus.FREE:
                continue
            t = _ntag(a.tag)
            if tag is not None and t != _ntag(tag):
                continue
            result[t] = result.get(t, 0) + 1
        return result

    @staticmethod
    def get_free_periods(tag: str) -> List[int]:
        tag = _ntag(tag)
        periods = set()
        for a in ACCOUNTS:
            if _ntag(a.tag) == tag and a.status == RentStatus.FREE:
                periods.update(a.allowed_hours)
        return sorted(periods)

    @staticmethod
    def claim_free(tag, hours, order_id, buyer, buyer_id, chat_id) -> Optional[AccountModel]:
        tag_n = _ntag(tag)
        with _data_lock:
            with _rmguard_lock:
                rm_busy = set(_rmguard_accounts)
            candidates = [
                a for a in ACCOUNTS
                if _ntag(a.tag) == tag_n
                and a.status == RentStatus.FREE
                and a.id not in rm_busy
                and _account_supports_rent_hours(a, hours)
            ]
            if not candidates:
                return None
            last_id = _last_assigned.get(tag_n, 0)
            after = [a for a in candidates if a.id > last_id]
            chosen = after[0] if after else candidates[0]
            _last_assigned[tag_n] = chosen.id
            now = _now()
            chosen.status = RentStatus.ACTIVE
            chosen.current_order = order_id
            chosen.owner = buyer
            chosen.owner_id = buyer_id
            chosen.owner_chat_id = chat_id
            chosen.rental_start = _fmt(now)
            chosen.rental_end = _fmt(now + timedelta(hours=float(hours)))
            chosen.rent_hours = hours
            _save_accounts()
            _code_limit_reset(order_id)
            return chosen

    @staticmethod
    def add(login, password, mafile, tag, allowed_hours=None) -> Tuple[bool, str]:
        if allowed_hours is None:
            allowed_hours = [24]
        tag = _ntag(tag)
        with _data_lock:
            if any(a.login.lower() == login.lower() for a in ACCOUNTS):
                return False, "Аккаунт уже существует"
            nid = max((a.id for a in ACCOUNTS), default=0) + 1
            ACCOUNTS.append(AccountModel(
                id=nid, login=login, password=password, mafile=_normalize_mafile(mafile),
                tag=tag, allowed_hours=sorted(allowed_hours), rent_hours=allowed_hours[0]))
            _save_accounts()
        return True, f"Аккаунт {login} добавлен (ID: {nid}, тег: {tag}, периоды: {_format_periods(allowed_hours)})"

    @staticmethod
    def delete(acc_id: int) -> bool:
        with _data_lock:
            for i, a in enumerate(ACCOUNTS):
                if a.id == acc_id:
                    del ACCOUNTS[i]
                    _save_accounts()
                    with _acc_pwd_locks_mutex:
                        _acc_pwd_locks.pop(acc_id, None)
                    return True
        return False

    @staticmethod
    def assign(acc_id, order_id, buyer, buyer_id, chat_id, hours):
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return
            acc.status = RentStatus.BUSY
            acc.current_order = order_id
            acc.owner = buyer
            acc.owner_id = buyer_id
            acc.owner_chat_id = chat_id
            acc.rental_start = _fmt(_now())
            acc.rental_end = None
            acc.rent_hours = hours
            _save_accounts()
            _code_limit_reset(order_id)

    @staticmethod
    def start_rent(order_id) -> Optional[AccountModel]:
        with _data_lock:
            acc = AccountRepo.by_order(order_id)
            if acc:
                acc.status = RentStatus.ACTIVE
                acc.rental_end = _fmt(_now() + timedelta(hours=acc.rent_hours))
                _save_accounts()
            _code_limit_reset(order_id)
            return acc

    @staticmethod
    def extend_rent(acc_id: int, hours: float) -> Optional[str]:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if acc and acc.rental_end:
                acc.rental_end = _fmt(_parse(acc.rental_end) + timedelta(hours=hours))
                _save_accounts()
                return acc.rental_end
        return None

    @staticmethod
    def shrink_rent(acc_id: int, hours: float) -> Optional[str]:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if acc and acc.rental_end and hours > 0:
                acc.rental_end = _fmt(_parse(acc.rental_end) - timedelta(hours=hours))
                _save_accounts()
                return acc.rental_end
        return None

    @staticmethod
    def release(acc_id: int, new_password: str = None, error: bool = False):
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return
            acc.status = RentStatus.ERROR if error else RentStatus.FREE
            acc.current_order = acc.owner = acc.owner_id = None
            acc.owner_chat_id = acc.rental_start = acc.rental_end = None
            acc.access_count = 0
            if new_password:
                acc.password = new_password
            _save_accounts()

    @staticmethod
    def reset_to_free(acc_id: int):
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return
            acc.status = RentStatus.FREE
            acc.current_order = acc.owner = acc.owner_id = None
            acc.owner_chat_id = acc.rental_start = acc.rental_end = None
            acc.access_count = 0
            _save_accounts()

    @staticmethod
    def manual_assign(acc_id: int, buyer: str, hours: int) -> Optional[AccountModel]:
        with _data_lock:
            with _rmguard_lock:
                if acc_id in _rmguard_accounts:
                    return None
            acc = AccountRepo.get(acc_id)
            if not acc or acc.status not in (RentStatus.FREE, RentStatus.ERROR):
                return None
            oid = f"manual_{acc_id}_{int(time.time())}"
            now = _now()
            acc.status = RentStatus.ACTIVE
            acc.current_order = oid
            acc.owner = buyer
            acc.owner_id = acc.owner_chat_id = None
            acc.rental_start = _fmt(now)
            acc.rental_end = _fmt(now + timedelta(hours=hours))
            acc.rent_hours = hours
            acc.access_count = 0
            ORDERS[oid] = RentOrder(id=oid, chat_id=None, buyer=buyer, buyer_id=0,
                                    acc_id=acc.id, acc_login=acc.login, acc_tag=_ntag(acc.tag),
                                    hours=float(hours), status=RentStatus.ACTIVE)
            _save_accounts()
            _save_orders()
            return acc

    @staticmethod
    def update_allowed_hours(acc_id: int, allowed_hours: List[int]) -> bool:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return False
            acc.allowed_hours = sorted(allowed_hours)
            if acc.status == RentStatus.FREE:
                acc.rent_hours = allowed_hours[0] if allowed_hours else 24
            _save_accounts()
            return True

    @staticmethod
    def set_password(acc_id: int, new_password: str) -> bool:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return False
            acc.password = new_password
            if acc.status == RentStatus.ERROR:
                acc.status = RentStatus.FREE
                acc.current_order = acc.owner = acc.owner_id = None
                acc.owner_chat_id = acc.rental_start = acc.rental_end = None
                acc.access_count = 0
            _save_accounts()
            return True

    @staticmethod
    def set_mafile(acc_id: int, mafile: Dict[str, Any]) -> Tuple[bool, str]:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return False, "Аккаунт не найден"
            missing = _validate_mafile(mafile)
            if missing:
                return False, f"Отсутствует в maFile: {', '.join(missing)}"
            acc.mafile = _normalize_mafile(mafile)
            new_login = acc.mafile.get("account_name")
            if isinstance(new_login, str) and new_login.strip():
                acc.login = new_login.strip()
            _save_accounts()
            return True, ""

    @staticmethod
    def mark_guard_removed(acc_id: int, scheme: int = STEAM_GUARD_SCHEME_EMAIL) -> Optional[AccountModel]:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return None
            acc.status = RentStatus.NO_GUARD
            acc.current_order = acc.owner = acc.owner_id = None
            acc.owner_chat_id = acc.rental_start = acc.rental_end = None
            acc.access_count = 0
            mf = _normalize_mafile(acc.mafile if isinstance(acc.mafile, dict) else {})
            for alias_key in _MAFILE_SECRET_ALIASES["shared_secret"]:
                mf.pop(alias_key, None)
            for alias_key in _MAFILE_SECRET_ALIASES["identity_secret"]:
                mf.pop(alias_key, None)
            mf["shared_secret"] = ""
            mf["identity_secret"] = ""
            mf["guard_removed"] = True
            mf["guard_removed_scheme"] = int(scheme)
            acc.mafile = mf
            _save_accounts()
            return acc

    @staticmethod
    def guard_removable_accounts() -> List[AccountModel]:
        with _data_lock:
            return [a for a in ACCOUNTS if a.status in (RentStatus.FREE, RentStatus.ERROR)]

    @staticmethod
    def set_games_cache(acc_id: int, games: List[Dict[str, Any]]) -> Optional[AccountModel]:
        with _data_lock:
            acc = AccountRepo.get(acc_id)
            if not acc:
                return None
            acc.games_cache = list(games)
            acc.games_updated_at = _fmt(_now())
            _save_accounts()
            return acc

    @staticmethod
    def no_guard_accounts() -> List[AccountModel]:
        with _data_lock:
            return [a for a in ACCOUNTS if a.status == RentStatus.NO_GUARD]

    @staticmethod
    def get_stats() -> dict:
        r = {s: 0 for s in (RentStatus.FREE, RentStatus.ACTIVE, RentStatus.BUSY, RentStatus.ERROR, RentStatus.NO_GUARD)}
        with _data_lock:
            snapshot = list(ACCOUNTS)
        for a in snapshot:
            if a.status in r:
                r[a.status] += 1
        r["total"] = len(snapshot)
        return r

    @staticmethod
    def all_tags() -> List[str]:
        return sorted({_ntag(a.tag) for a in ACCOUNTS if a.tag})

    @staticmethod
    def count_tag_stats(tag: str) -> Dict[str, int]:
        tag_n = _ntag(tag)
        free = busy = total = 0
        with _data_lock:
            snapshot = list(ACCOUNTS)
        for a in snapshot:
            if _ntag(a.tag) != tag_n:
                continue
            total += 1
            if a.status == RentStatus.FREE:
                free += 1
            elif a.status in (RentStatus.ACTIVE, RentStatus.BUSY):
                busy += 1
        return {"free": free, "busy": busy, "total": total}

    @staticmethod
    def has_tag(tag: str) -> bool:
        tag_n = _ntag(tag)
        return any(_ntag(a.tag) == tag_n for a in ACCOUNTS)

    @staticmethod
    def find_active_by_buyer(buyer_id: int, tag: str = None,
                             buyer_name: str = None,
                             rent_lot_id: str = None) -> Optional[RentOrder]:
        tag_n = _ntag(tag) if tag else None
        name_key = (buyer_name or "").strip().lower()
        rent_lid = str(rent_lot_id) if rent_lot_id else None
        for o in ORDERS.values():
            if o.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
                continue
            if rent_lid and str(o.lot_id or "") != rent_lid:
                continue
            if tag_n:
                acc = AccountRepo.get(o.acc_id)
                if not acc or _ntag(acc.tag) != tag_n:
                    continue
            if buyer_id and buyer_id > 0 and o.buyer_id == buyer_id:
                return o
            if name_key and (o.buyer or "").strip().lower() == name_key:
                return o
        return None

    @staticmethod
    def _order_matches_extend_target(o: RentOrder, tag: str,
                                     rent_lot_id: str = None,
                                     rent_lot_ids: List[str] = None) -> bool:
        lids: List[str] = []
        if rent_lot_ids:
            lids.extend(str(x) for x in rent_lot_ids if str(x).strip())
        if rent_lot_id:
            rl = str(rent_lot_id)
            if rl not in lids:
                lids.append(rl)
        if lids:
            ol = str(o.lot_id or "")
            return bool(ol and ol in lids)
        tag_n = _ntag(tag) if tag else ""
        if not tag_n:
            return True
        acc = AccountRepo.get(o.acc_id)
        return bool(acc and _ntag(acc.tag) == tag_n)

    @staticmethod
    def _buyer_matches_order(o: RentOrder, buyer_id: int, buyer_name: str = None) -> bool:
        name_key = (buyer_name or "").strip().lower()
        if buyer_id and buyer_id > 0 and o.buyer_id == buyer_id:
            return True
        if name_key and (o.buyer or "").strip().lower() == name_key:
            return True
        return False

    @staticmethod
    def find_active_rent_by_login(login: str, buyer_id: int, buyer_name: str = None,
                                  tag: str = None,
                                  rent_lot_ids: List[str] = None) -> Optional[RentOrder]:
        key = (login or "").strip().lower()
        if not key:
            return None
        tag_n = _ntag(tag) if tag else None
        rent_lids = [str(x) for x in (rent_lot_ids or []) if str(x).strip()]
        candidates = []
        for o in ORDERS.values():
            if o.is_extension or o.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
                continue
            acc = AccountRepo.get(o.acc_id)
            if not acc or (acc.login or "").strip().lower() != key:
                continue
            if acc.current_order != o.id:
                continue
            if rent_lids:
                if str(o.lot_id or "") not in rent_lids:
                    continue
            elif tag_n and _ntag(acc.tag) != tag_n:
                continue
            if not AccountRepo._buyer_matches_order(o, buyer_id, buyer_name):
                continue
            candidates.append(o)
        if not candidates:
            return None
        return max(candidates, key=lambda x: x.created_at)

    @staticmethod
    def find_active_for_extend(buyer_id: int, tag: str, buyer_name: str = None,
                               rent_lot_id: str = None,
                               rent_lot_ids: List[str] = None,
                               chat_id=None) -> Optional[RentOrder]:
        """Ищет активную аренду для продления (покупатель / чат / занятый аккаунт)."""
        rent_lids = list(rent_lot_ids) if rent_lot_ids else []
        if rent_lot_id:
            rl = str(rent_lot_id)
            if rl not in rent_lids:
                rent_lids.append(rl)
        rent_lid = rent_lids[0] if len(rent_lids) == 1 else None
        tag_n = _ntag(tag) if tag else ""
        ck_order = _chat_keys(chat_id)

        def _pick(candidates: List[RentOrder], reason: str) -> Optional[RentOrder]:
            if not candidates:
                return None
            parent = max(candidates, key=lambda x: x.created_at)
            logger.info(
                f"[AutoSteamRent] продление: аренда #{parent.id} ({reason}), "
                f"лот #{parent.lot_id or '—'}, buyer={parent.buyer!r} bid={parent.buyer_id}"
            )
            return parent

        def _tag_ok(o: RentOrder) -> bool:
            if not tag_n:
                return True
            acc = AccountRepo.get(o.acc_id)
            return bool(acc and _ntag(acc.tag) == tag_n)

        by_buyer = [
            o for o in ORDERS.values()
            if o.status in (RentStatus.ACTIVE, RentStatus.BUSY) and _tag_ok(o)
            and AccountRepo._buyer_matches_order(o, buyer_id, buyer_name)
        ]
        if rent_lids:
            strict = [
                o for o in by_buyer
                if AccountRepo._order_matches_extend_target(o, tag, rent_lot_ids=rent_lids)
            ]
            p = _pick(strict, f"покупатель+тег, лоты {rent_lids}")
            if p:
                return p
            return None
        if rent_lid:
            strict = [o for o in by_buyer if AccountRepo._order_matches_extend_target(o, tag, rent_lid)]
            p = _pick(strict, f"покупатель+тег, лот #{rent_lid}")
            if p:
                return p
        p = _pick(by_buyer, "покупатель+тег")
        if p:
            if rent_lid and p.lot_id and str(p.lot_id) != rent_lid:
                logger.warning(
                    f"[AutoSteamRent] продление: лот аренды в заказе #{p.lot_id}, "
                    f"ожидался #{rent_lid} — продлеваем всё равно"
                )
            return p

        if ck_order:
            by_chat = [
                o for o in ORDERS.values()
                if o.status in (RentStatus.ACTIVE, RentStatus.BUSY) and _tag_ok(o)
                and _chats_match(o.chat_id, chat_id)
            ]
            if rent_lids:
                strict = [
                    o for o in by_chat
                    if AccountRepo._order_matches_extend_target(o, tag, rent_lot_ids=rent_lids)
                ]
                p = _pick(strict, "чат+тег+лоты")
                if p:
                    return p
                return None
            if rent_lid:
                strict = [o for o in by_chat if AccountRepo._order_matches_extend_target(o, tag, rent_lid)]
                p = _pick(strict, "чат+тег+лот")
                if p:
                    return p
            p = _pick(by_chat, "чат+тег")
            if p:
                return p

        by_acc = []
        name_key = (buyer_name or "").strip().lower()
        for acc in ACCOUNTS:
            if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
                continue
            if _ntag(acc.tag) != tag_n:
                continue
            owner_ok = False
            if buyer_id and buyer_id > 0 and acc.owner_id == buyer_id:
                owner_ok = True
            elif name_key and (acc.owner or "").strip().lower() == name_key:
                owner_ok = True
            elif ck_order and _chats_match(acc.owner_chat_id, chat_id):
                owner_ok = True
            if not owner_ok or not acc.current_order:
                continue
            o = ORDERS.get(acc.current_order)
            if o and o.status in (RentStatus.ACTIVE, RentStatus.BUSY):
                if rent_lids:
                    if AccountRepo._order_matches_extend_target(o, tag, rent_lot_ids=rent_lids):
                        by_acc.append(o)
                elif not rent_lid or AccountRepo._order_matches_extend_target(o, tag, rent_lid) or not o.lot_id:
                    by_acc.append(o)
        p = _pick(by_acc, "занятый аккаунт (owner)")
        if p:
            return p

        return None

    @staticmethod
    def log_active_rentals_for_buyer(buyer_id: int, buyer_name: str, tag: str = None,
                                     chat_id=None):
        name_key = (buyer_name or "").strip().lower()
        cid = str(chat_id) if chat_id not in (None, "", 0, "0") else None
        logger.info(f"[AutoSteamRent] активные аренды (buyer_id={buyer_id}, chat={cid or '—'}):")
        n = 0
        for o in ORDERS.values():
            if o.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
                continue
            acc = AccountRepo.get(o.acc_id)
            if tag and acc and _ntag(acc.tag) != _ntag(tag):
                continue
            logger.info(
                f"[AutoSteamRent]   #{o.id}: buyer={o.buyer!r} bid={o.buyer_id}, "
                f"лот={o.lot_id or '—'}, chat={o.chat_id or '—'}, "
                f"тег={acc.tag if acc else '?'}, acc={o.acc_login}"
            )
            n += 1
        if not n:
            logger.info("[AutoSteamRent]   (нет активных аренд)")

    @staticmethod
    def _active_orders() -> List[RentOrder]:
        return [o for o in ORDERS.values()
                if o.status not in (RentStatus.FINISHED, RentStatus.REFUND)]

    @staticmethod
    def _order_from_active_account(acc: AccountModel) -> Optional[RentOrder]:
        if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY) or not acc.current_order:
            return None
        o = ORDERS.get(acc.current_order)
        if o and o.status not in (RentStatus.FINISHED, RentStatus.REFUND):
            return o
        return None

    @staticmethod
    def _account_matches_chat(acc: AccountModel, chat_id, author_id, author_name) -> bool:
        if _chats_match(acc.owner_chat_id, chat_id):
            return True
        if author_id and author_id > 0 and acc.owner_id == author_id:
            return True
        if author_name and acc.owner and acc.owner.strip().lower() == author_name.strip().lower():
            return True
        return False

    @staticmethod
    def find_order_by_chat(chat_id, author_id=None, author_name=None) -> Optional[RentOrder]:
        now = _now()
        for acc in ACCOUNTS:
            if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
                continue
            if not acc.current_order or not acc.rental_end:
                continue
            if (_parse(acc.rental_end) - now).total_seconds() <= 0:
                continue
            if not AccountRepo._account_matches_chat(acc, chat_id, author_id, author_name):
                continue
            o = ORDERS.get(acc.current_order)
            if o and o.status not in (RentStatus.FINISHED, RentStatus.REFUND):
                return o
        for acc in ACCOUNTS:
            if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
                continue
            if not AccountRepo._account_matches_chat(acc, chat_id, author_id, author_name):
                continue
            o = AccountRepo._order_from_active_account(acc)
            if o:
                return o

        active = AccountRepo._active_orders()
        if chat_id not in (None, "", 0, "0"):
            matched = [o for o in active if _chats_match(o.chat_id, chat_id)]
            if matched:
                now = _now()
                for o in sorted(matched, key=lambda x: x.created_at, reverse=True):
                    a = AccountRepo.get(o.acc_id)
                    if (a and a.current_order == o.id and a.rental_end
                            and (_parse(a.rental_end) - now).total_seconds() > 0):
                        return o
                return max(matched, key=lambda x: x.created_at)
        if author_id and author_id > 0:
            by_buyer = [o for o in active if o.buyer_id == author_id]
            if len(by_buyer) == 1:
                return by_buyer[0]
            if chat_id not in (None, "", 0, "0"):
                for o in by_buyer:
                    if _chats_match(o.chat_id, chat_id):
                        return o
        if author_name:
            al = author_name.strip().lower()
            by_name = [o for o in active if o.buyer and o.buyer.strip().lower() == al]
            if len(by_name) == 1:
                return by_name[0]
            if chat_id not in (None, "", 0, "0"):
                for o in by_name:
                    if _chats_match(o.chat_id, chat_id):
                        return o
        return AccountRepo._find_order_by_active_account(chat_id, author_id, author_name)

    @staticmethod
    def find_orders_by_chat(chat_id, author_id=None, author_name=None) -> List[RentOrder]:
        """Все активные аренды покупателя в чате (для !time / !code / !login)."""
        seen: Set[str] = set()
        out: List[RentOrder] = []
        now = _now()

        def _append(o: Optional[RentOrder]) -> None:
            if not o or o.id in seen or o.is_extension:
                return
            if o.status in (RentStatus.FINISHED, RentStatus.REFUND):
                return
            acc = AccountRepo.get(o.acc_id)
            if not acc:
                return
            state, _ = _rental_command_state(acc, o)
            if state == "expired":
                return
            seen.add(o.id)
            out.append(o)

        for acc in ACCOUNTS:
            if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
                continue
            if not acc.current_order:
                continue
            if acc.rental_end and (_parse(acc.rental_end) - now).total_seconds() <= 0:
                continue
            if not AccountRepo._account_matches_chat(acc, chat_id, author_id, author_name):
                continue
            _append(ORDERS.get(acc.current_order))

        for acc in ACCOUNTS:
            if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
                continue
            if not AccountRepo._account_matches_chat(acc, chat_id, author_id, author_name):
                continue
            _append(AccountRepo._order_from_active_account(acc))

        active = AccountRepo._active_orders()
        if chat_id not in (None, "", 0, "0"):
            for o in active:
                if _chats_match(o.chat_id, chat_id):
                    _append(o)
        if author_id and author_id > 0:
            for o in active:
                if o.buyer_id == author_id:
                    _append(o)
        if author_name:
            al = author_name.strip().lower()
            for o in active:
                if o.buyer and o.buyer.strip().lower() == al:
                    _append(o)
        return sorted(out, key=lambda x: x.created_at or 0)

    @staticmethod
    def find_recent_ended_by_chat(chat_id, author_id=None, author_name=None) -> Optional[RentOrder]:
        """Последняя завершённая аренда покупателя (для !code / !time после окончания)."""
        candidates: List[RentOrder] = []
        al = author_name.strip().lower() if author_name else ""
        for o in ORDERS.values():
            if o.status != RentStatus.FINISHED:
                continue
            if chat_id not in (None, "", 0, "0") and _chats_match(o.chat_id, chat_id):
                candidates.append(o)
            elif author_id and author_id > 0 and o.buyer_id == author_id:
                candidates.append(o)
            elif al and o.buyer and o.buyer.strip().lower() == al:
                candidates.append(o)
        if not candidates:
            return None
        return max(candidates, key=lambda x: x.created_at)

    @staticmethod
    def _find_order_by_active_account(chat_id, author_id=None, author_name=None) -> Optional[RentOrder]:
        """Аренда ещё идёт на аккаунте, даже если заказ FunPay уже CLOSED (FINISHED)."""
        al = author_name.strip().lower() if author_name else ""
        now = _now()
        for acc in ACCOUNTS:
            if acc.status != RentStatus.ACTIVE or not acc.rental_end or not acc.current_order:
                continue
            if (_parse(acc.rental_end) - now).total_seconds() <= 0:
                continue
            if _chats_match(acc.owner_chat_id, chat_id):
                return ORDERS.get(acc.current_order)
            if author_id and author_id > 0 and acc.owner_id == author_id:
                return ORDERS.get(acc.current_order)
            if al and acc.owner and acc.owner.strip().lower() == al:
                return ORDERS.get(acc.current_order)
        return None

    @staticmethod
    def find_tag_by_chat(chat_id, author_id=None, author_name=None) -> Optional[str]:
        order = AccountRepo.find_order_by_chat(chat_id, author_id, author_name)
        if order:
            acc = AccountRepo.get(order.acc_id)
            if acc:
                return _ntag(acc.tag)
        if author_id and author_id > 0:
            for o in sorted(ORDERS.values(), key=lambda x: x.created_at, reverse=True):
                if o.buyer_id == author_id:
                    acc = AccountRepo.get(o.acc_id)
                    if acc:
                        return _ntag(acc.tag)
        return None

class TgLogs:

    def __init__(self, c: Cardinal):
        self.c = c
        self.bot = c.telegram.bot

    def _send(self, text):
        for uid in self.c.telegram.authorized_users:
            try:
                self.bot.send_message(uid, f"<b>--- 👨‍💻 Auto Steam Rent ---</b>\n{text}", parse_mode="HTML")
            except Exception:
                pass

    def order_completed(self, order, login):
        if SETTINGS.notification_order_completed:
            self._send(f"✅ Заказ #{order.id[:12]}...\n∟ Аккаунт: {login}\n∟ Покупатель: {order.buyer}")

    def error(self, msg):
        if SETTINGS.notification_error:
            self._send(f"❌ Ошибка: {msg}")

    def password_change_failed(self, order, acc, err: str):
        """Аренда уже была выдана — возврат на FunPay не делаем."""
        if not SETTINGS.notification_error:
            return
        tag = _display_game_tag(acc.tag) if acc else "?"
        self._send(
            f"⚠️ <b>Смена пароля не удалась</b>\n"
            f"∟ Возврат покупателю: <b>не выполнялся</b>\n"
            f"∟ Заказ: <code>#{order.id}</code>\n"
            f"∟ Аккаунт: <code>{acc.login if acc else '?'}</code>\n"
            f"∟ Игра: <code>{tag}</code>\n"
            f"∟ Покупатель: <code>{order.buyer}</code>\n"
            f"∟ Ошибка: <code>{_safe_err(err)[:200]}</code>\n\n"
            f"<i>Смените пароль вручную в Steam / через кнопку в боте.</i>"
        )

    def refund(self, order_id, reason):
        if SETTINGS.notification_refund:
            self._send(f"💰 Возврат #{order_id[:12]}...\n∟ Причина: {reason}")

    def rent_expired(self, order, acc, password_ok: bool, reason: str = "TIME"):
        if not SETTINGS.notification_rent_expired:
            return
        tag = _display_game_tag(acc.tag) if acc else "?"
        pwd = "✅ Пароль изменён" if password_ok else "❌ Смена пароля не удалась"
        self._send(
            f"⏰ Аренда истекла #{order.id[:16]}\n"
            f"∟ Аккаунт: <code>{acc.login if acc else '?'}</code>\n"
            f"∟ Игра: <code>{tag}</code>\n"
            f"∟ Покупатель: <code>{order.buyer}</code>\n"
            f"∟ Часов: <code>{order.hours}</code>\n"
            f"∟ {pwd}\n"
            f"∟ Причина: <code>{reason}</code>"
        )

    def lots_auto_disabled(self, tag: str, lot_ids: List[str]):
        self._send(
            f"🔴 Авто-выключение лотов\n"
            f"∟ Тег: <code>{tag}</code>\n"
            f"∟ Лоты: {', '.join(f'#{lid}' for lid in lot_ids)}"
        )

    def lots_auto_enabled(self, tag: str, lot_ids: List[str]):
        self._send(
            f"🟢 Авто-включение лотов\n"
            f"∟ Тег: <code>{tag}</code>\n"
            f"∟ Лоты: {', '.join(f'#{lid}' for lid in lot_ids)}"
        )

def _tmpl(template: str, **kw) -> str:
    r = template
    for k, v in kw.items():
        r = r.replace(f"${k}", str(v))
    return r

def _format_order_completed_message(order_id: str, login: str, password: str,
                                    rent_period: str, end_time: str) -> str:
    """Сообщение выдачи; ID аренды всегда в тексте (даже если шаблон в TG старый)."""
    oid = str(order_id or "").strip().upper()
    body = _tmpl(
        SETTINGS.messages.order_completed,
        rent_id=oid,
        login=login,
        password=password,
        rent_period=rent_period,
        end_time=end_time or "?",
    )
    plain = _fp_plain_text(body).upper()
    if oid and oid not in plain.replace("#", "").replace(" ", ""):
        body = body.rstrip() + f"\n∟ ID аренды: {oid} (для !продлить)"
    return body

def _fp_plain_text(text: str) -> str:
    """FunPay-чат не поддерживает HTML — убираем теги, чтобы не светились как текст."""
    if not text:
        return text
    s = str(text)
    s = re.sub(r"</?(?:b|i|u|s|code|pre)(?:\s[^>]*)?>", "", s, flags=re.I)
    s = re.sub(r"<a\s[^>]*>", "", s, flags=re.I)
    s = re.sub(r"</a>", "", s, flags=re.I)
    for ch in _INVISIBLE_CHARS:
        s = s.replace(ch, "")
    s = re.sub(r"[\u200b-\u200f\ufe00-\ufe0f\ufffc\u00ad\u2060-\u2064]+", "", s)
    return s.strip()

def _send_fp(c, chat_id, text):
    text = _fp_plain_text(text)
    delays = (0, 3, 8)
    last_err = None
    for d in delays:
        if d:
            time.sleep(d)
        try:
            c.send_message(chat_id, text)
            return
        except Exception as e:
            last_err = e
            es = str(e).lower()
            if not any(s in es for s in ("429", "flood", "too many", "rate")):
                logger.debug(f"[AutoSteamRent] send_message non-retriable: {e}")
                return
    logger.warning(f"[AutoSteamRent] send_message gave up after retries: {last_err}")

def _do_refund(c, order_id) -> bool:
    try:
        c.account.refund(order_id)
        return True
    except Exception as e:
        s = str(e).lower()
        return "уже" in s or "already" in s

_CYR_TO_LAT = {
    "а": "a", "б": "b", "в": "v", "г": "g", "д": "d", "е": "e", "ё": "e", "ж": "zh",
    "з": "z", "и": "i", "й": "y", "к": "k", "л": "l", "м": "m", "н": "n", "о": "o",
    "п": "p", "р": "r", "с": "s", "т": "t", "у": "u", "ф": "f", "х": "h", "ц": "c",
    "ч": "ch", "ш": "sh", "щ": "shch", "ъ": "", "ы": "y", "ь": "", "э": "e", "ю": "yu",
    "я": "ya",
}

def _fold_latin_cyrillic(s: str) -> str:
    return "".join(_CYR_TO_LAT.get(ch, ch) for ch in (s or "").lower())

def _normalize_match_text(text: str) -> str:
    """NFKC: жирные Unicode-символы FunPay → обычные буквы для сравнения с тегом."""
    if not text:
        return ""
    t = unicodedata.normalize("NFKC", str(text))
    t = re.sub(r"[\u200b-\u200f\ufeff]", "", t)
    return t.lower()

def _tag_words(tag: str) -> List[str]:
    return [w for w in re.split(r"[\s_\-]+", _ntag(tag)) if len(w) >= 3]

def _tag_compact(s: str) -> str:
    return re.sub(r"[^a-z0-9а-яё]", "", _normalize_match_text(s or ""))

_ORDER_META_BRACKETS = (
    "аренда", "продлен", "продлить", "час", "часа", "часов", "отзыв",
    "автовыдач", "steam", "стим", "аккаунт", "accounts", "россия", "уровень",
    "авто", "выдач",
)

def _game_blocks_from_order_text(text: str) -> List[str]:
    """Блоки 【 ... 】 с названием игры (без «Аренда», «1 час» и т.д.)."""
    norm = _normalize_match_text(text)
    blocks: List[str] = []
    for block in re.findall(r"【([^】]+)】", norm):
        b = block.strip()
        if not b:
            continue
        low = b.lower()
        if any(m in low for m in _ORDER_META_BRACKETS):
            continue
        blocks.append(b)
    return blocks

def _tag_matches_order_text(text: str, tag: str) -> bool:
    """Тег/название игры в тексте заказа (в т.ч. «𝐑.𝐄.𝐏.𝐎.» → repo)."""
    if not text or not tag:
        return False
    norm = _normalize_match_text(text)
    if not norm.strip():
        return False
    ct = _tag_compact(tag)
    if len(ct) >= 3:
        for block in _game_blocks_from_order_text(text):
            if _tag_compact(block) == ct:
                return True
            if _tags_equivalent(_tag_compact(block), ct):
                return True
    if _tag_in_order_text(norm, tag):
        return True
    words = _tag_words(tag)
    if len(words) >= 2:
        return all(
            re.search(rf"(?<![a-zа-яё0-9]){re.escape(w)}(?![a-zа-яё0-9])", norm)
            for w in words
        )
    t = _ntag(tag)
    if len(t) >= 3:
        return bool(re.search(rf"(?<![a-zа-яё0-9]){re.escape(t)}(?![a-zа-яё0-9])", norm))
    return False

def _order_is_extension_purchase(texts: List[str]) -> bool:
    """Оплата лота продления (не новая аренда): «ПРОДЛЕНИЕ АРЕНДЫ» и т.п."""
    norm = _normalize_match_text(" ".join(texts))
    if not norm.strip():
        return False
    if _order_is_rent_purchase(texts):
        return False
    if re.search(r"продлени[еяю]\s+аренд", norm):
        return True
    if "продление аренды" in norm or "продление rent" in norm:
        return True
    if "продление" in norm and re.search(r"【[^】]*продлен", norm):
        return True
    return False

def _order_is_rent_purchase(texts: List[str]) -> bool:
    """Новая аренда: блок «【 АРЕНДА 】» или поле «Аренда» в описании FunPay."""
    norm = _normalize_match_text(" ".join(texts))
    if not norm.strip():
        return False
    if re.search(r"продлени[еяю]\s+аренд", norm):
        return False
    if re.search(r"【[^】]*\bаренд[аы]?\b[^】]*】", norm):
        return True
    if re.search(r"(?:^|[,|])\s*аренда\s*(?:[,|]|$)", norm):
        if re.search(r"steam|аккаунт", norm):
            return True
    return False

def _order_texts_sufficient(texts: List[str]) -> bool:
    norm = _normalize_match_text(" ".join(texts))
    if len(norm.strip()) < 24 and "steam" not in norm:
        return False
    if _order_is_rent_purchase(texts) or _order_is_extension_purchase(texts):
        return True
    return "steam" in norm and len(norm.strip()) >= 40

def _order_is_multi_game_listing(texts: List[str]) -> bool:
    """В описании перечислены игры через запятую (типично лот продления: HFF, PEAK, REPO)."""
    norm = _normalize_match_text(" ".join(texts))
    for block in re.findall(r"【([^】]+)】", norm):
        parts = [p.strip() for p in re.split(r"[,;]", block) if p.strip()]
        if len(parts) >= 3:
            return True
    return False

def _configured_extend_lot_ids() -> List[str]:
    return [
        str(lid) for lid in SETTINGS.lots
        if (SETTINGS.get_lot(str(lid)) or LotConfig(tag="?", hours=1)).is_extend()
    ]

def _find_extend_lot_for_order(c, ctx: OrderLotContext) -> Optional[str]:
    """Лот kind=extend по offer_id, ID в заказе или названию лота продления."""
    ext_all = _configured_extend_lot_ids()
    if not ext_all:
        return None
    if ctx.primary and str(ctx.primary) in ext_all:
        return str(ctx.primary)
    ext_from_ids = [lid for lid in ctx.lot_ids if str(lid) in ext_all]
    if len(ext_from_ids) == 1:
        return ext_from_ids[0]
    if ext_from_ids:
        picked = _best_title_match_lot(c, ext_from_ids, ctx.texts)
        return picked or ext_from_ids[0]
    if _order_is_extension_purchase(ctx.texts):
        picked = _best_title_match_lot(c, ext_all, ctx.texts)
        if picked:
            return picked
        if len(ext_all) == 1:
            return ext_all[0]
    return None

def _rent_lots_matching_order_tags(texts: List[str]) -> List[str]:
    if _order_is_extension_purchase(texts) or _order_is_multi_game_listing(texts):
        return []
    combined = " ".join(texts)
    hits = []
    for lid in _configured_rent_lot_ids():
        lc = SETTINGS.get_lot(lid)
        if lc and (lc.tag or "").strip() and _tag_matches_order_text(combined, lc.tag):
            hits.append(str(lid))
    return hits

def _tags_equivalent(a: str, b: str) -> bool:
    a, b = _ntag(a), _ntag(b)
    if not a or not b:
        return False
    if a == b:
        return True
    return _fold_latin_cyrillic(a) == _fold_latin_cyrillic(b)

def _order_text_segments(text: str) -> List[str]:
    if not text:
        return []
    parts = re.split(r"[,;]", text.lower())
    return [p.strip() for p in parts if p.strip()]

def _tag_in_order_text(text: str, tag: str) -> bool:
    if not text or not tag:
        return False
    text = _normalize_match_text(text)
    t = _ntag(tag)
    if len(t) < 2:
        return False
    low = text
    if f"[{t}]" in low:
        return True
    for seg in _order_text_segments(text):
        if _tags_equivalent(seg, t):
            return True
    if len(t) < 4:
        return False
    if re.search(rf"(?<![a-zа-яё0-9]){re.escape(t)}(?![a-zа-яё0-9])", low):
        return True
    folded_t = _fold_latin_cyrillic(t)
    if folded_t and len(folded_t) >= 4 and re.search(
            rf"(?<![a-z0-9]){re.escape(folded_t)}(?![a-z0-9])", _fold_latin_cyrillic(low)):
        return True
    return False

# Категории FunPay, которые плагин Steam-аренды не должен обрабатывать
_ORDER_BLOCKED_CATEGORIES = (
    "tiktok", "instagram", "telegram", "discord", "youtube", "twitch",
    "vkontakte", "вконтакте", "spotify", "netflix", "rustme", "rust,",
    "clash of clans", "clash royale", "mobile legends", "roblox", "genshin",
    "minecraft", "fortnite", "valorant", "pubg", "dota", "cs2", "cs:go",
    "whatsapp", "facebook", "meta ", "ozon", "wildberries",
)

_ORDER_STEAM_MARKERS = (
    "steam", "стим", "аккаунты с играми", "accounts with games",
)

def _order_is_blocked_foreign_category(texts: List[str]) -> bool:
    combined = " ".join(texts).lower()
    if not combined.strip():
        return False
    for marker in _ORDER_BLOCKED_CATEGORIES:
        if marker in combined:
            return True
    first_seg = _order_text_segments(combined)[0] if _order_text_segments(combined) else ""
    if first_seg and first_seg not in ("steam", "стим"):
        for marker in _ORDER_BLOCKED_CATEGORIES:
            if first_seg.startswith(marker) or marker.startswith(first_seg[:6]):
                return True
    return False

def _order_has_steam_category(texts: List[str]) -> bool:
    combined = " ".join(texts).lower()
    return any(m in combined for m in _ORDER_STEAM_MARKERS)

@dataclass
class OrderLotContext:
    order: Any
    order_id: Optional[str]
    full: Any
    texts: List[str]
    lot_ids: List[str]
    paid_lot_ids: List[str]
    primary: Optional[str]


def _collect_order_paid_lot_ids(order, full) -> List[str]:
    """
    ID оплаченного лота: offer_id/lot_id (если есть) + ссылки offer?id= из HTML заказа.
    В FunPayAPI у Order нет поля offer_id — ID берётся со страницы заказа (html).
    """
    seen: List[str] = []
    for src in (order, full):
        if not src:
            continue
        for attr in ("offer_id", "lot_id"):
            v = getattr(src, attr, None)
            if v is not None and SETTINGS.has_lot(str(v)):
                s = str(v)
                if s not in seen:
                    seen.append(s)
    for lid in _collect_order_html_lot_ids(order, full):
        if lid not in seen:
            seen.append(lid)
    return seen


def _collect_order_html_lot_ids(order, full) -> List[str]:
    seen: List[str] = []
    for src in (order, full):
        if not src:
            continue
        for attr in ("html", "description", "short_description", "full_description"):
            v = getattr(src, attr, None)
            if not v:
                continue
            ex = _extract_lot_id_from_html(str(v))
            if ex and SETTINGS.has_lot(ex) and ex not in seen:
                seen.append(ex)
    return seen


def _get_order_lot_context(
    c, event, retries: int = 2, delay: float = 0.8,
) -> OrderLotContext:
    """get_order + offer_id API + тексты (HTML-ID — только для продления)."""
    order = event.order
    order_id = getattr(order, "id", None)
    full = _fetch_order_full(c, order_id, retries=retries, delay=delay) if order_id else None
    texts = _collect_order_texts(order, full)
    paid = _collect_order_paid_lot_ids(order, full)
    html_ids = _collect_order_html_lot_ids(order, full)
    lot_ids = list(paid)
    for lid in html_ids:
        if lid not in lot_ids:
            lot_ids.append(lid)
    primary = _primary_order_lot_id(order, full)
    if primary and SETTINGS.has_lot(primary) and primary not in paid:
        paid = list(paid) + [primary]
    return OrderLotContext(order, order_id, full, texts, lot_ids, paid, primary)


def _paid_rent_lot_ids(ctx: OrderLotContext) -> List[str]:
    """Лоты аренды из заказа FunPay (HTML / offer_id), только лоты из настроек TG."""
    out: List[str] = []
    for lid in ctx.paid_lot_ids:
        if not SETTINGS.has_lot(lid):
            continue
        lc = SETTINGS.get_lot(lid)
        if lc and not lc.is_extend():
            out.append(str(lid))
    return out


def _find_rent_lot_by_offer_id(ctx: OrderLotContext, order_id: str) -> Optional[str]:
    """
    Аренда: оплаченный лот FunPay (offer_id) → лот в TG → тег → склад аккаунтов.
    Без угадывания по названию игры в тексте заказа.
    """
    rent_paid = _paid_rent_lot_ids(ctx)
    if not rent_paid:
        return None
    if len(rent_paid) == 1:
        lid = rent_paid[0]
    elif ctx.primary and str(ctx.primary) in rent_paid:
        lid = str(ctx.primary)
    else:
        lid = rent_paid[0]
        logger.warning(
            f"[AutoSteamRent] order={order_id}: несколько offer_id аренды {rent_paid}, "
            f"взят #{lid}"
        )
    lc = SETTINGS.get_lot(lid)
    logger.info(
        f"[AutoSteamRent] order={order_id}: лот #{lid} (Аренда), "
        f"тег «{lc.tag if lc else '?'}» — ID лота FunPay (настройки TG)"
    )
    return lid


def _find_rent_lot_by_bound_title(
    c, ctx: OrderLotContext, order_id: str,
) -> Optional[str]:
    """
    Аренда: сопоставление с лотом из TG по полному заголовку лота на FunPay
    (get_lot_fields), без угадывания по названию игры в тексте.
    """
    if not _order_is_rent_purchase(ctx.texts):
        return None
    rent_ids = _configured_rent_lot_ids()
    if not rent_ids:
        return None
    picked = _best_title_match_lot(c, rent_ids, ctx.texts)
    if not picked:
        return None
    lc = SETTINGS.get_lot(picked)
    logger.info(
        f"[AutoSteamRent] order={order_id}: лот #{picked} (Аренда), "
        f"тег «{lc.tag if lc else '?'}» — заголовок лота FunPay (настройки TG)"
    )
    return picked


def _lot_id_in_order_data(ctx: OrderLotContext, lot_id: str) -> bool:
    """Лот подтверждён offer_id / lot_id / id в HTML."""
    lid = str(lot_id)
    if _order_has_direct_lot_id(ctx.order, lid):
        return True
    if ctx.full and _order_has_direct_lot_id(ctx.full, lid):
        return True
    for src in (ctx.order, ctx.full):
        if not src:
            continue
        for attr in ("html", "description", "short_description", "full_description"):
            v = getattr(src, attr, None)
            if not v:
                continue
            ex = _extract_lot_id_from_html(str(v))
            if ex and str(ex) == lid:
                return True
    return False


def _order_confirms_lot_id(c, event, lot_id: str, ctx: OrderLotContext = None) -> bool:
    if not lot_id or not SETTINGS.has_lot(lot_id):
        return False
    if ctx is None:
        ctx = _get_order_lot_context(c, event, retries=1, delay=0)
    return _lot_id_in_order_data(ctx, str(lot_id))


def _configured_rent_lot_ids() -> List[str]:
    return [
        str(lid) for lid in SETTINGS.lots
        if not (SETTINGS.get_lot(str(lid)) or LotConfig(tag="?", hours=1)).is_extend()
    ]

def _order_has_tag(description: str, tag: str) -> bool:
    return _tag_in_order_text(description, tag)

def _collect_order_texts(order, full_order=None) -> List[str]:
    texts: List[str] = []
    for obj in (order, full_order):
        if not obj:
            continue
        for attr in ("description", "short_description", "full_description", "title"):
            v = getattr(obj, attr, None)
            if v and str(v).strip():
                texts.append(str(v))
    return texts

def _lot_matches_order_texts(c, lot_id: str, texts: List[str]) -> bool:
    if not texts:
        return False
    combined = " ".join(texts)
    lc = SETTINGS.get_lot(lot_id)
    if lc and lc.is_extend():
        if _order_is_extension_purchase(combined):
            ext_all = _configured_extend_lot_ids()
            if str(lot_id) in ext_all:
                if _best_title_match_lot(c, [str(lot_id)], texts) == str(lot_id):
                    return True
                if len(ext_all) == 1:
                    return True
            return False
        for rid in _lot_rent_lot_ids(lc):
            rlc = SETTINGS.get_lot(rid)
            if rlc and (rlc.tag or "").strip() and _tag_matches_order_text(combined, rlc.tag):
                return True
    elif lc and not lc.is_extend() and _order_is_extension_purchase(combined):
        return False
    elif lc and (lc.tag or "").strip() and _tag_matches_order_text(combined, lc.tag):
        return True
    norm = _normalize_match_text(combined)
    if not norm.strip():
        return False
    try:
        lf = c.account.get_lot_fields(int(lot_id))
        for title in (lf.title_ru, lf.title_en, lf.description_ru):
            title = (title or "").strip()
            if not title:
                continue
            tl = _normalize_match_text(title)
            if tl and tl in norm:
                if lc and (lc.tag or "").strip():
                    if not _tag_matches_order_text(combined, lc.tag):
                        other = _rent_lots_matching_order_tags(texts)
                        if other and str(lot_id) not in other:
                            continue
                return True
            for seg in _order_text_segments(norm):
                if tl in seg or seg in tl or _tags_equivalent(seg, title):
                    return True
    except Exception as e:
        logger.debug(f"[AutoSteamRent] lot title match {lot_id}: {e}")
    return False

def _order_has_direct_lot_id(order, lot_id: str) -> bool:
    lid = str(lot_id)
    for attr in ("offer_id", "lot_id"):
        v = getattr(order, attr, None)
        if v is not None and str(v) == lid:
            return True
    return False

def _fetch_order_full(c, order_id: str, retries: int = 3, delay: float = 1.0):
    full = None
    for attempt in range(retries):
        try:
            full = c.account.get_order(order_id)
            if full:
                return full
        except Exception as e:
            logger.debug(f"[AutoSteamRent] get_order({order_id}) attempt {attempt + 1}: {e}")
        if attempt < retries - 1:
            time.sleep(delay)
    return None

def _order_matches_extend_lot(c, event, lot_id: str, ctx: OrderLotContext = None) -> bool:
    """Продление: offer_id лота продления или название лота FunPay."""
    if ctx is None:
        ctx = _get_order_lot_context(c, event)
    order_id = ctx.order_id
    lc = SETTINGS.get_lot(lot_id)
    if not lc or not lc.is_extend():
        return False
    if _lot_id_in_order_data(ctx, str(lot_id)):
        logger.info(f"[AutoSteamRent] order={order_id}: продление #{lot_id} по offer_id")
        return True
    if _order_is_extension_purchase(ctx.texts):
        ext_all = _configured_extend_lot_ids()
        if str(lot_id) in ext_all:
            if _best_title_match_lot(c, [str(lot_id)], ctx.texts) == str(lot_id):
                logger.info(
                    f"[AutoSteamRent] order={order_id}: продление #{lot_id} "
                    f"по описанию заказа (лот продления)"
                )
                return True
            if len(ext_all) == 1:
                return True
    if _best_title_match_lot(c, [str(lot_id)], ctx.texts) == str(lot_id):
        logger.info(
            f"[AutoSteamRent] order={order_id}: продление #{lot_id} по названию лота FunPay"
        )
        return True
    linked = [str(x) for x in _lot_rent_lot_ids(lc)]
    for lid in ctx.lot_ids:
        if str(lid) == str(lot_id):
            return True
        if linked and str(lid) in linked:
            if _best_title_match_lot(c, [str(lot_id)], ctx.texts) == str(lot_id):
                return True
    if ctx.primary and str(ctx.primary) == str(lot_id):
        return True
    return False

def _order_matches_plugin_lot(c, event, lot_id: str, ctx: OrderLotContext = None) -> bool:
    """Аренда: offer_id в API; продление — прежняя логика."""
    if ctx is None:
        ctx = _get_order_lot_context(c, event)
    order_id = ctx.order_id
    if not lot_id or not SETTINGS.has_lot(lot_id):
        return False
    lc = SETTINGS.get_lot(lot_id)
    if lc and lc.is_extend():
        return _order_matches_extend_lot(c, event, lot_id, ctx)
    if str(lot_id) in _paid_rent_lot_ids(ctx):
        return True
    if _lot_id_in_order_data(ctx, str(lot_id)):
        return True
    if _order_has_direct_lot_id(ctx.order, lot_id) or (
            ctx.full and _order_has_direct_lot_id(ctx.full, lot_id)
    ):
        return True
    if _best_title_match_lot(c, [str(lot_id)], ctx.texts) == str(lot_id):
        return True
    logger.info(
        f"[AutoSteamRent] order={order_id}: лот #{lot_id} не подтверждён "
        f"(нет ID лота в данных заказа — пропуск)"
    )
    return False

def _extract_lot_id_from_html(html: str) -> Optional[str]:
    if not html:
        return None
    for pat in (r'/lots/[^"\']*offer[^"\']*[?&]id=(\d+)',
                r'href=["\'][^"\']*[?&]id=(\d+)',
                r'data-offer=["\'](\d+)',
                r'data-id=["\'](\d+)'):
        m = re.search(pat, html)
        if m:
            return m.group(1)
    return None

def _lot_id_from_order_obj(order) -> Optional[str]:
    if not order:
        return None
    for attr in ("offer_id", "lot_id"):
        v = getattr(order, attr, None)
        if v is not None and SETTINGS.has_lot(str(v)):
            return str(v)
    for attr in ("html", "description", "short_description", "full_description"):
        v = getattr(order, attr, None)
        if not v:
            continue
        ex = _extract_lot_id_from_html(str(v))
        if ex and SETTINGS.has_lot(ex):
            return ex
    html = getattr(order, "html", None) or ""
    ex = _extract_lot_id_from_html(html)
    if ex and SETTINGS.has_lot(ex):
        return ex
    return None

def _best_title_match_lot(c, candidates: List[str], texts: List[str]) -> Optional[str]:
    combined = _normalize_match_text(" ".join(texts))
    if not combined.strip():
        return None
    tag_ok = {
        str(lid) for lid in candidates
        if (SETTINGS.get_lot(str(lid)) or LotConfig()).tag
        and _tag_matches_order_text(" ".join(texts), SETTINGS.get_lot(str(lid)).tag)
    }
    pool = list(candidates) if not tag_ok else [lid for lid in candidates if str(lid) in tag_ok]
    if not pool:
        return None
    best_lid, best_len = None, 0
    for lid in pool:
        try:
            lf = c.account.get_lot_fields(int(lid))
            for title in (lf.title_ru, lf.title_en, lf.description_ru):
                t = _normalize_match_text((title or "").strip())
                if t and t in combined and len(t) > best_len:
                    best_len = len(t)
                    best_lid = lid
        except Exception as e:
            logger.debug(f"[AutoSteamRent] title match lot {lid}: {e}")
    return best_lid


def _pick_rent_lot_among_candidates(
    c,
    candidates: List[str],
    texts: List[str],
    primary: Optional[str] = None,
) -> Optional[str]:
    """Выбор лота аренды: тег в тексте заказа → offer_id → название FunPay."""
    rent = [
        str(x) for x in candidates
        if SETTINGS.has_lot(x)
        and not (SETTINGS.get_lot(str(x)) or LotConfig(tag="?", hours=1)).is_extend()
    ]
    if not rent:
        return None
    if len(rent) == 1:
        return rent[0]
    combined = " ".join(texts)
    tag_hits = [
        lid for lid in rent
        if (SETTINGS.get_lot(lid) or LotConfig()).tag
        and _tag_matches_order_text(combined, SETTINGS.get_lot(lid).tag)
    ]
    if len(tag_hits) == 1:
        return tag_hits[0]
    if len(tag_hits) > 1:
        if primary and str(primary) in tag_hits:
            return str(primary)
        picked = _best_title_match_lot(c, tag_hits, texts)
        return picked or tag_hits[0]
    if primary and str(primary) in rent:
        return str(primary)
    title = _best_title_match_lot(c, rent, texts)
    if title:
        return title
    return None

def _resolve_lot_candidates(c, event, candidates: List[str], texts: List[str]) -> Optional[str]:
    """Если по тегу совпало несколько лотов — выбрать аренду или продление."""
    order = event.order
    order_id = getattr(order, "id", None)
    if len(candidates) == 1:
        return candidates[0]
    combined = " ".join(texts).lower()
    extend_lots = [
        lid for lid in candidates
        if _lot_is_extend_offer(c, lid, SETTINGS.get_lot(lid))
    ]
    rent_lots = [lid for lid in candidates if lid not in extend_lots]
    title_lid = _best_title_match_lot(c, candidates, texts)
    if title_lid:
        lc = SETTINGS.get_lot(title_lid)
        logger.info(
            f"[AutoSteamRent] order={order_id}: лот #{title_lid} "
            f"({_lot_kind_label(lc.kind) if lc else '?'}) по названию лота FunPay"
        )
        return title_lid
    buyer_id = getattr(order, "buyer_id", 0) or 0
    buyer_name = getattr(order, "buyer_username", None) or getattr(order, "buyer", None)
    if extend_lots:
        for lid in extend_lots:
            lc = SETTINGS.get_lot(lid)
            if lc and AccountRepo.find_active_by_buyer(buyer_id, lc.tag, buyer_name):
                logger.info(
                    f"[AutoSteamRent] order={order_id}: лот #{lid} (продление, "
                    f"активная аренда [{lc.tag}])"
                )
                return lid
    if rent_lots:
        full = None
        try:
            if order_id:
                full = _fetch_order_full(c, order_id, retries=1, delay=0)
        except Exception:
            pass
        primary = _primary_order_lot_id(order, full)
        lid = _pick_rent_lot_among_candidates(c, rent_lots, texts, primary) or rent_lots[0]
        logger.info(
            f"[AutoSteamRent] order={order_id}: лот #{lid} (аренда, совпадения: {candidates})"
        )
        return lid
    if extend_lots:
        lid = extend_lots[0]
        logger.info(f"[AutoSteamRent] order={order_id}: лот #{lid} (продление)")
        return lid
    return candidates[0]

def _find_lot_id_for_order_once(c, event, retries: int = 2) -> Optional[str]:
    """
    Аренда: только offer_id → лот TG → тег.
    Продление: прежняя логика (текст заказа / привязки лотов).
    """
    ctx = _get_order_lot_context(c, event, retries=retries, delay=1.0)
    order_id = ctx.order_id

    rent_lid = _find_rent_lot_by_offer_id(ctx, order_id)
    if rent_lid:
        return rent_lid

    rent_lid = _find_rent_lot_by_bound_title(c, ctx, order_id)
    if rent_lid:
        return rent_lid

    ext_only_paid = [
        lid for lid in ctx.paid_lot_ids
        if SETTINGS.has_lot(lid) and (SETTINGS.get_lot(lid) or LotConfig()).is_extend()
    ]
    if ext_only_paid and _order_texts_sufficient(ctx.texts) and _order_is_rent_purchase(ctx.texts):
        logger.info(
            f"[AutoSteamRent] order={order_id}: в API лот продления, в заказе «Аренда» — "
            f"ожидание offer_id лота аренды"
        )
        return None

    if not _order_texts_sufficient(ctx.texts):
        return None

    if ctx.primary and SETTINGS.has_lot(ctx.primary):
        lc = SETTINGS.get_lot(ctx.primary)
        if lc and lc.is_extend():
            logger.info(
                f"[AutoSteamRent] order={order_id}: лот #{ctx.primary} "
                f"({_lot_kind_label(lc.kind) if lc else '?'}) — offer_id"
            )
            return str(ctx.primary)

    if _order_is_extension_purchase(ctx.texts):
        ext_lid = _find_extend_lot_for_order(c, ctx)
        if ext_lid:
            logger.info(
                f"[AutoSteamRent] order={order_id}: лот #{ext_lid} "
                f"(Продление) — описание заказа (продление аренды)"
            )
            return ext_lid

    ext_from_ids = [
        lid for lid in ctx.paid_lot_ids
        if SETTINGS.has_lot(lid)
        and (SETTINGS.get_lot(lid) or LotConfig(tag="?", hours=1)).is_extend()
    ]
    if ext_from_ids and _order_is_extension_purchase(ctx.texts):
        lid = ext_from_ids[0] if len(ext_from_ids) == 1 else _resolve_lot_candidates(
            c, event, ext_from_ids, ctx.texts,
        )
        logger.info(
            f"[AutoSteamRent] order={order_id}: лот #{lid} (продление) по offer_id"
        )
        return lid

    if _order_is_rent_purchase(ctx.texts):
        logger.info(
            f"[AutoSteamRent] order={order_id}: аренда — ID лота в заказе ещё не получен "
            f"(ожидание страницы заказа FunPay)"
        )
        return None

    if _order_is_extension_purchase(ctx.texts):
        return None

    confirmed: List[str] = []
    for lid in ctx.lot_ids:
        if SETTINGS.has_lot(lid) and _lot_id_in_order_data(ctx, lid):
            confirmed.append(str(lid))
    ext_confirmed = [
        lid for lid in confirmed
        if (SETTINGS.get_lot(lid) or LotConfig(tag="?", hours=1)).is_extend()
    ]
    if ext_confirmed and _order_is_extension_purchase(ctx.texts):
        lid = ext_confirmed[0]
        logger.info(
            f"[AutoSteamRent] order={order_id}: лот #{lid} (продление) по подтверждённому ID"
        )
        return lid

    if _order_is_extension_purchase(ctx.texts):
        ext_lid = _find_extend_lot_for_order(c, ctx)
        if ext_lid:
            return ext_lid

    preview = " | ".join(ctx.texts)[:80]
    logger.info(
        f"[AutoSteamRent] order={order_id}: не заказ Steam-аренды плагина "
        f"(нет ID лота в заказе, тексты={preview!r}...)"
    )
    return None

def _find_lot_id_for_order(c, event):
    order_id = getattr(event.order, "id", None)
    for wait_s, retries in ((0, 2), (3, 4), (8, 5), (15, 6), (25, 8), (40, 8)):
        if wait_s:
            time.sleep(wait_s)
        lot_id = _find_lot_id_for_order_once(c, event, retries=retries)
        if lot_id:
            return lot_id
    logger.debug(
        f"[AutoSteamRent] order={order_id}: lot_id не определён после ожидания"
    )
    return None

_REVIEW_STARS_FULL = 5

def _fmt_rub(amount: float) -> str:
    try:
        v = float(amount)
    except (TypeError, ValueError):
        return "0 ₽"
    if abs(v - round(v)) < 0.01:
        return f"{int(round(v)):,}".replace(",", " ") + " ₽"
    return f"{v:,.2f}".replace(",", " ") + " ₽"

def _parse_order_price_rub(order, full_order=None) -> float:
    """Сумма заказа в рублях (FunPay: sum/price + currency)."""
    try:
        from FunPayAPI.common.enums import Currency
    except Exception:
        Currency = None

    def _from_obj(obj) -> float:
        if not obj:
            return 0.0
        cur = getattr(obj, "currency", None)
        val = getattr(obj, "sum", None)
        if val is None:
            val = getattr(obj, "price", None)
        if val is None:
            return 0.0
        try:
            amount = float(val)
        except (TypeError, ValueError):
            return 0.0
        if amount <= 0:
            return 0.0
        if Currency and cur is not None:
            if cur in (Currency.USD, Currency.EUR):
                return 0.0
            if cur == Currency.RUB:
                return amount
        return amount

    for obj in (full_order, order):
        rub = _from_obj(obj)
        if rub > 0:
            return rub
    return 0.0

def _parse_order_amount(order, full_order=None) -> Optional[int]:
    for obj in (order, full_order):
        if not obj:
            continue
        v = getattr(obj, "amount", None)
        if v is not None:
            try:
                n = int(v)
                if n > 0:
                    return n
            except (TypeError, ValueError):
                pass
    for obj in (order, full_order):
        if not obj:
            continue
        for attr in ("description", "short_description", "full_description"):
            text = getattr(obj, attr, None)
            if not text:
                continue
            try:
                from FunPayAPI.common.utils import RegularExpressions
                found = RegularExpressions().PRODUCTS_AMOUNT.findall(str(text))
                if found:
                    return int(found[0])
            except Exception:
                pass
            m = re.search(r"(\d+)\s*шт", str(text), re.I)
            if m:
                return int(m.group(1))
    return None

def _order_rent_hours(c, event, lot_cfg: LotConfig) -> float:
    """
    Продление: 1 шт. = +1 ч.
    Аренда: 1 лот = 1 пакет (lot_cfg.hours), 1 шт. = 1 пакет, N шт. = N × пакет.
    """
    order = event.order
    order_id = getattr(order, "id", None)
    full = None
    if order_id:
        try:
            full = c.account.get_order(order_id)
        except Exception as e:
            logger.debug(f"[AutoSteamRent] _order_rent_hours get_order({order_id}): {e}")
    amount = _parse_order_amount(order, full)
    qty = max(1, int(amount)) if amount and amount > 0 else 1

    if lot_cfg.is_extend():
        logger.info(f"[AutoSteamRent] order={order_id}: {qty} шт. → {qty} ч. (продление)")
        return float(qty)

    package_h = float(lot_cfg.rent_package_hours())
    total = package_h * qty
    pkg_lbl = _period_label(int(package_h))
    if qty > 1:
        logger.info(
            f"[AutoSteamRent] order={order_id}: пакет {pkg_lbl} × {qty} шт. = {total} ч."
        )
    else:
        logger.info(f"[AutoSteamRent] order={order_id}: пакет {pkg_lbl} = {total} ч.")
    return total

def _get_extend_lot_id(order: RentOrder) -> Optional[str]:
    if order.lot_id:
        ol = str(order.lot_id)
        for lid in SETTINGS.lots:
            lc = SETTINGS.get_lot(lid)
            if lc and lc.is_extend() and ol in _lot_rent_lot_ids(lc):
                return str(lid)
    tag = _ntag(order.acc_tag)
    for lid in SETTINGS.lots:
        lc = SETTINGS.get_lot(lid)
        if not lc or not lc.is_extend():
            continue
        if _ntag(lc.tag) == tag:
            return str(lid)
    acc = AccountRepo.get(order.acc_id)
    if acc:
        tag = _ntag(acc.tag)
        for lid in SETTINGS.lots:
            lc = SETTINGS.get_lot(lid)
            if lc and lc.is_extend() and _ntag(lc.tag) == tag:
                return str(lid)
    if order.lot_id and SETTINGS.has_lot(order.lot_id):
        lc = SETTINGS.get_lot(order.lot_id)
        if lc and not lc.is_extend():
            return order.lot_id
    return SETTINGS.find_lot_id_by_tag(tag, LOT_KIND_RENT)

def _apply_rent_extension(c, parent_order: RentOrder, extend_order_id: str,
                          chat_id, buyer: str, buyer_id: int, hours: float,
                          lot_id: str, notify_chat: bool = True) -> bool:
    """Продлевает активную аренду на hours (из шт. заказа продления)."""
    acc = AccountRepo.get(parent_order.acc_id)
    if not acc or not _is_order_current_rental(parent_order, acc):
        return False
    from datetime import timedelta
    base_end = acc.rental_end
    if base_end and (_parse(base_end) - _now()).total_seconds() > 0:
        acc.rental_end = _fmt(_parse(base_end) + timedelta(hours=hours))
    elif acc.rental_end:
        acc.rental_end = _fmt(_now() + timedelta(hours=hours))
    else:
        acc.rental_end = _fmt(_now() + timedelta(hours=hours))
        if acc.status == RentStatus.BUSY:
            acc.status = RentStatus.ACTIVE
    ne = acc.rental_end
    _save_accounts()
    ext_price = 0.0
    try:
        full_ext = c.account.get_order(extend_order_id)
        ext_price = _parse_order_price_rub(None, full_ext)
    except Exception as e:
        logger.debug(f"[AutoSteamRent] extend price_rub #{extend_order_id}: {e}")
    ORDERS[extend_order_id] = RentOrder(
        id=extend_order_id, chat_id=chat_id, buyer=buyer, buyer_id=buyer_id,
        acc_id=acc.id, acc_login=acc.login, acc_tag=_ntag(acc.tag),
        hours=float(hours), status=RentStatus.ACTIVE,
        is_extension=True, lot_id=lot_id, price_rub=ext_price,
        revenue_gross=ext_price if ext_price > 0 else 0.0)
    _save_orders()
    if notify_chat and chat_id:
        _send_fp(c, chat_id, _tmpl(SETTINGS.messages.extended, hours=str(hours), end_time=ne))
    logger.info(
        f"[AutoSteamRent] продление #{extend_order_id}: +{hours} ч. "
        f"к аренде {parent_order.id} ({acc.login}), до {ne}"
    )
    return True

def _parse_order_id_from_text(text: str) -> Optional[str]:
    if not text:
        return None
    t = _normalize_chat_text(text).strip()
    try:
        from FunPayAPI.common.utils import RegularExpressions
        oids = RegularExpressions().ORDER_ID.findall(t)
        if oids:
            return oids[0].replace("#", "").strip()
    except Exception:
        pass
    m = re.search(r"#?([A-Za-z0-9]{4,20})\b", t)
    return m.group(1).upper() if m else None

def _orders_get(order_id: str) -> Optional[RentOrder]:
    if not order_id:
        return None
    s = str(order_id).strip()
    if not s:
        return None
    return ORDERS.get(s) or ORDERS.get(s.upper())

def _parse_extend_target_login(text: str, order_id_hint: Optional[str] = None) -> Optional[str]:
    t = _normalize_chat_text(text).strip()
    if not t:
        return None
    if order_id_hint and t.upper() == order_id_hint.upper():
        return None
    if " " in t or len(t) < 2 or len(t) > 64:
        return None
    if re.fullmatch(r"[A-Za-z0-9]{4,20}", t) and t.upper() == t and any(c.isdigit() for c in t):
        return None
    return t

def _rent_order_is_extendable(o: RentOrder) -> bool:
    if not o or o.is_extension:
        return False
    if o.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
        return False
    acc = AccountRepo.get(o.acc_id)
    if not acc or acc.current_order != o.id:
        return False
    if acc.rental_end and (_parse(acc.rental_end) - _now()).total_seconds() <= 0:
        return False
    return True

def _register_pending_extend(extend_order_id: str, extend_lot_id: str, hours: float,
                               tag: str, buyer_id: int, buyer: str, chat_id,
                               rent_lot_ids: List[str]) -> PendingExtend:
    pe = PendingExtend(
        extend_order_id=str(extend_order_id),
        extend_lot_id=str(extend_lot_id),
        hours=float(hours),
        tag=_ntag(tag),
        buyer_id=int(buyer_id or 0),
        buyer=(buyer or "").strip(),
        chat_id=chat_id,
        created_at=time.time(),
        rent_lot_ids=list(rent_lot_ids or []),
    )
    with _pending_extend_lock:
        _pending_extends[pe.extend_order_id] = pe
    logger.info(
        f"[AutoSteamRent] ожидание продления #{pe.extend_order_id}: +{pe.hours} ч., "
        f"buyer={pe.buyer!r}, tag={pe.tag}"
    )
    return pe

def _pop_pending_extend(extend_order_id: str) -> Optional[PendingExtend]:
    with _pending_extend_lock:
        return _pending_extends.pop(str(extend_order_id), None)

def _find_pending_extend_for_buyer(chat_id, buyer_id: int,
                                 buyer_name: str = None) -> Optional[PendingExtend]:
    """
    Ищет оплаченное, но не применённое продление.
    Сначала buyer_id / ник (FunPay может отдавать разные chat_id: 241… и users-…-…).
    """
    now = time.time()
    name_key = _normalize_chat_text(buyer_name or "").lower()
    active: List[PendingExtend] = []
    with _pending_extend_lock:
        for pe in _pending_extends.values():
            if now - pe.created_at <= PENDING_EXTEND_TTL_SEC:
                active.append(pe)
    if not active:
        return None

    def _newest(cands: List[PendingExtend]) -> Optional[PendingExtend]:
        return max(cands, key=lambda x: x.created_at) if cands else None

    if buyer_id and buyer_id > 0:
        by_id = [pe for pe in active if pe.buyer_id == buyer_id]
        hit = _newest(by_id)
        if hit:
            return hit
    if name_key:
        by_name = [pe for pe in active if (pe.buyer or "").strip().lower() == name_key]
        hit = _newest(by_name)
        if hit:
            return hit
    if chat_id is not None:
        by_chat = [pe for pe in active if _chats_match(pe.chat_id, chat_id)]
        return _newest(by_chat)
    return _newest(active)

def _list_extendable_rents_for_pending(pe: PendingExtend) -> List[RentOrder]:
    out: List[RentOrder] = []
    for o in ORDERS.values():
        if o.is_extension or o.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
            continue
        if not AccountRepo._buyer_matches_order(o, pe.buyer_id, pe.buyer):
            continue
        if pe.rent_lot_ids and str(o.lot_id or "") not in [str(x) for x in pe.rent_lot_ids]:
            continue
        elif pe.tag:
            acc = AccountRepo.get(o.acc_id)
            if _ntag(o.acc_tag) != _ntag(pe.tag) and (
                not acc or _ntag(acc.tag) != _ntag(pe.tag)
            ):
                continue
        if not _rent_order_is_extendable(o):
            continue
        out.append(o)
    return out

def _format_extend_rent_choices(pe: PendingExtend) -> str:
    """Подсказка с ID аренд, если у покупателя несколько активных."""
    candidates = _list_extendable_rents_for_pending(pe)
    if len(candidates) < 2:
        return ""
    lines = [
        _chat_sep(),
        "🎮 <b>Несколько активных аренд</b> — выберите, какую продлить:",
    ]
    for i, o in enumerate(sorted(candidates, key=lambda x: x.created_at or 0), 1):
        acc = AccountRepo.get(o.acc_id)
        if acc:
            lines.append(_rent_slot_header(i, o, acc))
        else:
            lines.append(f"🎮 <b>Лот {i}</b> · 🆔 <code>#{o.id}</code>")
        lines.append(f"   📌 <code>!продлить {o.id}</code>")
        lines.append("")
    return "\n".join(lines).rstrip()

def _try_auto_apply_pending_extend(c, pe: PendingExtend) -> bool:
    """Если ровно одна подходящая активная аренда — сразу начислить часы; иначе !продлить."""
    candidates = _list_extendable_rents_for_pending(pe)
    if not candidates:
        return False
    if len(candidates) != 1:
        logger.info(
            f"[AutoSteamRent] продление #{pe.extend_order_id}: авто-не применено "
            f"({len(candidates)} активных аренд — нужен !продлить)"
        )
        return False
    parent = candidates[0]
    hours = float(pe.hours)
    if _complete_pending_extend(c, pe, parent, hours, notify_chat_id=pe.chat_id):
        logger.info(
            f"[AutoSteamRent] продление #{pe.extend_order_id} авто → "
            f"аренда #{parent.id} +{hours} ч."
        )
        return True
    return False

def _find_rent_order_for_extend_target(target: str, pending: PendingExtend
                                       ) -> Tuple[Optional[RentOrder], Optional[str]]:
    """Ищет аренду по ID заказа, затем по логину. Возвращает (order, код_ошибки)."""
    raw = _normalize_chat_text(target or "").strip()
    if not raw:
        return None, "empty"

    ext_tag = "" if pending.rent_lot_ids else pending.tag
    oid = _parse_order_id_from_text(raw)
    if oid:
        o = _orders_get(oid)
        if o and not o.is_extension:
            parent = o
        else:
            parent = None
            if not o:
                login_guess = _parse_extend_target_login(raw, oid)
                if login_guess:
                    parent = AccountRepo.find_active_rent_by_login(
                        login_guess, pending.buyer_id, pending.buyer,
                        ext_tag, pending.rent_lot_ids)
    else:
        login_guess = _parse_extend_target_login(raw)
        parent = AccountRepo.find_active_rent_by_login(
            login_guess, pending.buyer_id, pending.buyer,
            ext_tag, pending.rent_lot_ids) if login_guess else None

    if not parent:
        return None, "not_found"
    if not AccountRepo._buyer_matches_order(parent, pending.buyer_id, pending.buyer):
        return parent, "not_yours"
    if not _rent_order_is_extendable(parent):
        return parent, "expired"
    if pending.rent_lot_ids:
        if str(parent.lot_id or "") not in [str(x) for x in pending.rent_lot_ids]:
            return parent, "wrong_lot"
    elif pending.tag:
        if _ntag(parent.acc_tag) != _ntag(pending.tag):
            acc = AccountRepo.get(parent.acc_id)
            if not acc or _ntag(acc.tag) != _ntag(pending.tag):
                return parent, "wrong_lot"
    return parent, None

def _pending_extend_hours_remaining(pe: PendingExtend) -> float:
    """Оставшиеся оплаченные часы (отсчёт с момента оплаты лота продления)."""
    elapsed_h = (time.time() - pe.created_at) / 3600.0
    return max(0.0, float(pe.hours) - elapsed_h)

def _pending_extend_all_rents_finished(pe: PendingExtend) -> bool:
    """Были аренды покупателя по этому продлению и все уже завершены."""
    had = False
    for o in ORDERS.values():
        if o.is_extension:
            continue
        if not AccountRepo._buyer_matches_order(o, pe.buyer_id, pe.buyer):
            continue
        acc = AccountRepo.get(o.acc_id)
        if not acc or _ntag(acc.tag) != pe.tag:
            continue
        if pe.rent_lot_ids and str(o.lot_id or "") not in [str(x) for x in pe.rent_lot_ids]:
            continue
        had = True
        if _rent_order_is_extendable(o):
            return False
    return had

def _refund_pending_extend(c, pe: PendingExtend, reason: str) -> None:
    logger.info(
        f"[AutoSteamRent] продление #{pe.extend_order_id}: возврат ({reason})"
    )
    if pe.chat_id:
        _send_fp(c, pe.chat_id, _tmpl(
            SETTINGS.messages.extend_pending_expired, extend_id=pe.extend_order_id))
    if SETTINGS.autoback_on_error and _do_refund(c, pe.extend_order_id):
        if pe.chat_id:
            _send_fp(c, pe.chat_id, SETTINGS.messages.refunded)
        if tg_logs:
            tg_logs.refund(
                pe.extend_order_id,
                "Продление не применено: аренды завершились"
                if reason == "rents_ended" else
                "Продление не применено: время истекло",
            )

def _complete_pending_extend(c, pending: PendingExtend,
                             parent: RentOrder, hours: float,
                             notify_chat_id=None) -> bool:
    if hours <= 0:
        return False
    if not _apply_rent_extension(
            c, parent, pending.extend_order_id, pending.chat_id,
            pending.buyer, pending.buyer_id, hours, pending.extend_lot_id,
            notify_chat=False):
        return False
    _pop_pending_extend(pending.extend_order_id)
    acc = AccountRepo.get(parent.acc_id)
    end_t = acc.rental_end if acc else "?"
    chat_out = notify_chat_id if notify_chat_id is not None else pending.chat_id
    if chat_out:
        _send_fp(c, chat_out, _tmpl(
            SETTINGS.messages.extend_applied,
            hours=str(round(hours, 2)).rstrip("0").rstrip("."),
            rent_id=parent.id,
            login=parent.acc_login or (acc.login if acc else "?"),
            end_time=end_t or "?",
        ))
    return True

def _try_apply_extend_target(c, msg, target: str,
                             pending: Optional[PendingExtend] = None) -> bool:
    """Применить продление по ID заказа или логину (из чата)."""
    author_id = getattr(msg, "author_id", None) or 0
    author_name = getattr(msg, "author", None) or getattr(msg, "author_username", None)
    pe = pending or _find_pending_extend_for_buyer(msg.chat_id, author_id, author_name)
    if not pe:
        _send_fp(c, msg.chat_id, SETTINGS.messages.extend_no_pending)
        return True
    parent, err = _find_rent_order_for_extend_target(target, pe)
    if err == "not_found":
        _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.extend_target_not_found, target=target[:40]))
        return True
    if err == "not_yours":
        _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.extend_target_not_yours, rent_id=parent.id))
        return True
    if err == "expired":
        _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.extend_target_expired, rent_id=parent.id))
        return True
    if err == "wrong_lot":
        _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.extend_target_wrong_game, rent_id=parent.id))
        return True
    if not parent:
        _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.extend_target_not_found, target=target[:40]))
        return True
    rem_h = _pending_extend_hours_remaining(pe)
    if rem_h <= 0:
        _pop_pending_extend(pe.extend_order_id)
        _send_fp(c, msg.chat_id, _tmpl(
            SETTINGS.messages.extend_hours_depleted, extend_id=pe.extend_order_id))
        return True
    if _complete_pending_extend(c, pe, parent, rem_h, notify_chat_id=msg.chat_id):
        logger.info(
            f"[AutoSteamRent] продление #{pe.extend_order_id} → аренда #{parent.id} "
            f"+{rem_h:.2f} ч. ({target!r})"
        )
    elif pe.chat_id:
        _send_fp(c, pe.chat_id, SETTINGS.messages.error_msg)
    return True

def _expire_pending_extends(c):
    now = time.time()
    to_close = []
    with _pending_extend_lock:
        for eid, pe in list(_pending_extends.items()):
            reason = None
            if now - pe.created_at > PENDING_EXTEND_TTL_SEC:
                reason = "ttl"
            elif _pending_extend_all_rents_finished(pe):
                reason = "rents_ended"
            elif _pending_extend_hours_remaining(pe) <= 0:
                reason = "hours_depleted"
            if reason:
                to_close.append((pe, reason))
                del _pending_extends[eid]
    for pe, reason in to_close:
        _refund_pending_extend(c, pe, reason)

def _process_extend_lot_order(c, event, lot_id: str, lot_cfg: LotConfig, hours: float,
                              order_id: str, buyer: str, buyer_id: int, chat_id) -> None:
    """Лот продления: после оплаты ждём команду !продлить ID или !продлить логин."""
    order = event.order
    if order_id:
        try:
            full = c.account.get_order(order_id)
            if full:
                buyer_id = getattr(full, "buyer_id", None) or buyer_id
                buyer = (getattr(full, "buyer_username", None)
                         or getattr(full, "buyer", None) or buyer)
        except Exception as e:
            logger.debug(f"[AutoSteamRent] extend get_order({order_id}): {e}")
    rent_lot_ids = _rent_lot_ids_for_extend(lot_id, lot_cfg)
    tag = ""
    if not rent_lot_ids:
        logger.warning(
            f"[AutoSteamRent] order={order_id}: лот продления #{lot_id} без привязанных лотов аренды"
        )
        if chat_id:
            _send_fp(c, chat_id, SETTINGS.messages.extend_no_lot)
        if SETTINGS.autoback_on_error and _do_refund(c, order_id):
            if chat_id:
                _send_fp(c, chat_id, SETTINGS.messages.refunded)
        return

    pe = _register_pending_extend(order_id, lot_id, hours, tag, buyer_id, buyer, chat_id, rent_lot_ids)
    if _try_auto_apply_pending_extend(c, pe):
        return
    logger.info(
        f"[AutoSteamRent] order={order_id}: ПРОДЛЕНИЕ +{hours} ч., ожидание ID/логина, "
        f"лот #{lot_id}, лоты аренды={rent_lot_ids or '—'}"
    )
    if chat_id:
        msg = _tmpl(
            SETTINGS.messages.extend_ask_target,
            hours=str(hours),
            extend_id=order_id,
        )
        choices = _format_extend_rent_choices(pe)
        if choices:
            msg = f"{msg}\n\n{choices}"
        _send_fp(c, chat_id, msg)

def _build_stock_message(tag: str = None) -> str:
    free_counts = AccountRepo.count_free(tag)
    if not free_counts:
        return SETTINGS.messages.stock_empty
    lines = []
    for t in sorted(free_counts.keys()):
        periods = AccountRepo.get_free_periods(t)
        lines.append(f"∟ {t}: {free_counts[t]} шт. ({_format_periods(periods) if periods else '—'})")
    return _tmpl(SETTINGS.messages.stock_info, stock_list="\n".join(lines))

def _build_games_message() -> str:
    tags = AccountRepo.all_tags()
    if not tags:
        return SETTINGS.messages.games_empty
    lines = [f"- {_display_game_tag(t)}" for t in tags]
    return _tmpl(SETTINGS.messages.games_list, games_list="\n".join(lines))

def _build_accounts_message(game: str) -> str:
    if not game or not str(game).strip():
        return SETTINGS.messages.accounts_usage
    tag_n = _ntag(game)
    if not AccountRepo.has_tag(tag_n):
        return _tmpl(SETTINGS.messages.game_not_found, game=_display_game_tag(game))
    st = AccountRepo.count_tag_stats(tag_n)
    return _tmpl(
        SETTINGS.messages.accounts_info,
        game=_display_game_tag(tag_n),
        free=st["free"],
        busy=st["busy"],
        total=st["total"],
    )

def _recover_account(c, acc, order, reason):
    acc_tag = _ntag(acc.tag)
    was_last_free = SETTINGS.auto_enable_lots and cardinal_ref and \
        AccountRepo.count_free(acc_tag).get(acc_tag, 0) == 0
    password_ok = False
    try:
        np = change_password_sync(acc.mafile, acc.password, acc.id)
        AccountRepo.release(acc.id, np)
        password_ok = True
        if was_last_free:
            def _auto_enable_recover(tag=acc_tag):
                toggled = _toggle_fp_lots_for_tag(cardinal_ref, tag, True)
                if toggled and tg_logs:
                    tg_logs.lots_auto_enabled(tag, toggled)
            threading.Thread(target=_auto_enable_recover, daemon=True).start()
        if order:
            if str(reason).startswith("REFUND"):
                order.update(status=RentStatus.REFUND)
                _order_mark_revenue_refund(order, c)
            else:
                order.update(status=RentStatus.FINISHED)
                _order_mark_revenue_gross(order)
            _code_limit_reset(order.id)
            if reason == "TIME" and order.chat_id:
                _send_fp(c, order.chat_id, _tmpl(SETTINGS.messages.rent_over, id=order.id))
            if tg_logs:
                tg_logs.rent_expired(order, acc, password_ok=True, reason=reason)
    except SteamEmailVerificationRequired as e:
        logger.error(f"[AutoSteamRent] Email-verification: {acc.login} — {e}")
        AccountRepo.release(acc.id, error=True)
        if order:
            _code_limit_reset(order.id)
            if not str(reason).startswith("REFUND"):
                order.update(status=RentStatus.FINISHED)
                _order_mark_revenue_gross(order)
            if reason == "TIME" and order.chat_id:
                _send_fp(c, order.chat_id, "⛔ Аренда завершена")
            if tg_logs:
                tg_logs.rent_expired(order, acc, password_ok=False, reason=reason)
                tg_logs.password_change_failed(order, acc, str(e))
        return
    except Exception as e:
        logger.error(f"[AutoSteamRent] Смена пароля не удалась: {acc.login} — {e}")
        AccountRepo.release(acc.id, error=True)
        if order:
            _code_limit_reset(order.id)
            if not str(reason).startswith("REFUND"):
                order.update(status=RentStatus.FINISHED)
                _order_mark_revenue_gross(order)
            if reason == "TIME" and order.chat_id:
                _send_fp(c, order.chat_id, "⛔ Аренда завершена")
            if tg_logs:
                tg_logs.rent_expired(order, acc, password_ok=False, reason=reason)
                tg_logs.password_change_failed(order, acc, str(e))

def _finished_orders_since(from_ts: float = 0) -> List[RentOrder]:
    threshold = _fmt(MOSCOW_TZ.localize(datetime.fromtimestamp(from_ts))) if from_ts else ""
    out = []
    for o in ORDERS.values():
        if o.status != RentStatus.FINISHED:
            continue
        if from_ts and o.created_at < threshold:
            continue
        out.append(o)
    return out

def _order_mark_revenue_gross(order: RentOrder):
    rub = float(getattr(order, "price_rub", 0) or 0)
    if rub > 0 and not float(getattr(order, "revenue_gross", 0) or 0):
        order.update(revenue_gross=rub)

def _order_mark_revenue_refund(order: RentOrder, c=None):
    rub = float(getattr(order, "price_rub", 0) or 0)
    if rub <= 0 and c and order.id:
        try:
            full = c.account.get_order(order.id)
            rub = _parse_order_price_rub(None, full)
            if rub > 0:
                order.update(price_rub=rub)
        except Exception:
            pass
    if rub > 0:
        order.update(revenue_refunded=rub)

def _revenue_aggregate(from_ts: float = 0) -> Dict[str, Any]:
    """
    Доход в ₽: revenue_gross +, revenue_refunded − (в т.ч. возврат после завершения аренды).
    """
    threshold = _fmt(MOSCOW_TZ.localize(datetime.fromtimestamp(from_ts))) if from_ts else ""
    gross = refunds = 0.0
    cnt_ok = cnt_ref = 0
    total_h = 0.0
    by_tag: Dict[str, Dict[str, float]] = defaultdict(
        lambda: {"gross": 0.0, "refunds": 0.0, "hrs": 0.0, "cnt_ok": 0.0, "cnt_ref": 0.0}
    )
    by_buyer: Dict[str, Dict[str, float]] = defaultdict(
        lambda: {"gross": 0.0, "refunds": 0.0, "hrs": 0.0, "cnt_ok": 0.0, "cnt_ref": 0.0}
    )
    for o in ORDERS.values():
        if from_ts and o.created_at < threshold:
            continue
        g = float(getattr(o, "revenue_gross", 0) or 0)
        r = float(getattr(o, "revenue_refunded", 0) or 0)
        tag = _display_game_tag(o.acc_tag or "?")
        buyer = (o.buyer or "?").strip() or "?"
        if g > 0:
            gross += g
            if o.status == RentStatus.FINISHED:
                cnt_ok += 1
                total_h += float(o.hours)
        if r > 0:
            refunds += r
            cnt_ref += 1
        if g > 0:
            by_tag[tag]["gross"] += g
            by_buyer[buyer]["gross"] += g
            if o.status == RentStatus.FINISHED:
                by_tag[tag]["hrs"] += float(o.hours)
                by_tag[tag]["cnt_ok"] += 1
                by_buyer[buyer]["hrs"] += float(o.hours)
                by_buyer[buyer]["cnt_ok"] += 1
        if r > 0:
            by_tag[tag]["refunds"] += r
            by_tag[tag]["cnt_ref"] += 1
            by_buyer[buyer]["refunds"] += r
            by_buyer[buyer]["cnt_ref"] += 1
    net = gross - refunds
    for d in (by_tag, by_buyer):
        for v in d.values():
            v["net"] = v["gross"] - v["refunds"]
    return {
        "gross": gross,
        "refunds": refunds,
        "net": net,
        "cnt_ok": cnt_ok,
        "cnt_ref": cnt_ref,
        "hours": total_h,
        "by_tag": dict(by_tag),
        "by_buyer": dict(by_buyer),
    }

def _snapshot_now_text() -> str:
    s = AccountRepo.get_stats()
    active_rent = sum(1 for o in ORDERS.values() if o.status in (RentStatus.ACTIVE, RentStatus.BUSY))
    lines = [
        "📍 <b>Сводка сейчас</b>\n",
        f"Аккаунты: <code>{s['total']}</code> | "
        f"🟢{s[RentStatus.FREE]} 👤{s[RentStatus.ACTIVE]} "
        f"⏳{s[RentStatus.BUSY]} ❌{s[RentStatus.ERROR]}",
        f"Активных аренд (заказы): <code>{active_rent}</code>\n",
    ]
    tags = AccountRepo.all_tags()
    if tags:
        lines.append("<b>По играм (тегам):</b>")
        for tag in tags:
            st = AccountRepo.count_tag_stats(tag)
            lines.append(
                f"∟ {_display_game_tag(tag)}: 🟢{st['free']} 🔴{st['busy']} 🟣{st['total']}"
            )
    else:
        lines.append("Игры: нет аккаунтов")
    now = _now()
    expiring = []
    for acc in ACCOUNTS:
        if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY) or not acc.rental_end:
            continue
        rem = (_parse(acc.rental_end) - now).total_seconds()
        if 0 < rem <= 3600:
            o = ORDERS.get(acc.current_order or "")
            buyer = o.buyer if o else (acc.owner or "—")
            expiring.append((rem, acc.login, buyer, acc.rental_end))
    expiring.sort(key=lambda x: x[0])
    lines.append("\n<b>Истекают в течение часа:</b>")
    if expiring:
        for rem, login, buyer, end in expiring[:12]:
            lines.append(
                f"∟ <code>{login}</code> | {buyer} | "
                f"{_remaining_str(end)} (до {end[11:16]})"
            )
        if len(expiring) > 12:
            lines.append(f"∟ … и ещё {len(expiring) - 12}")
    else:
        lines.append("∟ Нет")
    rev_today = _revenue_aggregate(time.time() - 86400)
    lines.append(
        f"\n<b>Доход сегодня (чистый):</b> <code>{_fmt_rub(rev_today['net'])}</code> "
        f"(−{_fmt_rub(rev_today['refunds'])})"
    )
    return "\n".join(lines)

def _stats_by_tags_text(period_days: int = 0) -> str:
    from_ts = time.time() - period_days * 86400 if period_days else 0
    rev = _revenue_aggregate(from_ts)
    period = f"за {period_days} дн." if period_days else "всего"
    lines = [f"🏷 <b>Доход по тегам</b> ({period})\n"]
    lines.append(
        f"∟ Начислено: <code>{_fmt_rub(rev['gross'])}</code> | "
        f"Возвраты: <code>{_fmt_rub(rev['refunds'])}</code>\n"
        f"∟ <b>Чистый доход:</b> <code>{_fmt_rub(rev['net'])}</code> "
        f"(<code>{int(rev['cnt_ok'])}</code> аренд, <code>{int(rev['cnt_ref'])}</code> возвратов)\n"
    )
    by_tag = rev["by_tag"]
    if not by_tag:
        lines.append("\nНет данных за период.")
        return "\n".join(lines)
    total_h = sum(v["hrs"] for v in by_tag.values())
    for tag, v in sorted(by_tag.items(), key=lambda x: -x[1].get("net", 0)):
        share = (v["hrs"] / total_h * 100) if total_h else 0
        ref_s = f" | −{_fmt_rub(v['refunds'])}" if v["refunds"] else ""
        lines.append(
            f"∟ <code>{tag}</code>: <b>{_fmt_rub(v['net'])}</b> "
            f"(+{_fmt_rub(v['gross'])}{ref_s})\n"
            f"   <code>{int(v['cnt_ok'])}</code> аренд | <code>{v['hrs']:.0f}</code> ч ({share:.0f}%)"
        )
    lines.append(
        f"\nИтого: <code>{_fmt_rub(rev['net'])}</code> | <code>{total_h:.0f}</code> ч"
    )
    return "\n".join(lines)

def _stats_top_renters_text(period_days: int = 0, limit: int = 15) -> str:
    from_ts = time.time() - period_days * 86400 if period_days else 0
    rev = _revenue_aggregate(from_ts)
    period = f"за {period_days} дн." if period_days else "всего"
    lines = [f"👥 <b>Топ арендаторов</b> ({period})\n"]
    by_buyer = rev["by_buyer"]
    if not by_buyer:
        lines.append("Нет данных за период.")
        return "\n".join(lines)
    top = sorted(by_buyer.items(), key=lambda x: (-x[1].get("net", 0), -x[1]["hrs"]))[:limit]
    for i, (name, v) in enumerate(top, 1):
        ref_s = f", −{_fmt_rub(v['refunds'])}" if v["refunds"] else ""
        lines.append(
            f"{i}. <code>{name}</code> — <b>{_fmt_rub(v['net'])}</b> "
            f"(+{_fmt_rub(v['gross'])}{ref_s})\n"
            f"   <code>{int(v['cnt_ok'])}</code> аренд | <code>{v['hrs']:.0f}</code> ч"
        )
    return "\n".join(lines)

def _stats_text() -> str:
    now = time.time()
    exts_all = sum(1 for o in ORDERS.values() if o.is_extension)
    s = AccountRepo.get_stats()

    def agg_period(ts):
        r = _revenue_aggregate(ts)
        return r["cnt_ok"], r["hours"], r["gross"], r["refunds"], r["net"]

    c_d, h_d, g_d, rf_d, n_d = agg_period(now - 86400)
    c_w, h_w, g_w, rf_w, n_w = agg_period(now - 604800)
    c_m, h_m, g_m, rf_m, n_m = agg_period(now - 2592000)
    all_r = _revenue_aggregate(0)
    return (
        "📊 <b>Статистика</b>\n\n"
        f"Аккаунтов: {s['total']} | 🟢{s[RentStatus.FREE]} 👤{s[RentStatus.ACTIVE]} "
        f"⏳{s[RentStatus.BUSY]} ❌{s[RentStatus.ERROR]}\n\n"
        f"<b>Доход (₽, чистый):</b>\n"
        f"∟ Сегодня: <code>{_fmt_rub(n_d)}</code> "
        f"(<code>{c_d}</code> аренд, −{_fmt_rub(rf_d)})\n"
        f"∟ Неделя: <code>{_fmt_rub(n_w)}</code> "
        f"(<code>{c_w}</code> аренд, −{_fmt_rub(rf_w)})\n"
        f"∟ Месяц: <code>{_fmt_rub(n_m)}</code> "
        f"(<code>{c_m}</code> аренд, −{_fmt_rub(rf_m)})\n"
        f"∟ Всего: <code>{_fmt_rub(all_r['net'])}</code> "
        f"(+{_fmt_rub(all_r['gross'])}, <code>{int(all_r['cnt_ok'])}</code> аренд, "
        f"<code>{int(all_r['cnt_ref'])}</code> возвратов)\n\n"
        f"∟ Часы: сегодня <code>{h_d:.0f}</code> | неделя <code>{h_w:.0f}</code> | "
        f"месяц <code>{h_m:.0f}</code> | всего <code>{all_r['hours']:.0f}</code>\n\n"
        f"Продлений: {exts_all}"
    )

def _order_detail_text(order_id: str):
    o = ORDERS.get(order_id)
    if not o:
        return "❌ Заказ не найден", None
    status_map = {
        RentStatus.FINISHED: "✅ Завершён", RentStatus.REFUND: "💰 Возврат",
        RentStatus.ACTIVE: "👤 Активна", RentStatus.BUSY: "⏳ Ожидание",
        RentStatus.ERROR: "❌ Ошибка"
    }
    st = status_map.get(o.status, o.status)
    acc = AccountRepo.get(o.acc_id)
    acc_name = acc.login if acc else (o.acc_login or f"#{o.acc_id}")
    order_url = FUNPAY_ORDER_URL.format(o.id)
    txt = f"📋 <b>Заказ <a href='{order_url}'>#{o.id}</a></b>\n\n"
    txt += f"∟ Статус: <b>{st}</b>\n"
    txt += f"∟ Покупатель: <code>{o.buyer}</code>\n"
    txt += f"∟ Аккаунт: <code>{acc_name}</code>\n"
    if o.lot_id:
        txt += f"∟ Лот: <code>{o.lot_id}</code>\n"
    txt += f"∟ Тег: <code>{o.acc_tag or '—'}</code>\n"
    pkg_h = _order_package_hours(o)
    if pkg_h and int(o.hours) != pkg_h:
        txt += (
            f"∟ Пакет лота: <code>{_period_label(pkg_h)}</code> · "
            f"итого аренда: <code>{_period_label(int(o.hours))}</code>\n"
        )
    else:
        txt += f"∟ Период: <code>{_period_label(int(o.hours))}</code>\n"
    if o.review_claimed and float(o.review_bonus_hours or 0) > 0:
        txt += f"∟ Бонус за отзыв: <code>+{o.review_bonus_hours}ч</code>\n"
    txt += f"∟ Создан: <code>{o.created_at[:19]}</code>\n"
    if o.is_extension:
        txt += "∟ Тип: 🔄 Продление\n"
    if float(o.price_rub or 0) > 0:
        txt += f"∟ Сумма заказа: <code>{_fmt_rub(o.price_rub)}</code>\n"
    if float(o.revenue_gross or 0) > 0:
        txt += f"∟ В доходе (начислено): <code>{_fmt_rub(o.revenue_gross)}</code>\n"
    if float(o.revenue_refunded or 0) > 0:
        txt += f"∟ Возврат в статистике: <code>{_fmt_rub(o.revenue_refunded)}</code>\n"
    if acc and acc.rental_end and o.status == RentStatus.ACTIVE:
        txt += f"∟ Осталось: <code>{_remaining_str(acc.rental_end)}</code>\n"
    if o.chat_id:
        chat_url = FUNPAY_CHAT_URL.format(o.chat_id)
        txt += f"∟ Чат: <a href='{chat_url}'>Перейти</a>\n"
    return txt, o

def _deferred_rent_order_retry(c, event, order_id: str):
    """Повторная обработка, если FunPay отдал HTML заказа с задержкой."""
    for wait_s in (12, 18, 25):
        time.sleep(wait_s)
        with _processed_lock:
            if order_id in _processed_orders or order_id in ORDERS:
                return
        try:
            lot_id = _find_lot_id_for_order_once(c, event, retries=5, delay=1.2)
        except Exception as e:
            logger.debug(f"[AutoSteamRent] deferred order={order_id}: {e}")
            continue
        if not lot_id:
            continue
        logger.info(
            f"[AutoSteamRent] order={order_id}: повторная обработка (лот #{lot_id})"
        )
        try:
            _process_new_order_impl(c, event)
        except Exception as e:
            logger.error(
                f"[AutoSteamRent] deferred process order={order_id}: {_safe_err(e)}",
                exc_info=True,
            )
        return

def process_new_order(c, event):
    try:
        _process_new_order_impl(c, event)
    except Exception as e:
        logger.error(f"[AutoSteamRent] process_new_order: {_safe_err(e)}", exc_info=True)

def _process_new_order_impl(c, event):
    if not SETTINGS or not SETTINGS.enabled:
        return
    order = event.order
    if not order:
        return
    order_id = getattr(order, 'id', None)
    if not order_id:
        return
    lot_id = _find_lot_id_for_order(c, event)
    if not lot_id:
        ctx0 = _get_order_lot_context(c, event, retries=1, delay=0)
        if _order_is_rent_purchase(ctx0.texts):
            threading.Thread(
                target=_deferred_rent_order_retry,
                args=(c, event, order_id),
                daemon=True,
            ).start()
        return
    ctx = _get_order_lot_context(c, event)
    if _order_is_blocked_foreign_category(ctx.texts):
        logger.info(
            f"[AutoSteamRent] order={order_id}: чужая категория (не Steam-аренда), "
            f"плагин не обрабатывает"
        )
        return
    if not _order_matches_plugin_lot(c, event, lot_id, ctx):
        time.sleep(2)
        ctx = _get_order_lot_context(c, event, retries=2, delay=0.8)
        if not _order_matches_plugin_lot(c, event, lot_id, ctx):
            lc_chk = SETTINGS.get_lot(lot_id)
            kind = _lot_kind_label(lc_chk.kind) if lc_chk else "?"
            logger.warning(
                f"[AutoSteamRent] order={order_id}: лот #{lot_id} ({kind}) — "
                f"не подтверждён после повтора, пропуск"
            )
            return
    with _processed_lock:
        if order_id in _processed_orders:
            return
        _processed_orders.add(order_id)
    if order_id in ORDERS:
        return
    _cleanup_processed()
    lot_cfg = SETTINGS.get_lot(lot_id)
    if not lot_cfg:
        return
    tag = _ntag(lot_cfg.tag)
    hours = _order_rent_hours(c, event, lot_cfg)
    buyer = getattr(order, 'buyer_username', None) or getattr(order, 'buyer', 'Unknown')
    buyer_id = getattr(order, 'buyer_id', 0) or 0
    chat_id = getattr(order, 'chat_id', None) or getattr(order, 'node_id', 0)
    full = ctx.full
    if full:
        buyer_id = getattr(full, "buyer_id", None) or buyer_id
        buyer = (getattr(full, "buyer_username", None)
                 or getattr(full, "buyer", None) or buyer)
        if not chat_id:
            chat_id = getattr(full, "chat_id", None) or getattr(full, "node_id", chat_id)
    texts = ctx.texts

    if lot_cfg.is_extend():
        ext_lot_id = str(lot_id)
        ext_cfg = lot_cfg
        rent_hint = ", ".join(f"#{x}" for x in _lot_rent_lot_ids(ext_cfg)) or "?"
        logger.info(
            f"[AutoSteamRent] order={order_id}: ПРОДЛЕНИЕ, лот #{ext_lot_id}, "
            f"аренда {rent_hint}, +{hours} ч."
        )
        _process_extend_lot_order(
            c, event, ext_lot_id, ext_cfg, hours, order_id, buyer, buyer_id, chat_id)
        return

    pkg_h = lot_cfg.rent_package_hours() if lot_cfg else 1
    logger.info(
        f"[AutoSteamRent] order={order_id}: АРЕНДА, лот #{lot_id}, "
        f"тег={tag}, пакет {_period_label(pkg_h)}, итого {hours} ч. (1 лот = 1 акк)"
    )

    acc = AccountRepo.claim_free(tag, hours, order_id, buyer, buyer_id, chat_id)
    if not acc:
        matching, free_total = _count_free_for_hours(tag, hours)
        pkg_lbl = _period_label(int(hours)) if hours == int(hours) else f"{hours}ч"
        if matching == 0 and free_total > 0:
            fail_reason = (
                f"нет акк. с периодом {pkg_lbl} "
                f"(свободно {free_total} шт., но другие периоды в allowed_hours)"
            )
            buyer_msg = (
                f"❌ Сейчас нет аккаунтов на период <b>{pkg_lbl}</b>.\n"
                f"Обратитесь к продавцу — средства пока не возвращены автоматически."
            )
        else:
            fail_reason = f"нет свободных аккаунтов (тег: {tag})"
            buyer_msg = SETTINGS.messages.no_accounts
        if chat_id:
            _send_fp(c, chat_id, buyer_msg)
        if SETTINGS.autoback_on_error:
            if _do_refund(c, order_id):
                _send_fp(c, chat_id, SETTINGS.messages.refunded)
                if tg_logs:
                    tg_logs.refund(order_id, fail_reason)
        else:
            logger.warning(
                f"[AutoSteamRent] Нет аккаунтов для заказа {order_id} "
                f"(тег: {tag}, {fail_reason}), autoback выключен"
            )
            if tg_logs:
                tg_logs.error(
                    f"Нет аккаунтов для заказа #{order_id[:12]} ({fail_reason}), "
                    f"возврат не выполнен"
                )
        if SETTINGS.auto_disable_lots:
            def _auto_disable(c=c, tag=tag):
                toggled = _toggle_fp_lots_for_tag(c, tag, False)
                if toggled and tg_logs:
                    tg_logs.lots_auto_disabled(tag, toggled)
            threading.Thread(target=_auto_disable, daemon=True).start()
        return
    price_rub = _parse_order_price_rub(order, full)
    with _data_lock:
        ro = RentOrder(id=order_id, chat_id=chat_id, buyer=buyer, buyer_id=buyer_id,
                       acc_id=acc.id, acc_login=acc.login, acc_tag=_ntag(acc.tag),
                       hours=float(hours), status=RentStatus.ACTIVE,
                       lot_id=lot_id, package_hours=float(pkg_h),
                       price_rub=price_rub)
        ORDERS[order_id] = ro
        _save_orders()
    _send_fp(c, chat_id, _format_order_completed_message(
        order_id, acc.login, acc.password,
        _period_label(hours), acc.rental_end or "?"))
    if tg_logs:
        tg_logs.order_completed(ro, acc.login)
    if SETTINGS.auto_disable_lots:
        remaining = AccountRepo.count_free(tag).get(_ntag(tag), 0)
        if remaining == 0:
            def _auto_disable_after(c=c, tag=tag):
                toggled = _toggle_fp_lots_for_tag(c, tag, False)
                if toggled and tg_logs:
                    tg_logs.lots_auto_disabled(tag, toggled)
            threading.Thread(target=_auto_disable_after, daemon=True).start()

def _rental_end_for_commands(acc: AccountModel, order: RentOrder) -> Optional[str]:
    """Время окончания аренды для !time / !code (аккаунт важнее записи заказа)."""
    if acc.current_order and acc.current_order != order.id:
        o = ORDERS.get(acc.current_order)
        if o:
            order = o
    if acc.current_order == order.id and acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
        if acc.rental_end:
            return acc.rental_end
    return None

def _rental_command_state(acc: Optional[AccountModel], order: RentOrder) -> Tuple[str, Optional[str]]:
    """
    Состояние аренды для команд в чате.
    active — идёт; not_started — выдан аккаунт, таймер ещё не запущен (!code);
    expired — время вышло или аккаунт уже освобождён.
    """
    if acc and acc.current_order and acc.current_order != order.id:
        o = ORDERS.get(acc.current_order)
        if o:
            order = o
    if acc and acc.current_order == order.id and acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
        end = acc.rental_end
        if end:
            if (_parse(end) - _now()).total_seconds() > 0:
                return "active", end
            return "expired", end
        if acc.status == RentStatus.BUSY and order.status == RentStatus.BUSY:
            return "not_started", None
        return "expired", None
    if order.status in (RentStatus.FINISHED, RentStatus.REFUND):
        return "expired", None
    if not acc or acc.status == RentStatus.FREE:
        return "expired", None
    return "not_started", None

def _rent_slot_header(index: int, order: RentOrder, acc: AccountModel) -> str:
    em = _game_emoji(acc.tag or order.acc_tag or "")
    game = _display_game_tag(acc.tag or order.acc_tag or "?")
    login = (acc.login or order.acc_login or "?").strip()
    return (
        f"{em} <b>Лот {index}</b> · 🎮 {game}\n"
        f"   👤 <code>{login}</code> · 🆔 <code>#{order.id}</code>"
    )

def _rent_slot_label(index: int, order: RentOrder, acc: AccountModel) -> str:
    """Короткая подпись для логов."""
    game = _display_game_tag(acc.tag or order.acc_tag or "?")
    login = (acc.login or order.acc_login or "?").strip()
    return f"Лот {index} ({login}) ({game})"

def _active_rent_pairs(chat_id, author_id=None, author_name=None
                       ) -> List[Tuple[RentOrder, AccountModel]]:
    pairs: List[Tuple[RentOrder, AccountModel]] = []
    for o in AccountRepo.find_orders_by_chat(chat_id, author_id, author_name):
        acc = AccountRepo.get(o.acc_id)
        if acc:
            pairs.append((o, acc))
    return pairs

def _sync_rent_chats(pairs: List[Tuple[RentOrder, AccountModel]], chat_id) -> None:
    for order, acc in pairs:
        if not _chats_match(order.chat_id, chat_id):
            order.update(chat_id=chat_id)
        if acc.owner_chat_id != chat_id:
            with _data_lock:
                acc.owner_chat_id = chat_id
                _save_accounts()

def _resolve_rent_pair_by_arg(
    arg: str, pairs: List[Tuple[RentOrder, AccountModel]],
) -> Optional[Tuple[RentOrder, AccountModel]]:
    if not arg or not pairs:
        return None
    raw = arg.strip()
    oid = _parse_order_id_from_text(raw)
    key = raw.lower()
    for order, acc in pairs:
        if oid and order.id.upper() == oid.upper():
            return order, acc
        if (acc.login or "").strip().lower() == key:
            return order, acc
        if (order.acc_login or "").strip().lower() == key:
            return order, acc
    return None

def _cmd_multi_time(c, chat_id, pairs: List[Tuple[RentOrder, AccountModel]]) -> None:
    lines = [
        "⏱ <b>ВРЕМЯ АРЕНДЫ</b>",
        f"📦 Активных лотов: <b>{len(pairs)}</b>",
        _chat_sep(),
    ]
    for i, (order, acc) in enumerate(pairs, 1):
        lines.append(_rent_slot_header(i, order, acc))
        rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state == "not_started":
            acc_after = _try_start_rent_timer(order, acc)
            if acc_after:
                acc = acc_after
                rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state == "expired":
            lines.append("   ⛔ <i>Аренда завершена</i>")
        elif rent_state == "active" and rent_end:
            lines.append(f"   ⏳ Осталось: <b>{_remaining_str(rent_end)}</b>")
            lines.append(f"   📅 До: <code>{rent_end}</code>")
        else:
            lines.append("   ⚠️ Таймер не запущен — <code>!code</code>")
        lines.append("")
    lines.append(_chat_sep())
    lines.append(_multi_cmd_hint("time"))
    _send_fp(c, chat_id, "\n".join(lines))

def _cmd_multi_code(c, chat_id, pairs: List[Tuple[RentOrder, AccountModel]]) -> None:
    lines = [
        "🔑 <b>STEAM GUARD</b>",
        "⏳ Код действует ~30 секунд",
        f"📦 Аккаунтов: <b>{len(pairs)}</b>",
        _chat_sep(),
    ]
    for i, (order, acc) in enumerate(pairs, 1):
        lines.append(_rent_slot_header(i, order, acc))
        limit_msg = _code_limit_check(order.id)
        if limit_msg:
            lines.append("   ⛔ Лимит <code>!code</code> для этой аренды")
            lines.append("")
            continue
        rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state == "expired":
            lines.append("   ⛔ <i>Аренда завершена</i>")
            lines.append("")
            continue
        if rent_state == "not_started":
            acc_after = _try_start_rent_timer(order, acc)
            if acc_after:
                acc = acc_after
                rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state == "expired":
            lines.append("   ⛔ <i>Аренда завершена</i>")
            lines.append("")
            continue
        ss = acc.mafile.get("shared_secret", "")
        if not ss:
            lines.append("   ❌ Ошибка конфигурации")
            lines.append("")
            continue
        code = SteamGuard.code_sync(ss, force_sync=True)
        if code in ("ERROR", "NO_SECRET"):
            lines.append("   ❌ Не удалось сгенерировать код")
            lines.append("")
            continue
        lines.append(f"   ✅ Код: <code>{code}</code>")
        lines.append(f"   📅 До: <code>{rent_end or acc.rental_end or '?'}</code>")
        _code_limit_record(order.id)
        with _data_lock:
            acc.access_count += 1
            _save_accounts()
        lines.append("")
    lines.append(_chat_sep())
    lines.append(_multi_cmd_hint("code"))
    _send_fp(c, chat_id, "\n".join(lines))

def _cmd_multi_login(c, chat_id, pairs: List[Tuple[RentOrder, AccountModel]]) -> None:
    lines = [
        "🔁 <b>ВАШИ АККАУНТЫ</b>",
        f"📦 Активных лотов: <b>{len(pairs)}</b>",
        _chat_sep(),
    ]
    for i, (order, acc) in enumerate(pairs, 1):
        lines.append(_rent_slot_header(i, order, acc))
        rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state == "expired":
            lines.append("   ⛔ <i>Аренда завершена</i>")
            lines.append("")
            continue
        if rent_state == "not_started":
            acc_after = _try_start_rent_timer(order, acc)
            if acc_after:
                acc = acc_after
                rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state != "active":
            lines.append("   ⚠️ Сначала запросите <code>!code</code>")
            lines.append("")
            continue
        lines.append(f"   👤 Логин: <code>{acc.login}</code>")
        lines.append(f"   🔐 Пароль: <code>{acc.password}</code>")
        lines.append(f"   ⏱ Срок: <b>{_period_label(acc.rent_hours)}</b>")
        lines.append(f"   📅 До: <code>{rent_end or acc.rental_end or '?'}</code>")
        lines.append("")
    lines.append(_chat_sep())
    lines.append(_multi_cmd_hint("login"))
    _send_fp(c, chat_id, "\n".join(lines))

def _cmd_multi_extend(c, chat_id, pairs: List[Tuple[RentOrder, AccountModel]]) -> None:
    lines = [
        "🔄 <b>ПРОДЛЕНИЕ АРЕНДЫ</b>",
        "➕ <b>1 шт.</b> в заказе = <b>+1 ч</b>",
        f"📦 Лотов: <b>{len(pairs)}</b>",
        _chat_sep(),
    ]
    for i, (order, acc) in enumerate(pairs, 1):
        lines.append(_rent_slot_header(i, order, acc))
        rent_state, rent_end = _rental_command_state(acc, order)
        lot_id = _get_extend_lot_id(order)
        if not lot_id:
            lines.append("   ❌ Лот продления не настроен")
            lines.append("")
            continue
        link = FUNPAY_LOT_URL.format(lot_id=lot_id)
        rem = _remaining_str(rent_end or acc.rental_end) if (rent_end or acc.rental_end) else "—"
        if rent_state == "expired":
            lines.append("   ⛔ <i>Аренда завершена</i>")
        else:
            lines.append(f"   ⏳ Осталось: <b>{rem}</b>")
        lines.append(f"   🔗 {link}")
        lines.append(f"   📌 После оплаты: <code>!продлить {order.id}</code>")
        lines.append("")
    lines.append(_chat_sep())
    lines.append("💡 Общий лот продления (HFF · PEAK · REPO) — выберите аренду командой выше")
    _send_fp(c, chat_id, "\n".join(lines))

def _try_start_rent_timer(order: RentOrder, acc: AccountModel) -> Optional[AccountModel]:
    """Запуск таймера для старых аренд без rental_end (до обновления плагина)."""
    if acc.current_order == order.id and acc.rental_end:
        if order.status != RentStatus.ACTIVE:
            order.update(status=RentStatus.ACTIVE)
        return acc
    if order.status != RentStatus.BUSY or acc.current_order != order.id:
        return acc
    acc_after = AccountRepo.start_rent(order.id)
    if acc_after:
        order.update(status=RentStatus.ACTIVE)
        return acc_after
    return acc

def process_message(c, event):
    try:
        _process_message_impl(c, event)
    except Exception as e:
        logger.error(f"[AutoSteamRent] process_message: {_safe_err(e)}", exc_info=True)

def _process_message_impl(c, event):
    if not SETTINGS or not SETTINGS.enabled:
        return
    msg = event.message
    if not msg or not msg.text:
        return
    if msg.author_id == 0:
        if msg.type == MessageTypes.NEW_FEEDBACK:
            _handle_feedback(c, msg, MessageTypes.NEW_FEEDBACK)
        elif msg.type == MessageTypes.FEEDBACK_CHANGED:
            _handle_feedback(c, msg, MessageTypes.FEEDBACK_CHANGED)
        elif msg.type == MessageTypes.FEEDBACK_DELETED:
            _handle_feedback(c, msg, MessageTypes.FEEDBACK_DELETED)
        return
    cmd, cmd_arg = _parse_chat_command(msg.text)
    if not cmd:
        return
    logger.debug(
        f"[AutoSteamRent] команда {cmd!r} arg={cmd_arg!r} от {getattr(msg, 'author', '?')} "
        f"chat={msg.chat_id}"
    )
    author_name = getattr(msg, 'author', None) or getattr(msg, 'author_username', None)
    author_id = getattr(msg, 'author_id', None) or 0

    if cmd == "help":
        _send_fp(c, msg.chat_id, SETTINGS.messages.cmd_help)
        return
    if cmd == "help_extend":
        _send_fp(c, msg.chat_id, SETTINGS.messages.cmd_help_extend)
        return
    if cmd == "games":
        _send_fp(c, msg.chat_id, _build_games_message())
        return
    if cmd == "accounts":
        _send_fp(c, msg.chat_id, _build_accounts_message(cmd_arg or ""))
        return
    if cmd == "rules":
        _send_fp(c, msg.chat_id, SETTINGS.messages.rules_text)
        return
    if cmd == "stock":
        tag = AccountRepo.find_tag_by_chat(msg.chat_id, author_id, author_name)
        _send_fp(c, msg.chat_id, _build_stock_message(tag))
        return
    if cmd == "extend" and cmd_arg:
        _try_apply_extend_target(c, msg, cmd_arg.strip())
        return

    is_code = cmd == "code"
    is_time = cmd == "time"
    is_extend = cmd == "extend"
    is_login = cmd == "login"
    rent_cmd = is_code or is_time or is_login or is_extend

    pairs = _active_rent_pairs(msg.chat_id, author_id, author_name) if rent_cmd else []
    if rent_cmd and cmd_arg and not is_extend:
        one = _resolve_rent_pair_by_arg(cmd_arg, pairs)
        if one:
            pairs = [one]
        elif len(pairs) > 1:
            _send_fp(c, msg.chat_id,
                     "❌ <b>Аренда не найдена</b>\n"
                     f"┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n"
                     f"🔍 Запрос: <code>{cmd_arg[:40]}</code>\n\n"
                     "📋 Отправьте команду <b>без аргумента</b> — покажем все аренды,\n"
                     "или укажите 🆔 ID / 👤 логин из списка.")
            return

    if rent_cmd and len(pairs) > 1 and not cmd_arg:
        _sync_rent_chats(pairs, msg.chat_id)
        if is_time:
            _cmd_multi_time(c, msg.chat_id, pairs)
            return
        if is_code:
            _cmd_multi_code(c, msg.chat_id, pairs)
            return
        if is_login:
            cd_key = f"login:{msg.chat_id}"
            now_ts = time.time()
            with _cooldowns_lock:
                last = _login_cooldowns.get(cd_key, 0)
                if last > now_ts - LOGIN_COOLDOWN:
                    wait = int(LOGIN_COOLDOWN - (now_ts - last)) + 1
                    _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.login_wait, wait=str(wait)))
                    return
                _login_cooldowns[cd_key] = now_ts
            _cmd_multi_login(c, msg.chat_id, pairs)
            return
        if is_extend:
            _cmd_multi_extend(c, msg.chat_id, pairs)
            return

    order = pairs[0][0] if pairs else AccountRepo.find_order_by_chat(
        msg.chat_id, author_id, author_name)
    if not order and (is_code or is_time or is_login):
        if AccountRepo.find_recent_ended_by_chat(msg.chat_id, author_id, author_name):
            expired_msg = (SETTINGS.messages.login_expired if is_login
                           else SETTINGS.messages.rent_expired)
            _send_fp(c, msg.chat_id, expired_msg)
            return
    if not order:
        _send_fp(c, msg.chat_id, SETTINGS.messages.no_order)
        return
    acc = pairs[0][1] if pairs else AccountRepo.get(order.acc_id)
    if not acc:
        _send_fp(c, msg.chat_id, SETTINGS.messages.no_account)
        return
    if pairs:
        _sync_rent_chats([(order, acc)], msg.chat_id)
    else:
        if not _chats_match(order.chat_id, msg.chat_id):
            order.update(chat_id=msg.chat_id)
        if acc.owner_chat_id != msg.chat_id:
            with _data_lock:
                acc.owner_chat_id = msg.chat_id
                _save_accounts()
    rent_state, rent_end = _rental_command_state(acc, order)
    if is_code:
        if rent_state == "expired":
            _send_fp(c, msg.chat_id, SETTINGS.messages.rent_expired)
            return
        limit_msg = _code_limit_check(order.id)
        if limit_msg:
            _send_fp(c, msg.chat_id, limit_msg)
            return
        ss = acc.mafile.get("shared_secret", "")
        if not ss:
            _send_fp(c, msg.chat_id, SETTINGS.messages.config_error)
            return
        code = SteamGuard.code_sync(ss, force_sync=True)
        if code in ("ERROR", "NO_SECRET"):
            _send_fp(c, msg.chat_id, SETTINGS.messages.code_error)
            return
        if rent_state == "not_started":
            acc_after = _try_start_rent_timer(order, acc)
            if acc_after:
                acc = acc_after
                rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state == "expired":
            _send_fp(c, msg.chat_id, SETTINGS.messages.rent_expired)
            return
        _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.guard_code,
                                        code=code, end_time=rent_end or acc.rental_end or "?"))
        _code_limit_record(order.id)
        with _data_lock:
            acc.access_count += 1
            _save_accounts()
    elif is_time:
        if rent_state == "not_started":
            acc_after = _try_start_rent_timer(order, acc)
            if acc_after:
                acc = acc_after
                rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state == "expired":
            _send_fp(c, msg.chat_id, SETTINGS.messages.rent_expired)
        elif rent_state == "active" and rent_end:
            _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.time_info,
                                            remaining=_remaining_str(rent_end),
                                            end_time=rent_end))
        else:
            _send_fp(c, msg.chat_id, SETTINGS.messages.rent_not_started)
    elif is_login:
        if rent_state == "expired":
            _send_fp(c, msg.chat_id, SETTINGS.messages.login_expired)
            return
        if rent_state == "not_started":
            acc_after = _try_start_rent_timer(order, acc)
            if acc_after:
                acc = acc_after
                rent_state, rent_end = _rental_command_state(acc, order)
        if rent_state != "active":
            _send_fp(c, msg.chat_id, SETTINGS.messages.rent_not_started)
            return
        cd_key = f"login:{msg.chat_id}"
        now_ts = time.time()
        with _cooldowns_lock:
            last = _login_cooldowns.get(cd_key, 0)
            if last > now_ts - LOGIN_COOLDOWN:
                wait = int(LOGIN_COOLDOWN - (now_ts - last)) + 1
                _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.login_wait, wait=str(wait)))
                return
            _login_cooldowns[cd_key] = now_ts
        _send_fp(c, msg.chat_id, _tmpl(
            SETTINGS.messages.login_repeat,
            login=acc.login,
            password=acc.password,
            rent_id=order.id,
            rent_period=_period_label(acc.rent_hours),
            end_time=rent_end or acc.rental_end or "?",
        ))
    elif is_extend:
        lot_id = _get_extend_lot_id(order)
        if not lot_id:
            _send_fp(c, msg.chat_id, SETTINGS.messages.extend_no_lot)
            return
        link = FUNPAY_LOT_URL.format(lot_id=lot_id)
        remaining = _remaining_str(rent_end or acc.rental_end) if (rent_end or acc.rental_end) else "—"
        _send_fp(c, msg.chat_id, _tmpl(SETTINGS.messages.extend_link, link=link, remaining=remaining))

def _parse_feedback_order_id(message) -> Optional[str]:
    try:
        from FunPayAPI.common.utils import RegularExpressions
        oids = RegularExpressions().ORDER_ID.findall(message.text or "")
    except Exception:
        return None
    if not oids:
        return None
    return oids[0].replace("#", "")

def _fetch_order_review_stars(c, order_id: str) -> Optional[int]:
    for attempt in range(2):
        try:
            fp_order = c.account.get_order(order_id)
            if fp_order and fp_order.review and fp_order.review.stars is not None:
                return int(fp_order.review.stars)
            if fp_order and fp_order.review is None:
                return None
        except Exception as e:
            logger.debug(f"[AutoSteamRent] get_order({order_id}) stars attempt {attempt + 1}: {e}")
        if attempt == 0:
            time.sleep(2)
    return None

def _order_review_bonus_hours(order: RentOrder) -> float:
    if order.review_bonus_hours and order.review_bonus_hours > 0:
        return float(order.review_bonus_hours)
    if order.review_claimed:
        return SETTINGS.get_bonus_for_hours(_order_package_hours(order))
    return 0.0

def _is_order_current_rental(order: RentOrder, acc: Optional[AccountModel]) -> bool:
    """Бонус/отзыв действует только если этот заказ — текущая аренда на аккаунте."""
    if not acc or not order:
        return False
    return acc.current_order == order.id and acc.status in (RentStatus.ACTIVE, RentStatus.BUSY)

def _try_grant_review_bonus(c, order: RentOrder):
    if order.review_claimed or order.is_extension:
        return
    pkg_h = _order_package_hours(order)
    bonus = SETTINGS.get_bonus_for_hours(pkg_h)
    if bonus <= 0:
        return
    acc = AccountRepo.get(order.acc_id)
    if not _is_order_current_rental(order, acc) or not acc.rental_end:
        return
    stars = _fetch_order_review_stars(c, order.id)
    if stars is not None and stars < _REVIEW_STARS_FULL:
        return
    ne = AccountRepo.extend_rent(order.acc_id, bonus)
    if ne:
        order.update(review_claimed=True, review_bonus_hours=bonus, review_stars_at_grant=stars)
        logger.info(
            f"[AutoSteamRent] бонус за отзыв #{order.id}: пакет {pkg_h} ч → +{bonus} ч "
            f"(аренда {order.hours} ч)"
        )
        if order.chat_id:
            _send_fp(c, order.chat_id, _tmpl(SETTINGS.messages.bonus, hours=str(bonus)))

def _try_revoke_review_bonus(c, order: RentOrder, event_type):
    if not order.review_claimed:
        return
    bonus = _order_review_bonus_hours(order)
    if bonus <= 0:
        return
    should_revoke = True
    if event_type == MessageTypes.FEEDBACK_CHANGED:
        stars = _fetch_order_review_stars(c, order.id)
        prev = order.review_stars_at_grant
        if stars is None:
            should_revoke = True
        elif stars >= _REVIEW_STARS_FULL:
            should_revoke = False
        elif prev is not None and stars < prev:
            should_revoke = True
        else:
            should_revoke = stars < _REVIEW_STARS_FULL
    if not should_revoke:
        return
    acc = AccountRepo.get(order.acc_id)
    if not _is_order_current_rental(order, acc):
        order.update(review_claimed=False, review_bonus_hours=0.0, review_stars_at_grant=None)
        logger.info(
            f"[AutoSteamRent] отзыв по #{order.id}: флаги сброшены, время не изменено "
            f"(текущая аренда: {acc.current_order if acc else '—'})"
        )
        return
    if not acc.rental_end:
        order.update(review_claimed=False, review_bonus_hours=0.0, review_stars_at_grant=None)
        return
    ne = AccountRepo.shrink_rent(order.acc_id, bonus)
    order.update(review_claimed=False, review_bonus_hours=0.0, review_stars_at_grant=None)
    if order.chat_id and ne:
        rem = _remaining_str(ne)
        _send_fp(c, order.chat_id, _tmpl(SETTINGS.messages.bonus_revoked,
                                        hours=str(bonus), remaining=rem, end_time=ne))
    acc_after = AccountRepo.get(order.acc_id)
    if (acc_after and _is_order_current_rental(order, acc_after) and acc_after.rental_end
            and (_parse(acc_after.rental_end) - _now()).total_seconds() <= 0):
        order_snap = ORDERS.get(order.id)
        def _recover_expired(a=acc_after, o=order_snap):
            with _recovering_lock:
                if a.id in _recovering_accounts:
                    return
                _recovering_accounts.add(a.id)
            try:
                _recover_account(c, a, o, "BONUS_REVOKE")
            finally:
                with _recovering_lock:
                    _recovering_accounts.discard(a.id)
        threading.Thread(target=_recover_expired, daemon=True).start()

def _handle_feedback(c, message, event_type=MessageTypes.NEW_FEEDBACK):
    oid = _parse_feedback_order_id(message)
    if not oid:
        return
    order = ORDERS.get(oid)
    if not order:
        return
    if event_type == MessageTypes.NEW_FEEDBACK:
        _try_grant_review_bonus(c, order)
    elif event_type == MessageTypes.FEEDBACK_CHANGED:
        stars = _fetch_order_review_stars(c, order.id)
        if stars is None:
            _try_revoke_review_bonus(c, order, MessageTypes.FEEDBACK_DELETED)
        elif stars >= _REVIEW_STARS_FULL:
            _try_grant_review_bonus(c, order)
        else:
            _try_revoke_review_bonus(c, order, event_type)
    elif event_type == MessageTypes.FEEDBACK_DELETED:
        _try_revoke_review_bonus(c, order, event_type)

def process_order_status_changed(c, event):
    if not SETTINGS.enabled or event.order.status not in (OrderStatuses.CLOSED, OrderStatuses.REFUNDED):
        return
    order = ORDERS.get(event.order.id)
    if not order or order.status in (RentStatus.FINISHED, RentStatus.REFUND):
        return
    if event.order.status == OrderStatuses.REFUNDED:
        rub = _parse_order_price_rub(event.order, None)
        if rub > 0 and not float(order.price_rub or 0):
            order.update(price_rub=rub)
        _order_mark_revenue_refund(order, c)
        acc = AccountRepo.by_order(event.order.id) or AccountRepo.get(order.acc_id)
        if acc:
            with _recovering_lock:
                if acc.id in _recovering_accounts:
                    return
                _recovering_accounts.add(acc.id)
            def _do_refund_recover(a=acc, o=order):
                try:
                    _recover_account(c, a, o, "REFUND_EXT")
                finally:
                    with _recovering_lock:
                        _recovering_accounts.discard(a.id)
            threading.Thread(target=_do_refund_recover, daemon=True).start()
    elif event.order.status == OrderStatuses.CLOSED:
        acc = AccountRepo.by_order(event.order.id) or AccountRepo.get(order.acc_id)
        if not acc:
            order.update(status=RentStatus.FINISHED)
            return
        if acc.current_order != order.id:
            logger.debug(
                f"[AutoSteamRent] order={order.id}: CLOSED, но аккаунт на заказе {acc.current_order} — пропуск"
            )
            return
        if acc.status == RentStatus.BUSY and not acc.rental_end:
            started = AccountRepo.start_rent(order.id)
            if started:
                order.update(status=RentStatus.ACTIVE)
                logger.info(
                    f"[AutoSteamRent] order={order.id}: FunPay CLOSED — таймер аренды запущен "
                    f"до {started.rental_end}"
                )
            return
        if acc.status == RentStatus.ACTIVE and acc.rental_end:
            rem = (_parse(acc.rental_end) - _now()).total_seconds()
            if rem > 0:
                logger.info(
                    f"[AutoSteamRent] order={order.id}: FunPay CLOSED, "
                    f"аренда до {acc.rental_end} продолжается ({int(rem // 60)} мин)"
                )
                return
        if acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
            return
        order.update(status=RentStatus.FINISHED)

_recovering_accounts: Set[int] = set()

_recovering_lock = threading.Lock()

_rmguard_accounts: Set[int] = set()
_rmguard_lock = threading.Lock()
_games_fetch_accounts: Set[int] = set()
_games_fetch_lock = threading.Lock()
_bulk_rmguard_lock = threading.Lock()
_bulk_rmguard_running = False
_bulk_rmguard_cancel = threading.Event()


def _format_bulk_rmguard_summary(
    cancelled: bool,
    scheme: int,
    ok_count: int,
    total: int,
    errs: List[Tuple[str, str]],
    max_len: int = 3800,
) -> str:
    """Форматирует сводку массовой отвязки с жёстким лимитом <= max_len (Telegram 4096)."""
    header = "⏹ <b>Массовая отвязка остановлена</b>" if cancelled else "✅ <b>Массовая отвязка завершена</b>"
    lines = [
        header,
        f"∟ ✅ Отвязано: <code>{ok_count}</code> из <code>{total}</code>",
        f"∟ ❌ Ошибок: <code>{len(errs)}</code>",
    ]
    if not errs:
        return "\n".join(lines)
    lines.append("\n<b>Ошибки:</b>")
    cur_len = sum(len(x) for x in lines) + len(lines) - 1
    shown = 0
    reserve = 40
    for login_e, reason_e in errs:
        entry = (
            f"∟ <code>{_html.escape(str(login_e))}</code>: "
            f"<code>{_html.escape(str(reason_e)[:140])}</code>"
        )
        if cur_len + 1 + len(entry) + reserve > max_len:
            break
        lines.append(entry)
        cur_len += 1 + len(entry)
        shown += 1
    remaining = len(errs) - shown
    if remaining > 0:
        lines.append(f"∟ … и ещё {remaining}")
    return "\n".join(lines)


def _run_bulk_remove_guard(
    account_ids: List[int],
    scheme: int,
    cancel_event: threading.Event,
    on_progress=None,
    delay_sec: float = 4.0,
) -> Tuple[List[AccountModel], List[Tuple[str, str]], bool]:
    """Последовательно удаляет Steam Guard у списка аккаунтов с перепроверкой статуса."""
    ok_accounts: List[AccountModel] = []
    errors: List[Tuple[str, str]] = []
    cancelled = False
    total = len(account_ids)
    done = 0

    for idx, aid in enumerate(account_ids):
        if cancel_event.is_set() or _stop_event.is_set():
            cancelled = True
            break
        skip_label: Optional[str] = None
        with _data_lock:
            acc = AccountRepo.get(aid)
            if not acc or acc.status not in (RentStatus.FREE, RentStatus.ERROR):
                skip_label = acc.login if acc else f"#{aid}"
            else:
                with _rmguard_lock:
                    if aid in _rmguard_accounts:
                        skip_label = acc.login
                    else:
                        _rmguard_accounts.add(aid)
                        login = acc.login
                        pwd = acc.password
                        mf = dict(acc.mafile) if isinstance(acc.mafile, dict) else {}

        if skip_label is not None:
            done += 1
            if on_progress:
                on_progress(done, total, len(ok_accounts), len(errors), skip_label)
            continue

        try:
            remove_steam_guard_sync(mf, pwd, scheme=scheme, acc_id=aid)
            updated = AccountRepo.mark_guard_removed(aid, scheme)
            if updated:
                ok_accounts.append(updated)
        except Exception as e:
            err_text = (str(e) or type(e).__name__).strip()
            errors.append((login, err_text[:180]))
            logger.warning(f"[AutoSteamRent] Bulk RemoveGuard failed for {login}: {e}")
        finally:
            with _rmguard_lock:
                _rmguard_accounts.discard(aid)

        done += 1
        if on_progress:
            on_progress(done, total, len(ok_accounts), len(errors), login)

        if idx < total - 1 and delay_sec > 0:
            if cancel_event.wait(delay_sec) or _stop_event.is_set():
                cancelled = True
                break

    return ok_accounts, errors, cancelled

def rental_check_loop(c):
    cleanup_counter = 0
    while not _stop_event.is_set():
        try:
            now = _now()
            with _data_lock:
                accounts_snapshot = list(ACCOUNTS)
            for acc in accounts_snapshot:
                if _stop_event.is_set():
                    return
                with _data_lock:
                    acc_status = acc.status
                    acc_order_id = acc.current_order
                    acc_rental_end = acc.rental_end
                    acc_id = acc.id
                if acc_status not in (RentStatus.ACTIVE, RentStatus.BUSY) or not acc_order_id:
                    continue
                order = ORDERS.get(acc_order_id)
                if not order:
                    AccountRepo.release(acc_id)
                    continue
                if acc_rental_end:
                    rem = (_parse(acc_rental_end) - now).total_seconds()
                    if 0 < rem < 600 and not order.warned:
                        if order.chat_id:
                            remaining = _remaining_str(acc_rental_end)
                            ext_lot = _get_extend_lot_id(order)
                            ext_link = (FUNPAY_LOT_URL.format(lot_id=ext_lot) if ext_lot
                                          else "— (настройте лот в плагине)")
                            _send_fp(c, order.chat_id, _tmpl(
                                SETTINGS.messages.warning,
                                remaining=remaining,
                                link=ext_link,
                            ))
                        order.update(warned=True)
                    if rem <= 0:
                        with _recovering_lock:
                            if acc_id in _recovering_accounts:
                                continue
                            _recovering_accounts.add(acc_id)
                        with _data_lock:
                            acc_snapshot = AccountRepo.get(acc_id)
                        order_snapshot = order
                        def _do_recover(a=acc_snapshot, o=order_snapshot):
                            try:
                                _recover_account(c, a, o, "TIME")
                            finally:
                                with _recovering_lock:
                                    _recovering_accounts.discard(a.id)
                        threading.Thread(target=_do_recover, daemon=True).start()
        except Exception as e:
            logger.error(f"[AutoSteamRent] rental_check_loop ошибка: {e}")
        cleanup_counter += 1
        if cleanup_counter >= 10:
            cleanup_counter = 0
            _cleanup_orders()
            _cleanup_cooldowns()
            _cleanup_temp()
            _cleanup_processed()
            _expire_pending_extends(c)
        _stop_event.wait(60)

class CBT:
    SP = f'{_CBT.PLUGIN_SETTINGS}:{UUID}'
    MAIN = "asr_main"
    ACC_MENU = "asr_accs"
    ACC_ADD = "asr_add"
    ACC_DEL = "asr_del"
    ACC_DEL_CONFIRM = "asr_adlcf"
    ACC_DEL_YES = "asr_adlyes"
    ACC_DEL_NO = "asr_adlno"
    ACC_LIST = "asr_lst"
    ACC_DETAIL = "asr_det"
    ACC_CODE = "asr_code"
    ACC_STOP = "asr_stop"
    ACC_CHPWD = "asr_chpwd"
    ACC_EXTEND = "asr_ext"
    ACC_EXTEND_DO = "asr_extdo"
    ACC_MANUAL = "asr_man"
    ACC_MANUAL_HOURS = "asr_manhr"
    ACC_EDIT_HOURS = "asr_ehrs"
    ACC_TOGGLE_HOUR = "asr_thrs"
    ACC_SAVE_HOURS = "asr_shrs"
    ACC_RESET = "asr_rst"
    ACC_SET_PWD = "asr_setpwd"
    ACC_EDIT_MAFILE = "asr_editma"
    ACC_RMGUARD = "asr_rmg"
    ACC_RMGUARD_DO = "asr_rmgdo"
    ACC_RMGUARD_ALL = "asr_rmgall"
    ACC_RMGUARD_ALL_DO = "asr_rmgalldo"
    ACC_RMGUARD_ALL_STOP = "asr_rmgallstop"
    ACC_EXPORT_NOGUARD = "asr_expng"
    ACC_GAMES = "asr_gms"
    ACC_GAMES_REFRESH = "asr_gmsref"
    LOTS = "asr_lots"
    LOTS_PAGE = "asr_lpg"
    LOTS_BY_TAG = "asr_ltg"
    LOTS_EXT = "asr_lext"
    LOT_TAG_ON = "asr_lton"
    LOT_TAG_OFF = "asr_ltoff"
    LOT_ADD = "asr_ladd"
    LOT_ADD_KIND = "asr_laddk"
    LOT_TAG = "asr_ltag"
    LOT_KIND = "asr_lkind"
    LOT_TOGGLE_KIND = "asr_ltknd"
    LOT_LINK_RENT = "asr_llr"
    LOT_LINK_REM = "asr_llrm"
    LOT_EDIT_LINK = "asr_lelnk"
    LOT_LINK_PICK = "asr_llpick"
    LOT_LINKS = "asr_llnks"
    LOT_LINKS_TAG = "asr_llnkst"
    LOT_HRS = "asr_lhrs"
    LOT_DETAIL = "asr_ldet"
    LOT_EDIT = "asr_ledt"
    LOT_EDIT_TAG = "asr_letag"
    LOT_EDIT_HRS = "asr_lehrs"
    LOT_PKG_PICK = "asr_lpkg"
    LOT_SET_PKG = "asr_lspkg"
    LOT_PKG_CUSTOM = "asr_lpkgc"
    LOT_HRS_CUSTOM = "asr_lhcust"
    LOT_EDIT_HRS_CUSTOM = "asr_lehcust"
    ACC_HOURS_CUSTOM = "asr_aehcust"
    LOT_RENAME = "asr_lren"
    LOT_DEL_CONFIRM = "asr_ldlcf"
    LOT_DEL_YES = "asr_ldlyes"
    LOT_DEL_NO = "asr_ldlno"
    LOT_TOGGLE_FP = "asr_ltglfp"
    LOTS_DISABLE_ALL = "asr_ldisall"
    LOTS_ENABLE_ALL = "asr_lenall"
    LOTS_SETTINGS = "asr_lsets"
    REVS = "asr_revs"
    REV_ADD = "asr_radd"
    REV_DEL = "asr_rdel"
    REV_HRS = "asr_rhrs"
    REV_BON = "asr_rbon"
    REV_THRESH_CUSTOM = "asr_rthc"
    REV_BONUS_CUSTOM = "asr_rbnc"
    NOTIFS = "asr_ntf"
    MSGS = "asr_msgs"
    MSG_EDIT = "asr_medt"
    STATS = "asr_stat"
    FULL_STATS = "asr_fstat"
    HIST = "asr_hist"
    HIST_DETAIL = "asr_hdet"
    HIST_REFUND_CF = "asr_hrcf"
    HIST_REFUND_YES = "asr_hryes"
    HIST_REFUND_NO = "asr_hrno"
    SNAPSHOT = "asr_snap"
    STATS_TAGS = "asr_stags"
    STATS_TAGS_D = "asr_stgd"
    STATS_TAGS_ALL = "asr_stga"
    STATS_TOP = "asr_stop"
    STATS_TOP_D = "asr_stpd"
    STATS_TOP_ALL = "asr_stpa"
    CODE_CFG = "asr_ccfg"
    CODE_MAX_DN = "asr_cmdn"
    CODE_MAX_UP = "asr_cmup"
    CODE_REQ_DN = "asr_crdn"
    CODE_REQ_UP = "asr_crup"
    CODE_BAN_DN = "asr_cbndn"
    CODE_BAN_UP = "asr_cbnup"
    PROXY = "asr_prx"
    PROXY_SET = "asr_prxset"
    PROXY_DEL = "asr_prxdel"
    PROXY_PAGE = "asr_prxpg"
    PROXY_CLEAR = "asr_prxclr"
    TOGGLE = "asr_tgl"

class States:
    LOGIN = "ASR_LOGIN"
    PASS = "ASR_PASS"
    TAG = "ASR_TAG"
    MAFILE = "ASR_MAFILE"
    MAN_BUYER = "ASR_MAN_BUYER"
    LOT_ID = "ASR_LOT_ID"
    LOT_RENAME = "ASR_LOT_RENAME"
    LOT_PACKAGE_HRS = "ASR_LOT_PKG_HRS"
    ACC_CUSTOM_HOURS = "ASR_ACC_CUST_HRS"
    REV_RULE_THRESH = "ASR_REV_TH"
    REV_RULE_BONUS = "ASR_REV_BN"
    MSG_EDIT = "ASR_MSG_EDIT"
    SET_PWD = "ASR_SET_PWD"
    EDIT_MAFILE = "ASR_MAFILE_EDIT"
    STEAM_PROXY = "ASR_STEAM_PROXY"

def _format_account_games_chunks(
    login: str,
    games: List[Dict[str, Any]],
    updated_at: Optional[str] = None,
    max_len: int = 3800,
) -> List[str]:
    """Форматирует список игр на аккаунте в HTML-безопасные сообщения <= max_len символов."""
    safe_login = _html.escape(str(login or "?"))
    upd = f"\n<i>Обновлено: {_html.escape(str(updated_at)[:16])}</i>" if updated_at else ""
    if not games:
        return [
            f"🎮 <b>Игры на аккаунте</b> <code>{safe_login}</code> (0 шт.)"
            f"{upd}\n\nИгр не найдено."
        ]

    lines: List[str] = []
    for g in games:
        name = _html.escape(str(g.get("name") or f"App {g.get('appid', '?')}"))
        mins = int(g.get("playtime_forever", 0) or 0)
        if mins > 0:
            hrs = mins / 60.0
            hrs_s = f"{hrs:.1f}" if hrs < 100 else f"{hrs:.0f}"
            lines.append(f"∟ {name} — <code>{hrs_s} ч</code>")
        else:
            lines.append(f"∟ {name} — <code>0 ч</code>")

    chunks: List[str] = []
    first_header = f"🎮 <b>Игры на аккаунте</b> <code>{safe_login}</code> ({len(games)} шт.){upd}\n\n"
    cont_header = f"🎮 <b>Игры</b> <code>{safe_login}</code> (продолжение):\n\n"
    cur_header = first_header
    cur_lines: List[str] = []
    cur_len = len(cur_header)

    for line in lines:
        add_len = len(line) + (1 if cur_lines else 0)
        if cur_lines and cur_len + add_len > max_len:
            chunks.append(cur_header + "\n".join(cur_lines))
            cur_header = cont_header
            cur_lines = [line]
            cur_len = len(cur_header) + len(line)
        else:
            cur_lines.append(line)
            cur_len += add_len
    if cur_lines:
        chunks.append(cur_header + "\n".join(cur_lines))
    return chunks


def _format_no_guard_export_chunks(accounts: List[AccountModel], max_len: int = 3800) -> List[str]:
    """Разбивает список login:password на HTML-безопасные сообщения <= max_len символов."""
    if not accounts:
        return []
    open_tag, close_tag = "<pre>", "</pre>"
    limit = max(64, int(max_len) - len(open_tag) - len(close_tag))
    chunks: List[str] = []
    current_lines: List[str] = []
    current_len = 0
    for acc in accounts:
        line = f"{_html.escape(str(acc.login or ''))}:{_html.escape(str(acc.password or ''))}"
        add_len = len(line) + (1 if current_lines else 0)
        if current_lines and current_len + add_len > limit:
            chunks.append(f"{open_tag}{chr(10).join(current_lines)}{close_tag}")
            current_lines = [line]
            current_len = len(line)
        else:
            current_lines.append(line)
            current_len += add_len
    if current_lines:
        chunks.append(f"{open_tag}{chr(10).join(current_lines)}{close_tag}")
    return chunks


def _startup_diagnostics():
    issues = []
    if not ACCOUNTS:
        issues.append("Аккаунты не добавлены")
    else:
        guarded = [a for a in ACCOUNTS if a.status != RentStatus.NO_GUARD]
        bad_mafile = [a.login for a in guarded if _validate_mafile(a.mafile)]
        bad_pwd = [a.login for a in guarded if _warn_mafile(a.mafile)]
        if bad_mafile:
            issues.append(f"Неполный maFile (нет shared/identity_secret): {', '.join(bad_mafile[:3])}")
        if bad_pwd:
            issues.append(f"Нет device_id/SteamID (смена пароля недоступна): {', '.join(bad_pwd[:3])}")
    if not SETTINGS.lots:
        issues.append("Лоты не настроены")
    try:
        from playwright.sync_api import sync_playwright as _spw
        with _spw() as _p:
            if not os.path.exists(_p.chromium.executable_path):
                issues.append("Chromium не установлен — смена пароля может не работать")
    except Exception as e:
        issues.append(f"Playwright недоступен: {e} — смена пароля может не работать")
    proxies = _steam_proxy_list()
    if proxies:
        logger.info(f"[AutoSteamRent] Steam-прокси: {len(proxies)} шт., ротация по кругу")
        for i, p in enumerate(proxies, 1):
            logger.info(f"  {i}. {_mask_proxy(p)}")
        _spawn_proxy_ip_probe()
    else:
        raw_proxy = str(getattr(SETTINGS, "steam_proxy", "") or "").strip()
        if raw_proxy:
            issues.append(f"Некорректный Steam-прокси: {raw_proxy}")
    if issues:
        logger.warning("[AutoSteamRent] Диагностика при старте:\n" +
                       "\n".join(f"  ⚠️ {i}" for i in issues))
    else:
        logger.info("[AutoSteamRent] Диагностика при старте: OK")
    if _is_getlist_global_burned():
        left = _getlist_global_left()
        logger.warning(
            f"[AutoSteamRent] Steam getlist на паузе ~{max(1, left // 60)} мин — "
            "смена пароля на всех аккаунтах отключена"
        )

def init(card: Cardinal):
    global cardinal_ref, tg_logs
    cardinal_ref = card
    tg_logs = TgLogs(card)
    SteamGuard.sync_time_sync()
    _startup_diagnostics()
    if not card.telegram:
        threading.Thread(target=rental_check_loop, args=(card,), daemon=True).start()
        return
    tg, bot = card.telegram, card.telegram.bot

    def send(cid, text, kb=None):
        real_id = cid.chat.id if hasattr(cid, 'chat') else cid
        return bot.send_message(real_id, text, reply_markup=kb, parse_mode='HTML')

    def edit(msg_or_cb, text, kb=None):
        try:
            if hasattr(msg_or_cb, 'chat'):
                return bot.edit_message_text(text, msg_or_cb.chat.id, msg_or_cb.message_id,
                                             reply_markup=kb, parse_mode='HTML')
            elif hasattr(msg_or_cb, 'message'):
                return bot.edit_message_text(text, msg_or_cb.message.chat.id, msg_or_cb.message.message_id,
                                             reply_markup=kb, parse_mode='HTML')
        except Exception:
            pass

    def answer(cb, msg=None, alert=False):
        try:
            return bot.answer_callback_query(cb.id, msg, show_alert=alert)
        except Exception:
            pass

    def _p(c, idx=-1):
        return c.data.split(":")[idx]

    def _pid(c, idx=-1):
        return int(_p(c, idx))

    def _back_kb(cb=None):
        return K().add(B("⬅️ Назад", None, cb or CBT.MAIN))

    def _hours_kb(selected, toggle_cb, done_cb, back_cb, custom_cb=None):
        kb = K(row_width=3)
        for h in ALL_PERIODS:
            check = "✅" if h in selected else "⬜"
            kb.add(B(f"{check} {_period_label(h)}", None, f"{toggle_cb}:{h}"))
        if custom_cb:
            kb.row(B(f"✏️ Свой период ({MIN_CUSTOM_HOURS}–{MAX_CUSTOM_HOURS} ч)",
                     None, custom_cb))
        kb.add(B("✅ Готово", None, done_cb))
        kb.add(B("⬅️ Назад", None, back_cb))
        return kb

    def _ask_custom_hours(chat_id, user_id, state, prompt: str, back_cb: str):
        _ask(chat_id, user_id, state,
             f"{prompt}\n\n"
             f"Введите число часов (<code>{MIN_CUSTOM_HOURS}</code>–<code>{MAX_CUSTOM_HOURS}</code>):\n"
             f"<i>Например: 5, 17, 36, 100</i>",
             _back_kb(back_cb))

    def _try_delete(cid, mid):
        if not mid:
            return
        try:
            bot.delete_message(cid, mid)
        except Exception as e:
            err = str(e).lower()
            if "message to delete not found" in err:
                pass
            elif "message can't be deleted" in err:
                pass
            elif "bot was blocked" in err:
                pass
            else:
                logger.debug(f"[AutoSteamRent] delete chat={cid} mid={mid}: {e}")

    def _try_delete_many(cid, *message_ids):
        for mid in message_ids:
            _try_delete(cid, mid)

    def _ask(chat_id, user_id, state, text, kb=None):
        msg = bot.send_message(chat_id, text, reply_markup=kb, parse_mode='HTML')
        _temp_storage.setdefault(user_id, {})["bot_msg_id"] = msg.message_id
        tg.set_state(chat_id, msg.message_id, user_id, state, {})
        return msg.message_id

    def _cleanup_dialog(chat_id, user_id, user_msg_id):
        d = _temp_storage.get(user_id, {})
        bot_msg_id = d.get("bot_msg_id")
        tg.clear_state(chat_id, user_id, False)
        _try_delete_many(chat_id, user_msg_id, bot_msg_id)
        if "bot_msg_id" in d:
            del d["bot_msg_id"]

    def _main_text():
        s = AccountRepo.get_stats()
        active = sum(1 for o in ORDERS.values() if o.status in (RentStatus.ACTIVE, RentStatus.BUSY))
        n_proxy = len(_steam_proxy_list())
        proxy_status = f"{n_proxy} шт., ротация" if n_proxy else "выкл"
        return (f"<b>👨‍💻 Настройки Auto Steam Rent</b>\n\n"
                f"∟ Аккаунтов: <code>{s['total']}</code>\n"
                f"∟ Лотов: <code>{len(SETTINGS.lots)}</code>\n"
                f"∟ Активных аренд: <code>{active}</code>\n"
                f"∟ Прокси Steam: <code>{_html.escape(proxy_status)}</code>\n")

    def _main_kb():
        kb = K(row_width=1)
        kb.row(B(f"{_is_on(SETTINGS.enabled)} Авто-выдача", None, f"{CBT.TOGGLE}:enabled"))
        kb.add(B(f"{_is_on(SETTINGS.autoback_on_error)} Авто-возврат", None, f"{CBT.TOGGLE}:autoback_on_error"))
        kb.add(B("📂 Аккаунты", None, CBT.ACC_MENU), B("🔗 Лоты", None, CBT.LOTS))
        kb.add(B("⭐️ Бонусы за отзывы", None, CBT.REVS))
        kb.row(B("🔔 Уведомления", None, CBT.NOTIFS), B("💬 Сообщения", None, CBT.MSGS))
        kb.row(B("📍 Сводка", None, CBT.SNAPSHOT), B("🔑 Лимит !code", None, CBT.CODE_CFG))
        kb.row(B("📊 Статистика", None, CBT.STATS), B("📜 История", None, f"{CBT.HIST}:1"))
        kb.add(B("🌐 Прокси Steam", None, CBT.PROXY))
        kb.add(B("⬅️ Назад", None, f"{_CBT.EDIT_PLUGIN}:{UUID}:0"))
        return kb

    def _acc_text(acc):
        icon = ICON_STATUS.get(acc.status, "❓")
        lines = [f"<b>{icon} Аккаунт #{acc.id}: {_html.escape(str(acc.login or ''))}</b>\n",
                 f"∟ Статус: <code>{_html.escape(str(acc.status or ''))}</code>",
                 f"∟ Тег: <code>{_html.escape(str(acc.tag or ''))}</code>",
                 f"∟ Периоды: <code>{_format_periods(acc.allowed_hours)}</code>",
                 f"∟ Пароль: <code>{_html.escape(str(acc.password or ''))}</code>"]
        if acc.status == RentStatus.NO_GUARD:
            lines.append("∟ Steam Guard: <code>удалён</code>")
        if acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
            lines.append(f"∟ Аренда: <code>{_period_label(acc.rent_hours)}</code>")
            if acc.owner:
                lines.append(f"∟ Арендатор: <code>{_html.escape(str(acc.owner))}</code>")
            if acc.rental_start:
                lines.append(f"∟ Начало: <code>{acc.rental_start}</code>")
            if acc.rental_end:
                lines.append(f"∟ Конец: <code>{acc.rental_end}</code>")
                lines.append(f"∟ Осталось: <code>{_remaining_str(acc.rental_end)}</code>")
            if acc.current_order:
                lines.append(f"∟ Заказ: <code>{_html.escape(str(acc.current_order[:20]))}...</code>")
        lines.append(f"∟ Доступов: <code>{acc.access_count}</code>")
        return "\n".join(lines)

    def _acc_kb(acc):
        kb = K(row_width=2)
        if acc.status != RentStatus.NO_GUARD:
            kb.add(B("🔑 Выдать код", None, f"{CBT.ACC_CODE}:{acc.id}"),
                   B("🔄 Сменить пароль", None, f"{CBT.ACC_CHPWD}:{acc.id}"))
        kb.add(B("✏️ Обновить пароль", None, f"{CBT.ACC_SET_PWD}:{acc.id}"),
               B("🗂 Обновить maFile", None, f"{CBT.ACC_EDIT_MAFILE}:{acc.id}"))
        if acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
            kb.add(B("⏹ Остановить", None, f"{CBT.ACC_STOP}:{acc.id}"),
                   B("⏰ Продлить", None, f"{CBT.ACC_EXTEND}:{acc.id}"))
        if acc.status in (RentStatus.FREE, RentStatus.ERROR):
            kb.add(B("🤝 Ручная аренда", None, f"{CBT.ACC_MANUAL}:{acc.id}"),
                   B("🔓 Убрать Steam Guard", None, f"{CBT.ACC_RMGUARD}:{acc.id}"))
        if acc.status == RentStatus.ERROR:
            kb.add(B("🔓 Сброс FREE", None, f"{CBT.ACC_RESET}:{acc.id}"))
        if acc.status != RentStatus.NO_GUARD:
            kb.add(B("⏱ Периоды", None, f"{CBT.ACC_EDIT_HOURS}:{acc.id}"))
        kb.add(B("🎮 Игры", None, f"{CBT.ACC_GAMES}:{acc.id}"),
               B("🗑 Удалить", None, f"{CBT.ACC_DEL_CONFIRM}:{acc.id}"))
        kb.add(B("⬅️ К списку", None, f"{CBT.ACC_LIST}:0"))
        return kb

    def open_main(c):
        edit(c.message, _main_text(), _main_kb())

    def open_main_cmd(m):
        send(m.chat.id, _main_text(), _main_kb())

    _TOGGLEABLE_SETTINGS = frozenset({
        "enabled", "autoback_on_error", "auto_disable_lots",
        "auto_enable_lots", "notification_order_completed", "notification_error",
        "notification_refund", "notification_rent_expired",
    })

    def toggle_setting(c):
        p = _p(c)
        if p not in _TOGGLEABLE_SETTINGS:
            return answer(c, "❌ Недопустимое поле", True)
        SETTINGS.toggle(p)
        if p.startswith("notification"):
            open_notifs(c)
        elif p in ("auto_disable_lots", "auto_enable_lots"):
            open_lots(c)
        else:
            open_main(c)

    def open_acc_menu(c):
        kb = K(row_width=1)
        kb.add(B("➕ Добавить аккаунт", None, CBT.ACC_ADD))
        if ACCOUNTS:
            kb.add(B("📜 Список аккаунтов", None, f"{CBT.ACC_LIST}:0"))
        removable = AccountRepo.guard_removable_accounts()
        if removable:
            kb.add(B(f"🔓 Убрать Steam Guard у всех ({len(removable)})", None, CBT.ACC_RMGUARD_ALL))
        ng_accs = AccountRepo.no_guard_accounts()
        if ng_accs:
            kb.add(B(f"📋 Экспорт без Guard ({len(ng_accs)})", None, CBT.ACC_EXPORT_NOGUARD))
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        edit(c.message, "<b>📂 Управление аккаунтами</b>", kb)

    def open_acc_list(c):
        pg = _pid(c)
        kb = K(row_width=1)
        total = len(ACCOUNTS)
        tp = max(1, (total + PAGE_SIZE - 1) // PAGE_SIZE)
        pg = max(0, min(pg, tp - 1))
        start, end = pg * PAGE_SIZE, (pg + 1) * PAGE_SIZE
        for acc in ACCOUNTS[start:end]:
            icon = ICON_STATUS.get(acc.status, "❓")
            owner = f' | {acc.owner}' if acc.owner else ''
            kb.add(B(f"{icon} {acc.login} [{acc.tag}] {_format_periods(acc.allowed_hours)}{owner}",
                     None, f"{CBT.ACC_DETAIL}:{acc.id}"))
        nav = []
        if pg > 0:
            nav.append(B("⬅️", None, f"{CBT.ACC_LIST}:{pg - 1}"))
        nav.append(B(f"{pg + 1}/{tp}", None, _CBT.EMPTY))
        if end < total:
            nav.append(B("➡️", None, f"{CBT.ACC_LIST}:{pg + 1}"))
        if nav:
            kb.row(*nav)
        kb.add(B("⬅️ Назад", None, CBT.ACC_MENU))
        edit(c.message, f"<b>📜 Аккаунты ({total})</b>", kb)

    def open_acc_detail(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        edit(c.message, _acc_text(acc), _acc_kb(acc))

    def acc_del_confirm(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
            return answer(c, "❌ Аккаунт сейчас в аренде!", True)
        text = (
            f"⚠️ <b>Удалить аккаунт?</b>\n\n"
            f"∟ Логин: <code>{acc.login}</code>\n"
            f"∟ Тег: <code>{acc.tag}</code>\n"
            f"∟ Статус: <code>{acc.status}</code>\n\n"
            f"❗ Это действие необратимо!"
        )
        kb = K(row_width=2)
        kb.add(
            B("✅ Да", None, f"{CBT.ACC_DEL_YES}:{aid}"),
            B("❌ Нет", None, f"{CBT.ACC_DEL_NO}:{aid}")
        )
        edit(c.message, text, kb)

    def acc_del_yes(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        login = acc.login if acc else str(aid)
        AccountRepo.delete(aid)
        answer(c, f"✅ {login} удалён")
        c.data = f"{CBT.ACC_LIST}:0"
        open_acc_list(c)

    def acc_del_no(c):
        aid = _pid(c)
        answer(c, "❌ Удаление отменено")
        c.data = f"{CBT.ACC_DETAIL}:{aid}"
        open_acc_detail(c)

    def acc_code(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status == RentStatus.NO_GUARD:
            return answer(c, "ℹ️ У этого аккаунта Steam Guard уже удалён", True)
        ss = acc.mafile.get("shared_secret", "")
        if not ss:
            return answer(c, "❌ Нет shared_secret", True)
        code = SteamGuard.code_sync(ss, force_sync=True)
        if code in ("ERROR", "NO_SECRET"):
            return answer(c, "❌ Ошибка генерации", True)
        if acc.status in (RentStatus.ACTIVE, RentStatus.BUSY) and acc.owner_chat_id:
            _send_fp(card, acc.owner_chat_id,
                     _tmpl(SETTINGS.messages.guard_code, code=code, end_time=acc.rental_end or "?"))
        kb = K(row_width=2)
        kb.add(B("🔄 Новый код", None, f"{CBT.ACC_CODE}:{acc.id}"),
               B("⬅️ К аккаунту", None, f"{CBT.ACC_DETAIL}:{acc.id}"))
        edit(c.message, f"🔑 <b>Steam Guard код</b>\n\n∟ Аккаунт: <code>{acc.login}</code>\n"
                        f"∟ Код: <code>{code}</code>\n∟ Действителен ~30 сек", kb)

    def acc_stop(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status not in (RentStatus.ACTIVE, RentStatus.BUSY):
            return answer(c, "ℹ️ Не активна", True)
        with _recovering_lock:
            if acc.id in _recovering_accounts:
                return answer(c, "⏳ Уже идёт остановка", True)
            _recovering_accounts.add(acc.id)
        order = ORDERS.get(acc.current_order) if acc.current_order else None
        owner_chat_id = acc.owner_chat_id
        chat_id = c.message.chat.id
        acc_id = acc.id
        def _do():
            try:
                a = AccountRepo.get(acc_id)
                if a:
                    _recover_account(card, a, order, "MANUAL_STOP")
                    if owner_chat_id:
                        _send_fp(card, owner_chat_id, SETTINGS.messages.rent_over)
                    send(chat_id, f"✅ Аренда <code>{a.login}</code> остановлена.")
            except Exception as e:
                send(chat_id, f"❌ Ошибка остановки: {_safe_err(e)}")
            finally:
                with _recovering_lock:
                    _recovering_accounts.discard(acc_id)
        answer(c)
        edit(c.message, f"⏳ Остановка <code>{acc.login}</code>...", _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))
        threading.Thread(target=_do, daemon=True).start()

    def _maybe_auto_enable_after_free(tag: str):
        if SETTINGS.auto_enable_lots and cardinal_ref:
            def _run(t=tag):
                toggled = _toggle_fp_lots_for_tag(cardinal_ref, t, True)
                if toggled and tg_logs:
                    tg_logs.lots_auto_enabled(t, toggled)
            threading.Thread(target=_run, daemon=True).start()

    def acc_chpwd(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status == RentStatus.NO_GUARD:
            return answer(c, "ℹ️ Steam Guard удалён — автосмена пароля недоступна", True)
        chat_id = c.message.chat.id
        acc_id = acc.id
        detail_cb = f"{CBT.ACC_DETAIL}:{acc.id}"
        def _do():
            try:
                a = AccountRepo.get(acc_id)
                if not a:
                    send(chat_id, "❌ Аккаунт не найден")
                    return
                was_error = a.status == RentStatus.ERROR
                acc_tag = _ntag(a.tag)
                np = change_password_sync(a.mafile, a.password, a.id)
                if was_error:
                    AccountRepo.release(acc_id, np)
                    _maybe_auto_enable_after_free(acc_tag)
                    a = AccountRepo.get(acc_id)
                    login = a.login if a else "?"
                    send(chat_id,
                         f"✅ <code>{login}</code> восстановлен (🟢 FREE)\n"
                         f"∟ Новый пароль: <code>{np}</code>")
                else:
                    with _data_lock:
                        a = AccountRepo.get(acc_id)
                        if a:
                            a.password = np
                            _save_accounts()
                    send(chat_id, f"✅ Пароль <code>{a.login}</code> изменён:\n<code>{np}</code>")
            except Exception as e:
                logger.error(f"[AutoSteamRent] Смена пароля (TG): {e}")
                try:
                    send(chat_id, f"❌ Ошибка: {_safe_err(e)}")
                except Exception as e2:
                    logger.warning(f"[AutoSteamRent] Не удалось отправить ошибку в TG: {e2}")
        answer(c)
        edit(c.message, f"⏳ Смена пароля <code>{acc.login}</code>...", _back_kb(detail_cb))
        threading.Thread(target=_do, daemon=True).start()

    def acc_rmguard_confirm(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
            return answer(c, "❌ Сначала остановите аренду!", True)
        if acc.status == RentStatus.NO_GUARD:
            return answer(c, "ℹ️ Steam Guard уже удалён", True)
        mf = _normalize_mafile(acc.mafile if isinstance(acc.mafile, dict) else {})
        if not (mf.get("revocation_code") or "").strip():
            return answer(c, "❌ В maFile нет revocation_code (R-кода)", True)
        answer(c)
        kb = K(row_width=1)
        kb.add(
            B("✅ Да, убрать Steam Guard", None, f"{CBT.ACC_RMGUARD_DO}:{aid}"),
            B("❌ Отмена", None, f"{CBT.ACC_DETAIL}:{aid}"),
        )
        edit(
            c.message,
            f"⚠️ <b>Удалить мобильный Steam Guard?</b>\n\n"
            f"∟ Аккаунт: <code>{_html.escape(str(acc.login))}</code>\n"
            f"∟ Тег: <code>{_html.escape(str(acc.tag))}</code>\n\n"
            f"После отвязки аккаунт перейдёт в статус <code>NO_GUARD</code> (🔓), "
            f"<code>!code</code> и автосмена пароля для него перестанут работать.",
            kb,
        )

    def acc_rmguard_do(c):
        try:
            parts = c.data.split(":")
            aid = int(parts[1])
            scheme = int(parts[2]) if len(parts) >= 3 else STEAM_GUARD_SCHEME_NONE
        except (IndexError, ValueError):
            return answer(c, "❌ Неверные данные", True)
        if scheme not in (STEAM_GUARD_SCHEME_EMAIL, STEAM_GUARD_SCHEME_NONE):
            return answer(c, "❌ Неверный режим", True)
        with _data_lock:
            acc = AccountRepo.get(aid)
            if not acc:
                return answer(c, "❌ Не найден", True)
            if acc.status in (RentStatus.ACTIVE, RentStatus.BUSY):
                return answer(c, "❌ Сначала остановите аренду!", True)
            if acc.status == RentStatus.NO_GUARD:
                return answer(c, "ℹ️ Steam Guard уже удалён", True)
            with _rmguard_lock:
                if aid in _rmguard_accounts:
                    return answer(c, "⏳ Уже выполняется удаление Guard", True)
                _rmguard_accounts.add(aid)
            login_snap = acc.login
            pwd_snap = acc.password
            mf_snap = dict(acc.mafile) if isinstance(acc.mafile, dict) else {}

        chat_id = c.message.chat.id
        detail_cb = f"{CBT.ACC_DETAIL}:{aid}"

        def _do():
            try:
                remove_steam_guard_sync(mf_snap, pwd_snap, scheme=scheme, acc_id=aid)
                updated = AccountRepo.mark_guard_removed(aid, scheme)
                final_login = updated.login if updated else login_snap
                final_pwd = updated.password if updated else pwd_snap
                send(
                    chat_id,
                    f"✅ <b>Steam Guard удалён</b> (🔓 NO_GUARD)\n\n"
                    f"∟ Данные для продажи:\n"
                    f"<pre>{_html.escape(str(final_login))}:{_html.escape(str(final_pwd))}</pre>",
                    _back_kb(detail_cb),
                )
            except Exception as e:
                logger.error(f"[AutoSteamRent] Удаление Steam Guard ({login_snap}): {e}")
                try:
                    send(
                        chat_id,
                        f"❌ Не удалось удалить Steam Guard у <code>{_html.escape(str(login_snap))}</code>:\n"
                        f"<code>{_safe_err(e)}</code>",
                        _back_kb(detail_cb),
                    )
                except Exception as e2:
                    logger.warning(f"[AutoSteamRent] TG error send failed: {e2}")
            finally:
                with _rmguard_lock:
                    _rmguard_accounts.discard(aid)

        answer(c)
        edit(
            c.message,
            f"⏳ Удаление Steam Guard у <code>{_html.escape(str(login_snap))}</code>...",
            _back_kb(detail_cb),
        )
        threading.Thread(target=_do, daemon=True).start()

    def acc_rmguard_all_confirm(c):
        with _bulk_rmguard_lock:
            if _bulk_rmguard_running:
                return answer(c, "⏳ Массовое удаление уже выполняется", True)
        removable = AccountRepo.guard_removable_accounts()
        if not removable:
            return answer(c, "ℹ️ Нет подходящих аккаунтов (FREE / ERROR)", True)
        answer(c)
        kb = K(row_width=1)
        kb.add(
            B(f"✅ Да, убрать у всех ({len(removable)} шт.)", None, CBT.ACC_RMGUARD_ALL_DO),
            B("❌ Отмена", None, CBT.ACC_MENU),
        )
        edit(
            c.message,
            f"⚠️ <b>Массовое удаление Steam Guard</b>\n\n"
            f"∟ К обработке: <code>{len(removable)}</code> акк. (статусы <code>FREE</code> / <code>ERROR</code>)\n"
            f"∟ Активные аренды и <code>NO_GUARD</code> пропускаются.\n\n"
            f"Обработка идёт по очереди с паузой 4 сек. "
            f"В конце бот пришлёт сводку и готовый список <code>login:password</code>.",
            kb,
        )

    def acc_rmguard_all_stop(c):
        _bulk_rmguard_cancel.set()
        answer(c, "⏹ Останавливаю после текущего аккаунта...", True)

    def acc_rmguard_all_do(c):
        global _bulk_rmguard_running
        parts = c.data.split(":")
        if len(parts) >= 2:
            try:
                scheme = int(parts[1])
            except ValueError:
                return answer(c, "❌ Неверный режим", True)
            if scheme not in (STEAM_GUARD_SCHEME_EMAIL, STEAM_GUARD_SCHEME_NONE):
                return answer(c, "❌ Неверный режим", True)
        else:
            scheme = STEAM_GUARD_SCHEME_NONE
        removable = AccountRepo.guard_removable_accounts()
        if not removable:
            return answer(c, "ℹ️ Нет подходящих аккаунтов", True)
        with _bulk_rmguard_lock:
            if _bulk_rmguard_running:
                return answer(c, "⏳ Массовое удаление уже выполняется", True)
            _bulk_rmguard_running = True
            _bulk_rmguard_cancel.clear()

        acc_ids = [a.id for a in removable]
        chat_id = c.message.chat.id
        progress_mid = c.message.message_id
        total = len(acc_ids)
        stop_kb = K().add(B("⏹ Остановить", None, CBT.ACC_RMGUARD_ALL_STOP))

        answer(c)
        edit(
            c.message,
            f"⏳ <b>Массовое удаление Steam Guard</b>\n"
            f"∟ Прогресс: <code>0/{total}</code>",
            stop_kb,
        )

        def _on_progress(done, tot, ok_n, err_n, cur_login):
            try:
                bot.edit_message_text(
                    f"⏳ <b>Массовое удаление Steam Guard</b>\n"
                    f"∟ Прогресс: <code>{done}/{tot}</code>\n"
                    f"∟ ✅ Успешно: <code>{ok_n}</code> | ❌ Ошибок: <code>{err_n}</code>\n"
                    f"∟ Последний: <code>{_html.escape(str(cur_login))}</code>",
                    chat_id,
                    progress_mid,
                    reply_markup=stop_kb,
                    parse_mode="HTML",
                )
            except Exception:
                pass

        def _worker():
            global _bulk_rmguard_running
            try:
                ok_accs, errs, cancelled = _run_bulk_remove_guard(
                    acc_ids, scheme, _bulk_rmguard_cancel, on_progress=_on_progress, delay_sec=4.0,
                )
                summary_text = _format_bulk_rmguard_summary(
                    cancelled=cancelled,
                    scheme=scheme,
                    ok_count=len(ok_accs),
                    total=total,
                    errs=errs,
                )
                try:
                    send(chat_id, summary_text, _back_kb(CBT.ACC_MENU))
                except Exception as e_sum:
                    logger.error(f"[AutoSteamRent] Bulk RemoveGuard summary send failed: {e_sum}")
                if ok_accs:
                    chunks = _format_no_guard_export_chunks(ok_accs)
                    for idx_c, chunk in enumerate(chunks, 1):
                        title = (
                            f"📋 <b>Отвязанные аккаунты ({len(ok_accs)})</b>"
                            if len(chunks) == 1
                            else f"📋 <b>Отвязанные аккаунты (часть {idx_c}/{len(chunks)})</b>"
                        )
                        try:
                            send(chat_id, f"{title}\n{chunk}")
                        except Exception as e_exp:
                            logger.error(f"[AutoSteamRent] Bulk RemoveGuard export chunk {idx_c} failed: {e_exp}")
            except Exception as e:
                logger.error(f"[AutoSteamRent] Bulk RemoveGuard crash: {e}", exc_info=True)
                try:
                    send(chat_id, f"❌ Ошибка массовой отвязки: <code>{_safe_err(e)}</code>", _back_kb(CBT.ACC_MENU))
                except Exception:
                    pass
            finally:
                with _bulk_rmguard_lock:
                    _bulk_rmguard_running = False

        threading.Thread(target=_worker, name="asr-bulk-rmguard", daemon=True).start()

    def acc_export_noguard(c):
        ng_accs = AccountRepo.no_guard_accounts()
        if not ng_accs:
            return answer(c, "ℹ️ Нет аккаунтов без Steam Guard", True)
        answer(c)
        chunks = _format_no_guard_export_chunks(ng_accs)
        for idx_c, chunk in enumerate(chunks, 1):
            title = (
                f"📋 <b>Аккаунты без Steam Guard ({len(ng_accs)})</b>"
                if len(chunks) == 1
                else f"📋 <b>Аккаунты без Steam Guard (часть {idx_c}/{len(chunks)})</b>"
            )
            send(c.message.chat.id, f"{title}\n{chunk}", _back_kb(CBT.ACC_MENU) if idx_c == len(chunks) else None)

    def _games_kb(aid: int):
        kb = K(row_width=2)
        kb.add(
            B("🔄 Обновить", None, f"{CBT.ACC_GAMES_REFRESH}:{aid}"),
            B("⬅️ К аккаунту", None, f"{CBT.ACC_DETAIL}:{aid}"),
        )
        return kb

    def _start_fetch_games(c, aid: int):
        with _data_lock:
            acc = AccountRepo.get(aid)
            if not acc:
                return answer(c, "❌ Не найден", True)
            with _games_fetch_lock:
                if aid in _games_fetch_accounts:
                    return answer(c, "⏳ Уже загружаю список игр", True)
                _games_fetch_accounts.add(aid)
            login_snap = acc.login
            pwd_snap = acc.password
            mf_snap = dict(acc.mafile) if isinstance(acc.mafile, dict) else {}

        chat_id = c.message.chat.id
        detail_cb = f"{CBT.ACC_DETAIL}:{aid}"

        def _do_fetch_games():
            try:
                games = fetch_account_games_sync(mf_snap, pwd_snap, login=login_snap, acc_id=aid)
                updated = AccountRepo.set_games_cache(aid, games)
                final_login = updated.login if updated else login_snap
                upd_at = updated.games_updated_at if updated else _fmt(_now())
                chunks = _format_account_games_chunks(final_login, games, upd_at)
                for idx_c, chunk in enumerate(chunks, 1):
                    kb_out = _games_kb(aid) if idx_c == len(chunks) else None
                    try:
                        send(chat_id, chunk, kb_out)
                    except Exception as e_send:
                        logger.warning(f"[AutoSteamRent] Games chunk {idx_c} send failed: {e_send}")
            except Exception as e:
                logger.error(f"[AutoSteamRent] Загрузка игр ({login_snap}): {e}")
                try:
                    send(
                        chat_id,
                        f"❌ Не удалось загрузить игры для <code>{_html.escape(str(login_snap))}</code>:\n"
                        f"<code>{_safe_err(e)}</code>",
                        _games_kb(aid),
                    )
                except Exception as e2:
                    logger.warning(f"[AutoSteamRent] Games error send failed: {e2}")
            finally:
                with _games_fetch_lock:
                    _games_fetch_accounts.discard(aid)

        answer(c)
        edit(
            c.message,
            f"⏳ Загружаю список игр для <code>{_html.escape(str(login_snap))}</code>...",
            _back_kb(detail_cb),
        )
        threading.Thread(target=_do_fetch_games, name="asr-fetch-games", daemon=True).start()

    def acc_games(c):
        aid = _pid(c)
        with _data_lock:
            acc = AccountRepo.get(aid)
            if not acc:
                return answer(c, "❌ Не найден", True)
            has_cache = bool(acc.games_updated_at) or bool(acc.games_cache)
            login_snap = acc.login
            games_snap = list(acc.games_cache)
            upd_snap = acc.games_updated_at
        if not has_cache:
            return _start_fetch_games(c, aid)
        answer(c)
        chunks = _format_account_games_chunks(login_snap, games_snap, upd_snap)
        if len(chunks) == 1:
            edit(c.message, chunks[0], _games_kb(aid))
        else:
            edit(c.message, chunks[0])
            for idx_c, chunk in enumerate(chunks[1:], 2):
                kb_out = _games_kb(aid) if idx_c == len(chunks) else None
                send(c.message.chat.id, chunk, kb_out)

    def acc_games_refresh(c):
        aid = _pid(c)
        return _start_fetch_games(c, aid)

    def acc_extend_menu(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        kb = K(row_width=3)
        for h in [1, 2, 3, 6, 12, 24]:
            kb.add(B(f"+{h}ч", None, f"{CBT.ACC_EXTEND_DO}:{acc.id}:{h}"))
        kb.add(B("⬅️", None, f"{CBT.ACC_DETAIL}:{acc.id}"))
        edit(c.message, f"⏰ Продлить <code>{acc.login}</code>:", kb)

    def acc_extend_do(c):
        try:
            parts = c.data.split(":")
            aid, h = int(parts[1]), int(parts[2])
        except (IndexError, ValueError):
            return answer(c, "❌ Неверные данные", True)
        ne = AccountRepo.extend_rent(aid, h)
        acc = AccountRepo.get(aid)
        if ne:
            if acc and acc.owner_chat_id:
                _send_fp(card, acc.owner_chat_id, _tmpl(SETTINGS.messages.extended, hours=str(h), end_time=ne))
            edit(c.message, f"✅ <code>{acc.login if acc else aid}</code> +{h}ч\n∟ Окончание: <code>{ne}</code>",
                 _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))
        else:
            answer(c, "❌ Не удалось", True)

    def acc_reset(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status != RentStatus.ERROR:
            return answer(c, "ℹ️ Не в ERROR", True)
        acc_tag = _ntag(acc.tag)
        if acc.current_order:
            order = ORDERS.get(acc.current_order)
            if order and order.status not in (RentStatus.FINISHED, RentStatus.REFUND):
                order.update(status=RentStatus.FINISHED)
        AccountRepo.reset_to_free(aid)
        answer(c, f"✅ {acc.login} → FREE")
        acc = AccountRepo.get(aid)
        edit(c.message, _acc_text(acc), _acc_kb(acc))
        _maybe_auto_enable_after_free(acc_tag)

    def acc_edit_hours(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        _temp_storage[c.from_user.id] = {"ehrs_id": acc.id, "sel_hrs": list(acc.allowed_hours)}
        kb = _hours_kb(acc.allowed_hours, CBT.ACC_TOGGLE_HOUR,
                       f"{CBT.ACC_SAVE_HOURS}:{acc.id}", f"{CBT.ACC_DETAIL}:{acc.id}",
                       f"{CBT.ACC_HOURS_CUSTOM}:{acc.id}")
        edit(c.message,
             f"⏱ <b>Периоды для {acc.login}</b>\n\nВыберите (✅ = вкл):"
             + _hours_selection_hint(list(acc.allowed_hours)), kb)

    def acc_hours_custom_ask(c):
        aid = _pid(c)
        acc = AccountRepo.get(aid)
        if not acc:
            return answer(c, "❌ Не найден", True)
        answer(c)
        _temp_storage.setdefault(c.from_user.id, {})["ehrs_id"] = aid
        _ask_custom_hours(
            c.message.chat.id, c.from_user.id, States.ACC_CUSTOM_HOURS,
            f"⏱ <b>Свой период</b> · {acc.login}", f"{CBT.ACC_EDIT_HOURS}:{aid}")

    def acc_toggle_hour(c):
        h = _pid(c)
        d = _temp_storage.get(c.from_user.id, {})
        sel = d.get("sel_hrs", [])
        if h in sel:
            sel.remove(h)
        else:
            sel.append(h)
        aid = d.get("ehrs_id")
        acc = AccountRepo.get(aid) if aid else None
        kb = _hours_kb(sel, CBT.ACC_TOGGLE_HOUR, f"{CBT.ACC_SAVE_HOURS}:{aid}",
                       f"{CBT.ACC_DETAIL}:{aid}", f"{CBT.ACC_HOURS_CUSTOM}:{aid}")
        edit(c.message,
             f"⏱ <b>Периоды для {acc.login if acc else '?'}</b>\n\nВыберите (✅ = вкл):"
             + _hours_selection_hint(sel), kb)
        answer(c)

    def acc_save_hours(c):
        aid = _pid(c)
        sel = _temp_storage.get(c.from_user.id, {}).get("sel_hrs", [])
        if not sel:
            return answer(c, "❌ Выберите хотя бы один!", True)
        AccountRepo.update_allowed_hours(aid, sel)
        acc = AccountRepo.get(aid)
        if acc:
            edit(c.message, _acc_text(acc), _acc_kb(acc))
            answer(c, "✅ Сохранено!")
        else:
            answer(c, "❌ Не найден", True)

    def acc_set_pwd(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["sp_acc_id"] = acc.id
        answer(c)
        _ask(c.message.chat.id, c.from_user.id,
             States.SET_PWD,
             f"✏️ Введите новый пароль для <code>{acc.login}</code>:",
             _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))

    def _h_set_pwd(m):
        d = _temp_storage.get(m.from_user.id, {})
        aid = d.get("sp_acc_id")
        pwd = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if not aid:
            send(m.chat.id, "❌ Данные утеряны, начните заново", _main_kb())
            return
        if not pwd:
            send(m.chat.id, "❌ Пароль не может быть пустым", _main_kb())
            return
        acc_before = AccountRepo.get(aid)
        was_error = acc_before and acc_before.status == RentStatus.ERROR
        ok = AccountRepo.set_password(aid, pwd)
        acc = AccountRepo.get(aid)
        if ok and acc:
            msg = f"✅ Пароль для <code>{acc.login}</code> обновлён"
            if was_error:
                msg += "\n🟢 Аккаунт восстановлен (FREE)"
                _maybe_auto_enable_after_free(_ntag(acc.tag))
            send(m.chat.id, msg, _acc_kb(acc))
        else:
            send(m.chat.id, "❌ Не удалось обновить пароль", _main_kb())

    def acc_edit_mafile(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["em_acc_id"] = acc.id
        _temp_storage[c.from_user.id]["em_current_login"] = acc.login
        answer(c)
        _ask(c.message.chat.id, c.from_user.id,
             States.EDIT_MAFILE,
             f"🗂 Отправьте <b>.maFile</b> для <code>{acc.login}</code> файлом или JSON текстом:",
             _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))

    def _read_mafile_content(m):
        if m.content_type == 'document' and m.document:
            file_info = bot.get_file(m.document.file_id)
            file_bytes = bot.download_file(file_info.file_path)
            return file_bytes.decode('utf-8-sig')
        elif m.text:
            return m.text.strip()
        return None

    def _h_mafile_edit(m):
        if not tg.check_state(m.chat.id, m.from_user.id, States.EDIT_MAFILE):
            return
        d = _temp_storage.get(m.from_user.id, {})
        aid = d.get("em_acc_id")
        if not aid:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, "❌ Данные утеряны, начните заново", _main_kb())
            return
        try:
            content = _read_mafile_content(m)
        except Exception as e:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, f"❌ Ошибка чтения файла: {_safe_err(e)}", _main_kb())
            return
        if content is None:
            _cleanup_dialog(m.chat.id, m.from_user.id, None)
            send(m.chat.id, "❌ Отправьте .maFile файлом или JSON текстом", _main_kb())
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if not content.strip():
            send(m.chat.id, "❌ Файл пустой или не содержит текст", _main_kb())
            return
        try:
            mf = json.loads(content)
        except json.JSONDecodeError as e:
            send(m.chat.id, f"❌ Невалидный JSON: {_safe_err(e)}", _main_kb())
            return
        if not isinstance(mf, dict):
            send(m.chat.id, "❌ Неверный формат maFile. Ожидается JSON-объект.", _main_kb())
            return
        mf = _normalize_mafile(mf)
        missing = _validate_mafile(mf)
        if missing:
            send(m.chat.id,
                 f"❌ В maFile отсутствуют обязательные поля:\n<code>{', '.join(missing)}</code>",
                 _main_kb())
            return
        current_login = d.get("em_current_login", "")
        mafile_login = mf.get("account_name", "").strip()
        ok, err = AccountRepo.set_mafile(aid, mf)
        acc = AccountRepo.get(aid)
        if ok and acc:
            extra = ""
            if mafile_login and current_login and mafile_login.lower() != current_login.lower():
                extra += f"\nℹ️ Логин обновлён: <code>{acc.login}</code>"
            warn = _warn_mafile(mf)
            if warn:
                extra += f"\n⚠️ Нет полей для смены пароля/деавторизации: <code>{', '.join(warn)}</code>"
            send(m.chat.id, f"✅ maFile для <code>{acc.login}</code> обновлён{extra}", _acc_kb(acc))
        else:
            send(m.chat.id, f"❌ {err or 'Не удалось обновить maFile'}", _main_kb())

    def acc_manual_start(c):
        acc = AccountRepo.get(_pid(c))
        if not acc:
            return answer(c, "❌ Не найден", True)
        if acc.status not in (RentStatus.FREE, RentStatus.ERROR):
            return answer(c, "ℹ️ Не свободен", True)
        _temp_storage.setdefault(c.from_user.id, {})["man_id"] = acc.id
        answer(c)
        _ask(c.message.chat.id, c.from_user.id,
             States.MAN_BUYER,
             f"🤝 Ручная аренда <code>{acc.login}</code>\n\nВведите <b>ник покупателя</b>:",
             _back_kb(f"{CBT.ACC_DETAIL}:{acc.id}"))

    def _h_manual_buyer(m):
        _temp_storage.setdefault(m.from_user.id, {})["man_buyer"] = m.text.strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        kb = K(row_width=3)
        for h in ALL_PERIODS:
            kb.add(B(_period_label(h), None, f"{CBT.ACC_MANUAL_HOURS}:{h}"))
        send(m.chat.id, "Выберите <b>период</b>:", kb)

    def handle_manual_hours(c):
        h = _pid(c)
        d = _temp_storage.get(c.from_user.id, {})
        aid = d.get("man_id")
        if not aid:
            return answer(c, "❌ Начните заново", True)
        acc = AccountRepo.manual_assign(aid, d.get("man_buyer", "manual"), h)
        if acc:
            edit(c.message, f"✅ <code>{acc.login}</code> → <code>{acc.owner}</code> на {h}ч\n"
                            f"∟ Окончание: <code>{acc.rental_end}</code>",
                 _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))
        else:
            edit(c.message, "❌ Не удалось (занят?)", _back_kb(f"{CBT.ACC_DETAIL}:{aid}"))

    def start_add(c):
        answer(c)
        _temp_storage[c.from_user.id] = {}
        _ask(c.message.chat.id, c.from_user.id,
             States.LOGIN,
             "1️⃣ Введите <b>логин</b>:",
             _back_kb(CBT.ACC_MENU))

    def _h_login(m):
        if m.text.startswith("/"):
            return
        login = m.text.strip()
        _temp_storage.setdefault(m.from_user.id, {})["login"] = login
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        _ask(m.chat.id, m.from_user.id,
             States.PASS,
             "2️⃣ Введите <b>пароль</b>:",
             _back_kb(CBT.ACC_MENU))

    def _h_pass(m):
        _temp_storage.setdefault(m.from_user.id, {})["password"] = m.text.strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        _ask(m.chat.id, m.from_user.id,
             States.TAG,
             "3️⃣ Введите <b>тег</b>:",
             _back_kb(CBT.ACC_MENU))

    def _h_tag(m):
        d = _temp_storage.setdefault(m.from_user.id, {})
        d["tag"] = m.text.strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        _ask(m.chat.id, m.from_user.id,
             States.MAFILE,
             "4️⃣ Отправьте <b>.maFile</b> (файлом или JSON текстом):",
             _back_kb(CBT.ACC_MENU))

    def _h_acc_custom_hours(m):
        h = _parse_hours_input(m.text)
        if not h:
            send(m.chat.id,
                 f"❌ Укажите число от <code>{MIN_CUSTOM_HOURS}</code> до "
                 f"<code>{MAX_CUSTOM_HOURS}</code> (например <code>17</code>)",
                 _back_kb(CBT.ACC_MENU))
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        d = _temp_storage.setdefault(m.from_user.id, {})
        sel = d.get("sel_hrs", [])
        if h not in sel:
            sel.append(h)
            sel.sort()
        d["sel_hrs"] = sel
        aid = d.get("ehrs_id")
        acc = AccountRepo.get(aid) if aid else None
        if not aid or not acc:
            send(m.chat.id, "❌ Сессия устарела", _back_kb(CBT.ACC_MENU))
            return
        kb = _hours_kb(sel, CBT.ACC_TOGGLE_HOUR, f"{CBT.ACC_SAVE_HOURS}:{aid}",
                       f"{CBT.ACC_DETAIL}:{aid}", f"{CBT.ACC_HOURS_CUSTOM}:{aid}")
        send(m.chat.id,
             f"⏱ Период <b>{_period_label(h)}</b> добавлен."
             + _hours_selection_hint(sel),
             kb)

    def _h_mafile(m):
        if not tg.check_state(m.chat.id, m.from_user.id, States.MAFILE):
            return
        try:
            content = _read_mafile_content(m)
        except Exception as e:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, f"❌ Ошибка чтения файла: {_safe_err(e)}", _main_kb())
            return
        if content is None:
            _cleanup_dialog(m.chat.id, m.from_user.id, None)
            send(m.chat.id, "❌ Отправьте .maFile файлом или JSON текстом", _main_kb())
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if not content.strip():
            send(m.chat.id, "❌ Файл пустой или не содержит текст", _main_kb())
            return
        try:
            mf = json.loads(content)
        except json.JSONDecodeError as e:
            send(m.chat.id, f"❌ Невалидный JSON: {_safe_err(e)}", _main_kb())
            return
        if not isinstance(mf, dict):
            send(m.chat.id, "❌ Неверный формат maFile. Ожидается JSON-объект.", _main_kb())
            return
        mf = _normalize_mafile(mf)
        missing = _validate_mafile(mf)
        if missing:
            send(m.chat.id,
                 f"❌ В maFile отсутствуют обязательные поля:\n<code>{', '.join(missing)}</code>",
                 _main_kb())
            return
        d = _temp_storage.get(m.from_user.id, {})
        if "login" not in d:
            send(m.chat.id, "❌ Данные потеряны, начните заново", _main_kb())
            return
        mafile_login = mf.get("account_name", "").strip()
        entered_login = d["login"].strip()
        actual_login = mafile_login if mafile_login else entered_login
        ok, txt = AccountRepo.add(actual_login, d["password"], mf, d["tag"], [1])
        _invalidate_lots_cache()
        if ok:
            extra = ""
            if mafile_login and entered_login.lower() != mafile_login.lower():
                extra += f"\nℹ️ Использован логин из maFile: <code>{actual_login}</code>"
            warn = _warn_mafile(mf)
            if warn:
                extra += f"\n⚠️ Нет полей для смены пароля/деавторизации: <code>{', '.join(warn)}</code>"
            send(m.chat.id, f"✅ {txt}{extra}", _main_kb())
            if SETTINGS.auto_enable_lots and cardinal_ref:
                acc_tag = _ntag(d["tag"])
                def _auto_enable_add(tag=acc_tag):
                    toggled = _toggle_fp_lots_for_tag(cardinal_ref, tag, True)
                    if toggled and tg_logs:
                        tg_logs.lots_auto_enabled(tag, toggled)
                threading.Thread(target=_auto_enable_add, daemon=True).start()
        else:
            send(m.chat.id, f"❌ {txt}", _main_kb())

    def _lots_root_text(rent_by_tag: Dict[str, List[str]], extend_ids: List[str],
                        page: int, total_pages: int) -> str:
        auto_dis = "🟢 вкл" if SETTINGS.auto_disable_lots else "🔴 выкл"
        auto_en = "🟢 вкл" if SETTINGS.auto_enable_lots else "🔴 выкл"
        if not SETTINGS.lots:
            return (
                f"<b>🔗 Лоты</b>\n\n"
                f"<b>Авто-управление</b>\n"
                f"∟ Выкл при пустом складе: {auto_dis}\n"
                f"∟ Вкл при добавлении аккаунта: {auto_en}\n\n"
                f"Лоты не добавлены."
            )
        ext_line = f"∟ Продление: <code>{len(extend_ids)}</code> лот.\n" if extend_ids else ""
        page_line = f"∟ Страница: <code>{page + 1}</code>/<code>{total_pages}</code>\n"
        return (
            f"<b>🔗 Лоты</b>\n\n"
            f"<b>Авто-управление</b>\n"
            f"∟ Выкл при пустом складе: {auto_dis}\n"
            f"∟ Вкл при добавлении аккаунта: {auto_en}\n\n"
            f"<b>Категории</b> — тегов: <code>{len(rent_by_tag)}</code>, "
            f"лотов аренды: <code>{sum(len(v) for v in rent_by_tag.values())}</code>\n"
            f"{ext_line}{page_line}\n"
            f"<i>Выберите категорию. Статусы FunPay — внутри категории.</i>"
        )

    def _lots_folder_text(tag: str, lids: List[str], page: int, total_pages: int) -> str:
        free = AccountRepo.count_free(tag).get(_ntag(tag), 0)
        return (
            f"<b>📁 {_display_game_tag(tag)}</b>\n\n"
            f"Лотов: <code>{len(lids)}</code> · свободных акк.: <code>{free}</code>\n"
            f"Страница: <code>{page + 1}</code>/<code>{total_pages}</code>\n"
            f"∟ 🟢 включён  🔴 выключен  ⚪ нет данных\n\n"
            f"<i>🟢/🔴 — вкл/выкл всю категорию на FunPay.</i>"
        )

    def _lots_ext_text(extend_ids: List[str], page: int, total_pages: int) -> str:
        return (
            f"<b>🔄 Лоты продления</b>\n\n"
            f"Всего: <code>{len(extend_ids)}</code>\n"
            f"Страница: <code>{page + 1}</code>/<code>{total_pages}</code>\n"
            f"∟ 1 шт. = +1 ч к активной аренде"
        )

    def _append_lot_buttons(kb: K, fp_active: Dict[str, Optional[bool]], lids: List[str]) -> None:
        for lid in lids:
            lc = SETTINGS.get_lot(lid)
            if not lc:
                continue
            fp_icon = _fp_lot_icon(fp_active, lid)
            if lc.is_extend():
                n_link = len(_lot_rent_lot_ids(lc))
                btn = f"{fp_icon} #{lid} · продл. · {n_link} лот."
            else:
                match, total = _count_free_for_hours(lc.tag, lc.hours)
                free_note = f"{match}/{total}" if total else "0"
                btn = f"{fp_icon} #{lid} · {_period_label(lc.hours)} · {free_note} акк."
            kb.add(B(btn, None, f"{CBT.LOT_DETAIL}:{lid}"))

    def _append_tag_toggle_row(kb: K, tag: str, page: int = 0) -> None:
        kb.row(
            B("🟢 Вкл все", None, f"{CBT.LOT_TAG_ON}:{tag}:f:{page}"),
            B("🔴 Выкл все", None, f"{CBT.LOT_TAG_OFF}:{tag}:f:{page}"),
        )

    def _build_lots_root_kb(page: int) -> Tuple[K, int, int]:
        rent_by_tag, extend_ids = _lots_menu_layout()
        tags = sorted(rent_by_tag.keys())
        page_tags, page, total_pages = _lots_paginate(tags, page, LOTS_TAGS_PER_PAGE)
        kb = K(row_width=1)
        kb.row(B(f"{_is_on(SETTINGS.auto_disable_lots)} Авто-выкл при пустом складе",
                 None, f"{CBT.TOGGLE}:auto_disable_lots"))
        kb.row(B(f"{_is_on(SETTINGS.auto_enable_lots)} Авто-вкл при добавлении аккаунта",
                 None, f"{CBT.TOGGLE}:auto_enable_lots"))
        if SETTINGS.lots:
            kb.row(
                B("🔴 Выкл все", None, CBT.LOTS_DISABLE_ALL),
                B("🟢 Вкл все", None, CBT.LOTS_ENABLE_ALL),
            )
            for tag in page_tags:
                lids = rent_by_tag[tag]
                label = _tag_lots_summary(tag, lids)
                disp = _display_game_tag(tag)
                if len(disp) > 18:
                    disp = disp[:17] + "…"
                kb.add(B(f"📁 {disp} · {label}", None, f"{CBT.LOTS_BY_TAG}:{tag}:0"))
            _lots_append_pages(kb, page, total_pages, CBT.LOTS_PAGE)
            if extend_ids:
                kb.add(B(f"🔄 Продление ({len(extend_ids)})", None, f"{CBT.LOTS_EXT}:0"))
        kb.row(B("➕ Добавить лот", None, CBT.LOT_ADD))
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        return kb, page, total_pages

    def _build_lots_folder_kb(fp_active: Dict[str, Optional[bool]], tag: str,
                              lids: List[str], page: int) -> Tuple[K, int, int]:
        page_lids, page, total_pages = _lots_paginate(lids, page, LOTS_FOLDER_PER_PAGE)
        kb = K(row_width=1)
        _append_tag_toggle_row(kb, tag, page)
        _append_lot_buttons(kb, fp_active, page_lids)
        _lots_append_pages(kb, page, total_pages, f"{CBT.LOTS_BY_TAG}:{tag}")
        kb.add(B("⬅️ К категориям", None, CBT.LOTS))
        return kb, page, total_pages

    def _build_lots_ext_kb(fp_active: Dict[str, Optional[bool]], extend_ids: List[str],
                           page: int) -> Tuple[K, int, int]:
        page_lids, page, total_pages = _lots_paginate(extend_ids, page, LOTS_EXT_PER_PAGE)
        kb = K(row_width=1)
        _append_lot_buttons(kb, fp_active, page_lids)
        _lots_append_pages(kb, page, total_pages, CBT.LOTS_EXT)
        kb.add(B("⬅️ К категориям", None, CBT.LOTS))
        return kb, page, total_pages

    def _parse_cb_page(c, default: int = 0) -> int:
        parts = c.data.split(":")
        if parts and str(parts[-1]).isdigit():
            return int(parts[-1])
        return default

    def _parse_cb_tag(c) -> str:
        parts = c.data.split(":")
        return _ntag(parts[1]) if len(parts) >= 2 else ""

    def _refresh_lots_view(msg, *, view: str = "root", tag: str = "", page: int = 0):
        rent_by_tag, extend_ids = _lots_menu_layout()
        if view == "folder":
            lids = rent_by_tag.get(_ntag(tag), [])
            fp_active: Dict[str, Optional[bool]] = {}
            page_lids, page, total_pages = _lots_paginate(lids, page, LOTS_FOLDER_PER_PAGE)
            if page_lids and cardinal_ref:
                try:
                    fp_active = _get_fp_lots_active_for_lids(cardinal_ref, page_lids)
                except Exception:
                    pass
            kb, page, total_pages = _build_lots_folder_kb(fp_active, tag, lids, page)
            edit(msg, _lots_folder_text(tag, lids, page, total_pages), kb)
        elif view == "ext":
            fp_active = {}
            page_lids, page, total_pages = _lots_paginate(extend_ids, page, LOTS_EXT_PER_PAGE)
            if page_lids and cardinal_ref:
                try:
                    fp_active = _get_fp_lots_active_for_lids(cardinal_ref, page_lids)
                except Exception:
                    pass
            kb, page, total_pages = _build_lots_ext_kb(fp_active, extend_ids, page)
            edit(msg, _lots_ext_text(extend_ids, page, total_pages), kb)
        else:
            kb, page, total_pages = _build_lots_root_kb(page)
            edit(msg, _lots_root_text(rent_by_tag, extend_ids, page, total_pages), kb)

    def _lots_root_view(page: int = 0) -> Tuple[str, K, int, int]:
        rent_by_tag, extend_ids = _lots_menu_layout()
        kb, page, total_pages = _build_lots_root_kb(page)
        return _lots_root_text(rent_by_tag, extend_ids, page, total_pages), kb, page, total_pages

    def _reply_lots_menu(chat_id, header: str = ""):
        text, kb, _, _ = _lots_root_view(0)
        if header:
            text = f"{header}\n\n{text}"
        send(chat_id, text, kb)

    def _edit_lots_menu(msg, header: str = ""):
        text, kb, _, _ = _lots_root_view(0)
        if header:
            text = f"{header}\n\n{text}"
        edit(msg, text, kb)

    def open_lots(c):
        answer(c)
        page = _parse_cb_page(c) if c.data.startswith(f"{CBT.LOTS_PAGE}:") else 0
        kb, page, total_pages = _build_lots_root_kb(page)
        rent_by_tag, extend_ids = _lots_menu_layout()
        edit(c.message, _lots_root_text(rent_by_tag, extend_ids, page, total_pages), kb)

    def open_lots_by_tag(c):
        answer(c)
        tag = _parse_cb_tag(c)
        page = _parse_cb_page(c)
        rent_by_tag, _ = _lots_menu_layout()
        lids = rent_by_tag.get(tag, [])
        if not lids:
            return answer(c, "❌ Категория не найдена", True)
        fp_active: Dict[str, Optional[bool]] = {}
        page_lids, page, total_pages = _lots_paginate(lids, page, LOTS_FOLDER_PER_PAGE)
        kb, page, total_pages = _build_lots_folder_kb(fp_active, tag, lids, page)
        edit(c.message, _lots_folder_text(tag, lids, page, total_pages), kb)
        if not page_lids or not cardinal_ref:
            return
        msg = c.message

        def _load_icons():
            try:
                fresh = _get_fp_lots_active_for_lids(cardinal_ref, page_lids)
                edit(msg, _lots_folder_text(tag, lids, page, total_pages),
                     _build_lots_folder_kb(fresh, tag, lids, page)[0])
            except Exception as ex:
                logger.debug(f"[AutoSteamRent] folder icons: {ex}")

        threading.Thread(target=_load_icons, daemon=True).start()

    def open_lots_ext(c):
        answer(c)
        page = _parse_cb_page(c)
        _, extend_ids = _lots_menu_layout()
        if not extend_ids:
            return answer(c, "❌ Нет лотов продления", True)
        fp_active: Dict[str, Optional[bool]] = {}
        page_lids, page, total_pages = _lots_paginate(extend_ids, page, LOTS_EXT_PER_PAGE)
        kb, page, total_pages = _build_lots_ext_kb(fp_active, extend_ids, page)
        edit(c.message, _lots_ext_text(extend_ids, page, total_pages), kb)
        if not page_lids or not cardinal_ref:
            return
        msg = c.message

        def _load_icons():
            try:
                fresh = _get_fp_lots_active_for_lids(cardinal_ref, page_lids)
                edit(msg, _lots_ext_text(extend_ids, page, total_pages),
                     _build_lots_ext_kb(fresh, extend_ids, page)[0])
            except Exception as ex:
                logger.debug(f"[AutoSteamRent] ext icons: {ex}")

        threading.Thread(target=_load_icons, daemon=True).start()

    def lots_tag_toggle(c, enable: bool):
        parts = c.data.split(":")
        if len(parts) < 2:
            return answer(c, "❌", True)
        tag = _ntag(parts[1])
        tag_page = 0
        if len(parts) > 3 and parts[2] == "f" and str(parts[3]).isdigit():
            tag_page = int(parts[3])
        answer(c, f"⏳ {'Включаю' if enable else 'Выключаю'} «{_display_game_tag(tag)}»...")
        msg = c.message

        def _do():
            toggled = _toggle_fp_lots_for_tag(cardinal_ref, tag, enable)
            if toggled and tg_logs:
                if enable:
                    tg_logs.lots_auto_enabled(tag, toggled)
                else:
                    tg_logs.lots_auto_disabled(tag, toggled)
            note = (
                f"{'🟢 Включено' if enable else '🔴 Выключено'}: "
                f"<b>{_display_game_tag(tag)}</b> — <code>{len(toggled)}</code> лот."
            )
            if not toggled:
                note = f"ℹ️ «{_display_game_tag(tag)}»: нечего переключать"
            try:
                _refresh_lots_view(msg, view="folder", tag=tag, page=tag_page)
                bot.send_message(msg.chat.id, note, parse_mode="HTML")
            except Exception as ex:
                logger.debug(f"[AutoSteamRent] lots_tag_toggle: {ex}")
                send(msg.chat.id, note)

        threading.Thread(target=_do, daemon=True).start()

    def lots_tag_on(c):
        lots_tag_toggle(c, True)

    def lots_tag_off(c):
        lots_tag_toggle(c, False)

    def open_lot_detail(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        lot_url = FUNPAY_LOT_URL.format(lot_id=lid)
        free_match, free_total = _count_free_for_hours(lc.tag, lc.hours)
        try:
            fp_active = _get_fp_lot_active(cardinal_ref, lid)
        except Exception:
            fp_active = None
        if fp_active is True:
            active_str = "🟢 Включён"
        elif fp_active is False:
            active_str = "🔴 Выключен"
        else:
            active_str = "⚪ Нет данных"
        if lc.is_extend():
            period_line = "∟ Длительность: <code>по шт. в заказе</code> (1 шт. = +1 ч)\n"
            stock_line = ""
            linked = _lot_rent_lot_ids(lc)
            if linked:
                if len(linked) == 1:
                    rlc = SETTINGS.get_lot(linked[0])
                    tag_hint = f" · {rlc.tag}" if rlc and (rlc.tag or "").strip() else ""
                    stock_line = f"∟ Продлевает лот аренды: <code>#{linked[0]}</code>{tag_hint}\n"
                else:
                    stock_line = (
                        f"∟ Продлевает <code>{len(linked)}</code> лотов аренды: "
                        f"<code>{', '.join('#' + x for x in linked)}</code>\n"
                    )
            else:
                stock_line = "∟ ⚠️ Лоты аренды не привязаны (добавьте ниже)\n"
            tag_line = ""
        else:
            period_line = (
                f"∟ Пакет: <b>{_period_label(lc.hours)}</b> "
                f"(<code>1 шт. = 1 пакет</code>)\n"
            )
            stock_line = (
                f"∟ Свободных аккаунтов: <code>{free_match}</code> "
                f"на пакет <b>{_period_label(lc.hours)}</b> "
                f"(всего по тегу: <code>{free_total}</code>)\n"
            )
            tag_line = f"∟ Тег: <code>{lc.tag}</code>\n"
        text = (
            f"<b>🔗 Лот #{lid}</b>\n\n"
            f"∟ Тип: <code>{_lot_kind_label(lc.kind)}</code>\n"
            f"{tag_line}"
            f"{period_line}"
            f"{stock_line}"
            f"∟ Статус на FunPay: {active_str}\n"
            f"∟ Ссылка: {lot_url}"
        )
        kb = K(row_width=2)
        if lc.is_extend():
            kb.add(B("🔢 Изменить ID", None, f"{CBT.LOT_RENAME}:{lid}"))
        else:
            kb.add(
                B("✏️ Изменить тег", None, f"{CBT.LOT_EDIT}:{lid}"),
                B("📦 Пакет часов", None, f"{CBT.LOT_PKG_PICK}:{lid}"),
            )
            kb.add(B("🔢 Изменить ID", None, f"{CBT.LOT_RENAME}:{lid}"))
        toggle_lbl = "🔄 Сделать лотом продления" if not lc.is_extend() else "🎮 Сделать лотом аренды"
        kb.add(B(toggle_lbl, None, f"{CBT.LOT_TOGGLE_KIND}:{lid}"))
        if lc.is_extend():
            n_link = len(_lot_rent_lot_ids(lc))
            kb.add(B(f"🔗 Лоты аренды ({n_link})", None, f"{CBT.LOT_LINKS}:{lid}"))
        if fp_active is True:
            kb.add(B("🔴 Выключить на FunPay", None, f"{CBT.LOT_TOGGLE_FP}:{lid}:0"))
        elif fp_active is False:
            kb.add(B("🟢 Включить на FunPay", None, f"{CBT.LOT_TOGGLE_FP}:{lid}:1"))
        else:
            kb.add(B("⚡ Вкл/Выкл на FunPay", None, f"{CBT.LOT_TOGGLE_FP}:{lid}:toggle"))
        kb.add(B("🗑 Удалить", None, f"{CBT.LOT_DEL_CONFIRM}:{lid}"))
        kb.add(B("⬅️ К категориям", None, CBT.LOTS))
        edit(c.message, text, kb)

    def lot_rename(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        _temp_storage.setdefault(c.from_user.id, {})["rename_lot_old"] = lid
        answer(c)
        _ask(c.message.chat.id, c.from_user.id,
             States.LOT_RENAME,
             f"🔢 Текущий ID лота: <code>{lid}</code>\n\nВведите <b>новый ID лота</b>:",
             _back_kb(f"{CBT.LOT_DETAIL}:{lid}"))

    def _h_lot_rename(m):
        raw = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        old_id = _temp_storage.get(m.from_user.id, {}).get("rename_lot_old")
        if not old_id:
            send(m.chat.id, "❌ Данные утеряны, начните заново", _main_kb())
            return
        new_id = _extract_lot_id(raw)
        if not new_id:
            send(m.chat.id,
                 "❌ Не удалось распознать ID лота. Введите число или ссылку funpay.com/lots/offer?id=...",
                 _back_kb(f"{CBT.LOT_DETAIL}:{old_id}"))
            return
        if SETTINGS.has_lot(new_id):
            send(m.chat.id, f"❌ Лот с ID <code>{new_id}</code> уже существует",
                 _back_kb(f"{CBT.LOT_DETAIL}:{old_id}"))
            return
        ok = SETTINGS.rename_lot(old_id, new_id)
        if ok:
            _invalidate_lots_cache()
            send(m.chat.id,
                 f"✅ ID лота изменён: <code>{old_id}</code> → <code>{new_id}</code>",
                 _back_kb(f"{CBT.LOT_DETAIL}:{new_id}"))
        else:
            send(m.chat.id, "❌ Не удалось изменить ID лота", _back_kb(f"{CBT.LOT_DETAIL}:{old_id}"))

    def lot_del_confirm(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        text = (
            f"⚠️ <b>Удалить лот?</b>\n\n"
            f"∟ ID: <code>{lid}</code>\n"
            f"∟ Тег: <code>{lc.tag}</code>\n"
            f"∟ Период: <code>{_period_label(lc.hours)}</code>\n\n"
            f"❗ Это действие необратимо!"
        )
        kb = K(row_width=2)
        kb.add(
            B("✅ Да", None, f"{CBT.LOT_DEL_YES}:{lid}"),
            B("❌ Нет", None, f"{CBT.LOT_DEL_NO}:{lid}")
        )
        edit(c.message, text, kb)

    def lot_del_yes(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        name = f"#{lid} ({lc.tag})" if lc else f"#{lid}"
        SETTINGS.del_lot(lid)
        _invalidate_lots_cache()
        answer(c, f"✅ Лот {name} удалён")
        open_lots(c)

    def lot_del_no(c):
        lid = _p(c)
        answer(c, "❌ Удаление отменено")
        c.data = f"{CBT.LOT_DETAIL}:{lid}"
        open_lot_detail(c)

    def lot_edit(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        if lc.is_extend():
            c.data = f"{CBT.LOT_LINKS}:{lid}"
            open_lot_links(c)
            return
        _temp_storage.setdefault(c.from_user.id, {})["edit_lot_id"] = lid
        _temp_storage[c.from_user.id]["edit_lot_tag"] = lc.tag
        _temp_storage[c.from_user.id]["edit_lot_hrs"] = lc.hours
        tags = AccountRepo.all_tags()
        if not tags:
            return answer(c, "❌ Нет аккаунтов!", True)
        kb = K(row_width=2)
        for tag in tags:
            prefix = "✅ " if tag == lc.tag else ""
            kb.add(B(f"{prefix}{tag}", None, f"{CBT.LOT_EDIT_TAG}:{lid}:{tag}"))
        kb.add(B("⬅️ Назад", None, f"{CBT.LOT_DETAIL}:{lid}"))
        edit(c.message,
             f"✏️ <b>Изменить лот #{lid}</b>\n\n"
             f"Текущий тег: <code>{lc.tag}</code>\n\n"
             f"Выберите новый тег:", kb)

    def lot_edit_tag(c):
        try:
            parts = c.data.split(":")
            lid = parts[1]
            new_tag = _ntag(parts[2])
        except (IndexError, ValueError):
            return answer(c, "❌ Неверные данные", True)
        d = _temp_storage.setdefault(c.from_user.id, {})
        d["edit_lot_id"] = lid
        d["edit_lot_tag"] = new_tag
        lc = SETTINGS.get_lot(lid)
        cur_hrs = lc.hours if lc else 24
        kb = _package_hours_keyboard(
            cur_hrs, f"{CBT.LOT_EDIT_HRS}:{lid}", f"{CBT.LOT_EDIT_HRS_CUSTOM}:{lid}",
            f"{CBT.LOT_EDIT}:{lid}")
        edit(c.message,
             f"✏️ <b>Изменить лот #{lid}</b>\n\n"
             f"Тег: <code>{new_tag}</code>\n\n"
             f"📦 <b>Пакет часов</b> (1 шт. = 1 пакет):", kb)

    def lot_pkg_pick(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc or lc.is_extend():
            return answer(c, "❌ Лот не найден", True)
        kb = _package_hours_keyboard(
            lc.hours, f"{CBT.LOT_SET_PKG}:{lid}", f"{CBT.LOT_PKG_CUSTOM}:{lid}",
            f"{CBT.LOT_DETAIL}:{lid}")
        extra = ""
        if lc.hours not in ALL_PERIODS:
            extra = f"\n<i>Текущий свой пакет: {_period_label(lc.hours)}</i>"
        edit(c.message,
             f"📦 <b>Пакет часов</b> · лот <code>#{lid}</code>\n\n"
             f"Текущий: <b>{_period_label(lc.hours)}</b>{extra}\n"
             f"<i>1 шт. в заказе = 1 пакет; несколько шт. — пакеты суммируются.</i>",
             kb)

    def lot_pkg_custom_ask(c):
        lid = _p(c)
        if not SETTINGS.has_lot(lid):
            return answer(c, "❌ Лот не найден", True)
        d = _temp_storage.setdefault(c.from_user.id, {})
        d["lot_pkg_mode"] = "pkg_only"
        d["lot_pkg_lid"] = lid
        answer(c)
        _ask_custom_hours(
            c.message.chat.id, c.from_user.id, States.LOT_PACKAGE_HRS,
            f"📦 <b>Свой пакет</b> · лот <code>#{lid}</code>",
            f"{CBT.LOT_PKG_PICK}:{lid}")

    def lot_set_pkg(c):
        parts = c.data.split(":")
        lid = parts[1]
        new_hrs = int(parts[2])
        lc = SETTINGS.get_lot(lid)
        if not lc or lc.is_extend():
            return answer(c, "❌ Лот не найден", True)
        SETTINGS.set_lot(lid, lc.tag, new_hrs, kind=lc.kind)
        _invalidate_lots_cache()
        answer(c, f"✅ Пакет: {_period_label(new_hrs)}")
        c.data = f"{CBT.LOT_DETAIL}:{lid}"
        open_lot_detail(c)

    def lot_edit_hrs_custom_ask(c):
        parts = c.data.split(":")
        if len(parts) < 2:
            return answer(c, "❌", True)
        lid = parts[1]
        d = _temp_storage.setdefault(c.from_user.id, {})
        d["lot_pkg_mode"] = "edit_lot"
        d["edit_lot_id"] = lid
        d["edit_lot_tag"] = d.get("edit_lot_tag") or (SETTINGS.get_lot(lid).tag if SETTINGS.get_lot(lid) else "default")
        answer(c)
        _ask_custom_hours(
            c.message.chat.id, c.from_user.id, States.LOT_PACKAGE_HRS,
            f"✏️ <b>Свой пакет</b> · лот <code>#{lid}</code>",
            f"{CBT.LOT_EDIT}:{lid}")

    def _h_lot_package_hrs(m):
        h = _parse_hours_input(m.text)
        if not h:
            send(m.chat.id,
                 f"❌ Укажите число от <code>{MIN_CUSTOM_HOURS}</code> до "
                 f"<code>{MAX_CUSTOM_HOURS}</code>",
                 _back_kb(CBT.LOTS))
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        d = _temp_storage.get(m.from_user.id, {})
        mode = d.get("lot_pkg_mode")
        lbl = _period_label(h)

        if mode == "add_lot":
            lid = d.get("lot_id")
            tag = d.get("lot_tag", "default")
            if not lid:
                send(m.chat.id, "❌ Данные утеряны", _back_kb(CBT.LOTS))
                return
            SETTINGS.set_lot(str(lid), tag, h, kind=LOT_KIND_RENT)
            _invalidate_lots_cache()
            _reply_lots_menu(
                m.chat.id,
                f"✅ Лот аренды <code>#{lid}</code> → <code>{tag}</code>\n"
                f"📦 Пакет: <b>{lbl}</b> (1 шт. = 1 пакет)",
            )
            return

        if mode == "edit_lot":
            lid = d.get("edit_lot_id")
            new_tag = d.get("edit_lot_tag", "default")
            lc = SETTINGS.get_lot(lid) if lid else None
            kind = lc.kind if lc else LOT_KIND_RENT
            rids = _lot_rent_lot_ids(lc) if lc and lc.is_extend() else None
            if not lid:
                send(m.chat.id, "❌ Данные утеряны", _main_kb())
                return
            SETTINGS.set_lot(lid, new_tag, h, kind=kind, rent_lot_ids=rids)
            _invalidate_lots_cache()
            send(m.chat.id, f"✅ Лот обновлён · пакет <b>{lbl}</b>", _main_kb())
            return

        if mode == "pkg_only":
            lid = d.get("lot_pkg_lid")
            lc = SETTINGS.get_lot(lid) if lid else None
            if not lc or lc.is_extend():
                send(m.chat.id, "❌ Лот не найден", _main_kb())
                return
            SETTINGS.set_lot(lid, lc.tag, h, kind=lc.kind)
            _invalidate_lots_cache()
            kb = K().add(B("⬅️ К лоту", None, f"{CBT.LOT_DETAIL}:{lid}"))
            send(m.chat.id, f"✅ Пакет лота <code>#{lid}</code>: <b>{lbl}</b>", kb)
            return

        send(m.chat.id, "❌ Сессия утеряна, повторите из меню лотов", _back_kb(CBT.LOTS))

    def lot_edit_hrs(c):
        parts = c.data.split(":")
        lid = parts[1]
        new_hrs = int(parts[2])
        d = _temp_storage.get(c.from_user.id, {})
        new_tag = d.get("edit_lot_tag", "default")
        lc = SETTINGS.get_lot(lid)
        kind = lc.kind if lc else LOT_KIND_RENT
        rids = _lot_rent_lot_ids(lc) if lc and lc.is_extend() else None
        SETTINGS.set_lot(lid, new_tag, new_hrs, kind=kind, rent_lot_ids=rids)
        _invalidate_lots_cache()
        answer(c, "✅ Лот обновлён!")
        c.data = f"{CBT.LOT_DETAIL}:{lid}"
        open_lot_detail(c)

    def lot_toggle_fp(c):
        parts = c.data.split(":")
        lid = parts[1]
        action = parts[2] if len(parts) > 2 else "toggle"
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        try:
            lf = cardinal_ref.account.get_lot_fields(int(lid))
            if action == "toggle":
                lf.active = not lf.active
            else:
                lf.active = bool(int(action))
            cardinal_ref.account.save_lot(lf)
            _invalidate_lots_cache()
            state = "🟢 включён" if lf.active else "🔴 выключен"
            answer(c, f"✅ Лот #{lid} {state}")
        except Exception as e:
            answer(c, f"❌ Ошибка: {_safe_err(e)}", True)
            return
        c.data = f"{CBT.LOT_DETAIL}:{lid}"
        open_lot_detail(c)

    def lots_disable_all(c):
        answer(c)
        edit(c.message, "⏳ Выключаю лоты на FunPay...", _back_kb(CBT.LOTS))
        chat_id = c.message.chat.id
        def _do():
            tags = list({_ntag((SETTINGS.get_lot(lid) or LotConfig(tag="default", hours=24)).tag)
                         for lid in SETTINGS.lots})
            total = []
            for tag in tags:
                total.extend(_toggle_fp_lots_for_tag(cardinal_ref, tag, False))
            if total and tg_logs:
                tg_logs.lots_auto_disabled("all", total)
            send(chat_id, f"🔴 Выключено лотов: {len(total)}" if total else "ℹ️ Нечего выключать")
        threading.Thread(target=_do, daemon=True).start()

    def lots_enable_all(c):
        answer(c)
        edit(c.message, "⏳ Включаю лоты на FunPay...", _back_kb(CBT.LOTS))
        chat_id = c.message.chat.id
        def _do():
            tags = list({_ntag((SETTINGS.get_lot(lid) or LotConfig(tag="default", hours=24)).tag)
                         for lid in SETTINGS.lots})
            total = []
            for tag in tags:
                total.extend(_toggle_fp_lots_for_tag(cardinal_ref, tag, True))
            if total and tg_logs:
                tg_logs.lots_auto_enabled("all", total)
            send(chat_id, f"🟢 Включено лотов: {len(total)}" if total else "ℹ️ Нечего включать")
        threading.Thread(target=_do, daemon=True).start()

    def lot_add(c):
        answer(c)
        kb = K(row_width=1)
        kb.add(B("🎮 Лот аренды (выдача аккаунта)", None, f"{CBT.LOT_ADD_KIND}:{LOT_KIND_RENT}"))
        kb.add(B("🔄 Лот продления (шт. = +часы)", None, f"{CBT.LOT_ADD_KIND}:{LOT_KIND_EXTEND}"))
        kb.add(B("⬅️ Назад", None, CBT.LOTS))
        edit(c.message,
             "<b>➕ Добавить лот</b>\n\n"
             "<b>Аренда</b> — выдаёт аккаунт, на лот задаётся <b>пакет часов</b> "
             "(4 ч, 6 ч, 12 ч…), 1 шт. = 1 пакет.\n"
             "<b>Продление</b> — только +часы к активной аренде, привязка к лотам аренды "
             "(тег не нужен).",
             kb)

    def lot_add_kind(c):
        kind = _ntag(_p(c))
        if kind not in (LOT_KIND_RENT, LOT_KIND_EXTEND):
            return answer(c, "❌ Неверный тип", True)
        d = _temp_storage.setdefault(c.from_user.id, {})
        d["lot_add_kind"] = kind
        answer(c)
        if kind == LOT_KIND_EXTEND:
            prompt = (
                "Введите <b>ID лота продления</b> или ссылку:\n\n"
                "<i>Далее привяжите один или несколько лотов аренды.</i>"
            )
        else:
            prompt = "Введите <b>ID лота аренды</b> или ссылку на лот:"
        _ask(c.message.chat.id, c.from_user.id, States.LOT_ID, prompt, _back_kb(CBT.LOTS))

    def _h_lot_id(m):
        raw = (m.text or "").strip()
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        lot_id = _extract_lot_id(raw)
        if not lot_id:
            send(m.chat.id,
                 "❌ Не удалось распознать ID лота. Введите число или ссылку funpay.com/lots/offer?id=...",
                 _back_kb(CBT.LOTS))
            return
        if SETTINGS.has_lot(lot_id):
            send(m.chat.id, f"❌ Лот <code>{lot_id}</code> уже добавлен", _back_kb(CBT.LOTS))
            return
        d = _temp_storage.setdefault(m.from_user.id, {})
        kind = d.get("lot_add_kind", LOT_KIND_RENT)
        d["lot_id"] = lot_id
        if kind == LOT_KIND_EXTEND:
            SETTINGS.set_lot(str(lot_id), "", 1, kind=LOT_KIND_EXTEND, rent_lot_ids=[])
            _invalidate_lots_cache()
            kb = K()
            kb.add(B("🔗 Привязать лоты аренды", None, f"{CBT.LOT_LINKS}:{lot_id}"))
            kb.add(B("⬅️ К списку лотов", None, CBT.LOTS))
            send(m.chat.id,
                 f"✅ Лот продления <code>#{lot_id}</code> добавлен.\n\n"
                 f"Привяжите лоты аренды, которые он продлевает:",
                 kb)
            return
        tags = AccountRepo.all_tags()
        if not tags:
            send(m.chat.id, "❌ Сначала добавьте аккаунты!", _back_kb(CBT.LOTS))
            return
        kb = K()
        for tag in tags:
            kb.add(B(tag, None, f"{CBT.LOT_TAG}:{tag}"))
        kb.add(B("⬅️ Назад", None, CBT.LOTS))
        send(m.chat.id, f"Лот <code>#{lot_id}</code> — выберите <b>тег</b> игры:", kb)

    def lot_tag(c):
        tag = _ntag(_p(c))
        d = _temp_storage.setdefault(c.from_user.id, {})
        d["lot_tag"] = tag
        d["lot_kind"] = LOT_KIND_RENT
        lid = d.get("lot_id")
        if not lid:
            return answer(c, "❌ Данные утеряны", True)
        kb = _package_hours_keyboard(
            24, f"{CBT.LOT_HRS}", f"{CBT.LOT_HRS_CUSTOM}:{lid}", CBT.LOTS)
        edit(c.message,
             f"Лот <code>#{lid}</code> · тег <code>{tag}</code>\n\n"
             f"📦 <b>Пакет часов</b> на этот лот (1 шт. в заказе = 1 пакет):", kb)

    def lot_hrs_custom_ask(c):
        lid = _p(c)
        d = _temp_storage.setdefault(c.from_user.id, {})
        if not d.get("lot_id") or str(d.get("lot_id")) != str(lid):
            return answer(c, "❌ Данные утеряны", True)
        d["lot_pkg_mode"] = "add_lot"
        answer(c)
        _ask_custom_hours(
            c.message.chat.id, c.from_user.id, States.LOT_PACKAGE_HRS,
            f"📦 <b>Свой пакет</b> · лот <code>#{lid}</code>",
            CBT.LOTS)

    def lot_kind_pick(c):
        """Совместимость со старыми кнопками; новый поток — LOT_ADD_KIND."""
        kind = _ntag(_p(c))
        d = _temp_storage.get(c.from_user.id, {})
        lid = d.get("lot_id")
        tag = d.get("lot_tag", "default")
        if not lid:
            return answer(c, "❌ Данные утеряны", True)
        if kind == LOT_KIND_EXTEND:
            SETTINGS.set_lot(str(lid), "", 1, kind=LOT_KIND_EXTEND, rent_lot_ids=[])
            _invalidate_lots_cache()
            c.data = f"{CBT.LOT_LINKS}:{lid}"
            open_lot_links(c)
            return
        d["lot_kind"] = LOT_KIND_RENT
        kb = _package_hours_keyboard(
            24, f"{CBT.LOT_HRS}", f"{CBT.LOT_HRS_CUSTOM}:{lid}", CBT.LOTS)
        edit(c.message,
             f"Тег: <code>{tag}</code>\n\n"
             f"📦 <b>Пакет часов</b> (1 шт. = 1 пакет):", kb)

    def _rent_lots_for_link_picker(ext_lid: str):
        out = []
        for rlid in SETTINGS.lots:
            if str(rlid) == str(ext_lid):
                continue
            rlc = SETTINGS.get_lot(rlid)
            if rlc and not _lot_is_extend_offer(cardinal_ref, str(rlid), rlc):
                out.append((str(rlid), rlc))
        return out

    def _link_rent_grouped(ext_lid: str, *, linked: Optional[bool] = None
                           ) -> Dict[str, List[Tuple[str, LotConfig]]]:
        """Лоты аренды для привязки, сгруппированные по тегу. linked=True/False/None."""
        lc = SETTINGS.get_lot(ext_lid)
        linked_set = set(_lot_rent_lot_ids(lc)) if lc else set()
        by_tag: Dict[str, List[Tuple[str, LotConfig]]] = defaultdict(list)
        for rlid, rlc in _rent_lots_for_link_picker(ext_lid):
            is_linked = rlid in linked_set
            if linked is True and not is_linked:
                continue
            if linked is False and is_linked:
                continue
            by_tag[_ntag(rlc.tag)].append((rlid, rlc))
        return dict(by_tag)

    def open_lot_links(c):
        ext_lid = _p(c)
        lc = SETTINGS.get_lot(ext_lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        linked = _lot_rent_lot_ids(lc)
        lines = [
            f"<b>🔗 Лоты аренды для продления</b>\n",
            f"Лот продления: <code>#{ext_lid}</code>\n",
            f"1 шт. в заказе = +1 ч к активной аренде.\n",
        ]
        linked_by_tag = _link_rent_grouped(ext_lid, linked=True)
        if linked_by_tag:
            lines.append("<b>Привязано по категориям:</b>")
            for tag in sorted(linked_by_tag.keys()):
                ids = ", ".join(f"#{rid}" for rid, _ in linked_by_tag[tag])
                lines.append(f"∟ <b>{_display_game_tag(tag)}</b>: {ids}")
        else:
            lines.append("<i>Нет привязанных лотов — добавьте ниже.</i>")
        kb = K(row_width=1)
        for tag in sorted(linked_by_tag.keys()):
            n = len(linked_by_tag[tag])
            disp = _display_game_tag(tag)
            if len(disp) > 16:
                disp = disp[:15] + "…"
            kb.add(B(f"📁 {disp} ({n})", None, f"{CBT.LOT_LINKS_TAG}:{ext_lid}:{tag}"))
        unlinked_by_tag = _link_rent_grouped(ext_lid, linked=False)
        if unlinked_by_tag:
            kb.add(B("➕ Добавить лот аренды", None, f"{CBT.LOT_EDIT_LINK}:{ext_lid}"))
        kb.add(B("⬅️ К лоту", None, f"{CBT.LOT_DETAIL}:{ext_lid}"))
        edit(c.message, "\n".join(lines), kb)

    def open_lot_links_tag(c):
        """Привязанные лоты одной категории — отвязка."""
        parts = c.data.split(":")
        if len(parts) < 3:
            return answer(c, "❌", True)
        ext_lid, tag = parts[1], _ntag(parts[2])
        lc = SETTINGS.get_lot(ext_lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        linked_by_tag = _link_rent_grouped(ext_lid, linked=True)
        items = linked_by_tag.get(tag, [])
        if not items:
            return answer(c, "❌ Категория пуста", True)
        lines = [
            f"<b>📁 {_display_game_tag(tag)}</b>\n",
            f"Лот продления: <code>#{ext_lid}</code>\n",
            f"Привязано: <code>{len(items)}</code>\n\n"
            f"<i>Нажмите ❌ чтобы отвязать лот.</i>",
        ]
        kb = K(row_width=1)
        for rlid, rlc in items:
            kb.add(B(f"❌ #{rlid} · {_period_label(rlc.hours)}",
                     None, f"{CBT.LOT_LINK_REM}:{ext_lid}:{rlid}"))
        kb.add(B("⬅️ К привязкам", None, f"{CBT.LOT_LINKS}:{ext_lid}"))
        edit(c.message, "\n".join(lines), kb)

    def lot_link_rent(c):
        parts = c.data.split(":")
        if len(parts) < 3:
            return answer(c, "❌ Неверные данные", True)
        ext_lid, rent_lid = parts[1], parts[2]
        if not SETTINGS.get_lot(ext_lid):
            return answer(c, "❌ Лот продления не найден", True)
        if SETTINGS.add_extend_rent_link(ext_lid, rent_lid):
            answer(c, f"✅ Привязан #{rent_lid}")
        else:
            answer(c, "⚠️ Уже привязан или ошибка")
        _invalidate_lots_cache()
        c.data = f"{CBT.LOT_LINKS}:{ext_lid}"
        open_lot_links(c)

    def lot_link_remove(c):
        parts = c.data.split(":")
        if len(parts) < 3:
            return answer(c, "❌ Неверные данные", True)
        ext_lid, rent_lid = parts[1], parts[2]
        if SETTINGS.remove_extend_rent_link(ext_lid, rent_lid):
            answer(c, f"✅ Отвязан #{rent_lid}")
        else:
            answer(c, "❌ Не привязан")
        _invalidate_lots_cache()
        c.data = f"{CBT.LOT_LINKS}:{ext_lid}"
        open_lot_links(c)

    def lot_edit_link(c):
        """Каталог категорий для добавления лота аренды."""
        parts = c.data.split(":")
        ext_lid = parts[1] if len(parts) >= 2 else _p(c)
        lc = SETTINGS.get_lot(ext_lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        unlinked_by_tag = _link_rent_grouped(ext_lid, linked=False)
        if not unlinked_by_tag:
            return answer(c, "✅ Все лоты аренды уже привязаны", True)
        kb = K(row_width=1)
        for tag in sorted(unlinked_by_tag.keys()):
            n = len(unlinked_by_tag[tag])
            disp = _display_game_tag(tag)
            if len(disp) > 18:
                disp = disp[:17] + "…"
            kb.add(B(f"📁 {disp} ({n})", None, f"{CBT.LOT_LINK_PICK}:{ext_lid}:{tag}:0"))
        kb.add(B("⬅️ К привязкам", None, f"{CBT.LOT_LINKS}:{ext_lid}"))
        edit(c.message,
             f"<b>➕ Добавить лот аренды</b>\n\n"
             f"Продление: <code>#{ext_lid}</code>\n\n"
             f"Выберите <b>категорию (игру)</b>:", kb)

    def open_lot_link_pick(c):
        """Лоты одной категории для привязки к продлению."""
        parts = c.data.split(":")
        if len(parts) < 4:
            return answer(c, "❌", True)
        ext_lid, tag = parts[1], _ntag(parts[2])
        page = int(parts[3]) if parts[3].isdigit() else 0
        lc = SETTINGS.get_lot(ext_lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        unlinked_by_tag = _link_rent_grouped(ext_lid, linked=False)
        items = unlinked_by_tag.get(tag, [])
        if not items:
            return answer(c, "❌ Нет лотов в категории", True)
        page_items, page, total_pages = _lots_paginate(items, page, LOTS_FOLDER_PER_PAGE)
        lines = [
            f"<b>📁 {_display_game_tag(tag)}</b>\n",
            f"Продление: <code>#{ext_lid}</code>\n",
            f"Доступно: <code>{len(items)}</code> · "
            f"стр. <code>{page + 1}</code>/<code>{total_pages}</code>\n\n"
            f"<i>Выберите лот для привязки:</i>",
        ]
        kb = K(row_width=1)
        for rlid, rlc in page_items:
            kb.add(B(f"➕ #{rlid} · {_period_label(rlc.hours)}",
                     None, f"{CBT.LOT_LINK_RENT}:{ext_lid}:{rlid}"))
        _lots_append_pages(kb, page, total_pages, f"{CBT.LOT_LINK_PICK}:{ext_lid}:{tag}")
        kb.add(B("⬅️ К категориям", None, f"{CBT.LOT_EDIT_LINK}:{ext_lid}"))
        edit(c.message, "\n".join(lines), kb)

    def lot_toggle_kind(c):
        lid = _p(c)
        lc = SETTINGS.get_lot(lid)
        if not lc:
            return answer(c, "❌ Лот не найден", True)
        new_kind = LOT_KIND_EXTEND if not lc.is_extend() else LOT_KIND_RENT
        rids = _lot_rent_lot_ids(lc) if new_kind == LOT_KIND_EXTEND else []
        tag = lc.tag if new_kind == LOT_KIND_RENT else ""
        SETTINGS.set_lot(lid, tag, lc.hours if new_kind == LOT_KIND_RENT else 1,
                         kind=new_kind, rent_lot_ids=rids)
        _invalidate_lots_cache()
        answer(c, f"✅ Тип: {_lot_kind_label(new_kind)}")
        c.data = f"{CBT.LOT_DETAIL}:{lid}"
        open_lot_detail(c)

    def lot_hours(c):
        h = _pid(c)
        d = _temp_storage.get(c.from_user.id, {})
        lid = d.get("lot_id")
        tag = d.get("lot_tag", "default")
        kind = d.get("lot_kind", LOT_KIND_RENT)
        if lid:
            SETTINGS.set_lot(str(lid), tag, h, kind=kind)
            _invalidate_lots_cache()
        _edit_lots_menu(
            c.message,
            f"✅ Лот аренды <code>{lid}</code> → <code>{tag}</code>\n"
            f"📦 Пакет: <b>{_period_label(h)}</b> (1 шт. = 1 пакет)",
        )

    def open_reviews(c):
        rules = SETTINGS.get_review_rules()
        kb = K(row_width=1)
        for r in rules:
            kb.add(B(f"🎁 {_review_rule_label(r)} ❌", None, f"{CBT.REV_DEL}:{r.rent_hours}"))
        kb.add(B("➕ Добавить правило", None, CBT.REV_ADD))
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        txt = (
            "<b>⭐️ Бонусы за отзывы</b>\n\n"
            "<i>Ступени по <b>пакету лота</b> (1 шт. = 1 пакет), "
            "не по сумме часов в заказе.</i>\n"
            "<i>Пример: пакет 12 ч, заказ 2 шт. (24 ч) → бонус как у 12 ч.</i>\n\n"
        )
        if rules:
            txt += "<b>Правила</b> (нажмите ❌ для удаления):\n"
            txt += "".join(f"∟ {_review_rule_label(r)}\n" for r in rules)
        else:
            txt += "Правил нет — добавьте ниже."
        edit(c.message, txt, kb)

    def rev_add(c):
        answer(c)
        edit(c.message,
             "<b>➕ Правило бонуса за отзыв</b>\n\n"
             "<b>Шаг 1.</b> Порог: минимальный <b>пакет лота</b> в часах.\n"
             "<i>Например: от 12 ч пакета → бонус +4 ч.</i>",
             _review_threshold_keyboard(CBT.REVS))

    def rev_thresh_custom_ask(c):
        answer(c)
        _ask(c.message.chat.id, c.from_user.id, States.REV_RULE_THRESH,
             f"<b>Свой порог пакета</b>\n\n"
             f"Введите часы (<code>{MIN_CUSTOM_HOURS}</code>–<code>{MAX_CUSTOM_HOURS}</code>):\n"
             f"<i>1, 12, 168, неделя, месяц, 720</i>",
             _back_kb(CBT.REV_ADD))

    def _h_rev_rule_thresh(m):
        h = _parse_hours_input(m.text)
        if not h:
            send(m.chat.id,
                 f"❌ Укажите число от <code>{MIN_CUSTOM_HOURS}</code> до "
                 f"<code>{MAX_CUSTOM_HOURS}</code> (например <code>12</code>, <code>месяц</code>)",
                 _back_kb(CBT.REV_ADD))
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        _temp_storage.setdefault(m.from_user.id, {})["rev_rh"] = h
        send(m.chat.id,
             f"<b>Шаг 2.</b> Бонус за отзыв при пакете ≥ <b>{_period_label(h)}</b>:",
             _review_bonus_keyboard(h, CBT.REVS))

    def rev_hours(c):
        parts = c.data.split(":")
        if len(parts) < 2:
            return answer(c, "❌", True)
        h = int(parts[1])
        _temp_storage.setdefault(c.from_user.id, {})["rev_rh"] = h
        answer(c)
        edit(c.message,
             f"<b>Шаг 2.</b> Бонус при пакете ≥ <b>{_period_label(h)}</b>:",
             _review_bonus_keyboard(h, CBT.REV_ADD))

    def rev_bonus_custom_ask(c):
        parts = c.data.split(":")
        if len(parts) < 2:
            return answer(c, "❌", True)
        rh = int(parts[1])
        _temp_storage.setdefault(c.from_user.id, {})["rev_rh"] = rh
        answer(c)
        _ask(c.message.chat.id, c.from_user.id, States.REV_RULE_BONUS,
             f"<b>Свой бонус</b> (пакет ≥ <b>{_period_label(rh)}</b>)\n\n"
             f"Введите часы бонуса (<code>{MIN_CUSTOM_HOURS}</code>–<code>{MAX_CUSTOM_HOURS}</code>):",
             _back_kb(f"{CBT.REV_HRS}:{rh}"))

    def _h_rev_rule_bonus(m):
        bh = _parse_hours_input(m.text)
        if not bh:
            send(m.chat.id,
                 f"❌ Укажите число от <code>{MIN_CUSTOM_HOURS}</code> до "
                 f"<code>{MAX_CUSTOM_HOURS}</code>",
                 _back_kb(CBT.REV_ADD))
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        rh = _temp_storage.get(m.from_user.id, {}).get("rev_rh", 1)
        SETTINGS.add_review_rule(int(rh), float(bh))
        rule = ReviewRule(rent_hours=int(rh), bonus_hours=float(bh))
        kb = K().add(B("⭐️ К правилам", None, CBT.REVS))
        send(m.chat.id, f"✅ Правило: {_review_rule_label(rule)}", kb)

    def rev_bonus(c):
        parts = c.data.split(":")
        if len(parts) < 3:
            return answer(c, "❌", True)
        rh, bh = int(parts[1]), float(parts[2])
        SETTINGS.add_review_rule(rh, bh)
        answer(c, f"✅ {_review_rule_label(ReviewRule(rent_hours=rh, bonus_hours=bh))}")
        c.data = CBT.REVS
        open_reviews(c)

    def rev_del(c):
        SETTINGS.del_review_rule(_pid(c))
        open_reviews(c)

    def open_notifs(c):
        kb = K(row_width=1)
        for attr, label in [("notification_order_completed", "Выдача"),
                            ("notification_error", "Ошибки"),
                            ("notification_refund", "Возвраты"),
                            ("notification_rent_expired", "Аренда истекла")]:
            kb.add(B(f"{_is_on(getattr(SETTINGS, attr))} {label}", None, f"{CBT.TOGGLE}:{attr}"))
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        edit(c.message, "<b>🔔 Уведомления</b>", kb)

    def _code_cfg_text() -> str:
        ban_m = int(getattr(SETTINGS, "code_limit_ban_cooldown", 600) // 60)
        return (
            "<b>🔑 Лимит !code</b>\n\n"
            f"∟ Запросов за одну аренду: <code>{SETTINGS.code_max_per_rent}</code>\n"
            f"∟ Пауза между запросами: <code>{int(SETTINGS.code_request_cooldown)}</code> сек\n"
            f"∟ Кулдаун после лимита: <code>{ban_m}</code> мин "
            f"(<code>{int(SETTINGS.code_limit_ban_cooldown)}</code> сек)\n\n"
            "<i>После исчерпания лимита покупатель ждёт кулдаун. "
            "Счётчик сбрасывается при новой аренде.</i>"
        )

    def _code_cfg_kb():
        kb = K(row_width=2)
        kb.row(
            B("−", None, CBT.CODE_MAX_DN), B("+", None, CBT.CODE_MAX_UP),
            B("запросов", None, _CBT.EMPTY),
        )
        kb.row(
            B("−", None, CBT.CODE_REQ_DN), B("+", None, CBT.CODE_REQ_UP),
            B("пауза сек", None, _CBT.EMPTY),
        )
        kb.row(
            B("−", None, CBT.CODE_BAN_DN), B("+", None, CBT.CODE_BAN_UP),
            B("кулдаун мин", None, _CBT.EMPTY),
        )
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        return kb

    def open_code_cfg(c):
        edit(c.message, _code_cfg_text(), _code_cfg_kb())

    def _adjust_code_setting(attr: str, delta, lo, hi, step=1):
        cur = getattr(SETTINGS, attr, 0)
        if isinstance(cur, float):
            nv = round(cur + delta * step, 1)
        else:
            nv = int(cur) + int(delta * step)
        setattr(SETTINGS, attr, max(lo, min(hi, nv)))
        _save_settings()

    def code_max_dn(c):
        _adjust_code_setting("code_max_per_rent", -1, 1, 50)
        open_code_cfg(c)

    def code_max_up(c):
        _adjust_code_setting("code_max_per_rent", 1, 1, 50)
        open_code_cfg(c)

    def code_req_dn(c):
        _adjust_code_setting("code_request_cooldown", -1, 1, 120, 1)
        open_code_cfg(c)

    def code_req_up(c):
        _adjust_code_setting("code_request_cooldown", 1, 1, 120, 1)
        open_code_cfg(c)

    def code_ban_dn(c):
        _adjust_code_setting("code_limit_ban_cooldown", -1, 60, 7200, 60)
        open_code_cfg(c)

    def code_ban_up(c):
        _adjust_code_setting("code_limit_ban_cooldown", 1, 60, 7200, 60)
        open_code_cfg(c)

    def _proxy_text():
        proxies = _steam_proxy_list()
        if proxies:
            lines = []
            for i, p in enumerate(proxies, 1):
                lines.append(f"{i}. <code>{_html.escape(_mask_proxy(p))}</code>")
            listed = "\n".join(lines)
            status = f"✅ {len(proxies)} шт., ротация по кругу"
        else:
            listed = "—"
            status = "выкл (прямое соединение)"
        return (
            "<b>🌐 Прокси Steam</b>\n\n"
            "Сначала берётся рабочий SOCKS (например :444), мёртвые :443 пропускаются.\n"
            "getlist идёт отдельным запросом (mobile API). Если IP в лимите — "
            "этот адрес больше не долбим.\n"
            "Прокси FunPay Cardinal на Steam не действует.\n\n"
            f"Статус: {status}\n\n"
            f"{listed}\n\n"
            "Форматы — кидай списком (каждая строка или через запятую):\n"
            "<code>socks5://user:pass@ip:port</code>\n"
            "<code>http://user:pass@ip:port</code>\n"
            "<code>ip:port:user:pass</code>\n"
            "<code>user:pass:ip:port</code>\n"
            "<code>ip:port</code>"
        )

    def _short_mask(raw: str, n: int = 42) -> str:
        m = _mask_proxy(raw)
        return m if len(m) <= n else m[: n - 1] + "…"

    def _proxy_kb(page: int = 0):
        proxies = _steam_proxy_list()
        per = 8
        total_pages = max(1, (len(proxies) + per - 1) // per) if proxies else 1
        page = max(0, min(page, total_pages - 1))
        kb = K(row_width=1)
        kb.add(B("📋 Добавить списком", None, CBT.PROXY_SET))
        chunk = proxies[page * per:(page + 1) * per]
        for i, p in enumerate(chunk):
            idx = page * per + i
            kb.add(B(f"🗑 {idx + 1}. {_short_mask(p)}", None, f"{CBT.PROXY_DEL}:{idx}"))
        if total_pages > 1:
            nav = []
            if page > 0:
                nav.append(B("⬅️", None, f"{CBT.PROXY_PAGE}:{page - 1}"))
            nav.append(B(f"{page + 1}/{total_pages}", None, _CBT.EMPTY))
            if page < total_pages - 1:
                nav.append(B("➡️", None, f"{CBT.PROXY_PAGE}:{page + 1}"))
            kb.row(*nav)
        if proxies:
            kb.add(B("🗑 Убрать все", None, CBT.PROXY_CLEAR))
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        return kb

    def _proxy_page_from_cb(c) -> int:
        if c.data.startswith(f"{CBT.PROXY_PAGE}:"):
            try:
                return int(c.data.split(":")[-1])
            except ValueError:
                return 0
        return 0

    def open_proxy(c):
        answer(c)
        edit(c.message, _proxy_text(), _proxy_kb(_proxy_page_from_cb(c)))

    def proxy_set(c):
        answer(c)
        _ask(
            c.message.chat.id, c.from_user.id, States.STEAM_PROXY,
            "Пришли <b>список прокси</b> одним сообщением или .txt файлом.\n\n"
            "Каждый с новой строки, через запятую или точку с запятой.\n\n"
            "<code>socks5://user:pass@ip:port</code>\n"
            "<code>http://user:pass@ip:port</code>\n"
            "<code>ip:port:user:pass</code>\n"
            "<code>user:pass:ip:port</code>\n"
            "<code>ip:port</code>\n\n"
            "Все валидные добавятся в ротацию, дубли пропустятся.",
            _back_kb(CBT.PROXY),
        )

    def proxy_clear(c):
        _save_steam_proxies([])
        answer(c, "Все прокси убраны")
        edit(c.message, _proxy_text(), _proxy_kb())

    def proxy_del(c):
        try:
            idx = int(c.data.split(":")[-1])
        except ValueError:
            answer(c, "Ошибка", True)
            return
        current = _steam_proxy_list()
        if 0 <= idx < len(current):
            current.pop(idx)
            _save_steam_proxies(current)
            answer(c, "Удалён")
        else:
            answer(c, "Уже нет")
        edit(c.message, _proxy_text(), _proxy_kb(idx // 8 if idx >= 0 else 0))

    def _h_steam_proxy(m):
        if not tg.check_state(m.chat.id, m.from_user.id, States.STEAM_PROXY):
            return
        try:
            if getattr(m, "document", None):
                info = bot.get_file(m.document.file_id)
                raw = bot.download_file(info.file_path)
                text = raw.decode("utf-8-sig", errors="replace")
            else:
                text = (m.text or m.caption or "").strip()
        except Exception as e:
            _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
            send(m.chat.id, f"❌ Не удалось прочитать список: {e}", _back_kb(CBT.PROXY))
            return
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        text = (text or "").strip()
        if text.lower() in ("-", "нет", "off", "none", "удалить"):
            send(m.chat.id, "Чтобы убрать прокси, открой меню и нажми «Убрать все».", _back_kb(CBT.PROXY))
            return
        current = _steam_proxy_list()
        added = 0
        skipped = 0
        bad: List[str] = []
        have = {x.lower() for x in current}
        for line in _split_proxy_lines(text):
            if not _parse_steam_proxy(line):
                bad.append(line)
                continue
            if line.lower() in have:
                skipped += 1
                continue
            current.append(line)
            have.add(line.lower())
            added += 1
        if added:
            _save_steam_proxies(current)
        parts = []
        if added:
            parts.append(f"✅ Добавлено: <b>{added}</b>. Всего: <b>{len(current)}</b>, ротация по кругу.")
        if skipped:
            parts.append(f"Пропущено дублей: {skipped}.")
        if bad:
            shown = "\n".join(f"<code>{_html.escape(x[:80])}</code>" for x in bad[:8])
            extra = f"\n…и ещё {len(bad) - 8}" if len(bad) > 8 else ""
            parts.append(f"❌ Не распознаны ({len(bad)}):\n{shown}{extra}")
        if not parts:
            parts.append("❌ В сообщении нет ни одного валидного прокси.")
        send(m.chat.id, "\n".join(parts), _back_kb(CBT.PROXY))

    def open_snapshot(c):
        edit(c.message, _snapshot_now_text(), _back_kb(CBT.MAIN))

    def open_msgs(c):
        kb = K(row_width=1)
        for key, desc in MessagesConfig.DESCRIPTIONS.items():
            kb.add(B(desc, None, f"{CBT.MSG_EDIT}:{key}"))
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        edit(c.message, "<b>💬 Тексты сообщений</b>", kb)

    def msg_edit(c):
        key = _p(c)
        _temp_storage.setdefault(c.from_user.id, {})["edit_key"] = key
        answer(c)
        cur = getattr(SETTINGS.messages, key, "")
        desc = MessagesConfig.DESCRIPTIONS.get(key, "")
        txt = (
            f"<b>{desc}</b>\n\n"
            f"Текущий:\n<code>{cur}</code>\n\n"
            f"Переменные: <code>$login $password $rent_period $code $end_time "
            f"$hours $remaining $id $link $rent_link $extend_link $stock_list "
            f"$games_list $game $free $busy $total $wait</code>\n\n"
            f"Введите новый текст:"
        )
        _ask(c.message.chat.id, c.from_user.id, States.MSG_EDIT, txt, _back_kb(CBT.MSGS))

    def _h_msg_edit(m):
        key = _temp_storage.get(m.from_user.id, {}).get("edit_key")
        _cleanup_dialog(m.chat.id, m.from_user.id, m.message_id)
        if key:
            SETTINGS.set_message(key, m.text.strip())
            send(m.chat.id, "✅ Сохранено!", _main_kb())
        else:
            send(m.chat.id, "❌ Данные утеряны, начните заново", _main_kb())

    def open_stats(c):
        kb = K(row_width=1)
        kb.add(B("📍 Сводка сейчас", None, CBT.SNAPSHOT))
        kb.row(B("🏷 Доход по тегам", None, CBT.STATS_TAGS),
               B("👥 Топ арендаторов", None, CBT.STATS_TOP))
        kb.add(B("📈 Полная статистика", None, CBT.FULL_STATS))
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        edit(c.message, _stats_text(), kb)

    def open_stats_tags(c):
        kb = K(row_width=2)
        kb.add(B("7 дней", None, f"{CBT.STATS_TAGS_D}:7"),
               B("Всё время", None, CBT.STATS_TAGS_ALL))
        kb.add(B("⬅️ Назад", None, CBT.STATS))
        edit(c.message, _stats_by_tags_text(7), kb)

    def open_stats_tags_period(c):
        if c.data == CBT.STATS_TAGS_ALL:
            txt = _stats_by_tags_text(0)
        else:
            try:
                txt = _stats_by_tags_text(int(_p(c)))
            except (TypeError, ValueError):
                txt = _stats_by_tags_text(7)
        kb = K().add(B("⬅️ Назад", None, CBT.STATS_TAGS))
        edit(c.message, txt, kb)

    def open_stats_top(c):
        kb = K(row_width=2)
        kb.add(B("7 дней", None, f"{CBT.STATS_TOP_D}:7"),
               B("Всё время", None, CBT.STATS_TOP_ALL))
        kb.add(B("⬅️ Назад", None, CBT.STATS))
        edit(c.message, _stats_top_renters_text(7), kb)

    def open_stats_top_period(c):
        if c.data == CBT.STATS_TOP_ALL:
            txt = _stats_top_renters_text(0)
        else:
            try:
                txt = _stats_top_renters_text(int(_p(c)))
            except (TypeError, ValueError):
                txt = _stats_top_renters_text(7)
        kb = K().add(B("⬅️ Назад", None, CBT.STATS_TOP))
        edit(c.message, txt, kb)

    def open_full_stats(c):
        now = time.time()
        finished = [o for o in ORDERS.values() if o.status == RentStatus.FINISHED]
        def make_block(name, from_ts):
            threshold = _fmt(MOSCOW_TZ.localize(datetime.fromtimestamp(from_ts)))
            arr = [o for o in finished if o.created_at >= threshold]
            buyers = defaultdict(lambda: {"cnt": 0, "hrs": 0.0})
            accs = defaultdict(lambda: {"cnt": 0, "hrs": 0.0})
            for o in arr:
                buyers[o.buyer]["cnt"] += 1
                buyers[o.buyer]["hrs"] += o.hours
                label = o.acc_login or f"#{o.acc_id}"
                accs[label]["cnt"] += 1
                accs[label]["hrs"] += o.hours
            def fmt_top(dct):
                top = sorted(dct.items(), key=lambda x: x[1]["hrs"], reverse=True)[:5]
                return "\n".join(f"  ∟ {k}: {v['cnt']} | {v['hrs']:.0f}ч" for k, v in top) or "  ∟ Нет данных"
            cnt = len(arr)
            hrs = sum(o.hours for o in arr)
            return (f"— <b>{name}</b>\nВсего: {cnt} аренд | {hrs:.0f} ч\n"
                    f"Покупатели:\n{fmt_top(buyers)}\nАккаунты:\n{fmt_top(accs)}\n")
        all_cnt = len(finished)
        all_hrs = sum(o.hours for o in finished)
        txt = f"📈 <b>Полная статистика</b>\n{all_cnt} аренд | {all_hrs:.0f} ч\n\n"
        txt += "\n".join([make_block("Сегодня", now - 86400),
                          make_block("Неделя", now - 604800),
                          make_block("Месяц", now - 2592000)])
        edit(c.message, txt, _back_kb(CBT.STATS))

    def open_history(c):
        page = _pid(c)
        all_orders = sorted(
            [o for o in ORDERS.values()
             if o.status in (RentStatus.FINISHED, RentStatus.REFUND,
                             RentStatus.ERROR, RentStatus.ACTIVE, RentStatus.BUSY)],
            key=lambda x: x.created_at, reverse=True)
        total = len(all_orders)
        per = 10
        pages = max(1, (total + per - 1) // per)
        page = min(max(1, page), pages)
        sl = all_orders[(page - 1) * per:page * per]
        kb = K(row_width=1)
        for o in sl:
            icons = {"FINISHED": "✅", "REFUND": "💰", "ERROR": "❌", "ACTIVE": "👤", "BUSY": "⏳"}
            icon = icons.get(o.status, "❓")
            ext = " 🔄" if o.is_extension else ""
            acc_name = o.acc_login or f"#{o.acc_id}"
            kb.add(B(f"{icon} {o.buyer} | {acc_name} | {_period_label(int(o.hours))}{ext}",
                     None, f"{CBT.HIST_DETAIL}:{o.id}"))
        if pages > 1:
            nav = []
            if page > 1:
                nav.append(B("⬅️", None, f"{CBT.HIST}:{page - 1}"))
            nav.append(B(f"{page}/{pages}", None, _CBT.EMPTY))
            if page < pages:
                nav.append(B("➡️", None, f"{CBT.HIST}:{page + 1}"))
            kb.row(*nav)
        kb.add(B("⬅️ Назад", None, CBT.MAIN))
        edit(c.message, f"<b>📜 История ({total})</b>", kb)

    def open_history_detail(c):
        oid = _p(c)
        txt, o = _order_detail_text(oid)
        if not o:
            edit(c.message, txt, _back_kb(f"{CBT.HIST}:1"))
            return
        kb = K(row_width=1)
        if (o.status not in (RentStatus.REFUND,)
                and not str(o.id).startswith("manual_")):
            kb.add(B("💰 Возврат на FunPay", None, f"{CBT.HIST_REFUND_CF}:{o.id}"))
        kb.add(B("⬅️ К списку", None, f"{CBT.HIST}:1"))
        edit(c.message, txt, kb)

    def hist_refund_confirm(c):
        oid = _p(c)
        o = ORDERS.get(oid)
        if not o:
            answer(c, "❌ Заказ не найден", True)
            return
        answer(c)
        kb = K(row_width=2)
        kb.add(B("✅ Да, возврат", None, f"{CBT.HIST_REFUND_YES}:{oid}"),
               B("❌ Отмена", None, f"{CBT.HIST_REFUND_NO}:{oid}"))
        edit(c.message,
             f"⚠️ <b>Возврат заказа</b> <code>#{oid}</code>?\n\n"
             f"Покупатель: <code>{o.buyer}</code>\n"
             f"Аккаунт: <code>{o.acc_login or o.acc_id}</code>",
             kb)

    def hist_refund_no(c):
        oid = _p(c)
        c.data = f"{CBT.HIST_DETAIL}:{oid}"
        open_history_detail(c)

    def hist_refund_yes(c):
        oid = _p(c)
        o = ORDERS.get(oid)
        if not o:
            answer(c, "❌ Заказ не найден", True)
            return
        answer(c, "⏳ Возврат...")
        ok = _do_refund(card, oid)
        if ok:
            _order_mark_revenue_refund(o, card)
            o.update(status=RentStatus.REFUND)
            acc = AccountRepo.by_order(oid) or AccountRepo.get(o.acc_id)
            if acc and acc.current_order == oid:
                AccountRepo.reset_to_free(acc.id)
            _code_limit_reset(oid)
            if tg_logs:
                tg_logs.refund(oid, "Ручной возврат из истории")
            edit(c.message, f"✅ Возврат выполнен: <code>#{oid}</code>",
                 _back_kb(f"{CBT.HIST}:1"))
        else:
            edit(c.message, f"❌ Не удалось вернуть <code>#{oid}</code> (уже возвращён?)",
                 _back_kb(f"{CBT.HIST_DETAIL}:{oid}"))

    tg.cbq_handler(open_main, lambda c: c.data == CBT.MAIN or c.data.startswith(CBT.SP))
    tg.cbq_handler(open_acc_menu, lambda c: c.data == CBT.ACC_MENU)
    tg.cbq_handler(start_add, lambda c: c.data == CBT.ACC_ADD)
    tg.cbq_handler(acc_rmguard_all_confirm, lambda c: c.data == CBT.ACC_RMGUARD_ALL)
    tg.cbq_handler(
        acc_rmguard_all_do,
        lambda c: c.data == CBT.ACC_RMGUARD_ALL_DO or c.data.startswith(f"{CBT.ACC_RMGUARD_ALL_DO}:"),
    )
    tg.cbq_handler(acc_rmguard_all_stop, lambda c: c.data == CBT.ACC_RMGUARD_ALL_STOP)
    tg.cbq_handler(acc_export_noguard, lambda c: c.data == CBT.ACC_EXPORT_NOGUARD)
    tg.cbq_handler(open_lots, lambda c: c.data == CBT.LOTS or c.data.startswith(f"{CBT.LOTS_PAGE}:"))
    tg.cbq_handler(open_lots_by_tag, lambda c: c.data.startswith(f"{CBT.LOTS_BY_TAG}:"))
    tg.cbq_handler(open_lots_ext, lambda c: c.data.startswith(f"{CBT.LOTS_EXT}:"))
    tg.cbq_handler(open_lot_link_pick, lambda c: c.data.startswith(f"{CBT.LOT_LINK_PICK}:"))
    tg.cbq_handler(open_lot_links_tag, lambda c: c.data.startswith(f"{CBT.LOT_LINKS_TAG}:"))
    tg.cbq_handler(lots_tag_on, lambda c: c.data.startswith(f"{CBT.LOT_TAG_ON}:"))
    tg.cbq_handler(lots_tag_off, lambda c: c.data.startswith(f"{CBT.LOT_TAG_OFF}:"))
    tg.cbq_handler(lot_add, lambda c: c.data == CBT.LOT_ADD)
    tg.cbq_handler(lot_add_kind, lambda c: c.data.startswith(f"{CBT.LOT_ADD_KIND}:"))
    tg.cbq_handler(lots_disable_all, lambda c: c.data == CBT.LOTS_DISABLE_ALL)
    tg.cbq_handler(lots_enable_all, lambda c: c.data == CBT.LOTS_ENABLE_ALL)
    tg.cbq_handler(open_reviews, lambda c: c.data == CBT.REVS)
    tg.cbq_handler(rev_add, lambda c: c.data == CBT.REV_ADD)
    tg.cbq_handler(rev_thresh_custom_ask, lambda c: c.data == CBT.REV_THRESH_CUSTOM)
    tg.cbq_handler(rev_bonus_custom_ask, lambda c: c.data.startswith(f"{CBT.REV_BONUS_CUSTOM}:"))
    tg.cbq_handler(open_notifs, lambda c: c.data == CBT.NOTIFS)
    tg.cbq_handler(open_msgs, lambda c: c.data == CBT.MSGS)
    tg.cbq_handler(open_stats, lambda c: c.data == CBT.STATS)
    tg.cbq_handler(open_snapshot, lambda c: c.data == CBT.SNAPSHOT)
    tg.cbq_handler(open_code_cfg, lambda c: c.data == CBT.CODE_CFG)
    tg.cbq_handler(code_max_dn, lambda c: c.data == CBT.CODE_MAX_DN)
    tg.cbq_handler(code_max_up, lambda c: c.data == CBT.CODE_MAX_UP)
    tg.cbq_handler(code_req_dn, lambda c: c.data == CBT.CODE_REQ_DN)
    tg.cbq_handler(code_req_up, lambda c: c.data == CBT.CODE_REQ_UP)
    tg.cbq_handler(code_ban_dn, lambda c: c.data == CBT.CODE_BAN_DN)
    tg.cbq_handler(code_ban_up, lambda c: c.data == CBT.CODE_BAN_UP)
    tg.cbq_handler(open_proxy, lambda c: c.data == CBT.PROXY or c.data.startswith(f"{CBT.PROXY_PAGE}:"))
    tg.cbq_handler(proxy_set, lambda c: c.data == CBT.PROXY_SET)
    tg.cbq_handler(proxy_del, lambda c: c.data.startswith(f"{CBT.PROXY_DEL}:"))
    tg.cbq_handler(proxy_clear, lambda c: c.data == CBT.PROXY_CLEAR)
    tg.cbq_handler(open_stats_tags, lambda c: c.data == CBT.STATS_TAGS)
    tg.cbq_handler(
        open_stats_tags_period,
        lambda c: c.data == CBT.STATS_TAGS_ALL or c.data.startswith(f"{CBT.STATS_TAGS_D}:"),
    )
    tg.cbq_handler(open_stats_top, lambda c: c.data == CBT.STATS_TOP)
    tg.cbq_handler(
        open_stats_top_period,
        lambda c: c.data == CBT.STATS_TOP_ALL or c.data.startswith(f"{CBT.STATS_TOP_D}:"),
    )
    tg.cbq_handler(open_full_stats, lambda c: c.data == CBT.FULL_STATS)
    for pfx, handler in [
        (CBT.ACC_LIST, open_acc_list), (CBT.ACC_DETAIL, open_acc_detail),
        (CBT.ACC_CODE, acc_code), (CBT.ACC_STOP, acc_stop),
        (CBT.ACC_CHPWD, acc_chpwd), (CBT.ACC_EXTEND_DO, acc_extend_do),
        (CBT.ACC_RESET, acc_reset), (CBT.ACC_EDIT_HOURS, acc_edit_hours),
        (CBT.ACC_TOGGLE_HOUR, acc_toggle_hour), (CBT.ACC_SAVE_HOURS, acc_save_hours),
        (CBT.ACC_MANUAL, acc_manual_start), (CBT.ACC_MANUAL_HOURS, handle_manual_hours),
        (CBT.ACC_DEL_CONFIRM, acc_del_confirm), (CBT.ACC_DEL_YES, acc_del_yes),
        (CBT.ACC_DEL_NO, acc_del_no),
        (CBT.LOT_DETAIL, open_lot_detail), (CBT.LOT_EDIT, lot_edit),
        (CBT.LOT_EDIT_TAG, lot_edit_tag), (CBT.LOT_EDIT_HRS, lot_edit_hrs),
        (CBT.LOT_PKG_PICK, lot_pkg_pick), (CBT.LOT_SET_PKG, lot_set_pkg),
        (CBT.LOT_PKG_CUSTOM, lot_pkg_custom_ask),
        (CBT.LOT_HRS_CUSTOM, lot_hrs_custom_ask),
        (CBT.LOT_EDIT_HRS_CUSTOM, lot_edit_hrs_custom_ask),
        (CBT.ACC_HOURS_CUSTOM, acc_hours_custom_ask),
        (CBT.LOT_RENAME, lot_rename),
        (CBT.LOT_DEL_CONFIRM, lot_del_confirm), (CBT.LOT_DEL_YES, lot_del_yes),
        (CBT.LOT_DEL_NO, lot_del_no),
        (CBT.LOT_TOGGLE_FP, lot_toggle_fp),
        (CBT.LOT_TAG, lot_tag), (CBT.LOT_KIND, lot_kind_pick),
        (CBT.LOT_TOGGLE_KIND, lot_toggle_kind),
        (CBT.LOT_LINK_RENT, lot_link_rent), (CBT.LOT_LINK_REM, lot_link_remove),
        (CBT.LOT_EDIT_LINK, lot_edit_link), (CBT.LOT_LINKS, open_lot_links),
        (CBT.LOT_HRS, lot_hours),
        (CBT.REV_HRS, rev_hours), (CBT.REV_BON, rev_bonus),
        (CBT.REV_DEL, rev_del), (CBT.MSG_EDIT, msg_edit),
        (CBT.TOGGLE, toggle_setting), (CBT.HIST, open_history),
        (CBT.HIST_DETAIL, open_history_detail),
        (CBT.HIST_REFUND_CF, hist_refund_confirm),
        (CBT.HIST_REFUND_YES, hist_refund_yes),
        (CBT.HIST_REFUND_NO, hist_refund_no),
        (CBT.ACC_SET_PWD, acc_set_pwd),
        (CBT.ACC_EDIT_MAFILE, acc_edit_mafile),
        (CBT.ACC_RMGUARD, acc_rmguard_confirm),
        (CBT.ACC_RMGUARD_DO, acc_rmguard_do),
        (CBT.ACC_GAMES, acc_games),
        (CBT.ACC_GAMES_REFRESH, acc_games_refresh),
    ]:
        tg.cbq_handler(handler, lambda c, p=pfx: c.data.startswith(f"{p}:"))
    tg.cbq_handler(acc_extend_menu,
                   lambda c: c.data.startswith(f"{CBT.ACC_EXTEND}:") and c.data.count(":") == 1)
    for state, handler in [
        (States.LOGIN, _h_login), (States.PASS, _h_pass),
        (States.TAG, _h_tag), (States.MAN_BUYER, _h_manual_buyer),
        (States.LOT_ID, _h_lot_id), (States.MSG_EDIT, _h_msg_edit),
        (States.SET_PWD, _h_set_pwd), (States.LOT_RENAME, _h_lot_rename),
        (States.LOT_PACKAGE_HRS, _h_lot_package_hrs),
        (States.ACC_CUSTOM_HOURS, _h_acc_custom_hours),
        (States.REV_RULE_THRESH, _h_rev_rule_thresh),
        (States.REV_RULE_BONUS, _h_rev_rule_bonus),
        (States.STEAM_PROXY, _h_steam_proxy),
    ]:
        tg.msg_handler(handler, func=lambda m, s=state: tg.check_state(m.chat.id, m.from_user.id, s))
    tg.msg_handler(_h_mafile, func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.MAFILE))
    tg.msg_handler(_h_mafile_edit, func=lambda m: tg.check_state(m.chat.id, m.from_user.id, States.EDIT_MAFILE))
    try:
        tg.file_handler(States.MAFILE, _h_mafile)
        tg.file_handler(States.EDIT_MAFILE, _h_mafile_edit)
        tg.file_handler(States.STEAM_PROXY, _h_steam_proxy)
    except Exception:
        pass
    tg.msg_handler(open_main_cmd, commands=['auto_steam_rent'])
    card.add_telegram_commands(UUID, [
        ("auto_steam_rent", "открыть настройки авто аренды аккаунтов", True),
    ])
    threading.Thread(target=rental_check_loop, args=(card,), daemon=True).start()

def cleanup(card: Cardinal):
    _stop_event.set()
    _bulk_rmguard_cancel.set()

BIND_TO_PRE_INIT = [init]
BIND_TO_NEW_ORDER = [process_new_order]
BIND_TO_NEW_MESSAGE = [process_message]
BIND_TO_ORDER_STATUS_CHANGED = [process_order_status_changed]
BIND_TO_DELETE = [cleanup]