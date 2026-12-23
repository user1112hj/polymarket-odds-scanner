#!/usr/bin/env python3
"""
polymarket-odds-scanner — Find mispriced sports markets on Polymarket

Compares Polymarket sports pricing against real sportsbook odds from ESPN (free),
SharpAPI (free), and The Odds API (optional). When Polymarket is mispriced vs.
bookmakers, alerts you with actionable signals.

Covers: NBA, NHL, MLB, NCAA Basketball, EPL, La Liga, Bundesliga, Serie A,
        Ligue 1, Champions League, Europa League, MLS

Setup:
  pip install requests
  python3 scanner.py --scan           # Find edges (ESPN = free, no key needed)
  python3 scanner.py --results        # Show signal track record
  python3 scanner.py --whales         # Find whale-heavy sports markets
  python3 scanner.py --monitor        # Scan every 2 minutes, send Telegram alerts

Optional env vars (all free tiers):
  SHARP_API_KEY    — SharpAPI key (12 req/min free, sharpapi.io)
  ODDS_API_KEY     — The Odds API key (500 req/month free, the-odds-api.com)
  TELEGRAM_BOT_TOKEN — Telegram bot token for alerts (TELEGRAM_TOKEN also works)
  TELEGRAM_CHAT_ID — Telegram chat/channel ID for alerts
"""

import argparse
import json
import os
import re
import sqlite3
import time
import logging
import unicodedata
import requests
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone, timedelta
from pathlib import Path
from dataclasses import dataclass, asdict

# ─── Config ──────────────────────────────────────────────────────────────────
GAMMA_API = "https://gamma-api.polymarket.com"
DATA_API = "https://data-api.polymarket.com"
ODDS_API = "https://api.the-odds-api.com/v4"
ODDS_API_KEY = os.environ.get("ODDS_API_KEY", "")

# SharpAPI — free tier: 12 req/min, no CC required
SHARP_API = "https://api.sharpapi.io/api/v1"
SHARP_API_KEY = os.environ.get("SHARP_API_KEY", "")

# Telegram alerts (optional)
TELEGRAM_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN") or os.environ.get("TELEGRAM_TOKEN", "")
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "")
TELEGRAM_PUBLIC_CHANNEL = os.environ.get("TELEGRAM_PUBLIC_CHANNEL", "")

DB_FILE = Path(__file__).parent / "signals.db"

LOG_DIR = Path(__file__).parent / "logs"
LOG_DIR.mkdir(exist_ok=True)

# Edge thresholds — calibrated from live trading data:
# 5%+ edge signals: 6/6 correct (100% WR)
# 2-3% edge signals: 1/9 correct (11% WR) — noise, not signal
MIN_EDGE_PCT = 5.0
MIN_VOLUME = 1000
MAX_POSITION = 15
SCAN_INTERVAL = 120  # seconds between scan starts in --monitor

# Sport keys to fetch from The Odds API (h2h moneyline odds) — BACKUP SOURCE
SPORT_KEYS = [
    "basketball_nba",
    "basketball_ncaab",
    "icehockey_nhl",
    "soccer_epl",
    "soccer_spain_la_liga",
    "soccer_germany_bundesliga",
    "soccer_italy_serie_a",
    "soccer_france_ligue_one",
    "soccer_uefa_champs_league",
    "soccer_uefa_europa_league",
    "soccer_usa_mls",
    "baseball_mlb",
]

# ESPN hidden API — PRIMARY SOURCE (free, no auth, unlimited)
ESPN_BASE = "https://site.web.api.espn.com/apis/site/v2/sports"
ESPN_ODDS_BASE = "https://sports.core.api.espn.com/v2/sports"

# Maps our sport_key to ESPN paths: (scoreboard_path, odds_path, is_soccer)
ESPN_SPORTS = {
    "basketball_nba":              ("basketball/nba",                          "basketball/leagues/nba",                          False),
    "basketball_ncaab":            ("basketball/mens-college-basketball",      "basketball/leagues/mens-college-basketball",       False),
    "icehockey_nhl":               ("hockey/nhl",                             "hockey/leagues/nhl",                              False),
    "soccer_epl":                  ("soccer/eng.1",                           "soccer/leagues/eng.1",                            True),
    "soccer_spain_la_liga":        ("soccer/esp.1",                           "soccer/leagues/esp.1",                            True),
    "soccer_germany_bundesliga":   ("soccer/ger.1",                           "soccer/leagues/ger.1",                            True),
    "soccer_italy_serie_a":        ("soccer/ita.1",                           "soccer/leagues/ita.1",                            True),
    "soccer_france_ligue_one":     ("soccer/fra.1",                           "soccer/leagues/fra.1",                            True),
    "soccer_uefa_champs_league":   ("soccer/uefa.champions",                  "soccer/leagues/uefa.champions",                   True),
    "soccer_uefa_europa_league":   ("soccer/uefa.europa",                     "soccer/leagues/uefa.europa",                      True),
    "soccer_usa_mls":              ("soccer/usa.1",                           "soccer/leagues/usa.1",                            True),
    "baseball_mlb":                ("baseball/mlb",                           "baseball/leagues/mlb",                            False),
}

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [ODDS] %(levelname)s %(message)s",
    handlers=[
        logging.FileHandler(LOG_DIR / "sports_odds.log"),
        logging.StreamHandler(),
    ],
)
log = logging.getLogger("odds")


@dataclass
class OddsOpportunity:
    polymarket_title: str
    polymarket_slug: str
    polymarket_outcome: str
    polymarket_price: float
    polymarket_implied_prob: float
    bookmaker_avg_prob: float
    edge_pct: float
    sport: str
    bookmaker_odds: dict
    recommended_side: str
    confidence: str
    pick: str = ""
    url: str = ""
    book_decimal: float = 0.0


def decimal_to_prob(odds: float) -> float:
    return 1.0 / odds * 100 if odds > 0 else 0


def american_to_prob(ml: float) -> float:
    if ml > 0:
        return 100 / (ml + 100) * 100
    elif ml < 0:
        return abs(ml) / (abs(ml) + 100) * 100
    return 0


def _ml_to_decimal(ml: float) -> float:
    if ml > 0:
        return ml / 100 + 1
    elif ml < 0:
        return 100 / abs(ml) + 1
    return 1.0


# ─── Odds Sources ────────────────────────────────────────────────────────────

def fetch_odds(sport_key: str) -> list[dict]:
    """Fetch odds from The Odds API (optional, 500 req/month free)."""
    if not ODDS_API_KEY:
        return []
    try:
        r = requests.get(f"{ODDS_API}/sports/{sport_key}/odds", params={
            "apiKey": ODDS_API_KEY,
            "regions": "us,eu,uk",
            "markets": "h2h",
            "oddsFormat": "decimal",
        }, timeout=15)
        r.raise_for_status()
        remaining = r.headers.get("x-requests-remaining", "?")
        log.info(f"Odds API: {sport_key} | {len(r.json())} events | {remaining} requests remaining")
        return r.json()
    except Exception as e:
        log.error(f"Odds API error for {sport_key}: {e}")
        return []


SHARP_LEAGUES = {
    "basketball_nba": "nba", "basketball_ncaab": "ncaab",
    "icehockey_nhl": "nhl", "soccer_epl": "epl",
    "soccer_spain_la_liga": "la_liga", "soccer_germany_bundesliga": "bundesliga",
    "soccer_italy_serie_a": "serie_a", "soccer_france_ligue_one": "ligue_1",
    "soccer_uefa_champs_league": "champions_league",
    "soccer_uefa_europa_league": "europa_league",
    "soccer_usa_mls": "mls", "baseball_mlb": "mlb",
}


def fetch_sharp_odds(sport_key: str) -> list[dict]:
    """Fetch odds from SharpAPI (free tier, 12 req/min)."""
    if not SHARP_API_KEY:
        return []
    league = SHARP_LEAGUES.get(sport_key)
    if not league:
        return []
    try:
        r = requests.get(f"{SHARP_API}/odds", params={
            "league": league, "market": "moneyline", "limit": 200,
        }, headers={"X-API-Key": SHARP_API_KEY}, timeout=15)
        r.raise_for_status()
        data = r.json()
        if not data.get("success"):
            return []

        events_by_id = {}
        for odd in data.get("data", []):
            eid = odd.get("event_id", "")
            if eid not in events_by_id:
                events_by_id[eid] = {
                    "id": eid, "sport_key": sport_key,
                    "home_team": odd.get("home_team", ""),
                    "away_team": odd.get("away_team", ""),
                    "bookmakers": {},
                }
            ev = events_by_id[eid]
            book = odd.get("sportsbook", "unknown")
            if book not in ev["bookmakers"]:
                ev["bookmakers"][book] = []
            ev["bookmakers"][book].append({
                "name": odd.get("selection", ""),
                "price": odd.get("odds_decimal", 2.0),
            })

        events_out = []
        for ev in events_by_id.values():
            bookmakers = []
            for book_name, outcomes in ev["bookmakers"].items():
                bookmakers.append({
                    "key": book_name,
                    "title": book_name.replace("_", " ").title(),
                    "markets": [{"key": "h2h", "outcomes": outcomes}],
                })
            ev["bookmakers"] = bookmakers
            events_out.append(ev)

        log.info(f"SharpAPI: {sport_key} -> {len(events_out)} events with odds")
        return events_out
    except Exception as e:
        log.debug(f"SharpAPI error for {sport_key}: {e}")
        return []


def fetch_espn_odds(sport_key: str, poly_games: list[dict]) -> list[dict]:
    """Fetch ESPN odds (free, no auth) for upcoming games that Polymarket lists."""
    espn_cfg = ESPN_SPORTS.get(sport_key)
    if not espn_cfg or not poly_games:
        return []
    scoreboard_path, odds_path, is_soccer = espn_cfg

    games = {}
    for day in sorted({g["start"] + timedelta(days=d) for g in poly_games for d in (-1, 0)}):
        params = {"dates": day.strftime("%Y%m%d"), "limit": 300}
        if sport_key == "basketball_ncaab":
            params["groups"] = 50  # all Division I, not only ranked teams
        try:
            r = requests.get(f"{ESPN_BASE}/{scoreboard_path}/scoreboard", params=params, timeout=8)
            r.raise_for_status()
            events = r.json().get("events", [])
        except Exception as e:
            log.warning(f"ESPN scoreboard error {sport_key} {params['dates']}: {e}")
            continue

        for event in events:
            comp = (event.get("competitions") or [{}])[0]
            # Pre-game only: live prices can't be compared with pre-game lines
            if comp.get("status", {}).get("type", {}).get("name") != "STATUS_SCHEDULED":
                continue
            teams = {c.get("homeAway"): c.get("team", {}).get("displayName", "")
                     for c in comp.get("competitors", [])}
            if not teams.get("home") or not teams.get("away"):
                continue
            game = {
                "id": event.get("id", ""), "sport_key": sport_key,
                "home_team": teams["home"], "away_team": teams["away"],
                "start": _parse_time(event.get("date")),
            }
            if any(find_game(poly, [game]) for poly in poly_games):
                games[game["id"]] = game

    def add_odds(game):
        eid = game["id"]
        try:
            r = requests.get(
                f"{ESPN_ODDS_BASE}/{odds_path}/events/{eid}/competitions/{eid}/odds", timeout=8)
            r.raise_for_status()
            items = r.json().get("items", [])
        except Exception as e:
            log.warning(f"ESPN odds error {sport_key} {eid}: {e}")
            items = []
        bookmakers = []
        for item in items:
            provider = item.get("provider", {}).get("name", "ESPN")
            if "live" in provider.lower():
                continue
            home_ml = item.get("homeTeamOdds", {}).get("moneyLine")
            away_ml = item.get("awayTeamOdds", {}).get("moneyLine")
            if not home_ml or not away_ml:
                continue
            outcomes = [
                {"name": game["home_team"], "price": _ml_to_decimal(home_ml)},
                {"name": game["away_team"], "price": _ml_to_decimal(away_ml)},
            ]
            if is_soccer:
                draw_ml = item.get("drawOdds", {}).get("moneyLine")
                if not draw_ml:
                    continue  # two of three prices would inflate both teams
                outcomes.append({"name": "Draw", "price": _ml_to_decimal(draw_ml)})
            bookmakers.append({
                "key": provider.lower().replace(" ", "_"),
                "title": provider,
                "markets": [{"key": "h2h", "outcomes": outcomes}],
            })
        game["bookmakers"] = bookmakers
        return game

    with ThreadPoolExecutor(max_workers=8) as pool:
        events_out = [g for g in pool.map(add_odds, games.values()) if g["bookmakers"]]

    log.info(f"ESPN: {sport_key} -> {len(events_out)} events with odds")
    return events_out


# ─── Polymarket Data ─────────────────────────────────────────────────────────

# Our sport_key -> Polymarket league code(s), as listed by GET /sports
POLY_LEAGUES = {
    "basketball_nba": ("nba",), "basketball_ncaab": ("cbb", "ncaab"),
    "icehockey_nhl": ("nhl",), "soccer_epl": ("epl",),
    "soccer_spain_la_liga": ("lal",), "soccer_germany_bundesliga": ("bun",),
    "soccer_italy_serie_a": ("sea",), "soccer_france_ligue_one": ("fl1",),
    "soccer_uefa_champs_league": ("ucl",), "soccer_uefa_europa_league": ("uel",),
    "soccer_usa_mls": ("mls",), "baseball_mlb": ("mlb",),
}
LOOKAHEAD_DAYS = 4


def _parse_time(value):
    try:
        t = datetime.fromisoformat(str(value).replace("Z", "+00:00").replace(" ", "T"))
    except ValueError:
        return None
    if re.search(r"[+-]\d\d$", str(value)):  # "2026-01-01 03:00:00+00"
        t = t.replace(tzinfo=timezone.utc)
    return t if t.tzinfo else t.replace(tzinfo=timezone.utc)


def fetch_polymarket_sports() -> list[dict]:
    """Upcoming games with moneyline markets, per league. Never cached: prices move."""
    try:
        r = requests.get(f"{GAMMA_API}/sports", timeout=15)
        r.raise_for_status()
        series = {x["sport"]: x["series"] for x in r.json()}
    except Exception as e:
        log.error(f"Polymarket league list error: {e}")
        return []

    now = datetime.now(timezone.utc)
    games = []
    for sport_key, codes in POLY_LEAGUES.items():
        for code in codes:
            if code not in series:
                continue
            for offset in range(0, 3000, 100):
                try:
                    r = requests.get(f"{GAMMA_API}/events", params={
                        "series_id": series[code], "closed": "false",
                        "limit": 100, "offset": offset,
                    }, timeout=15)
                    r.raise_for_status()
                    batch = r.json()
                except Exception as e:
                    log.error(f"Polymarket fetch error for {code}: {e}")
                    break
                for event in batch:
                    markets = [m for m in event.get("markets", [])
                               if m.get("sportsMarketType") == "moneyline"
                               and m.get("acceptingOrders") and not m.get("closed")]
                    if not markets:
                        continue
                    start = _parse_time(markets[0].get("gameStartTime"))
                    teams = re.split(r"\s+vs\.?\s+", event.get("title", ""))
                    if not start or len(teams) != 2 or not now < start < now + timedelta(days=LOOKAHEAD_DAYS):
                        continue
                    games.append({"sport_key": sport_key, "slug": event["slug"],
                                  "title": event["title"], "teams": teams,
                                  "start": start, "markets": markets})
                if len(batch) < 100:
                    break

    log.info(f"Found {len(games)} upcoming Polymarket games")
    return games


# ─── Matching Engine ─────────────────────────────────────────────────────────

_CLUB_WORDS = {"fc", "afc", "cf", "sc", "ac", "as", "ssc", "rc", "cd", "ud", "sv",
               "vfb", "vfl", "tsg", "bc", "club", "de", "and"}


def _tokens(name: str) -> set[str]:
    name = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode().lower()
    words = re.findall(r"[a-z]+", name.replace("&", " and "))
    return {w for w in words if w not in _CLUB_WORDS}


def same_team(a: str, b: str) -> bool:
    """'Pistons' == 'Detroit Pistons', but 'Manchester United' != 'Manchester City'."""
    ta, tb = _tokens(a), _tokens(b)
    return bool(ta and tb) and (ta <= tb or tb <= ta)


def find_game(poly: dict, events: list[dict]):
    """The one sportsbook event with both teams and the same start time, else None."""
    a, b = poly["teams"]
    found = [
        e for e in events
        if e.get("start") and abs(e["start"] - poly["start"]) <= timedelta(hours=3)
        and ((same_team(a, e["home_team"]) and same_team(b, e["away_team"]))
             or (same_team(a, e["away_team"]) and same_team(b, e["home_team"])))
    ]
    return found[0] if len(found) == 1 else None


def get_bookmaker_consensus(event: dict) -> dict:
    """{outcome name: (fair probability %, average quoted decimal odds)}."""
    probs, odds = {}, {}
    for bookmaker in event.get("bookmakers", []):
        for market in bookmaker.get("markets", []):
            if market.get("key") != "h2h":
                continue
            quoted = {}
            for o in market.get("outcomes", []):
                name, price = o.get("name", ""), o.get("price", 0)
                if price > 1:
                    # Sources spell teams differently; map onto the event's names
                    for known in (event["home_team"], event["away_team"], "Draw"):
                        if same_team(name, known):
                            quoted[known] = price
                            break
            needed = 3 if event["sport_key"].startswith("soccer") else 2
            if len(quoted) != needed:
                continue
            overround = sum(1 / p for p in quoted.values())
            for name, price in quoted.items():
                probs.setdefault(name, []).append(100 / price / overround)
                odds.setdefault(name, []).append(price)
    return {n: (sum(p) / len(p), sum(odds[n]) / len(odds[n])) for n, p in probs.items()}


def _selections(poly: dict):
    """Yield (market, outcome, pick name, buy price) for every bet worth comparing.

    US sports are one market with two team outcomes. Soccer is three Yes/No
    markets (home, draw, away); only the Yes side has a bookmaker equivalent.
    """
    for m in poly["markets"]:
        outcomes = json.loads(m.get("outcomes") or "[]")
        bid, ask = m.get("bestBid"), m.get("bestAsk")
        if len(outcomes) != 2 or float(m.get("liquidityNum") or 0) < MIN_VOLUME:
            continue
        if outcomes[0] == "Yes":
            question = m.get("question", "")
            if "end in a draw" in question:
                pick = "Draw"
            else:
                match = re.match(r"Will (.+) win on ", question)
                pick = match.group(1) if match else None
            if pick and ask:
                yield m, "Yes", pick, float(ask)
        else:
            # bestBid/bestAsk quote outcomes[0]; buying outcomes[1] costs 1 - bid
            if ask:
                yield m, outcomes[0], outcomes[0], float(ask)
            if bid:
                yield m, outcomes[1], outcomes[1], 1 - float(bid)


def match_odds_to_polymarket(odds_events: list[dict], poly_games: list[dict], sport_key: str = "") -> list[OddsOpportunity]:
    """Find Polymarket prices at least MIN_EDGE_PCT below the bookmakers' fair probability."""
    opportunities = []
    for poly in poly_games:
        event = find_game(poly, odds_events)
        if not event:
            continue
        consensus = get_bookmaker_consensus(event)
        for m, outcome, pick, price in _selections(poly):
            names = [n for n in consensus if (n == "Draw") == (pick == "Draw") and same_team(n, pick)]
            if len(names) != 1 or not 0.02 < price < 0.98:
                continue
            book_prob, book_decimal = consensus[names[0]]
            edge = book_prob - price * 100
            if edge < MIN_EDGE_PCT:
                continue
            opportunities.append(OddsOpportunity(
                polymarket_title=poly["title"],
                polymarket_slug=m["slug"],
                polymarket_outcome=outcome,
                polymarket_price=price,
                polymarket_implied_prob=price * 100,
                bookmaker_avg_prob=book_prob,
                edge_pct=edge,
                sport=sport_key,
                bookmaker_odds={"consensus": round(book_decimal, 2)},
                recommended_side="BUY",
                confidence="HIGH" if edge >= 10 else "MEDIUM",
                pick="Равен" if pick == "Draw" else pick,
                url=f"https://polymarket.com/event/{poly['slug']}",
                book_decimal=book_decimal,
            ))
    opportunities.sort(key=lambda x: x.edge_pct, reverse=True)
    return opportunities


# ─── Telegram Alerts ─────────────────────────────────────────────────────────

def send_telegram(msg: str, chat_id: str = "") -> bool:
    chat_id = chat_id or TELEGRAM_CHAT_ID
    if not TELEGRAM_TOKEN or not chat_id:
        return False
    try:
        r = requests.post(
            f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage",
            json={"chat_id": chat_id, "text": msg},
            timeout=10,
        )
        if r.ok:
            return True
        log.error(f"Telegram rejected the message: {r.status_code} {r.json().get('description', '')}")
    except Exception as e:
        # Not the exception text: it contains the URL, which contains the token
        log.error(f"Telegram request failed: {type(e).__name__}")
    return False


def send_public_signal(msg: str) -> bool:
    sent = send_telegram(msg)
    if TELEGRAM_PUBLIC_CHANNEL:
        send_telegram(msg, TELEGRAM_PUBLIC_CHANNEL)
    return sent


def format_signal_message(opp: OddsOpportunity) -> str:
    return (
        f"💎 VALUE BET СИГНАЛ (+{opp.edge_pct:.1f}% Edge)\n"
        f"🏆 Мач: {opp.polymarket_title}\n"
        f"✅ Избор: {opp.pick}\n"
        f"📊 Polymarket коеф: {1 / opp.polymarket_price:.2f} | Букмейкър коеф: {opp.book_decimal:.2f}\n"
        f"🔗 {opp.url}"
    )


def send_new_alerts(opportunities: list[OddsOpportunity]):
    """Alert once per bet. Unsent ones stay pending and are retried next scan."""
    conn = init_db()
    for opp in opportunities:
        key = (opp.polymarket_slug, opp.polymarket_outcome)
        if conn.execute("SELECT 1 FROM signals WHERE slug=? AND outcome=? AND telegram_sent=1", key).fetchone():
            continue
        if send_public_signal(format_signal_message(opp)):
            conn.execute("UPDATE signals SET telegram_sent=1 WHERE slug=? AND outcome=?", key)
            conn.commit()
            time.sleep(1)  # Telegram limits messages per chat
    conn.close()


# ─── Signal Tracking DB ─────────────────────────────────────────────────────

def init_db():
    conn = sqlite3.connect(str(DB_FILE))
    conn.execute("""
        CREATE TABLE IF NOT EXISTS signals (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            timestamp TEXT NOT NULL,
            sport TEXT, market_title TEXT, slug TEXT,
            outcome TEXT, side TEXT, entry_price REAL,
            poly_prob REAL, book_prob REAL, edge_pct REAL,
            confidence TEXT,
            resolved INTEGER DEFAULT 0, resolution_price REAL,
            won INTEGER, pnl REAL, resolved_at TEXT,
            telegram_sent INTEGER DEFAULT 0
        )
    """)
    conn.execute("""
        CREATE TABLE IF NOT EXISTS scan_log (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            timestamp TEXT NOT NULL,
            n_markets_scanned INTEGER,
            n_opportunities INTEGER,
            sports_checked TEXT
        )
    """)
    conn.commit()
    return conn


def save_signals(opportunities: list[OddsOpportunity]):
    conn = init_db()
    saved = 0
    for opp in opportunities:
        existing = conn.execute(
            "SELECT id FROM signals WHERE slug=? AND outcome=?",
            (opp.polymarket_slug, opp.polymarket_outcome)
        ).fetchone()
        if existing:
            continue
        conn.execute("""
            INSERT INTO signals (timestamp, sport, market_title, slug, outcome, side,
                                 entry_price, poly_prob, book_prob, edge_pct, confidence)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """, (
            datetime.now(timezone.utc).isoformat(),
            opp.sport, opp.polymarket_title, opp.polymarket_slug,
            opp.polymarket_outcome, opp.recommended_side,
            opp.polymarket_price, opp.polymarket_implied_prob,
            opp.bookmaker_avg_prob, opp.edge_pct, opp.confidence,
        ))
        saved += 1
    conn.commit()
    conn.close()
    return saved


def check_resolved_signals():
    conn = init_db()
    pending = conn.execute(
        "SELECT id, slug, outcome, side, entry_price FROM signals WHERE resolved=0"
    ).fetchall()
    if not pending:
        return []

    resolved = []
    for sig_id, slug, outcome, side, entry_price in pending:
        try:
            r = requests.get(f"{GAMMA_API}/markets", params={"slug": slug, "limit": 1, "closed": "true"}, timeout=10)
            markets = r.json()
            if not markets:
                continue
            m = markets[0]
            if not m.get("closed", False):
                continue

            outcomes_raw = m.get("outcomes", "[]")
            prices_raw = m.get("outcomePrices", "[]")
            if isinstance(outcomes_raw, str):
                outcomes_list = json.loads(outcomes_raw) if outcomes_raw else []
            else:
                outcomes_list = outcomes_raw
            if isinstance(prices_raw, str):
                prices_list = json.loads(prices_raw) if prices_raw else []
            else:
                prices_list = prices_raw

            resolution_price = None
            for i, o in enumerate(outcomes_list):
                if str(o) == outcome and i < len(prices_list):
                    resolution_price = float(prices_list[i])
                    break

            if resolution_price is None:
                continue

            if side == "BUY":
                won = 1 if resolution_price >= 0.95 else 0
                pnl = (1.0 - entry_price) if won else -entry_price
            else:
                won = 1 if resolution_price <= 0.05 else 0
                pnl = entry_price if won else -(1.0 - entry_price)

            conn.execute("""
                UPDATE signals SET resolved=1, resolution_price=?, won=?, pnl=?, resolved_at=?
                WHERE id=?
            """, (resolution_price, won, round(pnl, 4),
                  datetime.now(timezone.utc).isoformat(), sig_id))

            resolved.append({
                "id": sig_id, "slug": slug, "outcome": outcome,
                "side": side, "entry": entry_price, "resolution": resolution_price,
                "won": won, "pnl": pnl,
            })
        except Exception:
            continue

    conn.commit()
    conn.close()
    return resolved


def format_results_message(results: list[dict]) -> str:
    if not results:
        return ""
    wins = sum(1 for r in results if r["won"])
    total = len(results)
    total_pnl = sum(r["pnl"] for r in results)
    msg = f"*Results Update* -- {wins}/{total} correct ({wins/total*100:.0f}%)\n"
    msg += f"Total P&L: ${total_pnl:+.2f} per $1 stake\n\n"
    for r in results:
        icon = "W" if r["won"] else "L"
        msg += f"[{icon}] {r['side']} {r['outcome']} -> ${r['pnl']:+.4f}\n"
    return msg


# ─── Commands ────────────────────────────────────────────────────────────────

def cmd_scan():
    """Scan all sports for odds edges."""
    log.info("Fetching Polymarket sports markets...")
    poly_games = fetch_polymarket_sports()

    all_opportunities = []

    for sport_key in ESPN_SPORTS:
        games = [g for g in poly_games if g["sport_key"] == sport_key]
        if not games:
            continue
        odds = fetch_espn_odds(sport_key, games)
        sharp_odds = fetch_sharp_odds(sport_key)
        # SharpAPI adds bookmakers to games ESPN already dated
        for se in sharp_odds:
            for eo in odds:
                if same_team(se["home_team"], eo["home_team"]) and same_team(se["away_team"], eo["away_team"]):
                    eo["bookmakers"].extend(se["bookmakers"])
                    break

        if not odds and ODDS_API_KEY and sport_key in SPORT_KEYS:
            log.info(f"  ESPN empty for {sport_key}, trying Odds API fallback...")
            odds = fetch_odds(sport_key)
            for e in odds:
                e["start"] = _parse_time(e.get("commence_time"))

        if odds:
            opps = match_odds_to_polymarket(odds, games, sport_key)
            all_opportunities.extend(opps)
            matched = sum(1 for g in games if find_game(g, odds))
            log.info(f"  {sport_key}: {matched}/{len(games)} games matched, {len(opps)} opportunities")

    resolved = check_resolved_signals()
    if resolved:
        log.info(f"Resolved {len(resolved)} signals")
        results_msg = format_results_message(resolved)
        if results_msg:
            send_public_signal(results_msg)
            print(results_msg)

    conn = init_db()
    conn.execute("INSERT INTO scan_log (timestamp, n_markets_scanned, n_opportunities, sports_checked) VALUES (?,?,?,?)",
                 (datetime.now(timezone.utc).isoformat(), len(poly_games), len(all_opportunities),
                  ",".join(SPORT_KEYS)))
    conn.commit()
    conn.close()

    if not all_opportunities:
        log.info("No opportunities found. Markets are efficiently priced right now.")
        return

    all_opportunities.sort(key=lambda x: x.edge_pct, reverse=True)
    saved = save_signals(all_opportunities)
    log.info(f"Saved {saved} new signals to DB")

    print(f"\n=== SPORTS ODDS OPPORTUNITIES ({len(all_opportunities)} found) ===\n")
    for opp in all_opportunities[:20]:
        print(
            f"  {opp.confidence:6s} | {opp.recommended_side:4s} {opp.polymarket_outcome} "
            f"@ ${opp.polymarket_price:.3f} (Poly: {opp.polymarket_implied_prob:.1f}% vs Book: {opp.bookmaker_avg_prob:.1f}%) "
            f"| Edge: {opp.edge_pct:.1f}%"
        )
        print(f"         {opp.polymarket_title[:80]}")
        print()

    send_new_alerts(all_opportunities)


def cmd_no_api_scan():
    """Scan whale sports activity (no API key needed)."""
    log.info("Scanning whale sports activity...")
    try:
        r = requests.get(f"{DATA_API}/v1/leaderboard", params={
            "timePeriod": "MONTH", "orderBy": "PNL", "limit": 25
        }, timeout=15)
        lb = r.json()
    except Exception:
        lb = []

    market_counts = {}
    for entry in lb[:15]:
        wallet = entry.get("proxyWallet", "")
        name = entry.get("userName") or entry.get("pseudonym") or "???"
        try:
            r = requests.get(f"{DATA_API}/positions", params={
                "user": wallet, "sizeThreshold": 100, "limit": 20, "sortBy": "CURRENT"
            }, timeout=15)
            positions = r.json()
            for pos in positions:
                title = pos.get("title", "")
                slug = pos.get("slug", "")
                outcome = pos.get("outcome", "")
                size = pos.get("size", 0)
                tl = title.lower()
                if any(w in tl for w in ["vs.", "vs ", "win on", "spread", "o/u", "nba", "nhl", "epl"]):
                    key = (slug, outcome)
                    if key not in market_counts:
                        market_counts[key] = {"title": title, "outcome": outcome, "whales": [], "total_size": 0}
                    market_counts[key]["whales"].append(name)
                    market_counts[key]["total_size"] += size
        except Exception:
            pass
        time.sleep(0.5)

    markets = sorted(market_counts.values(), key=lambda x: len(x["whales"]), reverse=True)

    print(f"\n=== SPORTS MARKETS WITH WHALE ACTIVITY ===\n")
    for m in markets[:20]:
        whale_names = ", ".join(m["whales"][:3])
        more = f" +{len(m['whales'])-3}" if len(m["whales"]) > 3 else ""
        print(f"  [{len(m['whales'])} whales] {m['outcome']:15s} | {m['total_size']:>10,.0f} sh | {m['title'][:55]}")
        print(f"            {whale_names}{more}")
        print()


def cmd_results():
    """Show signal track record."""
    conn = init_db()

    total = conn.execute("SELECT COUNT(*) FROM signals").fetchone()[0]
    resolved_count = conn.execute("SELECT COUNT(*) FROM signals WHERE resolved=1").fetchone()[0]
    pending = total - resolved_count
    wins = conn.execute("SELECT COUNT(*) FROM signals WHERE resolved=1 AND won=1").fetchone()[0]
    losses = resolved_count - wins
    total_pnl = conn.execute("SELECT COALESCE(SUM(pnl), 0) FROM signals WHERE resolved=1").fetchone()[0]
    wr = (wins / resolved_count * 100) if resolved_count > 0 else 0

    print(f"\n=== SIGNAL TRACK RECORD ===\n")
    print(f"  Total signals: {total}")
    print(f"  Resolved: {resolved_count} ({wins}W / {losses}L = {wr:.0f}% WR)")
    print(f"  Pending: {pending}")
    print(f"  Total P&L: ${total_pnl:+.4f} per $1 stake")
    print()

    sports = conn.execute("""
        SELECT sport, COUNT(*) as total,
               SUM(CASE WHEN won=1 THEN 1 ELSE 0 END) as wins,
               SUM(pnl) as pnl
        FROM signals WHERE resolved=1 GROUP BY sport ORDER BY pnl DESC
    """).fetchall()
    if sports:
        print("  By Sport:")
        for sport, t, w, p in sports:
            print(f"    {sport:30s} | {w}/{t} ({w/t*100:.0f}% WR) | ${p:+.4f}")
        print()

    recent = conn.execute("""
        SELECT timestamp, side, outcome, market_title, edge_pct, entry_price, resolved, won, pnl
        FROM signals ORDER BY timestamp DESC LIMIT 15
    """).fetchall()
    if recent:
        print("  Recent Signals:")
        for ts, side, outcome, title, edge, entry, res, won, pnl in recent:
            date = ts[:10]
            if res:
                icon = "W" if won else "L"
                pnl_str = f"${pnl:+.3f}"
            else:
                icon = "?"
                pnl_str = "pending"
            print(f"    {date} [{icon}] {side:4s} {outcome[:20]:20s} @ ${entry:.3f} | {edge:.1f}% edge | {pnl_str} | {title[:35]}")

    conn.close()

    resolved = check_resolved_signals()
    if resolved:
        print(f"\n  Just resolved: {len(resolved)} signals")
        results_msg = format_results_message(resolved)
        if results_msg:
            send_public_signal(results_msg)
            print(results_msg)


def cmd_monitor():
    """Continuous monitoring -- start a scan every SCAN_INTERVAL seconds."""
    log.info(f"Starting sports odds monitor ({SCAN_INTERVAL}s intervals)...")
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        log.warning("Telegram alerts are OFF: set TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID")
    while True:
        started = time.monotonic()
        try:
            cmd_scan()
        except Exception as e:
            log.error(f"Scan error: {e}")
        wait = max(0, SCAN_INTERVAL - (time.monotonic() - started))
        log.info(f"Next scan in {wait:.0f}s...")
        time.sleep(wait)


def main():
    parser = argparse.ArgumentParser(description="Polymarket Sports Odds Scanner")
    parser.add_argument("--scan", action="store_true", help="Scan for odds edges (ESPN free, no key needed)")
    parser.add_argument("--whales", action="store_true", help="Scan whale sports activity (no API key needed)")
    parser.add_argument("--results", action="store_true", help="Show signal track record")
    parser.add_argument("--monitor", action="store_true", help="Continuous monitoring (2-min intervals)")
    args = parser.parse_args()

    if args.results:
        cmd_results()
    elif args.monitor:
        cmd_monitor()
    elif args.whales:
        cmd_no_api_scan()
    else:
        cmd_scan()


if __name__ == "__main__":
    main()
