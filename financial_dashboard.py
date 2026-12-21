#!/usr/bin/env python3
"""
Standalone Financial Dashboard Generator (Complete All-in-One)
- Left column:  US Macro (10 cards) + Top 10 High-Impact US Investment News
- Right column: Singapore (STI, SGD/USD, SGD/MYR + Top 10 SG News)
                Malaysia  (FBM KLCI, USD/MYR + Top 10 MY News)
- Data engine:  yfinance primary batch (threaded) + FRED, Finnhub, SGX JSON,
                Frankfurter FX fallbacks + stale cache protection.
- News engine:  30-source bank (10 US / 10 SG / 10 MY) + RSS cache-busting +
                URL & token deduplication + cross-refresh NEW-story rotation +
                free-tier Gemini AI semantic deduplication & priority ranking
                (with automatic rule-based fallback).
- Controls:     7 scoped refresh buttons wired to GitHub Actions workflow_dispatch.
"""

from __future__ import annotations

import argparse
import html
import json
import os
import re
import sys
import time
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from typing import Any
from urllib.parse import quote

import feedparser
import requests

try:
    import pandas as pd
    import yfinance as yf

    HAS_YFINANCE = True
except ImportError:
    pd = None
    yf = None
    HAS_YFINANCE = False

try:
    from dotenv import load_dotenv

    load_dotenv()
except ImportError:
    pass

try:
    from zoneinfo import ZoneInfo

    MYT = ZoneInfo("Asia/Kuala_Lumpur")
except Exception:
    MYT = timezone(timedelta(hours=8))


# ==============================================================================
# USER CONFIG SECTION
# ==============================================================================

BASE_DIR = Path(__file__).resolve().parent
OUTPUT_HTML = BASE_DIR / "dashboard.html"
CACHE_FILE = BASE_DIR / "cache.json"

HTTP_TIMEOUT_SEC = 15
FINNHUB_DELAY_SEC = 1.15   # Safe margin under Finnhub's free rate limit
FRED_DELAY_SEC = 0.25      # Safe margin under FRED's free rate limit
RSS_DELAY_SEC = 0.20

SGX_STI_ETF_CODE = "ES3"
SGX_FINNHUB_PROXY = "EWS"
BURSA_FINNHUB_PROXY = "EWM"

# Confirmed free-tier Gemini API models (tried in order if one hits 429/timeout)
GEMINI_MODELS = [
    "gemini-3.8-flash",
    "gemini-3.6-flash",
    "gemini-3.5-flash-lite",
    "gemini-3.1-flash-lite",
]

# US Macro Cards (display order)
US_MACRO_SPEC = [
    {
        "key": "sp500", "label": "S&P 500",
        "yf_symbols": ["^GSPC"], "fred_id": "SP500", "finnhub_fallback": "SPY",
        "unit": "", "decimals": 2,
    },
    {
        "key": "nasdaq", "label": "Nasdaq Composite",
        "yf_symbols": ["^IXIC"], "fred_id": "NASDAQCOM", "finnhub_fallback": "QQQ",
        "unit": "", "decimals": 2,
    },
    {
        "key": "dji", "label": "Dow Jones (DJI)",
        "yf_symbols": ["^DJI"], "fred_id": "DJIA", "finnhub_fallback": "DIA",
        "unit": "", "decimals": 2,
    },
    {
        "key": "gold", "label": "Gold (XAU/USD)",
        "yf_symbols": ["GC=F"], "fred_id": None, "finnhub_fallback": "GLD",
        "unit": "USD/oz", "decimals": 2,
    },
    {
        "key": "dxy", "label": "DXY Index",
        "yf_symbols": ["DX=F", "DX-Y.NYB"], "fred_id": None, "finnhub_fallback": "UUP",
        "unit": "", "decimals": 2,
    },
    {
        "key": "vix", "label": "VIX Volatility",
        "yf_symbols": ["^VIX"], "fred_id": "VIXCLS", "finnhub_fallback": None,
        "unit": "", "decimals": 2, "is_vix": True,
    },
    {
        "key": "cocoa", "label": "Cocoa Price",
        "yf_symbols": ["CC=F"], "fred_id": "PCOCOUSDM", "finnhub_fallback": None,
        "unit": "USD/MT", "decimals": 0, "fred_is_monthly": True,
    },
    {
        "key": "fcpo", "label": "FCPO (Palm Oil)",
        "yf_symbols": ["CPO=F"], "fred_id": "PPOILUSDM", "finnhub_fallback": None,
        "unit": "USD/MT", "decimals": 0, "fred_is_monthly": True, "show_myr": True,
    },
    {
        "key": "wti", "label": "WTI Crude Oil",
        "yf_symbols": ["CL=F"], "fred_id": "DCOILWTICO", "finnhub_fallback": "USO",
        "unit": "USD/bbl", "decimals": 2,
    },
    {
        "key": "us10y", "label": "US 10Y Bond Yield",
        "yf_symbols": ["^TNX"], "fred_id": "DGS10", "finnhub_fallback": None,
        "unit": "%", "decimals": 2, "is_yield": True,
    },
]

SCOPE_YFINANCE_TICKERS = {
    "us_data": ["^GSPC", "^IXIC", "^DJI", "GC=F", "DX=F", "DX-Y.NYB", "^VIX", "CC=F", "CPO=F", "CL=F", "^TNX", "MYR=X"],
    "sg_data": ["^STI", "SGDUSD=X", "SGDMYR=X"],
    "my_data": ["^KLSE", "MYR=X"],
}


def gnews_site_rss(domains: list[str], topic_terms: str, when: str, hl: str, gl: str, ceid: str) -> str:
    """Build a Google News RSS query scoped to curated finance publishers."""
    site_clause = " OR ".join(f"site:{d}" for d in domains)
    query = f"({site_clause}) ({topic_terms}) when:{when}" if topic_terms else f"({site_clause}) when:{when}"
    return f"https://news.google.com/rss/search?q={quote(query, safe='')}&hl={hl}&gl={gl}&ceid={ceid}"


# ==============================================================================
# 30-SOURCE HIGH-IMPACT NEWS BANK (10 US · 10 SG · 10 MY)
# ==============================================================================

# US Top 10: Reuters, Bloomberg, WSJ, CNBC, Financial Times, MarketWatch,
#            Barron's, Yahoo Finance, Morningstar, The Economist
US_RSS_FEEDS = [
    {
        "name": "Reuters · Bloomberg · WSJ · FT",
        "url": gnews_site_rss(
            ["reuters.com", "bloomberg.com", "wsj.com", "ft.com"],
            'markets OR Federal Reserve OR Treasury OR inflation OR "S&P 500" OR Nasdaq OR gold OR oil OR tariff OR earnings',
            "2d", "en-US", "US", "US:en",
        ),
    },
    {
        "name": "Barron's · Morningstar · Economist",
        "url": gnews_site_rss(
            ["barrons.com", "morningstar.com", "economist.com"],
            "markets OR stocks OR economy OR Fed OR yield OR inflation OR earnings OR commodities",
            "3d", "en-US", "US", "US:en",
        ),
    },
    {
        "name": "Yahoo Finance",
        "url": "https://feeds.finance.yahoo.com/rss/2.0/headline?s=%5EGSPC,%5EIXIC,%5EDJI,GC=F,CL=F&region=US&lang=en-US",
    },
    {"name": "CNBC Finance", "url": "https://www.cnbc.com/id/10000664/device/rss/rss.html"},
    {"name": "CNBC Economy", "url": "https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=20910258"},
    {"name": "MarketWatch", "url": "https://feeds.marketwatch.com/marketwatch/topstories"},
]

# SG Top 10: Business Times, The Edge Singapore, CNA Business, Straits Times Business,
#            SGX, DealStreetAsia, Money FM 89.3, Nikkei Asia, Bloomberg Asia, Reuters APAC
SG_RSS_FEEDS = [
    {
        "name": "Business Times · Edge SG · DealStreetAsia",
        "url": gnews_site_rss(
            ["businesstimes.com.sg", "theedgesingapore.com", "dealstreetasia.com"],
            "Singapore OR SGX OR STI OR REIT OR MAS OR bank OR earnings OR IPO OR economy OR SGD",
            "3d", "en-SG", "SG", "SG:en",
        ),
    },
    {
        "name": "Nikkei Asia · Bloomberg · Reuters (SG)",
        "url": gnews_site_rss(
            ["asia.nikkei.com", "bloomberg.com", "reuters.com"],
            'Singapore OR SGX OR "Straits Times Index" OR MAS OR SGD OR DBS OR OCBC OR UOB',
            "3d", "en-SG", "SG", "SG:en",
        ),
    },
    {
        "name": "SGX · Money FM 89.3",
        "url": gnews_site_rss(
            ["sgx.com", "moneyfm893.sg"],
            "",
            "7d", "en-SG", "SG", "SG:en",
        ),
    },
    {"name": "CNA Business", "url": "https://www.channelnewsasia.com/api/v1/rss-outbound-feed?_format=xml&category=6936"},
    {"name": "Straits Times Business", "url": "https://www.straitstimes.com/news/business/rss.xml"},
]

# MY Top 10: The Edge Malaysia, The Star Business, Bernama, The Malaysian Reserve,
#            NST Business, The Sun Business, Bursa Malaysia, BNM, SC Malaysia, DOSM
MY_RSS_FEEDS = [
    {
        "name": "The Edge MY · The Star · Bernama",
        "url": gnews_site_rss(
            ["theedgemalaysia.com", "thestar.com.my", "bernama.com"],
            'Bursa OR KLCI OR ringgit OR BNM OR OPR OR "palm oil" OR FCPO OR earnings OR economy OR Malaysia stocks',
            "3d", "en-MY", "MY", "MY:en",
        ),
    },
    {
        "name": "Malaysian Reserve · NST · The Sun",
        "url": gnews_site_rss(
            ["themalaysianreserve.com", "malaysianreserve.com", "nst.com.my", "thesun.my", "thesundaily.my"],
            'Bursa OR KLCI OR ringgit OR BNM OR OPR OR "palm oil" OR Malaysia business OR earnings OR GDP',
            "3d", "en-MY", "MY", "MY:en",
        ),
    },
    {
        "name": "Bursa MY · BNM · SC · DOSM",
        "url": gnews_site_rss(
            ["bursamalaysia.com", "bnm.gov.my", "sc.com.my", "dosm.gov.my"],
            "",
            "7d", "en-MY", "MY", "MY:en",
        ),
    },
    {
        "name": "Yahoo Finance MY",
        "url": "https://feeds.finance.yahoo.com/rss/2.0/headline?s=%5EKLSE,1155.KL,1295.KL,5347.KL&region=MY&lang=en-MY",
    },
]

TRUSTED_PUBLISHERS = [
    "reuters", "bloomberg", "wall street journal", "wsj", "cnbc", "financial times",
    "marketwatch", "barron", "yahoo finance", "morningstar", "the economist",
    "business times", "the edge", "cna", "channel newsasia", "straits times",
    "sgx", "dealstreetasia", "money fm", "nikkei",
    "the star", "bernama", "malaysian reserve", "new straits times", "nst",
    "the sun", "bursa malaysia", "bank negara", "bnm", "securities commission",
    "department of statistics", "dosm",
]

OFFICIAL_INSTITUTION_KEYWORDS = [
    "bank negara", "bnm", "securities commission", "dosm", "department of statistics",
    "bursa malaysia", "sgx", "monetary authority", "mas", "federal reserve", "fomc",
]

NEWS_POSITIVE_KEYWORDS = {
    "us": [
        "fed", "fomc", "powell", "rate cut", "rate hike", "interest rate", "treasury",
        "10-year", "yield", "cpi", "pce", "inflation", "payroll", "jobs report", "gdp",
        "recession", "tariff", "trade war", "s&p 500", "nasdaq", "dow", "vix",
        "earnings", "guidance", "forecast", "gold", "dollar", "dxy", "wti", "crude",
        "opec", "cocoa", "palm oil", "semiconductor", "ai", "china", "sanction",
        "merger", "acquisition", "ipo", "bank", "credit", "bond",
    ],
    "sg": [
        "sgx", "sti", "straits times index", "mas", "monetary authority", "singapore",
        "sgd", "dbs", "ocbc", "uob", "singtel", "s-reit", "reit", "dividend",
        "earnings", "profit", "guidance", "ipo", "gdp", "inflation", "cpi", "nodx",
        "exports", "trade", "tariff", "interest rate", "sora", "t-bill", "bank",
        "property", "data centre", "data center", "semiconductor", "merger", "buyback",
    ],
    "my": [
        "bursa", "klci", "fbm klci", "bnm", "bank negara", "opr", "ringgit", "myr",
        "usd/myr", "malaysia", "fcpo", "palm oil", "cpo", "mpob", "cocoa", "dosm",
        "securities commission", "petronas", "tenaga", "maybank", "cimb", "public bank",
        "earnings", "profit", "dividend", "ipo", "gdp", "inflation", "cpi", "exports",
        "trade", "tariff", "budget", "subsidy", "data centre", "data center", "js-sez",
        "johor", "semiconductor", "foreign inflow", "foreign outflow", "plantation",
    ],
}

NEWS_NEGATIVE_KEYWORDS = [
    "horoscope", "celebrity", "k-pop", "taylor swift", "podcast", "quiz", "crossword",
    "recipe", "restaurant review", "travel guide", "best credit cards", "lottery",
    "toto", "4d", "football", "premier league", "badminton", "movie review",
    "lifestyle", "concert", "fashion", "wedding", "crime", "murder", "accident",
]

STOP_WORDS = {
    "about", "after", "amid", "back", "being", "could", "from", "have", "into",
    "market", "markets", "more", "news", "over", "report", "reports", "said",
    "says", "share", "shares", "stock", "stocks", "that", "their", "this",
    "today", "update", "week", "what", "will", "with", "year", "years",
}

BROWSER_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/132.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
}


# ==============================================================================
# HELPERS: TIME, SECRET REDACTION, CACHE, SAFE FORMATTING
# ==============================================================================

def now_myt() -> datetime:
    return datetime.now(MYT)


def fmt_myt(dt: datetime | None = None) -> str:
    dt = dt or now_myt()
    return dt.astimezone(MYT).strftime("%Y-%m-%d %H:%M MYT")


def get_secret(env_name: str) -> str:
    return os.environ.get(env_name, "").strip()


def redact_secrets(text: str) -> str:
    if not text:
        return ""
    sanitized = str(text)
    for var in ("FINNHUB_API_KEY", "FRED_API_KEY", "GEMINI_API_KEY", "ITICK_API_KEY"):
        val = get_secret(var)
        if val:
            sanitized = sanitized.replace(val, "[REDACTED]")
    sanitized = re.sub(r"(api_key|token|key)=([^&\s]+)", r"\1=[REDACTED]", sanitized, flags=re.I)
    return sanitized


def load_cache() -> dict[str, Any]:
    if not CACHE_FILE.exists():
        return {}
    try:
        return json.loads(CACHE_FILE.read_text(encoding="utf-8"))
    except Exception:
        return {}


def save_cache(cache: dict[str, Any]) -> None:
    try:
        CACHE_FILE.write_text(json.dumps(cache, indent=2, ensure_ascii=False), encoding="utf-8")
    except Exception as exc:
        print(f"[WARN] Could not write cache file: {exc}", file=sys.stderr)


def safe_float(val: Any) -> float | None:
    if val is None:
        return None
    if isinstance(val, (int, float)):
        return None if val != val else float(val)
    s = str(val).strip().replace(",", "").replace("%", "")
    if not s or s in {".", "-", "N/A", "null", "None", "nan"}:
        return None
    try:
        v = float(s)
        return None if v != v else v
    except ValueError:
        return None


def fmt_num(val: float | None, decimals: int = 2) -> str:
    if val is None:
        return "—"
    return f"{val:,.{decimals}f}"


def fmt_signed(val: float | None, decimals: int = 2, suffix: str = "") -> str:
    if val is None:
        return "—"
    sign = "+" if val > 0 else ""
    return f"{sign}{val:,.{decimals}f}{suffix}"


def change_class(val: float | None) -> str:
    if val is None or val == 0:
        return "flat"
    return "up" if val > 0 else "down"


def vix_sentiment(vix_val: float | None) -> tuple[str, str, int]:
    if vix_val is None:
        return ("Unknown", "flat", 50)
    if vix_val < 12:
        return ("Extreme Greed", "up", 12)
    if vix_val < 16:
        return ("Greed", "up", 32)
    if vix_val < 20:
        return ("Neutral", "flat", 52)
    if vix_val < 25:
        return ("Fear", "down", 74)
    return ("Extreme Fear", "down", 92)


# ==============================================================================
# YFINANCE BATCH FETCHER (THREADED FOR SPEED)
# ==============================================================================

def extract_close_series(df: Any, symbol: str):
    if df is None or df.empty:
        return None
    if isinstance(df.columns, pd.MultiIndex):
        lvl0 = df.columns.get_level_values(0)
        if symbol in lvl0:
            sub = df[symbol]
            if hasattr(sub, "columns") and "Close" in sub.columns:
                return sub["Close"].dropna()
        if "Close" in lvl0:
            sub = df["Close"]
            if hasattr(sub, "columns") and symbol in sub.columns:
                return sub[symbol].dropna()
        return None
    if "Close" in df.columns:
        return df["Close"].dropna()
    return None


def fetch_yfinance_batch(tickers: list[str]) -> dict[str, dict[str, Any]]:
    if not HAS_YFINANCE or not tickers:
        return {}

    unique_tickers = list(dict.fromkeys(tickers))
    results: dict[str, dict[str, Any]] = {}
    try:
        df = yf.download(
            tickers=unique_tickers,
            period="5d",
            interval="1d",
            group_by="ticker",
            auto_adjust=False,
            progress=False,
            threads=True,
        )
    except Exception as exc:
        print(f"[WARN] yfinance batch download failed: {redact_secrets(str(exc))}", file=sys.stderr)
        return {}

    for sym in unique_tickers:
        try:
            series = extract_close_series(df, sym)
            if series is None or len(series) == 0:
                continue
            curr = safe_float(series.iloc[-1])
            if curr is None:
                continue
            prev = safe_float(series.iloc[-2]) if len(series) >= 2 else None

            if sym == "^TNX" and curr > 25.0:
                curr = curr / 10.0
                if prev is not None and prev > 25.0:
                    prev = prev / 10.0

            chg = (curr - prev) if prev is not None else None
            pct = ((chg / prev) * 100.0) if (chg is not None and prev) else None

            last_idx = series.index[-1]
            as_of = f"Close: {last_idx.strftime('%Y-%m-%d')}" if hasattr(last_idx, "strftime") else "yfinance"

            results[sym] = {
                "symbol": sym,
                "price": curr,
                "change": chg,
                "pct_change": pct,
                "as_of": as_of,
            }
        except Exception:
            continue

    print(f"  - yfinance loaded {len(results)}/{len(unique_tickers)} tickers: {sorted(results.keys())}")
    return results


# ==============================================================================
# BACKUP MARKET FETCHERS (FRED, FINNHUB, FRANKFURTER FX, SGX JSON)
# ==============================================================================

def fetch_finnhub_quote(symbol: str, api_key: str) -> dict[str, Any]:
    url = "https://finnhub.io/api/v1/quote"
    resp = requests.get(
        url,
        params={"symbol": symbol},
        headers={"X-Finnhub-Token": api_key},
        timeout=HTTP_TIMEOUT_SEC,
    )
    resp.raise_for_status()
    data = resp.json()

    price = safe_float(data.get("c"))
    if price is None or price == 0:
        raise ValueError(f"Finnhub returned empty/zero quote for '{symbol}': {data}")

    ts = data.get("t")
    as_of = fmt_myt(datetime.fromtimestamp(ts, tz=timezone.utc)) if isinstance(ts, (int, float)) and ts > 0 else ""

    return {
        "symbol": symbol,
        "price": price,
        "change": safe_float(data.get("d")),
        "pct_change": safe_float(data.get("dp")),
        "as_of": as_of,
    }


def fetch_fred_latest(series_id: str, api_key: str) -> dict[str, Any]:
    url = "https://api.stlouisfed.org/fred/series/observations"
    params = {
        "series_id": series_id,
        "sort_order": "desc",
        "limit": 12,
        "api_key": api_key,
        "file_type": "json",
    }
    resp = requests.get(url, params=params, timeout=HTTP_TIMEOUT_SEC)
    resp.raise_for_status()
    obs = resp.json().get("observations", [])

    valid = [(o.get("date", ""), safe_float(o.get("value"))) for o in obs]
    valid = [(d, v) for d, v in valid if v is not None]
    if not valid:
        raise ValueError(f"FRED series '{series_id}' returned no numeric values")

    curr_date, curr_val = valid[0]
    prev_val = valid[1][1] if len(valid) >= 2 else None
    chg = (curr_val - prev_val) if prev_val is not None else None
    pct = ((chg / prev_val) * 100.0) if (chg is not None and prev_val) else None

    return {
        "price": curr_val,
        "change": chg,
        "pct_change": pct,
        "as_of": f"Obs: {curr_date}",
    }


def fetch_frankfurter_fx(base: str, symbols: list[str]) -> dict[str, dict[str, Any]]:
    start_d = (datetime.now(timezone.utc).date() - timedelta(days=10)).strftime("%Y-%m-%d")
    url = f"https://api.frankfurter.dev/v1/{start_d}.."
    resp = requests.get(
        url,
        params={"base": base, "symbols": ",".join(symbols)},
        timeout=HTTP_TIMEOUT_SEC,
    )
    resp.raise_for_status()
    rates_by_date = resp.json().get("rates", {})
    dates = sorted(rates_by_date.keys())
    if not dates:
        raise ValueError(f"Frankfurter returned no FX dates for base={base}")

    latest_date = dates[-1]
    prev_date = dates[-2] if len(dates) >= 2 else None

    out: dict[str, dict[str, Any]] = {}
    for sym in symbols:
        curr = safe_float(rates_by_date[latest_date].get(sym))
        prev = safe_float(rates_by_date[prev_date].get(sym)) if prev_date else None
        chg = (curr - prev) if (curr is not None and prev is not None) else None
        pct = ((chg / prev) * 100.0) if (chg is not None and prev) else None
        out[sym] = {
            "pair": f"{base}/{sym}",
            "price": curr,
            "change": chg,
            "pct_change": pct,
            "as_of": f"Ref date: {latest_date}",
        }
    return out


def fetch_sgx_es3() -> dict[str, Any] | None:
    sgx_headers = {
        **BROWSER_HEADERS,
        "Referer": "https://www.sgx.com/securities/securities-prices",
        "Origin": "https://www.sgx.com",
    }
    endpoints = [
        ("https://api.sgx.com/securities/v1.1", {"excludetypes": "bonds", "params": "nc,n,lt,c,p,vl"}),
        ("https://api.sgx.com/securities/v1.1/stocks", {}),
    ]
    for url, params in endpoints:
        try:
            resp = requests.get(url, params=params, headers=sgx_headers, timeout=HTTP_TIMEOUT_SEC)
            resp.raise_for_status()
            payload = resp.json()
            raw_list = payload.get("data", [])
            if isinstance(raw_list, dict):
                raw_list = raw_list.get("prices", []) or raw_list.get("items", [])
            if not isinstance(raw_list, list):
                continue
            for entry in raw_list:
                if not isinstance(entry, dict):
                    continue
                code = str(entry.get("nc") or entry.get("code") or "").upper()
                if code == SGX_STI_ETF_CODE:
                    price = safe_float(entry.get("lt") or entry.get("last"))
                    if price is not None:
                        return {
                            "label": "STI Index (ES3 ETF)",
                            "price": price,
                            "change": safe_float(entry.get("c") or entry.get("chg")),
                            "pct_change": safe_float(entry.get("p") or entry.get("pct")),
                            "unit": "SGD",
                            "decimals": 3,
                            "as_of": "SGX Delayed Snapshot",
                            "tag": "BACKUP · SGX (ES3)",
                        }
        except Exception:
            continue
    return None


# ==============================================================================
# PANEL RUNNER & MARKET DATA PANELS
# ==============================================================================

def run_panel_with_cache(panel_key: str, fetcher_fn, cache: dict[str, Any]) -> dict[str, Any]:
    try:
        result = fetcher_fn()
        result["status"] = "ok"
        result["stale"] = False
        result["error"] = None
        result["fetched_at"] = fmt_myt()
        cache[panel_key] = result
        return result
    except Exception as exc:
        err_msg = redact_secrets(f"{type(exc).__name__}: {exc}")
        cached = cache.get(panel_key)
        if cached:
            stale_copy = dict(cached)
            stale_copy["status"] = "stale"
            stale_copy["stale"] = True
            stale_copy["error"] = err_msg
            return stale_copy
        return {
            "status": "error",
            "stale": False,
            "error": err_msg,
            "source": "Unavailable",
            "delayed": False,
            "fetched_at": fmt_myt(),
            "items": [],
        }


def fetch_us_macro_panel(yf_data: dict[str, dict[str, Any]], usd_myr_rate: float | None = None) -> dict[str, Any]:
    fred_key = get_secret("FRED_API_KEY")
    finnhub_key = get_secret("FINNHUB_API_KEY")
    items = []
    errors = []
    sources_used = set()

    for spec in US_MACRO_SPEC:
        label = spec["label"]
        is_yield = bool(spec.get("is_yield"))
        row = None
        err_parts = []

        for y_sym in spec.get("yf_symbols") or []:
            if y_sym in yf_data:
                q = yf_data[y_sym]
                row = {
                    "key": spec["key"],
                    "label": label,
                    "price": q["price"],
                    "change": q["change"],
                    "pct_change": q["pct_change"],
                    "unit": spec.get("unit", ""),
                    "decimals": spec.get("decimals", 2),
                    "as_of": q["as_of"],
                    "tag": f"yfinance ({y_sym})",
                    "is_vix": bool(spec.get("is_vix")),
                    "is_yield": is_yield,
                }
                sources_used.add("yfinance (Yahoo)")
                break

        if row is None and spec.get("fred_id") and fred_key:
            try:
                q = fetch_fred_latest(spec["fred_id"], fred_key)
                time.sleep(FRED_DELAY_SEC)
                tag = "MONTHLY · FRED" if spec.get("fred_is_monthly") else f"BACKUP · FRED ({spec['fred_id']})"
                row = {
                    "key": spec["key"],
                    "label": label,
                    "price": q["price"],
                    "change": q["change"],
                    "pct_change": q["pct_change"],
                    "unit": spec.get("unit", ""),
                    "decimals": spec.get("decimals", 2),
                    "as_of": q["as_of"],
                    "tag": tag,
                    "is_vix": bool(spec.get("is_vix")),
                    "is_yield": is_yield,
                }
                sources_used.add("FRED Backup")
            except Exception as exc:
                err_parts.append(f"FRED: {redact_secrets(str(exc))}")

        if row is None and spec.get("finnhub_fallback") and finnhub_key:
            fb_sym = spec["finnhub_fallback"]
            try:
                q = fetch_finnhub_quote(fb_sym, finnhub_key)
                time.sleep(FINNHUB_DELAY_SEC)
                row = {
                    "key": spec["key"],
                    "label": label,
                    "price": q["price"],
                    "change": q["change"],
                    "pct_change": q["pct_change"],
                    "unit": "USD",
                    "decimals": 2,
                    "as_of": q["as_of"],
                    "tag": f"BACKUP PROXY ({fb_sym})",
                    "is_vix": False,
                    "is_yield": False,
                }
                sources_used.add("Finnhub Backup")
            except Exception as exc:
                err_parts.append(f"Finnhub: {redact_secrets(str(exc))}")

        if row:
            if spec.get("show_myr") and usd_myr_rate and row.get("price") is not None:
                myr_equiv = row["price"] * usd_myr_rate
                row["extra_note"] = f"≈ MYR {myr_equiv:,.0f}/MT (USD/MYR {usd_myr_rate:.3f})"
            items.append(row)
        else:
            errors.append(f"{label} ({'; '.join(err_parts) or 'No data'})")
            items.append({
                "key": spec["key"],
                "label": label,
                "price": None,
                "change": None,
                "pct_change": None,
                "unit": spec.get("unit", ""),
                "decimals": 2,
                "as_of": "Unavailable",
                "tag": "ERR",
                "is_vix": False,
                "is_yield": False,
            })

    if all(i["price"] is None for i in items):
        raise RuntimeError("All US Macro feeds failed: " + " | ".join(errors[:2]))

    return {
        "source": " + ".join(sorted(sources_used)),
        "delayed": True,
        "items": items,
        "partial_errors": errors,
    }


def fetch_sg_market_panel(yf_data: dict[str, dict[str, Any]]) -> dict[str, Any]:
    items = []
    notes = []
    sources_used = set()

    sti_card = None
    if "^STI" in yf_data:
        q = yf_data["^STI"]
        sti_card = {
            "label": "Straits Times Index (STI)",
            "price": q["price"],
            "change": q["change"],
            "pct_change": q["pct_change"],
            "unit": "",
            "decimals": 2,
            "as_of": q["as_of"],
            "tag": "yfinance (^STI)",
        }
        sources_used.add("yfinance (Yahoo)")
    else:
        sti_card = fetch_sgx_es3()
        if sti_card:
            sources_used.add("SGX JSON Backup")
        else:
            finnhub_key = get_secret("FINNHUB_API_KEY")
            if finnhub_key:
                try:
                    q = fetch_finnhub_quote(SGX_FINNHUB_PROXY, finnhub_key)
                    time.sleep(FINNHUB_DELAY_SEC)
                    sti_card = {
                        "label": "STI Proxy (EWS ETF)",
                        "price": q["price"],
                        "change": q["change"],
                        "pct_change": q["pct_change"],
                        "unit": "USD",
                        "decimals": 2,
                        "as_of": q["as_of"],
                        "tag": f"BACKUP PROXY ({SGX_FINNHUB_PROXY})",
                    }
                    sources_used.add("Finnhub Backup")
                except Exception as exc:
                    notes.append(f"STI unavailable: {redact_secrets(str(exc))}")

    if sti_card:
        items.append(sti_card)

    fx_fallback_needed = []
    for pair_label, y_sym, unit in [("SGD/USD", "SGDUSD=X", "USD"), ("SGD/MYR", "SGDMYR=X", "MYR")]:
        if y_sym in yf_data:
            q = yf_data[y_sym]
            items.append({
                "label": pair_label,
                "price": q["price"],
                "change": q["change"],
                "pct_change": q["pct_change"],
                "unit": unit,
                "decimals": 4,
                "as_of": q["as_of"],
                "tag": f"yfinance ({y_sym})",
            })
            sources_used.add("yfinance (Yahoo)")
        else:
            fx_fallback_needed.append(unit)

    if fx_fallback_needed:
        try:
            fx = fetch_frankfurter_fx("SGD", fx_fallback_needed)
            for sym in fx_fallback_needed:
                f = fx[sym]
                items.append({
                    "label": f["pair"],
                    "price": f["price"],
                    "change": f["change"],
                    "pct_change": f["pct_change"],
                    "unit": sym,
                    "decimals": 4,
                    "as_of": f["as_of"],
                    "tag": "BACKUP · FRANKFURTER",
                })
            sources_used.add("Frankfurter FX Backup")
        except Exception as exc:
            notes.append(f"SGD FX backup failed: {redact_secrets(str(exc))}")

    if not items:
        raise RuntimeError(" | ".join(notes) or "SG market data unavailable")

    return {
        "source": " + ".join(sorted(sources_used)),
        "delayed": True,
        "items": items,
        "notes": notes,
    }


def fetch_my_market_panel(yf_data: dict[str, dict[str, Any]]) -> dict[str, Any]:
    items = []
    notes = []
    sources_used = set()

    # 1. FBM KLCI Index (yfinance ^KLSE -> Finnhub EWM backup)
    if "^KLSE" in yf_data:
        q = yf_data["^KLSE"]
        items.append({
            "label": "FBM KLCI Index",
            "price": q["price"],
            "change": q["change"],
            "pct_change": q["pct_change"],
            "unit": "",
            "decimals": 2,
            "as_of": q["as_of"],
            "tag": "yfinance (^KLSE)",
        })
        sources_used.add("yfinance (Yahoo)")
    else:
        finnhub_key = get_secret("FINNHUB_API_KEY")
        if finnhub_key:
            try:
                q = fetch_finnhub_quote(BURSA_FINNHUB_PROXY, finnhub_key)
                time.sleep(FINNHUB_DELAY_SEC)
                items.append({
                    "label": "FBM KLCI Proxy (EWM ETF)",
                    "price": q["price"],
                    "change": q["change"],
                    "pct_change": q["pct_change"],
                    "unit": "USD",
                    "decimals": 2,
                    "as_of": q["as_of"],
                    "tag": f"BACKUP PROXY ({BURSA_FINNHUB_PROXY})",
                })
                sources_used.add("Finnhub Backup")
                notes.append("yfinance ^KLSE unavailable; showing EWM ETF proxy.")
            except Exception as exc:
                notes.append(f"KLCI unavailable: {redact_secrets(str(exc))}")
        else:
            notes.append("yfinance ^KLSE unavailable and FINNHUB_API_KEY not set.")

    # 2. USD/MYR Currency (yfinance MYR=X -> Frankfurter FX backup)
    if "MYR=X" in yf_data:
        q = yf_data["MYR=X"]
        items.append({
            "label": "USD/MYR",
            "price": q["price"],
            "change": q["change"],
            "pct_change": q["pct_change"],
            "unit": "MYR",
            "decimals": 4,
            "as_of": q["as_of"],
            "tag": "yfinance (MYR=X)",
        })
        sources_used.add("yfinance (Yahoo)")
    else:
        try:
            f = fetch_frankfurter_fx("USD", ["MYR"])["MYR"]
            items.append({
                "label": "USD/MYR",
                "price": f["price"],
                "change": f["change"],
                "pct_change": f["pct_change"],
                "unit": "MYR",
                "decimals": 4,
                "as_of": f["as_of"],
                "tag": "BACKUP · FRANKFURTER",
            })
            sources_used.add("Frankfurter FX Backup")
        except Exception as exc:
            notes.append(f"USD/MYR unavailable: {redact_secrets(str(exc))}")

    if not items:
        raise RuntimeError(" | ".join(notes) or "Malaysia market data unavailable")

    return {
        "source": " + ".join(sorted(sources_used)),
        "delayed": True,
        "items": items,
        "notes": notes,
    }


# ==============================================================================
# NEWS ENGINE: CACHE-BUSTED RSS + DEDUPLICATION + GEMINI AI PRIORITY FILTER
# ==============================================================================

def normalize_url(url: str) -> str:
    return url.split("?")[0].rstrip("/").lower()


def headline_tokens(title: str) -> set[str]:
    words = re.findall(r"[a-z0-9]{4,}", title.lower())
    return {w for w in words if w not in STOP_WORDS}


def headline_signature(title: str) -> str:
    return " ".join(sorted(headline_tokens(title)))


def parse_entry_timestamp(entry: Any) -> float:
    for attr in ("published_parsed", "updated_parsed"):
        parsed = getattr(entry, attr, None)
        if parsed:
            try:
                return time.mktime(parsed)
            except Exception:
                pass
    for attr in ("published", "updated"):
        raw = entry.get(attr)
        if raw:
            try:
                return parsedate_to_datetime(raw).timestamp()
            except Exception:
                pass
    return 0.0


def extract_publisher_and_clean_title(title: str, entry: Any, fallback_source: str) -> tuple[str, str]:
    publisher = fallback_source
    src_obj = entry.get("source")
    if isinstance(src_obj, dict) and src_obj.get("title"):
        publisher = str(src_obj["title"]).strip()
    elif " - " in title:
        parts = title.rsplit(" - ", 1)
        if len(parts[1]) <= 45:
            title, publisher = parts[0].strip(), parts[1].strip()
    if title.endswith(f" - {publisher}"):
        title = title[: -(len(publisher) + 3)].strip()
    return title, publisher


def score_article(title: str, summary: str, publisher: str, ts: float, region: str) -> float:
    title_l = title.lower()
    text_l = f"{title_l} {summary.lower()}"
    pub_l = publisher.lower()
    score = 0.0

    for kw in NEWS_POSITIVE_KEYWORDS[region]:
        if kw in title_l:
            score += 3.5
        elif kw in text_l:
            score += 1.5

    if any(tp in pub_l for tp in TRUSTED_PUBLISHERS):
        score += 3.5

    if any(inst in pub_l or inst in title_l for inst in OFFICIAL_INSTITUTION_KEYWORDS):
        score += 2.5

    for neg in NEWS_NEGATIVE_KEYWORDS:
        if neg in text_l:
            score -= 8.0

    if ts > 0:
        age_hours = max(0.0, (time.time() - ts) / 3600.0)
        if age_hours <= 8:
            score += 4.5
        elif age_hours <= 24:
            score += 3.0
        elif age_hours <= 48:
            score += 1.5
        elif age_hours <= 96:
            score += 0.5
        else:
            score -= 2.0

    return score


def deduplicate_and_rank(
    articles: list[dict[str, Any]],
    region: str,
    limit: int = 30,
    prev_urls: set[str] | None = None,
    prev_sigs: set[str] | None = None,
) -> list[dict[str, Any]]:
    prev_urls = prev_urls or set()
    prev_sigs = prev_sigs or set()

    for a in articles:
        base_score = score_article(a["title"], a.get("summary", ""), a.get("source", ""), a.get("ts", 0.0), region)
        was_shown = (normalize_url(a["url"]) in prev_urls) or (headline_signature(a["title"]) in prev_sigs)
        a["previously_shown"] = was_shown
        # Mildly demote already-shown items so newer news surfaces when Refresh is clicked
        a["score"] = base_score - (3.0 if was_shown else 0.0)

    articles.sort(key=lambda x: (x["score"], x.get("ts", 0.0)), reverse=True)

    selected: list[dict[str, Any]] = []
    seen_urls: set[str] = set()
    seen_token_sets: list[set[str]] = []

    for a in articles:
        norm_u = normalize_url(a["url"])
        if norm_u in seen_urls:
            continue
        tokens = headline_tokens(a["title"])
        if not tokens:
            continue
        is_dup = any(
            (len(tokens & prev) / max(1, min(len(tokens), len(prev)))) >= 0.45
            for prev in seen_token_sets
        )
        if not is_dup:
            seen_urls.add(norm_u)
            seen_token_sets.append(tokens)
            a["impact"] = "HIGH IMPACT" if a["score"] >= 11.0 else ("KEY MOVE" if a["score"] >= 7.5 else "")
            selected.append(a)
        if len(selected) >= limit:
            break

    return selected


def strip_json_fences(raw: str) -> str:
    cleaned = raw.strip()
    if cleaned.startswith("```"):
        cleaned = re.sub(r"^```(?:json)?\s*", "", cleaned, flags=re.I)
        cleaned = re.sub(r"\s*```$", "", cleaned)
    return cleaned.strip()


def ai_rank_high_priority_news(
    candidates: list[dict[str, Any]],
    region: str,
    limit: int = 10,
) -> tuple[list[dict[str, Any]], str | None]:
    """Use free-tier Gemini API for semantic deduplication, priority ranking, and freshness."""
    api_key = get_secret("GEMINI_API_KEY")
    if not api_key or not candidates:
        return candidates[:limit], None

    region_context = {
        "us": "US macroeconomy, Fed/FOMC, Treasuries, S&P 500/Nasdaq/DJI, DXY, Gold, WTI, Cocoa, tariffs, mega-cap earnings",
        "sg": "Singapore economy, MAS policy, SGD/USD & SGD/MYR, SGX/STI, S-REITs, DBS/OCBC/UOB/Singtel, regional trade",
        "my": "Malaysia economy, BNM/OPR, USD/MYR ringgit, Bursa Malaysia/FBM KLCI, FCPO palm oil, DOSM/SC releases, major MY corporates",
    }[region]

    compact_list = [
        {
            "id": idx,
            "title": a["title"],
            "source": a.get("source", ""),
            "published_myt": a.get("published_myt", ""),
            "previously_shown": bool(a.get("previously_shown")),
            "summary": a.get("summary", "")[:180],
        }
        for idx, a in enumerate(candidates)
    ]

    prompt = (
        f"You are a senior institutional portfolio manager curating a live market brief for {region.upper()}.\n"
        f"Focus areas: {region_context}.\n\n"
        f"Select the {limit} HIGHEST-PRIORITY, NON-DUPLICATE stories from the numbered candidates below.\n"
        "STRICT RULES:\n"
        "1. SEMANTIC DEDUPLICATION: Never select two articles covering the same underlying event, even if worded differently by different publishers. Keep only the single best/newest source per event.\n"
        "2. FRESHNESS ON REFRESH: Favor unseen/breaking items (`previously_shown: false`) over `previously_shown: true` items, UNLESS a previously shown story remains a major Tier-1 shock (e.g., central bank rate move, inflation/jobs surprise, major tariff or market crash).\n"
        "3. PRIORITY RUBRIC: Rank HIGH IMPACT (central banks, CPI/GDP/jobs, tariffs/geopolitics, major FX/yield/commodity shocks, official regulator/exchange announcements) above KEY MOVE (index-heavyweight earnings surprises, M&A, IPOs, sector-wide policy shifts). Reject opinion fluff, generic investing tips, and minor corporate PR.\n\n"
        'Return ONLY a JSON array ordered from highest to lowest priority:\n'
        '[{"id": <int>, "impact": "HIGH IMPACT" | "KEY MOVE" | "", "why": "<max 14-word investor takeaway>"}]\n\n'
        f"Candidates:\n{json.dumps(compact_list, ensure_ascii=False)}"
    )

    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        # No deprecated sampling params (temperature/top_p/top_k) for Gemini 3.6+
        "generationConfig": {"responseMimeType": "application/json"},
    }

    for model in GEMINI_MODELS:
        try:
            url = f"[https://generativelanguage.googleapis.com/v1beta/models/](https://generativelanguage.googleapis.com/v1beta/models/){model}:generateContent"
            resp = requests.post(
                url,
                headers={"Content-Type": "application/json", "x-goog-api-key": api_key},
                json=payload,
                timeout=30,
            )
            if resp.status_code in (404, 429, 500, 503):
                print(f"[WARN] Gemini ({model}) HTTP {resp.status_code} for {region}; trying next model.", file=sys.stderr)
                continue
            resp.raise_for_status()
            data = resp.json()
            raw_text = data["candidates"][0]["content"]["parts"][0]["text"]
            picks = json.loads(strip_json_fences(raw_text))
            if not isinstance(picks, list):
                continue

            selected: list[dict[str, Any]] = []
            used_ids: set[int] = set()
            for p in picks:
                if not isinstance(p, dict):
                    continue
                idx = p.get("id")
                if isinstance(idx, int) and not isinstance(idx, bool) and 0 <= idx < len(candidates) and idx not in used_ids:
                    used_ids.add(idx)
                    item = dict(candidates[idx])
                    imp = str(p.get("impact") or "").upper().strip()
                    item["impact"] = imp if imp in {"HIGH IMPACT", "KEY MOVE"} else ""
                    item["why"] = str(p.get("why") or "").strip()[:140]
                    selected.append(item)
                if len(selected) >= limit:
                    break

            if len(selected) >= min(5, len(candidates)):
                return selected, model
        except Exception as exc:
            print(f"[WARN] Gemini ({model}) failed for {region}: {redact_secrets(str(exc))}", file=sys.stderr)
            continue

    return candidates[:limit], None


def fetch_rss_list(feed_defs: list[dict[str, str]]) -> tuple[list[dict[str, Any]], list[str]]:
    articles = []
    errors = []
    cb = int(time.time())
    nocache_headers = {**BROWSER_HEADERS, "Cache-Control": "no-cache", "Pragma": "no-cache"}

    for fdef in feed_defs:
        try:
            sep = "&" if "?" in fdef["url"] else "?"
            fresh_url = f"{fdef['url']}{sep}_cb={cb}"
            resp = requests.get(fresh_url, headers=nocache_headers, timeout=HTTP_TIMEOUT_SEC, allow_redirects=True)
            # If a strict publisher rejects the cache-busting parameter, retry cleanly
            if resp.status_code in (400, 403, 404):
                resp = requests.get(fdef["url"], headers=nocache_headers, timeout=HTTP_TIMEOUT_SEC, allow_redirects=True)
            resp.raise_for_status()
            parsed = feedparser.parse(resp.content)
            for entry in parsed.entries[:30]:
                raw_title = (entry.get("title") or "").strip()
                link = (entry.get("link") or "").strip()
                if not raw_title or not link:
                    continue
                clean_title, publisher = extract_publisher_and_clean_title(raw_title, entry, fdef["name"])
                ts = parse_entry_timestamp(entry)
                pub_str = fmt_myt(datetime.fromtimestamp(ts, tz=timezone.utc)) if ts > 0 else ""
                articles.append({
                    "title": clean_title,
                    "url": link,
                    "source": publisher,
                    "summary": (entry.get("summary") or "")[:300],
                    "ts": ts,
                    "published_myt": pub_str,
                })
            time.sleep(RSS_DELAY_SEC)
        except Exception as exc:
            errors.append(f"{fdef['name']}: {redact_secrets(str(exc))}")
    return articles, errors


def fetch_us_news_panel(
    prev_urls: set[str] | None = None,
    prev_sigs: set[str] | None = None,
) -> dict[str, Any]:
    articles, errors = fetch_rss_list(US_RSS_FEEDS)

    finnhub_key = get_secret("FINNHUB_API_KEY")
    if finnhub_key:
        try:
            resp = requests.get(
                "[https://finnhub.io/api/v1/news](https://finnhub.io/api/v1/news)",
                params={"category": "general"},
                headers={"X-Finnhub-Token": finnhub_key},
                timeout=HTTP_TIMEOUT_SEC,
            )
            resp.raise_for_status()
            data = resp.json()
            if isinstance(data, list):
                for item in data[:40]:
                    title = (item.get("headline") or "").strip()
                    link = (item.get("url") or "").strip()
                    if not title or not link:
                        continue
                    ts = float(item.get("datetime") or 0)
                    pub_str = fmt_myt(datetime.fromtimestamp(ts, tz=timezone.utc)) if ts > 0 else ""
                    articles.append({
                        "title": title,
                        "url": link,
                        "source": item.get("source") or "Finnhub",
                        "summary": (item.get("summary") or "")[:300],
                        "ts": ts,
                        "published_myt": pub_str,
                    })
            time.sleep(FINNHUB_DELAY_SEC)
        except Exception as exc:
            errors.append(f"Finnhub News: {redact_secrets(str(exc))}")

    if not articles:
        raise RuntimeError("No US news fetched: " + "; ".join(errors))

    candidates = deduplicate_and_rank(articles, region="us", limit=30, prev_urls=prev_urls, prev_sigs=prev_sigs)
    ranked, ai_model = ai_rank_high_priority_news(candidates, region="us", limit=10)
    ai_tag = f" · AI: {ai_model}" if ai_model else " · Rule-Based"
    return {
        "source": "10-Source US Bank" + ai_tag,
        "delayed": False,
        "items": ranked,
        "notes": errors,
    }


def fetch_region_news_panel(
    feeds: list[dict[str, str]],
    region: str,
    source_label: str,
    prev_urls: set[str] | None = None,
    prev_sigs: set[str] | None = None,
) -> dict[str, Any]:
    articles, errors = fetch_rss_list(feeds)
    if not articles:
        raise RuntimeError(f"No {region.upper()} news fetched: " + "; ".join(errors))

    candidates = deduplicate_and_rank(articles, region=region, limit=30, prev_urls=prev_urls, prev_sigs=prev_sigs)
    ranked, ai_model = ai_rank_high_priority_news(candidates, region=region, limit=10)
    ai_tag = f" · AI: {ai_model}" if ai_model else " · Rule-Based"
    return {
        "source": source_label + ai_tag,
        "delayed": False,
        "items": ranked,
        "notes": errors,
    }


# ==============================================================================
# HTML ASSETS (CSS & JS)
# ==============================================================================

DASHBOARD_CSS = """
  :root {
    --bg: #f4f6f9;
    --surface: #ffffff;
    --surface-2: #f8fafc;
    --border: #e2e8f0;
    --text: #0f172a;
    --muted: #64748b;
    --up: #15803d;
    --down: #b91c1c;
    --warn-bg: #fef3c7;
    --warn-fg: #92400e;
    --err-bg: #fee2e2;
    --err-fg: #991b1b;
    --info-bg: #eff6ff;
    --info-fg: #1e40af;
    --accent: #2563eb;
    --accent-fg: #ffffff;
  }
  @media (prefers-color-scheme: dark) {
    :root:not([data-theme="light"]) {
      --bg: #0b1120;
      --surface: #111827;
      --surface-2: #1e293b;
      --border: #263244;
      --text: #f1f5f9;
      --muted: #94a3b8;
      --up: #4ade80;
      --down: #f87171;
      --warn-bg: #451a03;
      --warn-fg: #fcd34d;
      --err-bg: #450a0a;
      --err-fg: #fca5a5;
      --info-bg: #172554;
      --info-fg: #93c5fd;
      --accent: #3b82f6;
      --accent-fg: #ffffff;
    }
  }
  :root[data-theme="dark"] {
    --bg: #0b1120;
    --surface: #111827;
    --surface-2: #1e293b;
    --border: #263244;
    --text: #f1f5f9;
    --muted: #94a3b8;
    --up: #4ade80;
    --down: #f87171;
    --warn-bg: #451a03;
    --warn-fg: #fcd34d;
    --err-bg: #450a0a;
    --err-fg: #fca5a5;
    --info-bg: #172554;
    --info-fg: #93c5fd;
    --accent: #3b82f6;
    --accent-fg: #ffffff;
  }
  * { box-sizing: border-box; }
  body {
    margin: 0;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    background: var(--bg);
    color: var(--text);
    line-height: 1.45;
  }
  header {
    position: sticky;
    top: 0;
    z-index: 20;
    background: var(--surface);
    border-bottom: 1px solid var(--border);
    padding: 12px 20px;
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 10px;
  }
  header h1 { margin: 0; font-size: 1.18rem; letter-spacing: -0.01em; }
  .header-right { display: flex; flex-wrap: wrap; align-items: center; gap: 8px; font-size: 0.83rem; color: var(--muted); }
  .btn {
    border: 1px solid var(--border);
    background: var(--surface-2);
    color: var(--text);
    padding: 5px 10px;
    border-radius: 6px;
    cursor: pointer;
    font-size: 0.78rem;
    font-weight: 600;
    display: inline-flex;
    align-items: center;
    gap: 5px;
    text-decoration: none;
  }
  .btn:hover:not(:disabled) { border-color: var(--accent); color: var(--accent); }
  .btn:disabled { opacity: 0.55; cursor: wait; }
  .btn-primary { background: var(--accent); border-color: var(--accent); color: var(--accent-fg); }
  .btn-primary:hover:not(:disabled) { opacity: 0.9; color: var(--accent-fg); }
  .btn-sm { padding: 3px 8px; font-size: 0.72rem; }
  .dot { width: 7px; height: 7px; border-radius: 50%; background: var(--muted); display: inline-block; }
  .dot-on { background: var(--up); }
  .status-bar {
    display: none;
    background: var(--info-bg);
    color: var(--info-fg);
    border-bottom: 1px solid var(--border);
    padding: 9px 20px;
    font-size: 0.83rem;
    font-weight: 500;
  }
  .status-bar.show { display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 8px; }
  .status-bar.err { background: var(--err-bg); color: var(--err-fg); }
  main {
    max-width: 1480px;
    margin: 0 auto;
    padding: 18px 16px 40px;
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 20px;
  }
  @media (max-width: 960px) { main { grid-template-columns: 1fr; } }
  .region-title {
    margin: 0 0 12px;
    font-size: 0.9rem;
    text-transform: uppercase;
    letter-spacing: 0.08em;
    color: var(--muted);
    border-bottom: 2px solid var(--border);
    padding-bottom: 6px;
  }
  .panel {
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 16px;
    margin-bottom: 18px;
  }
  .panel-head { margin-bottom: 12px; }
  .panel-title-row { display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 8px; }
  .panel-head h3 { margin: 0; font-size: 1.02rem; }
  .panel-actions { display: flex; align-items: center; gap: 6px; flex-wrap: wrap; }
  .panel-meta {
    margin-top: 5px;
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    font-size: 0.75rem;
    color: var(--muted);
  }
  .badge {
    font-size: 0.66rem;
    font-weight: 700;
    padding: 2px 7px;
    border-radius: 999px;
    letter-spacing: 0.03em;
  }
  .badge-warn { background: var(--warn-bg); color: var(--warn-fg); }
  .badge-stale { background: var(--warn-bg); color: var(--warn-fg); border: 1px solid currentColor; }
  .badge-err { background: var(--err-bg); color: var(--err-fg); }
  .mini-tag {
    font-size: 0.65rem;
    padding: 1px 5px;
    border-radius: 4px;
    background: var(--surface);
    border: 1px solid var(--border);
    color: var(--muted);
    font-weight: 600;
    white-space: nowrap;
  }
  .imp-tag {
    display: inline-block;
    font-size: 0.64rem;
    font-weight: 700;
    padding: 1px 5px;
    border-radius: 4px;
    margin-right: 5px;
    background: var(--info-bg);
    color: var(--info-fg);
  }
  .new-tag {
    display: inline-block;
    font-size: 0.64rem;
    font-weight: 700;
    padding: 1px 5px;
    border-radius: 4px;
    margin-right: 5px;
    background: var(--up);
    color: #ffffff;
  }
  .alert {
    font-size: 0.8rem;
    padding: 8px 11px;
    border-radius: 7px;
    margin-bottom: 10px;
    word-break: break-word;
  }
  .alert-err { background: var(--err-bg); color: var(--err-fg); }
  .alert-warn { background: var(--warn-bg); color: var(--warn-fg); }
  .alert-info { background: var(--info-bg); color: var(--info-fg); }
  .cards-grid {
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(190px, 1fr));
    gap: 10px;
  }
  .metric-card {
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 11px;
    display: flex;
    flex-direction: column;
    justify-content: space-between;
  }
  .metric-top { display: flex; justify-content: space-between; align-items: flex-start; gap: 6px; }
  .metric-label { font-size: 0.8rem; color: var(--muted); font-weight: 600; }
  .metric-val { font-size: 1.24rem; font-weight: 700; margin-top: 6px; font-variant-numeric: tabular-nums; }
  .unit { font-size: 0.72rem; font-weight: 500; color: var(--muted); }
  .metric-chg { font-size: 0.82rem; font-weight: 600; margin-top: 2px; font-variant-numeric: tabular-nums; }
  .metric-extra { font-size: 0.72rem; color: var(--muted); margin-top: 4px; }
  .metric-sub { font-size: 0.71rem; color: var(--muted); margin-top: 5px; }
  .up { color: var(--up); }
  .down { color: var(--down); }
  .flat { color: var(--muted); }
  .vix-wrap { margin-top: 6px; }
  .vix-bar {
    position: relative;
    height: 6px;
    border-radius: 999px;
    background: linear-gradient(90deg, #16a34a 0%, #84cc16 25%, #eab308 50%, #f97316 75%, #dc2626 100%);
  }
  .vix-pin {
    position: absolute;
    top: -3px;
    width: 4px;
    height: 12px;
    background: var(--text);
    border-radius: 2px;
    transform: translateX(-50%);
  }
  .vix-lbl { font-size: 0.73rem; margin-top: 4px; }
  .news-list { list-style: none; padding: 0; margin: 0; }
  .news-item {
    display: flex;
    gap: 10px;
    padding: 9px 0;
    border-bottom: 1px solid var(--border);
  }
  .news-item:last-child { border-bottom: none; }
  .news-rank { font-size: 0.78rem; font-weight: 700; color: var(--muted); min-width: 22px; padding-top: 2px; }
  .news-body a { color: var(--text); text-decoration: none; font-weight: 500; font-size: 0.9rem; }
  .news-body a:hover { color: var(--accent); text-decoration: underline; }
  .news-why { font-size: 0.77rem; color: var(--text); opacity: 0.85; margin-top: 3px; }
  .news-meta { font-size: 0.74rem; color: var(--muted); margin-top: 3px; }
  footer { text-align: center; font-size: 0.76rem; color: var(--muted); padding: 12px 16px 28px; }
  .modal-backdrop {
    display: none;
    position: fixed;
    inset: 0;
    background: rgba(15, 23, 42, 0.65);
    z-index: 50;
    align-items: center;
    justify-content: center;
    padding: 16px;
  }
  .modal-backdrop.open { display: flex; }
  .modal {
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 12px;
    max-width: 460px;
    width: 100%;
    padding: 18px;
  }
  .modal h3 { margin: 0 0 8px; font-size: 1.05rem; }
  .modal p { margin: 0 0 12px; font-size: 0.83rem; color: var(--muted); }
  .modal label { display: block; font-size: 0.78rem; font-weight: 600; margin: 10px 0 4px; }
  .modal input {
    width: 100%;
    padding: 8px 10px;
    border: 1px solid var(--border);
    border-radius: 6px;
    background: var(--surface-2);
    color: var(--text);
    font-size: 0.85rem;
  }
  .modal-actions { margin-top: 14px; display: flex; flex-wrap: wrap; justify-content: flex-end; gap: 8px; }
"""

DASHBOARD_JS = """
(function () {
  var root = document.documentElement;
  var pathKey = (window.location.pathname || "/").replace(/\\/+$/, "") || "/";
  var STORE_REPO = "findash:" + pathKey + ":gh-repo";
  var STORE_TOKEN = "findash:" + pathKey + ":gh-token";
  var STORE_THEME = "findash:theme";

  var themeBtn = document.getElementById("themeToggle");
  var savedTheme = localStorage.getItem(STORE_THEME);
  if (savedTheme) root.setAttribute("data-theme", savedTheme);
  if (themeBtn) {
    themeBtn.addEventListener("click", function () {
      var dark = root.getAttribute("data-theme") === "dark" ||
        (!root.getAttribute("data-theme") && window.matchMedia("(prefers-color-scheme: dark)").matches);
      var next = dark ? "light" : "dark";
      root.setAttribute("data-theme", next);
      localStorage.setItem(STORE_THEME, next);
    });
  }

  var metaBuild = document.querySelector('meta[name="build-id"]');
  var metaRepo = document.querySelector('meta[name="gh-repo"]');
  var currentBuildId = metaBuild ? metaBuild.content : "";
  var defaultRepo = metaRepo ? metaRepo.content : "";

  function cleanRepo(raw) {
    return (raw || "")
      .trim()
      .replace(/^https?:\\/\\/github\\.com\\//i, "")
      .replace(/\\.git$/i, "")
      .replace(/^\\/+|\\/+$/g, "");
  }

  function inferRepoFromHost() {
    var host = window.location.hostname || "";
    if (host.endsWith(".github.io")) {
      var owner = host.replace(".github.io", "");
      var segs = window.location.pathname.split("/").filter(Boolean);
      if (segs.length > 0) return owner + "/" + segs[0];
    }
    return "";
  }

  function getRepo() {
    return cleanRepo(localStorage.getItem(STORE_REPO) || defaultRepo || inferRepoFromHost());
  }
  function getToken() {
    return (localStorage.getItem(STORE_TOKEN) || "").trim();
  }

  var statusBar = document.getElementById("refreshStatusBar");
  var statusText = document.getElementById("refreshStatusText");
  var tokenDot = document.getElementById("tokenDot");
  var modal = document.getElementById("setupModal");
  var repoInput = document.getElementById("repoInput");
  var tokenInput = document.getElementById("tokenInput");
  var openActionsLink = document.getElementById("openActionsLink");
  var pendingScope = null;
  var isRefreshing = false;

  function syncTokenIndicator() {
    if (tokenDot) {
      tokenDot.className = getToken() ? "dot dot-on" : "dot";
    }
  }
  syncTokenIndicator();

  function setStatus(msg, isError) {
    if (!statusBar || !statusText) return;
    statusText.textContent = msg;
    statusBar.className = isError ? "status-bar show err" : "status-bar show";
  }

  function setAllButtonsDisabled(disabled) {
    document.querySelectorAll("[data-scope]").forEach(function (b) {
      b.disabled = disabled;
    });
  }

  function openSetupModal(scopeAfterSave) {
    pendingScope = scopeAfterSave || null;
    var repo = getRepo();
    if (repoInput) repoInput.value = repo;
    if (tokenInput) tokenInput.value = getToken();
    if (openActionsLink) {
      openActionsLink.href = repo
        ? "[https://github.com/](https://github.com/)" + repo + "/actions/workflows/update.yml"
        : "[https://github.com](https://github.com)";
    }
    if (modal) modal.classList.add("open");
  }

  function closeSetupModal() {
    if (modal) modal.classList.remove("open");
    pendingScope = null;
  }

  var setupBtn = document.getElementById("setupRefreshBtn");
  if (setupBtn) setupBtn.addEventListener("click", function () { openSetupModal(null); });
  var cancelBtn = document.getElementById("modalCancelBtn");
  if (cancelBtn) cancelBtn.addEventListener("click", closeSetupModal);
  var clearBtn = document.getElementById("modalClearBtn");
  if (clearBtn) {
    clearBtn.addEventListener("click", function () {
      localStorage.removeItem(STORE_TOKEN);
      if (tokenInput) tokenInput.value = "";
      syncTokenIndicator();
      setStatus("Saved refresh token cleared from this browser.", false);
      closeSetupModal();
    });
  }
  var saveBtn = document.getElementById("modalSaveBtn");
  if (saveBtn) {
    saveBtn.addEventListener("click", function () {
      var r = cleanRepo(repoInput ? repoInput.value : "");
      var t = (tokenInput ? tokenInput.value : "").trim();
      if (r) localStorage.setItem(STORE_REPO, r);
      if (t) localStorage.setItem(STORE_TOKEN, t);
      syncTokenIndicator();
      var toRun = pendingScope;
      closeSetupModal();
      if (toRun && t) triggerRefresh(toRun);
    });
  }

  async function waitForNewBuild(repo, token, startedMs) {
    var headers = {
      "Accept": "application/vnd.github+json",
      "Authorization": "Bearer " + token,
      "X-GitHub-Api-Version": "2022-11-28"
    };
    var deadline = Date.now() + 180000;
    var workflowDone = false;

    while (Date.now() < deadline) {
      await new Promise(function (r) { setTimeout(r, 3000); });

      if (!workflowDone) {
        try {
          var runRes = await fetch(
            "[https://api.github.com/repos/](https://api.github.com/repos/)" + repo + "/actions/workflows/update.yml/runs?event=workflow_dispatch&per_page=3&_=" + Date.now(),
            { headers: headers, cache: "no-store" }
          );
          if (runRes.ok) {
            var runData = await runRes.json();
            var runs = runData.workflow_runs || [];
            var latest = runs.find(function (x) {
              return new Date(x.created_at).getTime() >= startedMs - 15000;
            });
            if (latest) {
              if (latest.status === "completed") {
                if (latest.conclusion !== "success") {
                  throw new Error("GitHub workflow ended with status: " + latest.conclusion);
                }
                workflowDone = true;
                setStatus("Deployed! Checking live page...", false);
              } else {
                setStatus("GitHub Actions is " + latest.status + " (" + (latest.name || "update") + ")...", false);
              }
            }
          }
        } catch (err) {
          if (String(err.message || "").indexOf("workflow ended") !== -1) throw err;
        }
      }

      if (workflowDone || (Date.now() - startedMs > 15000)) {
        try {
          var pageRes = await fetch(window.location.pathname + "?_cb=" + Date.now(), { cache: "no-store" });
          if (pageRes.ok) {
            var txt = await pageRes.text();
            var m = txt.match(/<meta\\s+name=["']build-id["']\\s+content=["']([^"']+)["']/i);
            if (m && m[1] && m[1] !== currentBuildId) {
              setStatus("Fresh snapshot is live! Reloading...", false);
              window.location.replace(window.location.pathname + "?_r=" + Date.now());
              return;
            }
          }
        } catch (e) {}
      }
    }
    setStatus("Workflow finished triggering, but GitHub Pages is still updating. Reload manually in ~20 seconds.", false);
  }

  async function triggerRefresh(scope) {
    if (isRefreshing) return;
    var repo = getRepo();
    var token = getToken();
    if (!repo || !token) {
      openSetupModal(scope);
      return;
    }

    isRefreshing = true;
    setAllButtonsDisabled(true);
    var labelMap = {
      all: "Whole Page",
      us_data: "US Macro Data",
      us_news: "US News",
      sg_data: "SG Market Data",
      sg_news: "SG News",
      my_data: "MY Market Data",
      my_news: "MY News"
    };
    setStatus("Triggering refresh for " + (labelMap[scope] || scope) + "...", false);

    try {
      var startedMs = Date.now();
      var res = await fetch(
        "[https://api.github.com/repos/](https://api.github.com/repos/)" + repo + "/actions/workflows/update.yml/dispatches",
        {
          method: "POST",
          headers: {
            "Accept": "application/vnd.github+json",
            "Authorization": "Bearer " + token,
            "X-GitHub-Api-Version": "2022-11-28",
            "Content-Type": "application/json"
          },
          body: JSON.stringify({ ref: "main", inputs: { scope: scope } })
        }
      );

      if (res.status !== 204) {
        var errTxt = "";
        try { errTxt = (await res.json()).message || ""; } catch (e) {}
        if (res.status === 401 || res.status === 403) {
          throw new Error("Token rejected (HTTP " + res.status + "). Check 'Actions: Read and write' permission in Refresh Setup.");
        }
        throw new Error("GitHub returned HTTP " + res.status + (errTxt ? ": " + errTxt : ""));
      }

      setStatus("Refresh started on GitHub Actions (" + (labelMap[scope] || scope) + "). Usually takes ~15-35 seconds...", false);
      await waitForNewBuild(repo, token, startedMs);
    } catch (err) {
      setStatus("Refresh failed: " + err.message, true);
    } finally {
      isRefreshing = false;
      setAllButtonsDisabled(false);
    }
  }

  document.querySelectorAll("[data-scope]").forEach(function (btn) {
    btn.addEventListener("click", function () {
      triggerRefresh(btn.getAttribute("data-scope"));
    });
  });
})();
"""


# ==============================================================================
# HTML RENDERING
# ==============================================================================

def render_panel_header(title: str, panel: dict[str, Any], refresh_scope: str, refresh_label: str) -> str:
    badges = []
    if panel.get("delayed"):
        badges.append('<span class="badge badge-warn">DELAYED / EOD</span>')
    if panel.get("stale"):
        badges.append('<span class="badge badge-stale">STALE (CACHED)</span>')
    if panel.get("status") == "error":
        badges.append('<span class="badge badge-err">UNAVAILABLE</span>')

    source = html.escape(str(panel.get("source", "Unknown")))
    updated = html.escape(str(panel.get("fetched_at", "—")))

    return f"""
    <div class="panel-head">
      <div class="panel-title-row">
        <h3>{html.escape(title)}</h3>
        <div class="panel-actions">
          {''.join(badges)}
          <button class="btn btn-sm" type="button" data-scope="{html.escape(refresh_scope)}">&#x21bb; {html.escape(refresh_label)}</button>
        </div>
      </div>
      <div class="panel-meta">
        <span>Source: <strong>{source}</strong></span>
        <span>Updated: {updated}</span>
      </div>
    </div>
    """


def render_error_banner(panel: dict[str, Any]) -> str:
    blocks = []
    if panel.get("status") == "error":
        err = html.escape(str(panel.get("error") or "Unknown error"))
        blocks.append(f'<div class="alert alert-err"><strong>Data unavailable:</strong> {err}</div>')
    elif panel.get("stale"):
        err = html.escape(str(panel.get("error") or "Fetch failed"))
        blocks.append(
            f'<div class="alert alert-warn"><strong>Showing cached (stale) data.</strong> '
            f'Latest refresh failed: {err}</div>'
        )
    for note in (panel.get("notes") or []) + (panel.get("partial_errors") or []):
        blocks.append(f'<div class="alert alert-info">{html.escape(str(note))}</div>')
    return "".join(blocks)


def render_metric_card(it: dict[str, Any]) -> str:
    decimals = int(it.get("decimals", 2))
    unit = it.get("unit", "")
    val_str = fmt_num(it.get("price"), decimals=decimals)
    if unit == "%" and it.get("price") is not None:
        val_str += "%"
    elif unit and it.get("price") is not None:
        val_str = f"{val_str} <span class='unit'>{html.escape(unit)}</span>"

    chg = it.get("change")
    pct = it.get("pct_change")
    cls = change_class(chg)

    if it.get("is_yield") and chg is not None:
        chg_str = f"{fmt_signed(chg * 100.0, decimals=1, suffix=' bps')} ({fmt_signed(pct, suffix='%')})"
    else:
        chg_str = f"{fmt_signed(chg, decimals=decimals)} ({fmt_signed(pct, suffix='%')})"

    extra_html = ""
    if it.get("is_vix"):
        v_lbl, v_cls, v_pct = vix_sentiment(it.get("price"))
        extra_html = f"""
        <div class="vix-wrap">
          <div class="vix-bar"><div class="vix-pin" style="left:{v_pct}%;"></div></div>
          <div class="vix-lbl {v_cls}">Sentiment: <strong>{v_lbl}</strong></div>
        </div>
        """
    elif it.get("extra_note"):
        extra_html = f'<div class="metric-extra">{html.escape(str(it["extra_note"]))}</div>'

    return f"""
    <div class="metric-card">
      <div class="metric-top">
        <span class="metric-label">{html.escape(str(it['label']))}</span>
        <span class="mini-tag">{html.escape(str(it.get('tag') or ''))}</span>
      </div>
      <div class="metric-val">{val_str}</div>
      <div class="metric-chg {cls}">{chg_str}</div>
      {extra_html}
      <div class="metric-sub">{html.escape(str(it.get('as_of') or ''))}</div>
    </div>
    """


def render_cards_panel(title: str, panel: dict[str, Any], refresh_scope: str) -> str:
    body = render_error_banner(panel)
    if panel.get("status") != "error":
        cards = "".join(render_metric_card(it) for it in panel.get("items", []))
        body += f'<div class="cards-grid">{cards}</div>'
    return f'<section class="panel">{render_panel_header(title, panel, refresh_scope, "Refresh Data")}{body}</section>'


def render_news_panel(title: str, panel: dict[str, Any], refresh_scope: str) -> str:
    body = render_error_banner(panel)
    if panel.get("status") != "error":
        lis = []
        for idx, it in enumerate(panel.get("items", []), start=1):
            t = html.escape(it["title"])
            u = html.escape(it["url"])
            src = html.escape(it["source"])
            pub = html.escape(it.get("published_myt") or "")
            imp = it.get("impact") or ""
            imp_badge = f'<span class="imp-tag">{html.escape(imp)}</span>' if imp else ""
            new_badge = '<span class="new-tag">NEW</span>' if not it.get("previously_shown") else ""
            why = it.get("why") or ""
            why_html = f'<div class="news-why">&#8627; {html.escape(why)}</div>' if why else ""
            lis.append(f"""
            <li class="news-item">
              <span class="news-rank">{idx:02d}</span>
              <div class="news-body">
                <a href="{u}" target="_blank" rel="noopener noreferrer">{t}</a>
                {why_html}
                <div class="news-meta">{new_badge}{imp_badge}<strong>{src}</strong>{(' · ' + pub) if pub else ''}</div>
              </div>
            </li>
            """)
        body += f'<ol class="news-list">{"".join(lis)}</ol>'
    return f'<section class="panel">{render_panel_header(title, panel, refresh_scope, "Refresh News")}{body}</section>'


def build_html(data: dict[str, Any]) -> str:
    generated_at = html.escape(fmt_myt())
    build_id = str(int(time.time() * 1000))
    gh_repo = html.escape(os.environ.get("GITHUB_REPOSITORY", "").strip())

    us_col = (
        render_cards_panel("US Macro & Commodities", data["us_macro"], "us_data")
        + render_news_panel("Top 10 High-Impact US Investment News", data["us_news"], "us_news")
    )
    sgmy_col = (
        render_cards_panel("Singapore — STI & Currencies", data["sg_market"], "sg_data")
        + render_news_panel("Top 10 High-Impact SG Investment News", data["sg_news"], "sg_news")
        + render_cards_panel("Malaysia — FBM KLCI & USD/MYR", data["my_market"], "my_data")
        + render_news_panel("Top 10 High-Impact MY Investment News", data["my_news"], "my_news")
    )

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="build-id" content="{build_id}">
<meta name="gh-repo" content="{gh_repo}">
<title>Financial Dashboard — {generated_at}</title>
<style>{DASHBOARD_CSS}</style>
</head>
<body>
<header>
  <h1>Financial Dashboard</h1>
  <div class="header-right">
    <span>Generated: <strong>{generated_at}</strong></span>
    <button class="btn btn-primary" type="button" data-scope="all">&#x21bb; Refresh Whole Page</button>
    <button class="btn" id="setupRefreshBtn" type="button"><span id="tokenDot" class="dot"></span> Refresh Setup</button>
    <button class="btn" id="themeToggle" type="button">Light / Dark</button>
  </div>
</header>
<div id="refreshStatusBar" class="status-bar"><span id="refreshStatusText"></span></div>
<main>
  <div class="region-col">
    <h2 class="region-title">United States — Macro &amp; News</h2>
    {us_col}
  </div>
  <div class="region-col">
    <h2 class="region-title">Singapore &amp; Malaysia</h2>
    {sgmy_col}
  </div>
</main>
<footer>
  Static snapshot generated via GitHub Actions. No API keys are embedded in this file; your refresh token stays strictly in this browser.
</footer>

<div id="setupModal" class="modal-backdrop">
  <div class="modal">
    <h3>Enable 1-Click Live Refresh Buttons</h3>
    <p>Paste a GitHub <strong>Fine-Grained Token</strong> scoped only to this repository with <strong>Actions: Read and write</strong> permission. It is stored locally in this browser (enter once per device).</p>
    <label for="repoInput">GitHub Repository (owner/repo)</label>
    <input id="repoInput" type="text" placeholder="username/repo-name">
    <label for="tokenInput">GitHub Fine-Grained Token</label>
    <input id="tokenInput" type="password" placeholder="github_pat_...">
    <div class="modal-actions">
      <a id="openActionsLink" class="btn" href="[https://github.com](https://github.com)" target="_blank" rel="noopener noreferrer">Open Actions Tab</a>
      <button id="modalClearBtn" class="btn" type="button">Clear Token</button>
      <button id="modalCancelBtn" class="btn" type="button">Cancel</button>
      <button id="modalSaveBtn" class="btn btn-primary" type="button">Save</button>
    </div>
  </div>
</div>

<script>{DASHBOARD_JS}</script>
</body>
</html>
"""


# ==============================================================================
# MAIN ENTRYPOINT (SCOPED REFRESH ENGINE)
# ==============================================================================

def main() -> None:
    parser = argparse.ArgumentParser(description="Generate standalone Financial Dashboard HTML.")
    parser.add_argument(
        "--scope",
        default="all",
        choices=["all", "us_data", "us_news", "sg_data", "sg_news", "my_data", "my_news"],
        help="Refresh all panels or only one targeted section.",
    )
    args = parser.parse_args()
    scope = args.scope

    cache = load_cache()
    print(f"[{fmt_myt()}] Running refresh scope='{scope}' (yfinance={HAS_YFINANCE}, gemini_key={bool(get_secret('GEMINI_API_KEY'))})...")

    scope_to_panels = {
        "all": {"us_macro", "us_news", "sg_market", "sg_news", "my_market", "my_news"},
        "us_data": {"us_macro"},
        "us_news": {"us_news"},
        "sg_data": {"sg_market"},
        "sg_news": {"sg_news"},
        "my_data": {"my_market"},
        "my_news": {"my_news"},
    }
    target_panels = set(scope_to_panels[scope])

    # First run or missing cached panel gets populated automatically
    for pkey in ("us_macro", "us_news", "sg_market", "sg_news", "my_market", "my_news"):
        if pkey not in cache:
            target_panels.add(pkey)

    needed_tickers: list[str] = []
    if "us_macro" in target_panels:
        needed_tickers.extend(SCOPE_YFINANCE_TICKERS["us_data"])
    if "sg_market" in target_panels:
        needed_tickers.extend(SCOPE_YFINANCE_TICKERS["sg_data"])
    if "my_market" in target_panels:
        needed_tickers.extend(SCOPE_YFINANCE_TICKERS["my_data"])

    yf_data = fetch_yfinance_batch(needed_tickers) if needed_tickers else {}

    usd_myr_rate = yf_data["MYR=X"]["price"] if "MYR=X" in yf_data else None
    if usd_myr_rate is None and "us_macro" in target_panels:
        try:
            usd_myr_rate = fetch_frankfurter_fx("USD", ["MYR"])["MYR"]["price"]
        except Exception:
            usd_myr_rate = None

    def prev_news_memory(pkey: str) -> tuple[set[str], set[str]]:
        items = cache.get(pkey, {}).get("items", [])
        urls = {normalize_url(x["url"]) for x in items if x.get("url")}
        sigs = {headline_signature(x["title"]) for x in items if x.get("title")}
        return urls, sigs

    us_prev_urls, us_prev_sigs = prev_news_memory("us_news")
    sg_prev_urls, sg_prev_sigs = prev_news_memory("sg_news")
    my_prev_urls, my_prev_sigs = prev_news_memory("my_news")

    fetchers = {
        "us_macro": lambda: fetch_us_macro_panel(yf_data, usd_myr_rate),
        "us_news": lambda: fetch_us_news_panel(us_prev_urls, us_prev_sigs),
        "sg_market": lambda: fetch_sg_market_panel(yf_data),
        "sg_news": lambda: fetch_region_news_panel(
            SG_RSS_FEEDS, "sg", "10-Source SG Bank", sg_prev_urls, sg_prev_sigs,
        ),
        "my_market": lambda: fetch_my_market_panel(yf_data),
        "my_news": lambda: fetch_region_news_panel(
            MY_RSS_FEEDS, "my", "10-Source MY Bank", my_prev_urls, my_prev_sigs,
        ),
    }

    data: dict[str, Any] = {}
    for pkey, fn in fetchers.items():
        if pkey in target_panels:
            data[pkey] = run_panel_with_cache(pkey, fn, cache)
        else:
            data[pkey] = cache[pkey]

    save_cache(cache)
    html_output = build_html(data)
    OUTPUT_HTML.write_text(html_output, encoding="utf-8")

    for k, v in data.items():
        marker = "UPDATED" if k in target_panels else "CACHED"
        print(f"  - {k:10s} [{marker:7s}]: {v['status']} ({v.get('source', '')})")
    print(f"\nWrote standalone dashboard to: {OUTPUT_HTML}")


if __name__ == "__main__":
    main()
