"""Datas no fuso de Brasília."""

import os
import re
from datetime import date, datetime, timedelta
from email.utils import parsedate_to_datetime
from zoneinfo import ZoneInfo

FUSO = ZoneInfo("America/Sao_Paulo")

# Quantos dias para trás cada rodada aceita. O Actions atrasa e às vezes pula
# rodadas; a janela cobre o buraco e o link já gravado impede duplicata.
JANELA_DIAS = int(os.getenv("JANELA_DIAS", "3"))

MESES = {
    "janeiro": 1, "fevereiro": 2, "março": 3, "marco": 3, "abril": 4, "maio": 5, "junho": 6,
    "julho": 7, "agosto": 8, "setembro": 9, "outubro": 10, "novembro": 11, "dezembro": 12,
}
DIAS_SEMANA = ["segunda-feira", "terça-feira", "quarta-feira", "quinta-feira", "sexta-feira", "sábado", "domingo"]


def hoje() -> date:
    return datetime.now(FUSO).date()


def inicio_janela() -> date:
    return hoje() - timedelta(days=JANELA_DIAS)


def na_janela(d: date | None) -> bool:
    return d is not None and inicio_janela() <= d <= hoje()


def de_iso(texto: str) -> date | None:
    """'2026-12-09T20:16:44+00:00' -> data em Brasília."""
    try:
        dt = datetime.fromisoformat(texto.replace("Z", "+00:00"))
    except (ValueError, AttributeError):
        return None
    if dt.tzinfo is None:
        return dt.date()
    return dt.astimezone(FUSO).date()


def de_rfc822(texto: str) -> date | None:
    """Data de RSS ('Wed, 09 Dec 2026 20:41:33 +0000')."""
    try:
        return parsedate_to_datetime(texto).astimezone(FUSO).date()
    except (TypeError, ValueError):
        return None


def de_texto(texto: str) -> date | None:
    """Primeira data dd/mm/aaaa (ou d/m/aaaa) do texto."""
    m = re.search(r"\b(\d{1,2})/(\d{1,2})/(\d{4})\b", texto or "")
    if not m:
        return None
    d, mes, a = map(int, m.groups())
    try:
        return date(a, mes, d)
    except ValueError:
        return None


def br(d: date | None) -> str:
    return d.strftime("%d/%m/%Y") if d else ""
