"""Notícias de ministérios, agências e entidades.

Cada fonte devolve uma lista de Noticia; a gravação fica em planilha.py.
Uma fonte que falha não derruba as outras (ver coletar()).
"""

import re
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from datetime import date
from html import unescape
from urllib.parse import urljoin

from . import datas, prazo, rede

CABECALHO = ["Data", "Fonte", "Editoria", "Título", "Resumo", "Link"]


@dataclass
class Noticia:
    data: date
    fonte: str
    editoria: str
    titulo: str
    resumo: str
    link: str

    def linha(self) -> list[str]:
        return [datas.br(self.data), self.fonte, self.editoria, self.titulo, self.resumo, self.link]


def _limpa(texto) -> str:
    texto = re.sub(r"<[^>]+>", " ", unescape(texto or ""))
    return " ".join(texto.split())


def _editoria(texto) -> str:
    """'SAÚDE INDÍGENA' -> 'Saúde indígena'; o que já vem em caixa mista fica."""
    texto = _limpa(texto)
    return texto.capitalize() if texto.isupper() else texto


def _passou_da_janela(itens: list) -> bool:
    datas_validas = [n.data for n in itens if n.data]
    return bool(datas_validas) and min(datas_validas) < datas.inicio_janela()


# ---------------------------------------------------------------------------
# gov.br, portais no tema novo (Volto): API de busca do Plone
# ---------------------------------------------------------------------------
def govbr_api(fonte: str, site: str, pasta: str) -> list[Noticia]:
    url = f"https://www.gov.br/{site}/++api++{pasta}/@search"
    params = {
        "portal_type": "News Item",
        "sort_on": "effective",
        "sort_order": "descending",
        "b_size": 40,
        "metadata_fields": ["effective", "subtitle"],
    }
    itens = rede.json(url, params=params).get("items", [])
    return [
        Noticia(
            data=datas.de_iso(it.get("effective")),
            fonte=fonte,
            editoria=_editoria(it.get("subtitle")),
            titulo=_limpa(it.get("title")),
            resumo=_limpa(it.get("description")),
            link=it["@id"],
        )
        for it in itens
    ]


# ---------------------------------------------------------------------------
# gov.br, portais no tema antigo (Plone clássico): lista em HTML
# ---------------------------------------------------------------------------
CARTOES = "div.collection-item, article.tileItem, ul.noticias > li"


def _data_cartao(c) -> date | None:
    t = c.find("time", attrs={"datetime": True})
    if t:
        return datas.de_iso(t["datetime"])
    for sel in ("span.data", "span.summary-view-icon", "span.documentByLine"):
        el = c.select_one(sel)
        if el and datas.de_texto(el.get_text()):
            return datas.de_texto(el.get_text())
    return datas.de_texto(c.get_text(" "))


def _editoria_cartao(c) -> str:
    el = c.select_one(".subtitulo-noticia, span.subtitle")
    if el:
        return _limpa(el.get_text())
    # MEC: a editoria vem num <div> solto, sem classe, antes do título
    for div in c.find_all("div", recursive=False):
        if not div.get("class") and not div.find(True) and _limpa(div.get_text()):
            return _limpa(div.get_text())
    return ""


def _resumo_cartao(c) -> str:
    el = c.select_one("p.description, span.description, span.descricao")
    if not el:
        return ""
    texto = _limpa(el.get_text(" "))
    return re.sub(r"^\d{1,2}/\d{1,2}/\d{4}\s*-\s*", "", texto)


def govbr_html(fonte: str, url: str, max_paginas: int = 4) -> list[Noticia]:
    saida = []
    for _ in range(max_paginas):
        soup = rede.html(url, params={"b_start:int": len(saida)} if saida else None)
        lote = []
        for c in soup.select(CARTOES):
            a = c.select_one("h2 a[href], h3 a[href]")
            if not a:
                continue
            lote.append(
                Noticia(
                    data=_data_cartao(c),
                    fonte=fonte,
                    editoria=_editoria(_editoria_cartao(c)),
                    titulo=_limpa(a.get_text()),
                    resumo=_resumo_cartao(c),
                    link=urljoin(url, a["href"]),
                )
            )
        saida += lote
        if not lote or _passou_da_janela(lote):
            break
    return saida


# ---------------------------------------------------------------------------
# Feeds RSS (WordPress)
# ---------------------------------------------------------------------------
def rss(fonte: str, url: str) -> list[Noticia]:
    raiz = ET.fromstring(rede.conteudo(url))
    saida = []
    for item in raiz.iter("item"):
        resumo = _limpa(item.findtext("description"))
        resumo = re.sub(r"\s*(The post|O post) .*$", "", resumo)
        cats = [_limpa(c.text) for c in item.findall("category") if _limpa(c.text)]
        saida.append(
            Noticia(
                data=datas.de_rfc822(item.findtext("pubDate")),
                fonte=fonte,
                editoria=_editoria(cats[0]) if cats else "",
                titulo=_limpa(item.findtext("title")),
                resumo=resumo[:600],
                link=(item.findtext("link") or "").strip(),
            )
        )
    return saida


# ---------------------------------------------------------------------------
# Sites com estrutura própria
# ---------------------------------------------------------------------------
def consed(max_paginas: int = 8) -> list[Noticia]:
    saida = []
    for p in range(1, max_paginas + 1):
        soup = rede.html(f"https://www.consed.org.br/noticias?page={p}")
        lote = []
        for a in soup.find_all("a", href=True):
            h2, small = a.find("h2"), a.find("small")
            if not (h2 and small):
                continue
            p_tag = a.find("p")
            lote.append(
                Noticia(
                    data=datas.de_texto(small.get_text()),
                    fonte="Consed",
                    editoria="",
                    titulo=_limpa(h2.get_text()),
                    resumo=_limpa(p_tag.get_text()) if p_tag else "",
                    link=urljoin("https://www.consed.org.br", a["href"]),
                )
            )
        saida += lote
        if not lote or _passou_da_janela(lote):
            break
    return saida


def fiocruz(conhecidos: set[str]) -> list[Noticia]:
    """A página de notícias da Fiocruz monta a lista no navegador; a página
    inicial traz as recentes no HTML. Data, título e resumo vêm de cada notícia."""
    base = "https://fiocruz.br"
    soup = rede.html(base + "/")
    ini = datas.inicio_janela()
    links = []
    for a in soup.find_all("a", href=re.compile(r"^/noticia/\d{4}/\d{2}/")):
        ano, mes = map(int, re.match(r"^/noticia/(\d{4})/(\d{2})/", a["href"]).groups())
        link = base + a["href"]
        # o mês está no endereço: pula o que é anterior ao mês do início da janela
        if (ano, mes) >= (ini.year, ini.month) and link not in links:
            links.append(link)
    saida = []
    for link in links:
        if link in conhecidos:
            continue
        pag = rede.html(link)
        t = pag.find("time", attrs={"datetime": True})
        titulo = pag.find("meta", property="og:title")
        resumo = pag.find("meta", attrs={"name": "description"})
        saida.append(
            Noticia(
                data=datas.de_iso(t["datetime"]) if t else None,
                fonte="Fiocruz",
                editoria="",
                titulo=re.sub(r"\s*\|\s*Portal Fiocruz$", "", titulo["content"]) if titulo else "",
                resumo=_limpa(resumo["content"])[:600] if resumo else "",
                link=link,
            )
        )
    return saida


# ---------------------------------------------------------------------------
# Fontes por aba: (nome no log, função)
# ---------------------------------------------------------------------------
FONTES = {
    "Ministérios": [
        ("Ministério da Educação", lambda c: govbr_html("Ministério da Educação", "https://www.gov.br/mec/pt-br/assuntos/noticias")),
        ("Ministério da Saúde", lambda c: govbr_html("Ministério da Saúde", "https://www.gov.br/saude/pt-br/assuntos/noticias")),
        ("Ministério do Esporte", lambda c: govbr_api("Ministério do Esporte", "esporte", "/pt-br/noticias")),
        ("Ministério dos Povos Indígenas", lambda c: govbr_api("Ministério dos Povos Indígenas", "povosindigenas", "/pt-br/assuntos/noticias")),
        ("Ministério da Igualdade Racial", lambda c: govbr_api("Ministério da Igualdade Racial", "igualdaderacial", "/pt-br/assuntos/noticias")),
    ],
    "ANS": [("ANS", lambda c: govbr_html("ANS", "https://www.gov.br/ans/pt-br/assuntos/noticias"))],
    "Anvisa": [("Anvisa", lambda c: govbr_api("Anvisa", "anvisa", "/pt-br/assuntos/noticias-anvisa"))],
    "CFM": [("CFM", lambda c: rss("CFM", "https://portal.cfm.org.br/noticias/feed/"))],
    "Fiocruz": [("Fiocruz", fiocruz)],
    "Consed": [("Consed", lambda c: consed())],
    "Undime": [("Undime", lambda c: rss("Undime", "https://undime.org.br/noticia/feed/"))],
}


def coletar(aba: str, conhecidos: set[str]) -> tuple[list[Noticia], list[str]]:
    """Notícias novas da aba dentro da janela de datas, e os erros por fonte."""
    novas, erros, vistos = [], [], set(conhecidos)
    for nome, fonte in FONTES[aba]:
        try:
            itens = prazo.ler(nome, fonte, vistos)
        except Exception as e:  # uma fonte fora do ar não para a rodada
            erros.append(f"{nome}: {type(e).__name__}: {e}")
            continue
        for n in itens:
            if n.link and n.link not in vistos and datas.na_janela(n.data):
                novas.append(n)
                vistos.add(n.link)
    novas.sort(key=lambda n: n.data, reverse=True)
    return novas, erros
