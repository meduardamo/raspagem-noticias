"""Conselho Nacional de Educação (gov.br/mec/pt-br/cne).

Cada documento do CNE (pauta, previsão de relato, pareceres relatados,
calendário) é um PDF que o conselho atualiza no mesmo endereço. Por isso as
abas do CNE são regravadas por documento: as linhas de um PDF lido na rodada
substituem as linhas antigas do mesmo PDF; as de outros PDFs ficam.
"""

import io
import re
from collections import Counter
from dataclasses import dataclass, field
from datetime import date

import pdfplumber

from . import datas, rede

BASE = "https://www.gov.br/mec/pt-br/cne"


@dataclass
class Documento:
    """Um PDF listado numa página do CNE."""
    descricao: str
    link: str
    ano: int
    mes: int


@dataclass
class Aba:
    nome: str
    cabecalho: list[str]
    linhas: list[list[str]] = field(default_factory=list)
    documentos: list[str] = field(default_factory=list)  # PDFs lidos nesta rodada
    coluna_pdf: int = -1


def _limpa(texto) -> str:
    return " ".join((texto or "").split())


def _linhas(texto) -> str:
    """Limpa espaços e mantém as quebras de linha da célula."""
    return "\n".join(l for l in (_limpa(x) for x in (texto or "").split("\n")) if l)


def _mes_ano(texto: str) -> tuple[int, int] | None:
    m = re.search(r"(janeiro|fevereiro|março|marco|abril|maio|junho|julho|agosto|setembro|outubro|novembro|dezembro)\s*/\s*(\d{4})", texto, re.I)
    if not m:
        return None
    return datas.MESES[m.group(1).lower()], int(m.group(2))


def _listagem(pagina: str) -> list[Documento]:
    """Linhas (descrição + PDF) das páginas de pautas, previsão e pareceres relatados."""
    soup = rede.html(f"{BASE}/{pagina}")
    docs = []
    for tr in soup.select("table tr"):
        tds = tr.find_all("td")
        a = tr.find("a", href=re.compile(r"\.pdf$", re.I))
        if len(tds) < 2 or not a:
            continue
        descricao = _limpa(" ".join(td.get_text(" ") for td in tds[1:-1]) or tds[1].get_text(" "))
        mm = _mes_ano(descricao)
        if not mm:
            continue
        docs.append(Documento(descricao=descricao, link=a["href"], mes=mm[0], ano=mm[1]))
    return docs


def _mais_recentes(docs: list[Documento]) -> list[Documento]:
    """Todos os PDFs do mês mais recente da lista (ordinária e extraordinárias)."""
    if not docs:
        return []
    topo = max((d.ano, d.mes) for d in docs)
    return [d for d in docs if (d.ano, d.mes) == topo]


def _abre_pdf(link: str):
    return pdfplumber.open(io.BytesIO(rede.conteudo(link)))


def _reuniao(doc: Documento) -> str:
    """'Pauta das Reuniões do CNE - Dezembro/2026 - Reunião Extraordinária' -> 'Dezembro/2026 - Reunião Extraordinária'."""
    m = re.search(r"(Janeiro|Fevereiro|Março|Abril|Maio|Junho|Julho|Agosto|Setembro|Outubro|Novembro|Dezembro)\s*/\s*\d{4}.*", doc.descricao, re.I)
    return _limpa(m.group(0)) if m else doc.descricao


# ---------------------------------------------------------------------------
# Pautas das reuniões
# ---------------------------------------------------------------------------
HORARIO = re.compile(r"\d{1,2}h\d{0,2}\s*[-–]\s*\d{1,2}h\d{0,2}")
INICIO_ATIVIDADE = re.compile(r"^(Reunião|Audiência|Sessão|Seminário|Posse|Solenidade|Abertura|Encerramento)", re.I)


def _pauta_pagina(pagina) -> tuple[str, list[tuple[str, str, str]]]:
    """(colegiado, [(dia, horário, atividade)]) de uma página da pauta.

    A pauta é uma tabela de duas colunas (horário | atividade). Linhas vazias
    separam atividades; uma linha que começa com 'Reunião', 'Audiência' etc.
    também abre atividade nova. O horário pode cair em qualquer linha do bloco.
    """
    texto = pagina.extract_text() or ""
    tit = next((_limpa(l) for l in texto.split("\n") if _limpa(l).upper().startswith("REUNIÃO")), "")
    colegiado = tit.title().replace(" Da ", " da ").replace(" Do ", " do ").replace(" De ", " de ")
    itens, dia, bloco = [], "", []

    def fecha():
        if bloco:
            juntos = " ".join(t for _, t in bloco)
            hora = next((h for h, _ in bloco if h), "")
            atividade = "\n".join(t for _, t in bloco if t)
            if juntos.strip():
                itens.append((dia, hora, atividade))
        bloco.clear()

    for tabela in pagina.extract_tables():
        for linha in tabela:
            celulas = [_linhas(c) for c in linha] + ["", ""]
            esq, dir_ = celulas[0], "\n".join(c for c in celulas[1:] if c)
            m = re.search(r"Dia\s+(\d{1,2}/\d{1,2}/\d{4})", esq + " " + dir_)
            if m:
                fecha()
                dia = m.group(1)
                continue
            if not esq and not dir_:
                fecha()
                continue
            if dir_ and INICIO_ATIVIDADE.match(dir_) and any(t for _, t in bloco):
                fecha()
            hora = HORARIO.search(esq)
            bloco.append((hora.group(0).replace("–", "-").replace(" ", "").replace("-", " - ") if hora else "", dir_))
    fecha()
    return colegiado, itens


def pautas() -> Aba:
    aba = Aba("CNE | Pautas", ["Reunião", "Colegiado", "Dia", "Horário", "Atividade", "PDF"], coluna_pdf=5)
    for doc in _mais_recentes(_listagem("pauta-das-reunioes")):
        with _abre_pdf(doc.link) as pdf:
            for pagina in pdf.pages:
                colegiado, itens = _pauta_pagina(pagina)
                for dia, hora, atividade in itens:
                    aba.linhas.append([_reuniao(doc), colegiado, dia, hora, atividade, doc.link])
        aba.documentos.append(doc.link)
    return aba


# ---------------------------------------------------------------------------
# Previsão de relato e pareceres relatados (tabelas de processos)
# ---------------------------------------------------------------------------
COLEGIADOS = re.compile(r"(CONSELHO PLENO|CÂMARA DE EDUCAÇÃO BÁSICA|CÂMARA DE EDUCAÇÃO SUPERIOR)", re.I)


def _processos(doc: Documento) -> list[dict]:
    """Linhas das tabelas de processos, com o colegiado do cabeçalho da seção."""
    linhas, colegiado, retirado = [], "", False
    with _abre_pdf(doc.link) as pdf:
        for pagina in pdf.pages:
            for tabela in pagina.extract_tables():
                cab = None
                for linha in tabela:
                    celulas = [_limpa(c) for c in linha]
                    preenchidas = [c for c in celulas if c]
                    if not preenchidas:
                        continue
                    if len(preenchidas) == 1 and COLEGIADOS.search(preenchidas[0]):
                        colegiado = COLEGIADOS.search(preenchidas[0]).group(1).title().replace(" De ", " de ")
                        retirado = "RETIRADO" in preenchidas[0].upper()
                        continue
                    if celulas[0].upper().startswith("N"):
                        if celulas[0].rstrip("º°.").upper() in ("N", "NO"):
                            cab = celulas
                            continue
                    if cab and re.match(r"^\d+\.?$", celulas[0]):
                        d = dict(zip(cab, celulas))
                        d["_colegiado"] = colegiado
                        d["_retirado"] = retirado
                        linhas.append(d)
    return linhas


def _campo(d: dict, *nomes: str) -> str:
    for k, v in d.items():
        if any(k.lower().startswith(n.lower()) for n in nomes):
            return v
    return ""


def previsao_relato() -> Aba:
    aba = Aba(
        "CNE | Previsão de relato",
        ["Reunião", "Colegiado", "Nº", "Processo", "Interessado", "Assunto", "Relator", "PDF"],
        coluna_pdf=7,
    )
    for doc in _mais_recentes(_listagem("previsao-de-relato")):
        for d in _processos(doc):
            aba.linhas.append([
                _reuniao(doc), d["_colegiado"], _campo(d, "N").rstrip("."), _campo(d, "Processo"),
                _campo(d, "Interessad"), _campo(d, "Assunto"), _campo(d, "Relator"), doc.link,
            ])
        aba.documentos.append(doc.link)
    return aba


def pareceres_relatados() -> Aba:
    aba = Aba(
        "CNE | Pareceres relatados",
        ["Reunião", "Colegiado", "Nº", "Processo", "Interessado", "Assunto", "Relator",
         "Parecer", "Data", "Decisão", "PDF"],
        coluna_pdf=10,
    )
    for doc in _mais_recentes(_listagem("pareceres-relatados")):
        for d in _processos(doc):
            parecer_data = _campo(d, "Parecer")
            numero = re.search(r"\d+/\d{4}(?!\d)", parecer_data.split(" ")[0]) if parecer_data else None
            dt = datas.de_texto(parecer_data)
            decisao = _campo(d, "Decisão")
            if d["_retirado"]:
                decisao = "Retirado de pauta"
            aba.linhas.append([
                _reuniao(doc), d["_colegiado"], _campo(d, "N").rstrip("."), _campo(d, "Processo"),
                _campo(d, "Interessad"), _campo(d, "Assunto"), _campo(d, "Relator"),
                numero.group(0) if numero else "", datas.br(dt), decisao, doc.link,
            ])
        aba.documentos.append(doc.link)
    return aba


# ---------------------------------------------------------------------------
# Calendário de reuniões (PDF com os dias pintados por cor)
# ---------------------------------------------------------------------------
NOMES_MESES = ["Janeiro", "Fevereiro", "Março", "Abril", "Maio", "Junho", "Julho",
               "Agosto", "Setembro", "Outubro", "Novembro", "Dezembro"]


DIAS_COLUNA = {"SEG": 0, "TER": 1, "QUA": 2, "QUI": 3, "SEX": 4, "SÁB": 5, "SAB": 5, "DOM": 6}


def _cor_de_fundo(img, escala: float, x0, topo, x1, base, so_vivas: bool = False) -> tuple | None:
    """Cor que mais aparece no retângulo da página. Com so_vivas, ignora branco, cinza e preto."""
    recorte = img.crop([round(v * escala) for v in (x0, topo, x1, base)])
    cores = Counter()
    for n, cor in recorte.getcolors(recorte.width * recorte.height) or []:
        if not so_vivas or max(cor) - min(cor) > 60:
            cores[tuple(c // 16 for c in cor)] += n  # junta tons quase iguais
    return cores.most_common(1)[0][0] if cores else None


def _tipo_reuniao(rotulo: str) -> str | None:
    for trecho, nome in (("Pleno", "Conselho Pleno"), ("Câmaras", "Câmaras"), ("Dirigentes", "Dirigentes")):
        if trecho in rotulo:
            hora = re.search(r"\b\d{1,2}h\d{0,2}\b", rotulo)
            return f"{nome}, {hora.group(0)}" if hora else nome
    return None


def _ler_calendario(pdf, ano: int) -> list[tuple[date, str]]:
    """Dias marcados com a cor de uma reunião da legenda.

    A cor é lida na página desenhada, porque a marca do dia pode ser forma ou
    imagem dentro do PDF. O dia impresso é conferido com a coluna da semana:
    o calendário de 2027 traz 'ter 6' no lugar de 'ter 9' em novembro.
    """
    p = pdf.pages[0]
    palavras = p.extract_words()
    titulos = [w for w in palavras if w["text"] in NOMES_MESES]
    colunas = [w for w in palavras if w["text"].upper() in DIAS_COLUNA]
    escala = 3
    img = p.to_image(resolution=72 * escala).original.convert("RGB")

    # legenda: a marca colorida logo à esquerda de cada rótulo
    legenda = {}
    for w in palavras:
        if w["text"] not in ("Reuniões", "Reunião"):
            continue
        rotulo = " ".join(x["text"] for x in palavras
                          if abs(x["top"] - w["top"]) < 3 and w["x0"] <= x["x0"] < w["x0"] + 160)
        nome = _tipo_reuniao(rotulo)
        cor = _cor_de_fundo(img, escala, w["x0"] - 30, w["top"], w["x0"] - 3, w["bottom"], so_vivas=True)
        if nome and cor:
            legenda[cor] = nome

    def tipo(cor):
        perto = min(legenda, key=lambda c: sum(abs(a - b) for a, b in zip(c, cor)), default=None)
        return legenda[perto] if perto and sum(abs(a - b) for a, b in zip(perto, cor)) <= 5 else None

    # cada número fica na coluna (dia da semana) e no mês logo acima dele
    celulas = []
    for w in palavras:
        if not w["text"].isdigit():
            continue
        centro = (w["x0"] + w["x1"]) / 2
        acima = [c for c in colunas if c["top"] < w["top"] and abs((c["x0"] + c["x1"]) / 2 - centro) < 8]
        if not acima:
            continue
        col = max(acima, key=lambda c: c["top"])
        meses = [t for t in titulos if t["top"] < col["top"] and t["x0"] - 10 <= col["x0"]]
        if not meses:
            continue
        titulo = max(meses, key=lambda t: (round(t["top"] / 10), t["x0"]))
        celulas.append((NOMES_MESES.index(titulo["text"]) + 1, DIAS_COLUNA[col["text"].upper()], w))

    dias = set()
    for mes, semana, w in celulas:
        cor = _cor_de_fundo(img, escala, w["x0"] - 1, w["top"], w["x1"] + 1, w["bottom"])
        nome = tipo(cor)
        if not nome:
            continue
        # o domingo da linha, pela maioria dos números dela, corrige dia impresso errado
        domingo = Counter(int(x["text"]) - (s + 1) % 7 for m, s, x in celulas
                          if m == mes and abs(x["top"] - w["top"]) < 5).most_common(1)[0][0]
        for dia in (int(w["text"]), domingo + (semana + 1) % 7):
            try:
                d = date(ano, mes, dia)
            except ValueError:
                continue
            if d.weekday() == semana:
                dias.add((d, nome))
                break
    return sorted(dias)


def calendario() -> Aba:
    aba = Aba("CNE | Calendário", ["Data", "Dia da semana", "Reunião", "PDF"], coluna_pdf=3)
    soup = rede.html(f"{BASE}/calendario-de-reunioes")
    for a in soup.find_all("a", href=re.compile(r"calendario.*\.pdf$", re.I)):
        texto = _limpa(a.get_text())
        m = re.search(r"(20\d{2})", texto) or re.search(r"(20\d{2})\.pdf$", a["href"])
        if not m or "Calendário" not in texto:
            continue  # só o calendário em destaque; o histórico não interessa
        ano = int(m.group(1))
        with _abre_pdf(a["href"]) as pdf:
            dias = _ler_calendario(pdf, ano)
            if not dias:  # rodada vermelha, e o que já está na aba fica como está
                raise ValueError(f"nenhuma reunião reconhecida em {a['href']}")
            for d, nome in dias:
                aba.linhas.append([datas.br(d), datas.DIAS_SEMANA[d.weekday()], nome, a["href"]])
        aba.documentos.append(a["href"])
    return aba


# ---------------------------------------------------------------------------
# Audiências e consultas públicas
# ---------------------------------------------------------------------------
def consultas() -> Aba:
    """Temas do ano corrente e do anterior, com situação e documentos."""
    aba = Aba("CNE | Consultas e audiências", ["Tema", "Situação", "Documento", "Data", "PDF"], coluna_pdf=4)
    soup = rede.html(f"{BASE}/audiencias-e-consultas-publicas")
    ano_min = datas.hoje().year - 1
    for h2 in soup.find_all("h2"):
        titulo = _limpa(h2.get_text())
        if not titulo:
            continue
        m = re.match(r"(.*?)\s*[-–]\s*(ABERTA|ENCERRADA|EM ANDAMENTO|SUSPENSA)\s*$", titulo, re.I)
        tema, situacao = (m.group(1), m.group(2).capitalize()) if m else (titulo, "")
        tabela = h2.find_next("table")
        if not tabela:
            continue
        linhas = []
        for tr in tabela.find_all("tr"):
            tds = tr.find_all("td")
            pdf = tr.find("a", href=re.compile(r"\.pdf$", re.I))
            if len(tds) < 2 or not pdf:
                continue
            descricao = _limpa(tds[0].get_text(" "))
            dt = datas.de_texto(descricao)
            descricao = _limpa(re.sub(r"\s*[-–]\s*\d{1,2}/\d{1,2}/\d{4}\s*$", "", descricao))
            linhas.append([tema, situacao, descricao.replace("_", " "), datas.br(dt), pdf["href"]])
        anos = [int(a) for l in linhas for a in re.findall(r"/cne/(20\d{2})/", l[4])]
        if linhas and (situacao.lower() == "aberta" or (anos and max(anos) >= ano_min)):
            aba.linhas.extend(linhas)
            aba.documentos.extend(l[4] for l in linhas)
    return aba


ABAS = [pautas, previsao_relato, pareceres_relatados, calendario, consultas]
