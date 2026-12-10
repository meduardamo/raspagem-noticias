"""Gravação na planilha, no padrão visual da Eixo.

- Abas de notícias: linhas novas entram no fim e a aba é reordenada por data,
  da mais recente para a mais antiga. O link já gravado impede duplicata.
- Abas do CNE: regravadas por documento (ver cne.py).
- Toda aba sai com cabeçalho marinho, corpo gelo, Montserrat 10, alinhamento
  vertical no meio e grade cortada no tamanho dos dados.
"""

import os
import time

import gspread
from google.oauth2.service_account import Credentials

ESCOPOS = ["https://www.googleapis.com/auth/spreadsheets", "https://www.googleapis.com/auth/drive"]

MARINHO, GELO, BRANCO, TEXTO = "#192D4E", "#F4F3EF", "#FFFFFF", "#333333"
FONTE = "Montserrat"

# largura das colunas em pixels, pelo nome do cabeçalho
LARGURAS = {
    "Data": 95, "Fonte": 190, "Editoria": 150, "Título": 380, "Resumo": 480, "Link": 260,
    "Reunião": 210, "Colegiado": 210, "Dia": 95, "Horário": 95, "Atividade": 420, "PDF": 260,
    "Nº": 45, "Processo": 170, "Interessado": 220, "Assunto": 420, "Relator": 170,
    "Parecer": 85, "Decisão": 130, "Dia da semana": 120, "Tema": 260, "Situação": 100, "Documento": 380,
}
COLUNAS_DATA = {"Data", "Dia"}
COLUNAS_LINK = {"Link", "PDF"}


def _rgb(h: str) -> dict:
    h = h.lstrip("#")
    return {"red": int(h[0:2], 16) / 255, "green": int(h[2:4], 16) / 255, "blue": int(h[4:6], 16) / 255}


def _formato(fundo: str, cor: str, negrito: bool) -> dict:
    return {
        "backgroundColor": _rgb(fundo),
        "textFormat": {"fontFamily": FONTE, "fontSize": 10, "bold": negrito, "foregroundColor": _rgb(cor)},
        "verticalAlignment": "MIDDLE",
        "wrapStrategy": "WRAP",
    }


def com_retry(fn, *args, **kwargs):
    """Repete chamadas ao Sheets que batem no limite de cota por minuto."""
    for tentativa in range(6):
        try:
            return fn(*args, **kwargs)
        except gspread.exceptions.APIError as e:
            if e.response.status_code not in (429, 500, 503) or tentativa == 5:
                raise
            time.sleep(5 * 2 ** tentativa)


def _texto_seguro(cabecalho: list[str], linhas: list[list[str]]) -> list[list[str]]:
    """Grava com USER_ENTERED para a coluna de data virar data. Nas demais o
    apóstrofo prende o valor como texto: 'Dezembro/2026' viraria data e
    '= ...' viraria fórmula."""
    saida = []
    for linha in linhas:
        nova = []
        for nome, valor in zip(cabecalho, linha):
            valor = "" if valor is None else str(valor)
            if nome not in COLUNAS_DATA and valor:
                valor = "'" + valor
            nova.append(valor)
        saida.append(nova)
    return saida


class Planilha:
    def __init__(self, sheet_id: str | None = None, credenciais: str | None = None):
        sheet_id = sheet_id or os.environ["SHEET_ID"]
        credenciais = credenciais or os.getenv("GOOGLE_APPLICATION_CREDENTIALS", "credentials.json")
        cliente = gspread.authorize(Credentials.from_service_account_file(credenciais, scopes=ESCOPOS))
        self.sh = com_retry(cliente.open_by_key, sheet_id)
        self._abas = {ws.title: ws for ws in com_retry(self.sh.worksheets)}

    # ------------------------------------------------------------------ abas
    def aba(self, nome: str, cabecalho: list[str]) -> gspread.Worksheet:
        """Aba existente, ou criada com cabeçalho e formato."""
        if nome in self._abas:
            return self._abas[nome]
        ws = com_retry(self.sh.add_worksheet, title=nome, rows=2, cols=len(cabecalho))
        com_retry(ws.update, [cabecalho], "A1", value_input_option="RAW")
        self._abas[nome] = ws
        self.formatar(ws, cabecalho, 0)
        return ws

    def formatar(self, ws: gspread.Worksheet, cabecalho: list[str], n_linhas: int):
        """Aplica o padrão Eixo e corta a grade em cabeçalho + n_linhas.

        A grade guarda ao menos uma linha abaixo do cabeçalho, porque o Sheets
        não deixa congelar todas as linhas da aba.
        """
        sid, ncol = ws.id, len(cabecalho)
        total = max(n_linhas, 1) + 1
        reqs = [
            {"updateSheetProperties": {
                "properties": {"sheetId": sid, "gridProperties": {
                    "rowCount": total, "columnCount": ncol, "frozenRowCount": 1}},
                "fields": "gridProperties(rowCount,columnCount,frozenRowCount)"}},
            {"repeatCell": {
                "range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1},
                "cell": {"userEnteredFormat": {**_formato(MARINHO, BRANCO, True), "horizontalAlignment": "CENTER"}},
                "fields": "userEnteredFormat"}},
            {"repeatCell": {
                "range": {"sheetId": sid, "startRowIndex": 1, "endRowIndex": total},
                "cell": {"userEnteredFormat": _formato(GELO, TEXTO, False)},
                "fields": "userEnteredFormat"}},
        ]
        for i, nome in enumerate(cabecalho):
            reqs.append({"updateDimensionProperties": {
                "range": {"sheetId": sid, "dimension": "COLUMNS", "startIndex": i, "endIndex": i + 1},
                "properties": {"pixelSize": LARGURAS.get(nome, 150)}, "fields": "pixelSize"}})
            faixa = {"sheetId": sid, "startRowIndex": 1, "endRowIndex": total, "startColumnIndex": i, "endColumnIndex": i + 1}
            if nome in COLUNAS_DATA:
                reqs.append({"repeatCell": {"range": faixa, "cell": {"userEnteredFormat": {
                    "numberFormat": {"type": "DATE", "pattern": "dd/mm/yyyy"}, "horizontalAlignment": "CENTER"}},
                    "fields": "userEnteredFormat(numberFormat,horizontalAlignment)"}})
            if nome in COLUNAS_LINK:
                reqs.append({"repeatCell": {"range": faixa, "cell": {"userEnteredFormat": {"wrapStrategy": "CLIP"}},
                                            "fields": "userEnteredFormat.wrapStrategy"}})
        com_retry(self.sh.batch_update, {"requests": reqs})

    def _ordenar_por_data(self, ws: gspread.Worksheet, n_linhas: int, coluna: int = 0):
        if n_linhas < 2:
            return
        com_retry(self.sh.batch_update, {"requests": [{"sortRange": {
            "range": {"sheetId": ws.id, "startRowIndex": 1, "endRowIndex": n_linhas + 1},
            "sortSpecs": [{"dimensionIndex": coluna, "sortOrder": "DESCENDING"}]}}]})

    # ------------------------------------------------------- abas de notícia
    def links(self, nome: str, cabecalho: list[str]) -> set[str]:
        ws = self.aba(nome, cabecalho)
        col = cabecalho.index("Link") + 1
        return set(com_retry(ws.col_values, col)[1:])

    def acrescentar(self, nome: str, cabecalho: list[str], linhas: list[list[str]]):
        """Grava linhas novas no fim da aba, reordena por data e reformata."""
        ws = self.aba(nome, cabecalho)
        existentes = len(com_retry(ws.col_values, 1)) - 1
        total = existentes + len(linhas)
        if linhas:
            # entram na linha 2, logo abaixo do cabeçalho: no mesmo dia, a mais
            # nova fica acima das já gravadas (a ordenação abaixo mantém a ordem
            # entre linhas de mesma data)
            com_retry(ws.insert_rows, _texto_seguro(cabecalho, linhas), row=2,
                      value_input_option="USER_ENTERED")
        self.formatar(ws, cabecalho, total)
        # notícia atrasada de dia anterior desce para o lugar dela
        self._ordenar_por_data(ws, total)

    # ---------------------------------------------------------- abas do CNE
    def regravar_documentos(self, nome: str, cabecalho: list[str], coluna_pdf: int,
                            documentos: list[str], linhas: list[list[str]], ordenar_por_data: bool = False):
        """Troca as linhas dos PDFs lidos nesta rodada e mantém as dos outros."""
        ws = self.aba(nome, cabecalho)
        atuais = com_retry(ws.get_all_values, value_render_option="FORMATTED_VALUE")[1:]
        lidos = set(documentos)
        mantidas = [l + [""] * (len(cabecalho) - len(l)) for l in atuais
                    if any(c for c in l) and l[coluna_pdf] not in lidos]
        todas = linhas + mantidas
        com_retry(ws.batch_clear, ["A2:Z"])
        self.formatar(ws, cabecalho, len(todas))
        if todas:
            com_retry(ws.update, _texto_seguro(cabecalho, todas), "A2", value_input_option="USER_ENTERED")
        if ordenar_por_data:
            self._ordenar_por_data(ws, len(todas))
