"""Rodada da raspagem de sites institucionais.

Uso: python raspar.py            (notícias e CNE)
     python raspar.py noticias   (só notícias)
     python raspar.py cne        (só CNE)

Variáveis: SHEET_ID, GOOGLE_APPLICATION_CREDENTIALS (padrão credentials.json),
JANELA_DIAS (padrão 3).
"""

import sys
import time

from raspagem import cne, datas, noticias, prazo
from raspagem.planilha import Planilha

# o Sheets aceita 60 leituras por minuto; a pausa entre abas segura a cota
PAUSA_ENTRE_ABAS = 2.5


def rodar_noticias(pl: Planilha) -> list[str]:
    erros = []
    for aba in noticias.FONTES:
        conhecidos = pl.links(aba, noticias.CABECALHO)
        novas, erros_aba = noticias.coletar(aba, conhecidos)
        erros += erros_aba
        pl.acrescentar(aba, noticias.CABECALHO, [n.linha() for n in novas])
        print(f"{aba}: {len(novas)} novas")
        time.sleep(PAUSA_ENTRE_ABAS)
    return erros


def rodar_cne(pl: Planilha) -> list[str]:
    erros = []
    for montar in cne.ABAS:
        try:
            aba = prazo.ler(f"CNE {montar.__name__}", montar)
        except Exception as e:  # site do CNE fora do ar não apaga o que já está gravado
            erros.append(f"CNE {montar.__name__}: {type(e).__name__}: {e}")
            continue
        pl.regravar_documentos(aba.nome, aba.cabecalho, aba.coluna_pdf, aba.documentos, aba.linhas)
        print(f"{aba.nome}: {len(aba.linhas)} linhas de {len(aba.documentos)} documentos")
        time.sleep(PAUSA_ENTRE_ABAS)
    return erros


def main():
    # cada linha sai na hora: se a rodada for cortada, o log mostra onde parou
    sys.stdout.reconfigure(line_buffering=True)
    alvo = sys.argv[1] if len(sys.argv) > 1 else "tudo"
    print(f"Rodada de {datas.br(datas.hoje())}, janela desde {datas.br(datas.inicio_janela())}")
    pl = Planilha()
    erros = []
    if alvo in ("tudo", "noticias"):
        erros += rodar_noticias(pl)
    if alvo in ("tudo", "cne"):
        erros += rodar_cne(pl)
    for e in erros:
        print("ERRO", e)
    # falha de fonte aparece como rodada vermelha no Actions, depois de gravar o resto
    sys.exit(1 if erros else 0)


if __name__ == "__main__":
    main()
