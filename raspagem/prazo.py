"""Prazo de leitura dos sites e registro de cada um no log.

Um site que não responde consome até 9 min só em novas tentativas (rede.py), e
dois ou três assim estouravam o limite de 20 min do Actions. Aqui cada site tem
um prazo, e a soma deles também, com folga para a gravação na planilha.

O prazo cobre só a leitura. A gravação fica fora de propósito: as abas do CNE
são limpas e regravadas, e um corte no meio deixaria a aba vazia.
"""

import signal
import time

LIMITE_POR_SITE = 180   # segundos
LIMITE_TOTAL = 14 * 60  # segundos, somando todos os sites

_gasto = 0.0


class PrazoEsgotado(Exception):
    """Não herda de TimeoutError: o urllib3 trataria como queda de rede e tentaria de novo."""


def ler(nome: str, fn, *args):
    """Roda fn(*args) dentro do prazo, registrando início, duração e falha."""
    global _gasto
    limite = min(LIMITE_POR_SITE, LIMITE_TOTAL - _gasto)
    if limite < 1:
        print(f"  {nome}: não lido, tempo total da rodada esgotado")
        raise PrazoEsgotado("não lido, tempo total da rodada esgotado")

    def estourou(*_):
        raise PrazoEsgotado(f"passou do limite de {limite:.0f} s")

    print(f"  {nome}: lendo")
    inicio = time.monotonic()
    anterior = signal.signal(signal.SIGALRM, estourou)
    try:
        # repete a cada 5 s, caso uma biblioteca engula a primeira interrupção
        signal.setitimer(signal.ITIMER_REAL, limite, 5)
        resultado = fn(*args)
    except Exception as e:
        signal.setitimer(signal.ITIMER_REAL, 0)
        print(f"  {nome}: falhou em {time.monotonic() - inicio:.0f} s ({type(e).__name__})")
        raise
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, anterior)
        _gasto += time.monotonic() - inicio
    print(f"  {nome}: ok em {time.monotonic() - inicio:.0f} s")
    return resultado
