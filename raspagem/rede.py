"""Acesso HTTP com nova tentativa e checagem do bloqueio antirrobô do gov.br."""

import time

import requests
from bs4 import BeautifulSoup
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

CABECALHOS = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
    ),
    "Accept-Language": "pt-BR,pt;q=0.9",
}

# O gov.br às vezes devolve uma página de captcha (200) no lugar do conteúdo.
SINAL_CAPTCHA = "Please enable JavaScript to view the page content"


def _sessao() -> requests.Session:
    s = requests.Session()
    s.headers.update(CABECALHOS)
    retry = Retry(
        total=3,
        backoff_factor=2,
        status_forcelist=(429, 500, 502, 503, 504),
        allowed_methods=("GET",),
    )
    s.mount("https://", HTTPAdapter(max_retries=retry))
    s.mount("http://", HTTPAdapter(max_retries=retry))
    return s


SESSAO = _sessao()


def baixar(url: str, *, params=None, headers=None, tentativas: int = 3, timeout: int = 40) -> requests.Response:
    """GET que repete quando o gov.br devolve a página de captcha."""
    ultimo_erro = None
    for i in range(tentativas):
        try:
            r = SESSAO.get(url, params=params, headers=headers, timeout=timeout)
            r.raise_for_status()
            if SINAL_CAPTCHA in r.text[:3000]:
                raise requests.HTTPError(f"captcha do gov.br em {url}")
            return r
        except requests.RequestException as e:
            ultimo_erro = e
            time.sleep(5 * (i + 1))
    raise ultimo_erro


def html(url: str, **kw) -> BeautifulSoup:
    return BeautifulSoup(baixar(url, **kw).text, "html.parser")


def json(url: str, **kw):
    headers = {"Accept": "application/json", **(kw.pop("headers", None) or {})}
    return baixar(url, headers=headers, **kw).json()


def conteudo(url: str, **kw) -> bytes:
    return baixar(url, **kw).content
