# Raspagem de sites institucionais

Coleta notícias de ministérios, agências e entidades e os documentos do Conselho
Nacional de Educação, e grava tudo na planilha "Eixo | Raspagem de sites
institucionais" (ID no secret `SHEET_ID`).

## O que entra em cada aba

| Aba | Fonte | Como é lida |
|---|---|---|
| Ministérios | MEC, Saúde, Esporte, Povos Indígenas, Igualdade Racial | página de notícias (MEC, Saúde) ou API do gov.br (demais) |
| ANS | gov.br/ans | página de notícias |
| Anvisa | gov.br/anvisa | API do gov.br |
| CFM | portal.cfm.org.br | feed RSS |
| Fiocruz | fiocruz.br | página inicial + página de cada notícia |
| CNE \| Calendário | dias de reunião do ano (Câmaras, Conselho Pleno ou Dirigentes) | PDF |
| CNE \| Pautas | pauta das reuniões do mês | PDF |
| CNE \| Previsão de relato | processos que vão a voto no mês | PDF |
| CNE \| Pareceres relatados | processos votados e decisão | PDF |
| CNE \| Consultas e audiências | consultas e audiências públicas do ano e do anterior | página |
| Consed | consed.org.br | página de notícias |
| Undime | undime.org.br | feed RSS |

Notícias: entram as publicadas nos últimos 3 dias (`JANELA_DIAS`) que ainda não
estão na aba, conferidas pelo link. As novas entram na linha 2 e a aba é
reordenada por data: a primeira linha é sempre a mais recente.

CNE: o conselho atualiza os PDFs no mesmo endereço. A cada rodada os PDFs do mês
mais recente são lidos de novo e substituem as linhas deles; as linhas de meses
anteriores ficam.

## Arquivos

- `raspar.py`: rodada completa (`python raspar.py`, `python raspar.py noticias` ou `python raspar.py cne`)
- `raspagem/noticias.py`: fontes de notícia, uma função por tipo de site
- `raspagem/cne.py`: leitura das páginas e PDFs do CNE
- `raspagem/planilha.py`: gravação e formato da planilha (padrão Eixo)
- `raspagem/prazo.py`: limite de tempo por site e registro de cada um no log
- `raspagem/rede.py` e `raspagem/datas.py`: acesso HTTP e datas no fuso de Brasília

## Agendamento

`.github/workflows/raspagem.yml` roda todo dia às 6h, 9h, 12h e 15h (Brasília;
o GitHub costuma começar com atraso de até 2 horas), e também por `workflow_dispatch` ou `repository_dispatch`
(`raspar-institucionais`). Fonte que falha não impede as outras; a rodada
termina vermelha e o erro aparece no log.

Cada site tem até 3 min de leitura, e todos juntos até 14 min (`raspagem/prazo.py`),
para a rodada caber no limite de 20 min do Actions. O site que passa do limite é
lido de novo na rodada seguinte.

## Rodar na máquina

```
pip install -r requirements.txt
SHEET_ID=... GOOGLE_APPLICATION_CREDENTIALS=caminho/da/chave.json python raspar.py
```

Para incluir uma fonte de notícia: acrescentar uma linha em `FONTES`
(`raspagem/noticias.py`) com o nome do site e a função do tipo dele. A aba é criada na
primeira rodada.
