# Exact complexity of recognizing maximal-independent-set cardinality spectra

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13823](https://aixiv.online/abs/2612.13823)

**Result.** A maximal independent set is one that cannot be enlarged. For every fixed r ≥ 2, three recognition problems are DP-complete: graphs whose maximal independent sets have exactly r sizes, graphs where those r sizes are also consecutive, and graphs whose largest and smallest sizes differ by exactly r − 1. The same holds when r is part of the input. Recognizing at most r sizes is coNP-complete. Recognizing consecutive sizes with no prescribed number is complete for Θ₂ᵖ, the class of polynomial-time computation with parallel NP queries.

**Original question and prior work.** [Cappelle, Nascimento and Santos, 2024, Section 3](https://doi.org/10.1051/ro/2024110) report coNP-completeness for exactly r sizes and NP-completeness for r consecutive sizes. Their membership argument does not rule out further sizes, and by our theorem membership would give NP = coNP. The satisfiability gadget is classical and goes back to [Chvátal and Slater](https://doi.org/10.1016/S0167-5060(08)70387-X) and [Sankaranarayana and Stewart](https://doi.org/10.1002/net.3230220304). [Caro, Sebő and Tarsi](https://doi.org/10.1006/jagm.1996.0006) also give a switch between two consecutive sizes. [Ekim, Gözüpek, Hujdurović and Milanič](https://arxiv.org/abs/1812.05316v1) proved coNP-completeness for a gap of at most k.

**Review.** An independent AI reviewer checked the complete final argument, including membership, both reductions, the empty cases and the comparison with the 2024 paper. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `6dcafa643fbca4deb31ad33c6c44d9bc8e8588cd159afa89933b5b34844146b0`. After the audit, one sentence was updated to name the tool that prepared this release, and two sentences in the appendix now point to the script file. The mathematics is unchanged. The released TeX source has SHA-256 `ff9c32f9790c8d273df5d27e3d66e5a09ce4fbdfae47eb242f5aa9b5f8ee4f66`.

**Scope of the checks.** The program compares graph spectra with truth tables for 3,439 small formulas and checks 992 prefixes of the parity construction. It does not test the vertex blowups or the general reduction, which rest on the written proof.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The results do not settle the separate problem in Section 6 of the 2024 paper, where the input is promised to have exactly r sizes, or its questions about graphs of large girth. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled. It takes about a second.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/verify.py > build/observed.txt
cmp checks/verify.txt build/observed.txt
```
