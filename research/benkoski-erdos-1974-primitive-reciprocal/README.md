# Divergence of the reciprocal series of primitive divisor subset-sum collisions

**Jaime Nistal and Codex (OpenAI).** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Formal crosswalk](STATEMENTS.md).

The original 1974 **ordinary reciprocal-series conjecture** for primitive divisor-subset-sum collisions is false, even on the squarefree part and after excluding every fixed initial set of primes. This package formally proves literal nonsummability and unbounded ordinary reciprocal mass, strengthening the separately archived counting disproof at k=2. The manuscript also proves quantitative summatory and pointwise lower bounds as mathematical supplements, not separate machine-checked endpoints. Neither the v-set property P′ nor the separate primitive pseudoperfect problem is settled here.

Run `python3 verify.py --audit-only` for integrity. For a strict replay start from a clean extraction, use the pinned elan toolchain and Lake dependencies (`lake update`, `lake exe cache get`), then run `python3 verify.py`. Alternatively specify `--packages /path/to/.lake/packages --lean /path/to/lean`. No local project OLean cache is needed. See BUILD-RECORDS.tsv, ENDPOINTS.txt, FINAL-AXIOMS.txt and SEAL.txt for exact receipts.
