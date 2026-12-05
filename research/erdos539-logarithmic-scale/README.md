# Erdős #539: matching logarithmic correction scale

Jaime Nistal (AI-assisted proof by Codex), 4 December 2026.

For all sufficiently large n the actual arithmetic threshold, defined
using arbitrary n-element finite sets of natural numbers and their
literal cofactors a/gcd(a,b), is at least

    sqrt(n) · exp(sqrt(ln(n))/64000).

This is a strict Lean theorem. Together with the **prior** upper construction
of Schmitt et al., ProofCouncil, arXiv:2607.09474v1 Appendix A Theorem A.1,
it gives H(n)=sqrt(n) exp(Theta(sqrt(ln n))). That is the scale of the
logarithmic correction, not the exact multiplicative Theta-order of H(n)
or the optimal coefficient in the exponent. The stronger Formal
Conjectures question remains open. The previously known power exponent
and Kitamura's earlier qualitative divergence are credited, not claimed.

## Exact checked source

- directory lean: 13 modules, 3601 lines, no extra project imports;
- toolchain Lean 4.36.0, 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9;
- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842;
- final source SharpSolution.lean SHA256
  037076c14ffa1279427088d87f7fd91c8a5879627fd14f03dfd0e81c47c1e09d;
- staged and isolated fresh source-only replay each pass all 13 modules
  with warnings-as-errors; every public .olean is byte-identical;
- standard three axioms only: propext, Classical.choice, Quot.sound.
- literal endpoint Erdos539Sharp.erdos539_sqrtlog_lower.
- companion genuine geometric finite_log_growth, original-coordinate
  small_projection, and literal positive_cofactor_log also checked.

No PFR or Plünnecke theorem, external unlicensed Lean code, or asserted
surrogate bridge is imported. The two older source comments about PFR
reflect an earlier draft and are superseded by the actual verified
compression proof; the exact source bytes have been preserved.

## Replaying

On a machine with Lean/elan and the pinned public Mathlib dependencies:
from lean/, run lake update and lake exe cache get (or provide the
exact compiled dependency directories through MATHLIB_LEAN_PATH).
Then ./verify-fresh.sh copies only the sources into a new temporary
directory and checks all 13 modules in dependency order. This guarded
script is for Linux (/proc/meminfo), starting only with at least
5.5 GiB available and checking a single Lean process at a time. The
actual recorded replay used Lean directly, with no prior project object
paths. Logs and object hash receipts are in verification/.

The source archive contains no compiled Lean objects. paper/paper.tex is
the integrated mathematical writeup; paper/paper.pdf is its rendering.
math/ preserves the earlier audited geometric derivation and the later
stronger compression revision; in the earlier note the PFR-specific
reduction and smaller exponent are obsolete.

## Prior sources and license

- Erdős, *Problems and results on combinatorial number theory* (1973),
  p.125, https://www.renyi.hu/~p_erdos/1973-21.pdf .
- Granville–Roesler (1999), DOI 10.1080/00029890.1999.12005050;
  Holzman–Lev–Pinchasi (2008), DOI 10.1017/S0963548308009139.
- Green–Tao, arXiv:math/0511069v2 Lemma 2.8, coordinate initial-interval
  compression; related older compression methods cited there.
- Schmitt et al., arXiv:2607.09474v1 Appendix A Theorem A.1, prior upper.
- Kenta Kitamura, https://github.com/KitaKen1/erdos-539-sqrt-disproof ,
  earlier H(n)/sqrt(n) divergence; verified public Apache-2.0 commit
  78e0a02a462321e110c182b58e48dbbb8280ad4b. No upstream code included.
- Literal threshold definitions in SharpSolution reproduce the wording
  of Formal Conjectures/ErdosProblems/539.lean, Apache-2.0,
  the Formal Conjectures Authors. See
  https://github.com/google-deepmind/formal-conjectures .

New source copyright 2026 Jaime Nistal, Apache-2.0; see LICENSE. The
mathematical/semantic audits are independent AI-agent checks, not
external human peer review. No absolute novelty or catalogue acceptance
claim is made.
