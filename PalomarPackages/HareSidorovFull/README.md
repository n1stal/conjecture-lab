# Hare–Sidorov Conjecture 1.1: sharp bounds on all Pisot conjugates

This package proves the **entire three-clause conjecture**, including its formerly omitted interval (2,3), and formally verifies the original sharpness examples for every interval.

- [Full written proof](PROOF.md)
- [Lean theorem entry point](Solution.lean)
- [Challenge](Challenge.lean)
- [Comparator](comparator.json)
- [Original paper](https://arxiv.org/abs/2010.01511)

No degree restriction, numerical-only check, unproved hypotheses, or custom axioms. The middle interval uses an exact reciprocal-trace and Schur interpolation obstruction; its quartic constant is certified as the attained global minimum of root moduli.

Author: Jaime Nistal. AI research and formalization: OpenAI Codex and Dot. Original OMA statement by @max-otc. The original authors identified the sharpness witnesses; they are not claimed as new constructions.
