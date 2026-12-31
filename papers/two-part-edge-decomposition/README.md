# A proof of the two-part edge-decomposition theorem for topological-minor-closed classes

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13808](https://aixiv.online/abs/2612.13808)

**Result.** Fix a proper graph class containing a triangle and closed under topological minors and 1-sums. Deciding whether a graph’s edges split into two spanning subgraphs in this class is NP-hard. With polynomial-time membership testing it is NP-complete. The proof uses a fixed maximal graph to keep different anchors apart, then propagates two colors through the clauses of a satisfiability instance.

**Original question and prior work.** [Lee, Liu and Tsai, ICALP 2026, §5, p. 137:12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.137/LIPIcs.ICALP.2026.137.pdf#page=12) report the two-part outerthickness case. The next sentence is incomplete and may announce the full result. We credit that possible announcement. Their [February preprint](https://arxiv.org/abs/2602.07607v1) provides the anchor and shared-label arguments for three or more parts. [Bibrowski and Masařík, §3](https://arxiv.org/pdf/2607.13999v1#page=12) ask the general question after proving the triangular-forest case, and their §2.3 supplies the single-end attachment argument. [Blake Stone’s manuscript of 27 December 2026](https://github.com/blakestone-x/math/blob/cc720598aa886df433189956744f28c93c0b0f3f/Discrete-Mathematics/Lee-Liu-Tsai-TwoPart-F-Edge-Decomposition-20261228/Proof.md) proves hardness for the classes that contain a fixed five-vertex subdivision of the diamond, even on graphs that become subcubic and bipartite after a fixed finite part is deleted. The theorem here covers every class that contains a triangle. It does not give Stone’s stronger conclusion that hardness persists on those restricted inputs. We give a full proof without a claim of firstness.

**Review.** An independent AI reviewer checked the full argument, including the two-color gadgets, both directions of the reduction and closure under 1-sums. A fresh reviewer compared the revised text with the publisher’s PDF and verified that the mathematical argument was unchanged. A separate reviewer checked the diagnostic code in isolation. The reviewed TeX source has SHA-256 `032525b3dfa18933f9d083902536332e87349916ba43e7ca3a6405fb914b8666`.

**Scope of the checks.** The program reproduced all four local counts, 6,272 tests of label and color transport and 24 model constructions with 966 satisfying and 426 unsatisfying assignments. The finite models use independent anchors. They do not test membership in an arbitrary graph class.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. We found no general two-part proof in the versions we could inspect. The earlier announcement may cover the whole theorem, and the proof here should be cited with that qualification.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/check.py > build/observed.txt
cmp checks/check.txt build/observed.txt
```
