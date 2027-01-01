# The Three-Job-Type Threshold for High-Multiplicity Scheduling on Uniform Machines

Jaime Nistal · 1 January 2027 · Algorithms

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2701.00064](https://aixiv.online/abs/2701.00064)

**Result.** Makespan feasibility on uniform machines is NP-complete for three distinct job sizes given in binary with binary multiplicities. This holds even with integer speeds and a time limit of one. Two job sizes admit a polynomial algorithm, so this places the threshold at three unless P = NP.

**Original question and prior work.** [Koutecký and Zink, Section 5.2](https://doi.org/10.1007/s10951-024-00827-8) ask how far the six-type hardness theorem for uniform machines can be lowered. Their four-type theorem concerns unrelated machines. [McCormick, Smallwood and Spieksma, Section 4](https://doi.org/10.1287/moor.26.1.31.10590) give the two-type algorithm. The reduction retains the base weights, totals and two local count patterns of [Reduction Zoo’s unrelated-machine construction](https://github.com/reduction-zoo/three-type-unrelated-scheduling/blob/85c8d39cd7fe7b21e26aaa7017bca3f015f8fe60/paper/proof.md). Its [earlier two-configuration obstruction](https://github.com/reduction-zoo/three-type-unrelated-scheduling/blob/9f450b8ca11498f31abdaede7400ca6fcfbb2e2f/history/campaigns/three-type-unrelated-scheduling/rounds/006/round.md) assumes full physical loads. The [2022 preprint](https://arxiv.org/abs/2203.01741v1) cited in the paper has a [later edition](https://arxiv.org/abs/2203.01741) with a different title and author list. Its parameter dependence includes the maximum processing time.

**Proof idea.** Use the same three sizes on every machine. A common perturbation allows unused capacity, while equality of the total auxiliary load and capacity forces every machine to attain its auxiliary bound. Only two possible rows of job counts survive. Their column sums encode a balanced partition.

**Scope.** The sizes can vary with the input. This result gives no strong NP-hardness claim, no approximation bound and no new hardness claim for cutting stock. The machines are listed explicitly.

**Verification.** An independent AI review checked the exact final reduction, the odd-total case, binary encoding lengths, all three residue cases and both directions of the equivalence. The review also compared the construction with the public unrelated-machine proof. The review covered the final TeX source with SHA-256 `7add3b70e8afd0b5c2bd7ae09a9b9bd87eeb3c41420647f4397d62082da5d817`.

**Reproduction checks.** The main program checked 321,410 feasible rows in 210 cases and 1,896 partition instances. It ran a full scheduling dynamic program on 25 even-total instances. A separate program enumerated 2,098,265 feasible rows and ran 172 full scheduling checks. It rejected 180 additional odd totals by parity. The release distinguishes those counts and omits an unrelated historical control.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) and AI agents developed the argument and manuscript under Jaime Nistal’s direction. OpenAI Codex checked the release files and reproduced the diagnostics. There has been no human peer review or Lean formalization.

**Priority check.** On 1 January 2027 we compared the cited statements with recent preprints, DataCite titles and descriptions, World Research State, aiXiv and public proof repositories. Indexing and keyword coverage are incomplete. We make no claim of absolute priority.

## Reproduction

Run these commands from the paper directory with assertions enabled. The checks use only the Python standard library. The release was tested with Python 3.13.16 and Tectonic 0.17.0. The supplied PDF was built with pdfLaTeX. A new build can differ in pagination or metadata. The commands leave the new files in a fresh temporary directory.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
base="$PWD"
out="$(mktemp -d)"
cd "$out"
python3 -I -B "$base/checks/check.py" control-data.json > expected.txt
cmp "$base/checks/expected.txt" expected.txt
cmp "$base/checks/control-data.json" control-data.json
python3 -I -B "$base/checks/cold-check.py" > cold.txt
cmp "$base/checks/cold.txt" cold.txt
tectonic --untrusted --outdir "$out" "$base/paper.tex"
```
