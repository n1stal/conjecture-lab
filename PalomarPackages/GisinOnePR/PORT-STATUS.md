# Corrected independent statement port v2 (private source-only draft)

The immutable original canonical proof and its strict 11/11 replay are unchanged.
The first hosted wrapper (commit 33a1641c20f28120909864f22635426e59e4e357,
verification action 47219211521) compiled, but Lean Comparator rejected the
non-target helper theorem lat_unit. This is a structural declaration
comparison problem, not a mathematical or canonical kernel failure:
Comparator compares the full values of recursively reached non-target
constants. Even byte-identical tactic scripts can produce different proof
constants across independently elaborated modules. The earlier statement also
had proof-bearing rotate/pole/rowDir structures, risking similar failures.

Palomar's independent Challenge cannot import project-specific modules, so v2
duplicates the complete proof-free literal statement definitions byte-for-byte
in Challenge.lean and PRPalomarDefinitions.lean, with identical imports and
options. Raw wires are ordinary Bool triples, directions ordinary real tuples,
and Pauli/ket comparisons use Fin.val to avoid generated finite-numeral proof
constants. The literal normalized complex Born expression, all eight local
Boolean wirings, shared-randomness mixture, exact finite settings, entanglement
range and conclusion are unchanged. The Solution explicitly translates the
wire tuple to the canonical RawWire, erases only the redundant unit-vector
proof fields, and proves elementwise equality of the physical Pauli matrices,
ket, Born table and full target. The canonical all_partial_no_one_PR theorem
then excludes every wire mixture. No helper theorem targets or definition
holes are added.

The only compared theorem remains AllPartialPR.palomar_main_result. There is
one deliberate Challenge placeholder, none in Solution or its proof imports.
Canonical source modules and manuscript remain unchanged byte-for-byte. This
wrapper is a staged source-only correction, not a new mathematical result.
No compiler was launched here while another worker owns the shared lane.
A successful fresh hosted mechanical comparison is still required.

Comparator implementation: https://github.com/leanprover/comparator/blob/master/Comparator/Compare.lean
Palomar independent statement rule: https://palomar-registry.org/how-to-submit
