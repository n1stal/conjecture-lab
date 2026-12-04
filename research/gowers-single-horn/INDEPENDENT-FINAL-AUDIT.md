# Independent final source and literal-statement audit

**PASS (internal independent source audit, no compiler invoked here).**
The staged and fresh source bytes and staged/fresh .olean bytes were
independently compared for all four modules. Each matches exactly. The
fresh replay records four successful exits. All three advertised endpoint
axiom lists contain only propext, Classical.choice and Quot.sound. No
sorry, admit, native_decide or newly declared axiom occurs in the actual
proof source (comments excluded).

| Module | Lean SHA-256 | Byte-identical staged/fresh .olean SHA-256 |
| --- | --- | --- |
| HornSingleCore | ae73310c4f553305f064f5251331a2ee4a746f6743a2754293e2dd6ad625f9ff | 54c0708e580743413bf3490b4d9e81a8e7874f96ed77d924f5ff187883282de0 |
| HornSingleBalance | 1c2b06968af8e92392c93b58a4b02e6c584e14a65d2f1d37bdd17ab46466b3b8 | e1eb92ce995d30409ce5b92ea9ec7b126fbfce943aeadbe45ccbdfdc4eb37a1e |
| HornSingleAssociation | 356ed09df8140d865faad815edc0b0a22845249064cd8a0b7e101961581ce3d2 | 8824f49da73b9c0b01201984a672cdde1744be4f3f5e55c02d876fb7e620c984 |
| HornSingleMain | 7aa9009b9ada97a87efc8778dbb1023de983f4d6e16a323a54fe5715bc1ce741 | fd560048c318cccff83ffd26a1331dcb492ef137ee742bfef674dd1dad6ca6f9 |

The checked raw definitions are actual finite sets: for B : α → Finset α,
Valid B A means every x∈A has some y∈A∩B(x); family B is exactly the
filter of all finite subsets of the finite type α by this condition;
withBit is the actual filter of the family by membership of x. No
graph proxy, independent sampling assumption, restricted size, or
nonconstructive theorem premise is substituted.

HornSingleCore selects a genuine inclusion-minimal nonempty valid C;
removal of each vertex yields a unique predecessor witness, including an
explicit singleton case. Its finite injection is surjective, giving
the exact internal neighbor permutation on C. HornSingleBalance applies
inclusion-exclusion to all actually violated active implications: any
nonempty intersection of violation events either has no masks or fixes
equal numbers of included and excluded coordinates, and complementary
free-bit masks have canceling integer rank score. HornSingleAssociation
uses an actual finite component of the undirected implication graph on
the symmetric difference; the sign of each component is constant, and
swapping it preserves both masks and is invertible. Thus upper ideal
conditioning cannot decrease each coordinate's basic frequency.

HornSingleMain evaluates the actual exterior trace of each valid row.
The remaining internal constraints are exactly the active permutation
implications, while exterior constraints are monotone under enlarging
the feasible inside mask. The row-fibre image is exact and injective.
Summing all fibre rank bounds and double-counting incidences yields the
verified stronger minimal_core_balance theorem. A true nonempty valid
row guarantees the frequent coordinate is used. original_gowers_question
specializes to precisely the nonempty-ground, one nonempty disjunction
per variable formulation in Gowers' FUNC3 (13 February 2016), section
Natural questions that arise:
https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/.
The slightly more general gowers_one_disjunction also allows empty clauses
and self loops, provided there exists at least one nonempty valid row.

Independent bounded literature and full-comment text searches did not
locate an exact prior solution. The 2024 Lozin–Zamaraev double-Horn and
submodular classes are different. This is a complete result for the
specified old question only, not unrestricted Frankl. Two disjunctions
per variable already allow cyclic duplicate-variable equality plus one
original clause per copy and thus encode arbitrary union-closed families
containing the empty set, so the theorem resolves the maximal uniform
one-clause syntax before the unrestricted problem (a contextual
elementary reduction, not a separate claimed verified endpoint).

No priority certification or external human peer review is claimed.
