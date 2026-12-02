# Polynomial amortized CNOT complexity of exact quantum state preparation

Jaime Nistal — 2 December 2026. Private research result; no external review or registration claimed.

## Statement and exact scope

Fix an integer $m\ge 0$ and a normalized $m$-qubit pure state $\psi$ with arbitrary complex amplitudes. Let $C(\psi^{\otimes r})$ be the minimum number of CNOT gates in an exact circuit preparing $r$ copies from the all-zero basis state, using arbitrary one-qubit unitaries, all-to-all CNOT connectivity, and extra qubits initialized and returned to zero. There are no measurements, postselections, or supplied state/data oracles. This is the gate model specified in [Kretschmer, *Quantum Mass Production Theorems*, TQC 2023, §1.1](https://arxiv.org/abs/2212.14399v2). The large-copy amortization question is left open in his §5 and formulated explicitly for state preparation in [OpenQuantumProblems A33](https://openquantumproblems.com/p/A33).

**Theorem.** The limit exists and satisfies
$$
0\le \lim_{r\to\infty}\frac{C(\psi^{\otimes r})}{r}\le 284(m+1)^4.
$$
In particular, $2^m$ copies can be prepared with at most $284\,2^m(m+1)^4$ CNOTs.

The theorem resolves the unrestricted-copy **state-preparation** form in the exact CNOT-count model with clean ancillas. It does not resolve the analogous question for arbitrary unitaries, the no-ancilla question, the IQOQI rotation-angle cost, or synthesis over a fixed finite gate alphabet. The batch size and auxiliary space are exponential in $m$, permitted by the source model; the circuit is nonuniform in the prescribed state.

## 1. Reversible sorting components

An exact Toffoli is implementable with six CNOTs and single-qubit unitaries. Write $\omega=(1+i)/\sqrt2$. The Boolean identity (ordinary integer arithmetic outside XOR)
$$
a+b+c-(a\oplus b)-(a\oplus c)-(b\oplus c)+(a\oplus b\oplus c)=4abc
$$
gives the controlled-controlled-$Z$ phase using $T=\mathrm{diag}(1,\omega)$ and $T^\dagger$. Apply the three individual phases. Compute $a\oplus b$ into $b$, phase by $T^\dagger$, and undo (two CNOTs). Compute into $c$ the successive parities $c\oplus a$, $c\oplus a\oplus b$, $c\oplus b$ using CNOTs, phasing by $T^\dagger,T,T^\dagger$ respectively; a fourth CNOT restores $c$. Since $\omega^4=-1$, conjugation by Hadamards on the target implements Toffoli exactly. We conservatively charge eight CNOTs per Toffoli. A controlled swap of bits $a,b$ with control $c$ takes CNOT $a\to b$, Toffoli with controls $c,b$ and target $a$, then CNOT $a\to b$, hence charged cost ten CNOTs.

A reversible strict comparison of two $k$-bit unsigned keys costs at most $50k+1$ CNOTs. Write their bits from least to most significant as $a_j,b_j$ and initialize $g_0=0$. Compute fresh carry bits by
$$
g_{j+1}=g_j\oplus a_jg_j\oplus b_jg_j\oplus a_j(1-b_j).
$$
When the two current bits agree, the previous comparison persists; otherwise the new comparison equals $a_j$. Thus $g_k$ is the indicator that the first key is greater. Each stage uses one CNOT and three Toffolis, with the negative control implemented using two free single-qubit NOTs. CNOT from $g_k$ into the comparison flag, then reverse the carry computation. Keys and all carry bits are restored; the flag is toggled by the comparison. Its charged cost is $2k(1+3\cdot 8)+1$.

A fixed Batcher odd-even mergesort network on $2^k$ positions uses at most $k^2 2^k$ comparators. For completeness, to merge two sorted lists of length $2^h$, recursively merge their even and odd subsequences separately, interleave, and compare adjacent disjoint pairs $(1,2),(3,4),\ldots$ in zero-based indexing. The base case compares two items. Every comparator commutes with a monotone threshold to binary keys. In the binary case, after recursive merging the even subsequence has zero count equal to the odd subsequence's count, or one or two larger. The first two cases interleave sorted; in the third case there is a single adjacent inversion, at an odd position and the following even one, corrected by the last comparisons. Thus the merge is correct for binary keys, hence for arbitrary keys, since any inversion would be detected by a threshold. The merge has $M_h=2M_{h-1}+2^h-1\le (h+1)2^h$ comparators. Recursively sorting and merging halves gives the claimed loose bound.

## 2. Exact batched diagonal unitaries

Let $D=2^m$, $k=m+1$, and $f:\{0,\ldots,D-1\}\to\mathbb T$, where $\mathbb T$ is the unit circle. The diagonal unitary $U_f$ sends a computational basis word $|x\rangle$ to $f(x)|x\rangle$. We show that $U_f^{\otimes D}$ has an exact clean-ancilla implementation with at most $284Dk^3$ CNOTs.

**Coherent ranks.** On a basis tuple $x=(x_0,\ldots,x_{D-1})$ of arbitrary data words, create $D$ sentinel keys $2v$ for $0\le v<D$, and $D$ input keys $2x_i+1$. These are $k$ bits wide. The input keys consist of the original data bits and a low bit initialized to one. At each record position $j$ in the combined array of $2D$ records, initialize a $k$-bit payload to the fixed integer $j$. The fixed keys, low bits and payloads use only single-qubit NOTs.

Run the fixed sorting network on keys, computing and retaining its comparison flags and swapping the two keys per comparator if the flag indicates strict inversion. Payload registers are untouched while keys are sorted. Now pass through the *same comparators backwards*, using the stored flags to swap **payloads only**. Sorted keys and flags remain in place for the moment. If an original record moves to position $j$ under the sorting permutation, its payload receives the label $j$ after this reverse routing. Ties among input keys do not matter; every even sentinel is unique.

The original sentinel $v$ therefore holds the binary rank $p_v$ of its key $2v$ in sorted order. Exactly $v$ other sentinels and
$$
F_v=\#\{i:x_i<v\}
$$
input records precede it, so $p_v=v+F_v$. This formula is exact even with repeated inputs, and all operations are coherent reversible gates rather than measurements.

**Threshold phase telescope.** Let $g_v=f(v-1)/f(v)$ for $1\le v<D$ and let
$$
c=f(D-1)^D\prod_{v=1}^{D-1}g_v^{-v}.
$$
For each input word,
$$
f(x_i)=f(D-1)\prod_{v>x_i}g_v.
$$
Multiplying over inputs and using the count above gives
$$
\prod_i f(x_i)
=f(D-1)^D\prod_{v=1}^{D-1}g_v^{F_v}
=c\prod_{v=1}^{D-1}g_v^{p_v}.
$$
A binary integer $p_v$ in its payload register yields the exact desired phase $g_v^{p_v}$ by applying the single-qubit gate $\mathrm{diag}(1,g_v^{2^j})$ to payload bit $j$. Apply also the scalar one-qubit unitary $cI$ to an auxiliary wire. All these are permitted arbitrary one-qubit unitaries with zero CNOT cost. No finite representation or approximation of an angle is used.

Finally invert the entire constant-initialization, key-sorting, and reverse-payload-routing circuit. Every original data bit and all auxiliary bits return to their initial data-and-zero configuration. For each basis tuple the total transformation is
$$
|x\rangle|0\rangle_{\rm aux}
\longmapsto
\left(\prod_i f(x_i)\right)|x\rangle|0\rangle_{\rm aux}.
$$
By linearity this holds coherently on arbitrary superpositions, not just on computational-basis inputs.

**Cost.** Each comparator's forward comparison and key swap cost $50k+1+10k=60k+1$; backward payload routing adds $10k$. The complete reversible computation and its inverse thus cost at most
$$
2(70k+1)k^2 2^k\le 284Dk^3.
$$
There are finitely many key, payload, comparison and carry wires: $O(Dk^2)$ suffice. In particular the bookkeeping of wire labels does not introduce an unbounded ancillary resource.

## 3. Exact state preparation

Use standard conditional-rotation synthesis, cf. [Shende, Bullock and Markov, *Synthesis of Quantum Logic Circuits*](https://arxiv.org/abs/quant-ph/0406176). For each binary prefix $u$ put
$$
P(u)=\sum_{x\text{ beginning with }u}|\psi_x|^2.
$$
Since $P(\varnothing)=1$, prepare one bit at a time, conditional on the prefix $u$. If $P(u)>0$, rotate the next bit from $|0\rangle$ to
$$
\sqrt{P(u0)/P(u)}|0\rangle+\sqrt{P(u1)/P(u)}|1\rangle;
$$
if $P(u)=0$, use the identity. The untouched trailing bits remain zero. Induction shows that the prefix amplitude is $\sqrt{P(u)}$, and after $m$ levels the complete word amplitudes are $|\psi_x|$. Apply one final diagonal operation with factors $\psi_x/|\psi_x|$ on nonzero amplitudes and 1 on zero amplitudes.

Every conditional real rotation at one level is an $m$-qubit diagonal operator conjugated by two fixed single-qubit basis changes on its target: all real rotations are about the same $Y$ axis and share an eigenbasis. The diagonal depends on the prefix and target eigenbit, ignoring the trailing bits. Thus the entire synthesis uses $m+1$ diagonal stages, interspersed with local one-qubit gates. Batch each diagonal stage by Section 2, applying the one-qubit basis changes separately in each copy. Exactly $D$ copies are prepared with at most $(m+1)284D(m+1)^3=284D(m+1)^4$ CNOTs. Each diagonal stage returns its scratch qubits to zero.

## 4. Remainders and the actual limit

Finite exact synthesis is always possible independently of the batched construction: for every computational basis word, compute the conjunction of all matching bit tests into clean carry wires, apply a one-qubit phase controlled by the final carry, and uncompute. Each bit test uses one Toffoli forward and backward, with NOT gates for negative controls. An arbitrary $q$-qubit diagonal therefore costs at most $16q2^q$ charged CNOTs. For a remainder of $t$ copies, apply the above $m+1$ diagonal state-preparation stages directly on all $tm$ data bits. This gives finite uniform budget $16(m+1)tm2^{tm}$. It covers $m=0$ as well, with a scalar gate on a clean auxiliary wire and zero CNOTs.

Write $r=qD+t$ with $0\le t<D$. Use $q$ full batches and one remainder circuit, with separate data and finite clean ancilla wires. For example, the uniform remainder budget
$$
R(m)=16(m+1)\sum_{t=0}^{D-1} tm2^{tm}
$$
is finite and independent of $r,\psi$, and bounds all possible remainder costs. Hence
$$
C(\psi^{\otimes r})\le \lfloor r/D\rfloor 284 D(m+1)^4+R(m).
$$
Dividing by $r$ yields the bound on the limsup.

The minimum exists because a finite circuit is always available and feasible CNOT costs are nonnegative integers. Put $a_r=C(\psi^{\otimes r})$, with $a_0=0$. Disjoint concatenation gives $a_{r+s}\le a_r+a_s$. For fixed $d\ge1$, division of $r$ by $d$ gives
$$
\frac{a_r}{r}\le \frac{a_d}{d}+\frac{\max_{0\le t<d} a_t}{r}.
$$
Thus $\limsup_r a_r/r\le \inf_{d\ge1}a_d/d$. The reverse inequality for the liminf holds by definition of the infimum. The limit exists and is at most the polynomial stated in the theorem.

## 5. Formal verification and prior work

The exported Lean declaration is `QuantumGate.mass_production_limit`, stating the existence and exact upper bound of the limit of `cnotCost n ψ r/r` for every normalized complex state. The model in `Challenge.lean` specifies actual complex amplitudes, tensor products, finite lists of CNOTs and unitary one-qubit matrices, and finite clean ancilla sets. `cnotCost` is the infimum over feasible CNOT budgets; the solution proves it equals the actual minimum. The final strict local Lean check passes with only the standard axioms. The independent source-only replay and challenge/solution definition comparison are separately recorded in the source package's audit.

The comparator, exact six-CNOT Toffoli compilation, controlled swaps, Batcher network, sentinel rank telescope, finite ancillary support, state synthesis and limit argument are all machine-checked, rather than asserted as opaque oracle operations.

Priority and scope:
- Kretschmer, [arXiv:2212.14399v2](https://arxiv.org/abs/2212.14399v2), Theorem 1, established the near-one-copy cost for $r=2^{o(m/\log m)}$; §5 leaves the unrestricted-copy state problem open. The present result does not improve that moderate-$r$ bound.
- Beals, Brierley, Gray, Harrow, Kutin, Linden, Shepherd and Stather, [*Efficient Distributed Quantum Computing*, Proc. R. Soc. A 469 (2013), 20120686](https://arxiv.org/abs/1207.2307v2), Theorem 5 and §4.3, already use reversible sorting and logged flags for simultaneous finite-width quantum memory requests, including repeated addresses. We claim no novelty for this sorting or routing paradigm. The distinct application is the exact continuous-phase implementation by routing sorted ranks to sentinels and exploiting the multiplicative threshold identity, avoiding finite-bit approximation of phases.
- Huggins, Khattar and Wiebe, [*Productionizing Quantum Mass Production*, arXiv:2506.00132v1](https://arxiv.org/abs/2506.00132v1), Theorem 1, Proposition 3, Appendix B.5, extend recursive mass production to QROM and approximate state preparation. Their large-copy QROM bound is total $\widetilde\Theta(3^n)$ for $2^{n-a}$ queries, not polynomial amortized in the address width. Exact arbitrary continuous-phase preparation in the present model is different.
- Batcher, [*Sorting networks and their applications* (1968)](https://doi.org/10.1145/1468075.1468121), supplied the sorting network.
- The separate approximation and rotation-angle models remain outside this result. A targeted literature search found no matching earlier exact state-preparation theorem, but does not certify absolute priority.

Author-directed research with mathematical and formalization assistance from OpenAI Codex and Dot agents.
