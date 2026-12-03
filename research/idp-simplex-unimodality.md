# IDP lattice simplex unimodality — living research log

**Status:** Open. No proof or counterexample to the full statement has been obtained.

**Last updated:** 3 December 2026 (UTC). This is an ongoing AI-assisted mathematical investigation, not a publication or a formal verification report. The arguments below are mathematical partial results and proof sketches; they have not been formalized in Lean or independently peer-reviewed. Computational screens are distinguished from proofs. No priority claim is made for a partial result absent a comprehensive literature check.

## Target and background

Let $P\subset\mathbb R^d$ be a lattice simplex. Its Ehrhart numerator is defined by
$$
\sum_{k\ge0}|kP\cap\mathbb Z^d|t^k=\frac{h^*_P(t)}{(1-t)^{d+1}}.
$$
It has the integer decomposition property (IDP) if every lattice point of $kP$ is a sum of $k$ lattice points of $P$. The question is whether
$$
h^*_0(P)\le\cdots\le h^*_j(P)\ge\cdots\ge h^*_d(P)
$$
for some $j$, for every IDP lattice simplex.

The simplex-specific question is posed in [Liu and Zhang, *Unimodality for IDP Lattice Simplices of Prime Normalized Volume*, arXiv:2609.19637v2](https://arxiv.org/html/2609.19637v2), introduction following Problem 1.1. Their Theorem 1.2 proves the prime normalized volume case. The distinction from general IDP polytopes matters: [Ferroni, *Unimodality shenanigans in Ehrhart theory*, arXiv:2609.10513v2](https://arxiv.org/abs/2609.10513v2) gives counterexamples for polytopes, not a resolution for simplices. For prior general results on the decreasing half and reflexive cases, see [Adiprasito–Papadakis–Petrotou, arXiv:2509.14152](https://arxiv.org/html/2509.14152v1).

## Exact working model

The simplex group's half-open fundamental parallelepiped is a finite abelian subgroup $\Lambda\subset[0,1)^n$ under addition modulo one, with integer height $H(x)=\sum_i x_i$. Its order is the normalized volume, and its height enumerator is the Ehrhart numerator. IDP is equivalent to every nonzero element decomposing into height-one group elements with **coordinatewise ordinary addition**, without reducing modulo one. This is the reduction in Liu–Zhang, Lemmas 3.1–3.2.

In integer coordinates at common modulus $p$, we work with a subgroup $C\subset(\mathbb Z/p)^n$, representatives in $\{0,\ldots,p-1\}^n$, and integer heights $H(x)=\sum_i x_i/p$. This model represents actual lattice simplices: use the standard-basis simplex in the affine lattice of coordinate sum one inside
$$
L=\{y\in p^{-1}\mathbb Z^n:py\pmod p\in C\}.
$$
The finite IDP test is exact: every height at least two must have a height-one vector coordinatewise below it. Subtract and induct. Merely generating $C$ as a group is insufficient.

An equivalent zero-sum formulation uses $G=(\mathbb Z/p)^n/C$, with coordinate types given by images of standard basis vectors. Every minimal zero-sum sequence in those types must have length $p$. This is the established half-factorial-set perspective; for related classifications, see [Schmid, *Half-Factorial Sets in Elementary p-Groups*](https://www.math.univ-paris13.fr/~schmid/personal/schmid_12.pdf).

## Rigorous mathematical progress (partial)

### 1. An exact family and its failure of log-concavity

Partition coordinates into $p$ nonempty blocks of sizes $s_i$, and require that the sum of digits in each block has the same residue $r\pmod p$. This code is IDP: remove $r$ packets, each with one token from each of the $p$ blocks; then remove groups of $p$ tokens from each individual block. All packets have height one and the decomposition has no carry.

Writing $U_p(z)=1+z+\cdots+z^{p-1}$ and
$$
A_{s,r}(t)=\sum_{j\ge0}[z^{pj+r}]U_p(z)^s\,t^j,
$$
the exact height enumerator is
$$
H(t)=\sum_{r=0}^{p-1}t^r\prod_{i=1}^p A_{s_i,r}(t).
$$

This family already shows why proving log-concavity is too strong. For three blocks of size two and $p-3$ singleton blocks,
$$
H(t)=\sum_{r=0}^{p-1}t^r((r+1)+(p-1-r)t)^3.
$$
The coefficients at degrees $p-1,p,p+1$ are respectively $p^3+3p^2+6p+6,\ 3p+5,\ 1$. Therefore
$$
h_{p-1}h_{p+1}-h_p^2=p^3-6p^2-24p-19>0\quad(p\ge9).
$$
For $p=9$, the actual simplex has dimension 11 and normalized volume 6561, with $h_8=1032,h_9=32,h_{10}=1$. This violates log-concavity but **not unimodality**. We make no claim that it is the first such example.

### 2. Unimodality in several unbounded subfamilies

Put $D=\sum_i(s_i-1)$, and let $q$ count singleton blocks.

- **Sparse expansion ($D\le p$).** The family above is unimodal. For $D<p$, it has a flat plateau from degree $D$ through $p-1$. This follows from
  $$
  A_{s,r}-A_{s,r-1}=(1-t)A_{s-1,r}
  $$
  for $1\le r<p$. Telescoping products on an interval of residues splits the polynomial into a cumulative difference of two endpoint polynomials (equal mass and degree at most $D$) and smaller versions of the same problem. If interval length is at least $D+1$, all terms have the same monotonic directions and common plateau; equality of length and degree permits a single ambiguous transition.

- **Every block expanded ($q=0$).** Each residue section has nonnegative coefficients and only real, nonpositive roots, by the established Veronese interlacing theorem (see [Zhang, arXiv:1806.08165](https://arxiv.org/abs/1806.08165)). After normalization it is a sum of Bernoulli variables, possibly with a deterministic shift. The conditional mean of the quotient for block $s\ge2$ is $(s(p-1)/2-r)/p$: each digit remains uniform after conditioning on the total residue. The residue shift $t^r$ cancels the sum of the mean shifts over $p$ blocks. All components have the same mean; [Darroch's mode bound](https://doi.org/10.1214/aoms/1177703287) places all modes in the two common adjacent integer indices. Their sum is unimodal.

- **Exactly one expanded block**, with arbitrary size $s$. Here $H$ is the $p$-spaced coefficient sample of the symmetric polynomial $F=U_p(z)^sU_p(z^{p-1})$. The identity
  $$
  U_p(z)U_p(z^{p-1})=U_{p-1}(z^p)U_p(z)+z^{p-1}U_p(z^{p-1})
  $$
  iterates into a sum of symmetric unimodal components with centers no more than half an index below the fine polynomial's center, plus a remainder beginning on or above that center whenever $s\ge p-1$. Thus $F$ is nondecreasing up to its center and, by symmetry, nonincreasing thereafter. The sparse theorem covers the smaller sizes.

- **Dense fixed-defect limit.** Fix $q\ge1$ and finitely many higher block sizes $s_i\ge3$; all remaining blocks have size two. Let $p\to\infty$. Unimodality holds for all sufficiently large $p$, including $D>p$. The argument localizes uncertain coefficient differences by Darroch's bound. Near the two residue endpoints, the conditional binomial laws converge to oppositely oriented centered Poisson walks, convolved with a fixed product of Eulerian polynomials. The resulting limiting difference sequence has one sign change: for the downward skip-free walk with increment $\operatorname{Pois}(1)-1$, its potential kernel satisfies $a(-m)=m$, and $j+a(j)$ strictly increases for $j\ge0$. The limit is the difference of a plateau-shaped potential $-a(j)-a(-q-j)-\mathbf 1_{j=-q}$, convolved with the Eulerian product. Strict log-concavity of that product removes any ambiguous plateau when $D>p$. A summable $O(\min(r+1,p-1-r)^{-3/2})$ bound on adjacent binomial probability differences justifies the endpoint limit.

- **Very large extra dimension.** A uniform Fourier estimate gives strict local concavity of any Poisson-binomial probability mass function when its variance $V\ge40000$ and the index lies within $\sqrt V/20$ of its mean. Conditional means of the block family span an interval shorter than $q$, and conditional variances are at least $(D-p)/16$. Thus this closes the regime
  $$
  D\ge p+16\max\{40000,400(q+2)^2\}.
  $$
  These constants are deliberately conservative.

### 3. Structural reduction for repeated coordinate characters

There is a stronger reason the repeated-block family matters. If an IDP age code modulo $p$ has $m>p/2$ copies of the same surjective order-$p$ coordinate character, the code splits into an equal-residue $p$-block code (with $m$ singleton blocks) and an independent residual IDP code.

Sketch: every height-one atom has repeated residue either zero or one. Write $\delta=p-m$. A codeword of repeated residue $r$ must have remaining digit sum at least $\delta r$. Applying this to the inverse of a residue-one atom forces that atom to have exactly $\delta$ remaining entries equal to one. Adding a residue-zero atom to such an inverse shows that the two supports can meet in at most one coordinate. Decompose the difference of two residue-one atoms: each summand must be a pair transfer, with entries $1,p-1$. Thus their supports select one representative from each of the same fixed transfer-equivalence classes. Compress each class by summing its digits modulo $p$; IDP descends via concentrated lifts. There is now a unique residue-one atom, and its $p-1$ copies force the compressed residue-zero kernel to vanish on those selected classes. This gives the stated product decomposition.

This rules out many overlapping heavy-repetition constructions without numerical assumptions. It does not settle the remaining equal-residue regime or arbitrary codes.

### 4. Further exact construction barriers

- Vertex substitution: replacing each vertex of an IDP simplex with a scaled positive-dimensional IDP simplex $pR_i$ containing the origin in an independent lattice subspace preserves IDP if the original age denominators divide $p$. Decompose the original simplex point without carry and distribute the $R_i$-lattice points among the original vertex slacks. When every conditional Veronese section of $h^*_{R_i}(z)U_p(z)^{\dim R_i+1}$ is real-rooted and every vertex is replaced, the conditional means again agree, implying unimodality by Darroch. This includes ordinary simultaneous digit-block expansion at every vertex.
- In the radial simplex $\operatorname{conv}(A_0(-1,\ldots,-1),A_1e_1,\ldots,A_de_d)$, if the positive integral lengths $A_i$ split into at most two divisibility chains, IDP follows by packing each chain's unit-fraction items into full bins and at most one residual bin, then combining the two residuals. Writing $L=\operatorname{lcm} A_i$, $l_i=L/A_i$, $W=\sum l_i$, its numerator coefficients are $[z^{kL}]U_W(z)\prod_i U_{A_i}(z^{l_i})$. Grouping the two chains into symmetric interval layers and comparing differences one common period apart proves unimodality, even when the fine-grid coefficients ripple. The proof uses only the two-chain hypothesis, not a finite dimension bound.

## Failed approaches and finite evidence

- Cyclic and small-rank age-code searches, exact no-carry tests, and IDP-preserving block expansion, dilation, and character-aligned stretch searches have found non-log-concave examples but no qualifying unimodality counterexample. A candidate with a nonunimodal histogram is rejected if it has even one height-at-least-two vector lacking a dominated atom.
- The exact dilation test is stricter than simply checking that the original simplex is generated in small degrees. For dilation by two, even original height at least four with no integer shift requires a dominated degree-two atom; odd original height at least three with a single integer shift requires compatible degree-one or degree-two atoms. The closest tested cyclic dilation candidates still had unavoidable even-height obstructions.
- A symmetric-chain-layer proof that each individual conditional layer is unimodal is false. For example, at $p=24$, symmetric chain intervals $[14,78],[43,164],[0,92]$ and 21 copies of $[0,23]$, restricted to common residues, give consecutive local counts $47,46,47$. This is a fiber, not a complete age code, and hence not a disproof of the target.
- No finite negative scan proves the conjecture. No proof is claimed on the basis of failed searches.

## Next direction

The central unresolved subfamily is the equal-residue construction with singleton blocks, more than one expanded block, and intermediate $D>p$, outside the asymptotic and variance regimes just described. Exact phase inequalities rather than larger undirected scans are the priority. More fundamentally, a complete result must address arbitrary IDP age codes, not only repeated-block families. This log will be updated if a stronger rigorous theorem or a genuine counterexample is obtained.
