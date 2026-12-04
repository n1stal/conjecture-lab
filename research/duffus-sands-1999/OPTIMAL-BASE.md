# Sharp universal exponential base, and the asymptotic question
## Exact source
D. Duffus and B. Sands, *An inequality for the sizes of prime filters of finite distributive lattices*, Discrete Mathematics **201** (1999), 89–99. DOI: https://doi.org/10.1016/S0012-365X(98)00313-6. Author reprint: https://www.math.emory.edu/~dwight/papers/10-DS-Inequality.pdf. On p.98, inequality (7), they ask for the best universal base c>1 (known 1.6159...≤c₀≤4), and then ask whether every fixed c>1 works for all sufficiently large lattices. Theorem 4 treats short linear sums; its sharp lower example for (7) is the lattice 2³ followed by one extra greatest element. Their separate problem (3) for general lattices is not claimed here.

## Both exact answers
Write r₀ for the unique real q>1 satisfying 3q⁸−4q⁷+1=0. The universal optimal base is c₀=r₀² (the authors' lower-bound value 1.615917973...). Every fixed c>1 also works above a sufficiently large cardinality threshold depending only on c. This is a proof of both p.98 problems, not a numerical improvement, and not a proof of Frankl on arbitrary lattices.

By Birkhoff, a finite distributive lattice L is the lattice of order ideals of P=J(L). Let m be its cardinality, u(x) the number of ideals containing x, M the minimal elements of P, Q=P\\M, r=|M|, d=|Q|, n=r+d. For q=√c set
S_P(q)=Σ_{x∈P}q^{2u(x)−m}.
The source's inequality is exactly S_P(q)≥n.

For minimal a, put δ_a=2u(a)−m. As proved in PROOF.md by the exact add/delete-a bijection, δ_a counts the ideals containing a strict successor of a; hence δ_a≥0.

## Actual residual-ideal decomposition
Every order ideal I of P projects to an order ideal K=I∩Q in the induced order on Q. Conversely K has precisely 2^{r−t(K)} lifts, where R(K)={a∈M:a≤b for some b∈K}, t(K)=|R(K)|. Its required minima R(K) must be included, and all other minima can be chosen independently. Thus
Σ_{a∈M}δ_a = Σ_{K ideal of Q} t(K) 2^{r−t(K)}.
For each nonempty K, 1≤t(K)≤r. Since 2^s≥s+1, t·2^{r−t}≥r. The d distinct principal ideals of Q are nonempty, and if Q is not a chain the union of two incomparable principal ideals is a further nonprincipal one. Therefore
Σδ_a≥rd, and if Q is not a chain then Σδ_a≥r(d+1). (A)

The asymptotic conclusion now has an alternative short proof: if r(q−1)≥1, Bernoulli gives Σ_min q^{δ_a}≥r+(q−1)rd≥n. If r is bounded, m≤2^{r+d} forces d large as m→∞; by the arithmetic-geometric mean Σ_min q^{δ_a}≥r q^d≥r+d eventually. This also reinforces the independent constructive proof in PROOF.md.

## Exact scalar threshold
For q>1,
3q+q^{-7}−4 = (q−1)(3−Σ_{j=1}^7 q^{-j}).
The inverse-power sum decreases strictly from 7 at q=1 to 0 at infinity. Thus the equality has a unique root q=r₀>1; its polynomial form is the displayed equation. At q=127/100, Σ_{j=1}^7(100/127)^j>3 by rational arithmetic, so r₀>127/100>5/4. The nine-element lattice of all ideals of three incomparable minima and one common greatest element has u(a)=5 at each minimum and u(top)=1, hence S(q)=3q+q^{-7}; it fails for every 1<q<r₀. This is the original authors' witness, explicitly credited.

A useful transport observation: for any integer z, (q^z−1)/(q−1) is monotone nondecreasing in q>1. For z≥0 it is Σ_{j=0}^{z−1}q^j; for z<0 it is −Σ_{j=z}^{−1}q^j. Consequently if a full integer-power sum S(p)=Σ_i p^{z_i} is at least its number of summands at p>1, then S(q) remains at least this number for every q≥p. This is elementary geometric algebra, or equivalently convexity in ln q. Only FULL S is transported, not an arbitrary truncated lower bound.

## Universal upper proof for q≥r₀
We induct on n. Empty P trivial. If d=0 then P antichain and all u=m/2, equality. If r=1, the unique minimum is below every element; deleting it gives Q with m_Q=m−1 and u_Q(b)=u_P(b) for b∈Q. The minimum has u=m−1. By induction:
S_P(q)=q^{m−2}+S_Q(q)/q ≥ q^d+d/q ≥ d+1,
since m≥n+1=d+2 and Bernoulli q^d≥1+d(q−1), while q−1≥1−1/q.

If r≥4, Bernoulli and (A) give
Σ_min q^{δ_a}≥r+(q−1)rd≥r+d (as q≥5/4).
For r=2 or 3, AM–GM and (A) give Σ_min q^{δ_a}≥r q^d. At q≥127/100, this pays r+d for r=2,d≥6 and r=3,d≥3 (check d=6 and d=3 respectively; induction follows since (q−1)(r+d)≥1). If Q is not a chain, d≥2 and the strengthened (A) gives r q^{d+1}; for r=2,d≥2 this pays d+2 starting at d=2, and for r=3,d=2 it pays 5. Only the following chain patterns remain.

### Two minima, residual chain of length 1≤d≤5
Its nonminimal elements ordered b₁<...<b_d have nested required-minimal sets. Let l of them (necessarily an initial segment) require only one minimum; the rest require both. If l>0, those requiring one have the same sole predecessor a. The number of ideal lifts for each nonminimal principal element is 2 on this segment and 1 thereafter. Thus m=4+d+l, the minimal δ values are d+l and d−l, and u(b₁)=d+l. (For l=0 both δ=d.) These formulas follow directly from the actual residual-ideal decomposition.

At p=5/4 and l≥1, the two-minimum contribution is at least p^{d+1}+p^{d−1}, since p^l+p^{-l} increases with l≥0, and the first nonminimal term is p^{d+l−4}≥p^{d−3}. Hence
S_P(p)≥p^{d+1}+p^{d−1}+p^{d−3}≥d+2.
For l=0, m=4+d, u(b₁)=d, and (if d≥2) u(b₂)=d−1; thus
S_P(p)≥2p^d+p^{d−4}+1_{d≥2}p^{d−6}≥d+2.
The last two inequalities are ten exact rational elementary comparisons, five d values each; they do not enumerate or optimize over posets. The five substitutions are immediate rational arithmetic at p=5/4 (see the exact Lean scalar gates). The source's sharp threshold r₀>p then follows using the full-S transport.

### Three minima, residual chain of length d=1 or 2
A nonminimal element with fewer than all 3 minimal predecessors contributes exactly 4, rather than 3, to the sum (A), since t2^{3−t}=4 for t=1,2. Thus if any such element exists then Σδ≥3d+1. Integer discrete convexity yields Σ_min q^δ≥2q^d+q^{d+1}, by the tangent q^j≥q^d+(j−d)(q−1)q^d for integers j≥0. At q≥5/4 this is ≥d+3 for d=1,2. Otherwise each residual chain element requires all 3 minima, so m=8+d, the minima δ=d each.
* d=1: exact S(q)=3q+q^{-7}≥4 by the defining threshold.
* d=2: the first two nonminimal upper counts are 2 and 1, giving S(p)=3p²+p^{-6}+p^{-8}>5 at p=5/4. Transport full S to q≥r₀.

This completes the induction, proving universal sufficiency at the original lower bound and hence sharpness, resolving both final printed questions. No simulations or unverified numerical inequalities enter the argument.

## Verification and priority
Independent mathematical audit by IDP Max passed the exact cases and actual source (p.98); all scalar comparisons are rational or the defining polynomial condition. Targeted title, DOI, and exact inequality/problem searches did not locate a subsequent resolution. This is bounded prior-art checking, not an exhaustive claim of priority. The first arbitrary-lattice problem (3), and Frankl's full 1/2 conjecture, remain open here. The Lean source draft is being prepared; do not claim kernel verification until actual strict logs and fresh replay are sealed.
