# Elementary hereditary edge-isoperimetric stability, all cardinalities

Private mathematical proof, 3 Dec 2026. This is a downset-specific reconstruction and simplification of the published edge-isoperimetric stability theorem of Ellis–Keller–Lifshitz, *On the structure of subsets of the discrete cube with small edge boundary*, Discrete Analysis (2018), DOI 10.19086/da.3668, arXiv:1612.06680 (especially Propositions 4.1, 7.1, 8.1). It is **not** claimed as a new general edge-isoperimetric theorem or as a Lean-verified result. Its intended use is to provide a self-contained elementary input to the new all-cardinality union-closed minimum-weight stability argument. This reconstruction needs only exact integer cube shifts and colex arithmetic, and no black-box quantitative structure theorem.

## 1. Statement and elementary ingredients

Let (D\subseteq 2^{[n]}) be a downset, (m=|D|), (w(D)=\sum_{A\in D}|A|). Write (W(m)=\sum_{j=0}^{m-1}\mathrm{popcount}(j)), and (I(m)) for the colex initial segment (binary labels (0,\ldots,m-1)). Its weight is (W(m)). Define the nonnegative integer deficit (E(D)=W(m)-w(D)).

**Theorem.** There is an absolute constant (C\) such that every (D) is at symmetric-difference distance at most (CE(D)) from a coordinate permutation of (I(m)), in the same ambient ground. One explicit, deliberately enormous constant is (C=2^{32770}).

We use the elementary colex edge bound (w(D)\le W(m)); strengthened superadditivity
[
W(a+b)\ge W(a)+W(b)+\min(a,b);
]
binary parity identities (W(2a)=2W(a)+a), (W(2a+1)=W(a)+W(a+1)+a); and dyadic concatenation (W(2^r+s)=W(2^r)+W(s)+s) for (0\le s\le2^r). These are the usual finite edge-isoperimetric identities, and the colex bound and superadditivity already have strict local Lean proofs in the Eccles package.

If (M=2^n), then reflection of the last (h) binary labels gives
[
W(M-h)=W(M)-nh+W(h).
]
More generally, if (c+r\le2^\ell), reflection in the (ell)-bit cube and superadditivity imply
[
W(c+r)-W(c)\le \ell r-W(r).\tag{1}
]
Indeed the reflected interval has length (r) and its digit sum is at least (W(r)).

For coordinate (i), let (L={A\in D:i\notin A}) and (U={A-i:i\in A\in D}), as downsets on the other coordinates. Then (U\subseteq L). Set (a=|L|,b=|U|), (m=a+b); 
[
E(D)=E(L)+E(U)+g(a,b),\quad g(a,b)=W(a+b)-W(a)-W(b)-b\ge0.\tag{2}
]
Here (b=d_i(D)) is the ordinary degree. The reflected complement (D^*=\{[n]\setminus A:A\notin D}) is a downset, has cardinal (M-m) and **exactly the same deficit**. Also
[
d_i(D)=m-M/2+d_i(D^*).\tag{3}
]
These follow immediately from the reflected-complement cardinal/weight and binary identity. The reflected complement of the permuted (I(M-m)) is exactly the same-order permuted (I(m)).

## 2. Exact one- and two-coordinate deficit budget

Write (m=M_0+c), (M_0=2^{\lfloor\log_2 m\rfloor}), (0\le c<M_0), when (m>0). If some degree (b=d_i(D)\le c/2), the concatenation identity yields
[
g(m-b,b)=W(c)-W(c-b)-W(b)\ge b.
]
Thus deleting coordinate (i) **by restricting to its zero-slice** loses (b) rows and
[
E(D)\ge E(D_{i=0})+b.\tag{4}
]

Suppose instead there are distinct coordinates (i,j) of degrees (b_i\le b_j\le m/16), with (b_i>c/2). Let (a,b,d,e) denote the cardinalities of the four slices (00,10,01,11), so (h=b+d+e=m-a) rows lie outside the both-zero slice. Downset inclusion gives (e\le b,d), and (b\le d) because (b_i=b+e\le b_j=d+e). By the edge bound on each slice and superadditivity,
[
\begin{aligned}
w(D\setminus D_{00})&\le W(b)+W(d)+W(e)+h+e\\
&\le W(h)+h-b.
\end{aligned}
]
Consequently
[
E(D)\ge E(D_{00})+G+b,
\qquad G=W(m)-W(m-h)-W(h)-h.
]
We have (h\le b_i+b_j\le m/8\le M_0/4). If (h\le c), dyadic concatenation shows (G=W(c)-W(c-h)-W(h)\ge0). If (h>c), put (r=h-c>0). Writing (k\) for the integer with (M_0=2^k), reflection at (M_0) gives
[
G=(k-1)r+W(c)-W(r)-W(c+r).
]
Here (c+r=h\le 2^{k-2}); the positive integer (h) ensures (k\ge2). Apply (1) to conclude (G\ge r). Hence (G\ge(h-c)_+) in either case. Since (b\ge b_i/2) and (c<2b_i), a two-case comparison at (b_i=h/2) gives
[
E(D)\ge E(D_{00})+(h-c)_++b_i/2\ge E(D_{00})+h/4.\tag{5}
]
This provides the exact quantitative deficit loss needed for induction, including near every dyadic boundary. No fractional lexicographic objects are needed.

## 3. Elementary exact missing-coordinate property

If (0<m\le2^{n-1}) and (E(D)=0), then some coordinate is absent from all rows. Proof by induction on (n\ge1). For (n=1), the only nonempty such downset is ({\emptyset\}). For (n\ge2), choose any coordinate with slices (a,b); if (b=0), done. Otherwise let (Q=2^{n-2}). If (a>Q) then (a=Q+t) with (t>0), (t+b\le Q), and dyadic concatenation in (2) gives
[
g(a,b)=W(t+b)-W(t)-W(b)\ge\min(t,b)>0,
]
contradicting (E=0). Thus (a\le Q). From (2), (E(L)=0), so induction on its (n-1) dimensional ambient finds an unused coordinate in (L); it is also unused in (U\subseteq L). This also proves exact colex uniqueness by restricting along an unused coordinate when (m\le M/2), and applying reflected complement when (m>M/2), but only the missing-coordinate property is needed in the large-density argument.

## 4. Large-density structural lemma

Set the exact dyadic constants
[
\eta=2^{-12},\quad N=32768=8/\eta,\quad \kappa=2^{-(N+1)}=2^{-32769}.
]
**Lemma.** If (1/4+\eta\le m/M\le1/2) and (E(D)\le\kappa M), some coordinate has degree at most (E(D)).

Proof by induction on (n). For (n\le N), integrality gives (E<1) and the result follows from §3. For (n>N), set (c=m-M/4\ge\eta M), so (M/4\) is the lower dyadic power (at the upper boundary (m=M/2), this convention is also valid for concatenation). Call any downset of size (m) *good* if it has a coordinate of degree at most (c/2). By (4)'s proof, with base power (M/4), a good downset of deficit at most (E) has a coordinate of degree at most (E). If a same-size modification changes at most (c/2-E) rows in each direction and never increases (E), goodness transfers from the modified family back to the old: that coordinate's old degree is at most (E+(c/2-E)=c/2). We use this transfer after the induced shifts and after each individual swap, not a large cumulative sequence of swaps.

Choose a coordinate (j) of smallest pivot count (p_j=|L\setminus U|=m-2d_j(D)). The total count over coordinates is (nm-2w(D)\le M+2E). To see the last inequality, (P_n(t)=nt-2W(t)) satisfies (P_n(t)=P_n(M-t)) by reflection and (P_n(t)=t+P_{n-1}(t)\le M) when (t\le M/2) by induction. Therefore (p_j\le(M+2E)/n\le2M/n).

### Equal-cardinality shifts towards (j)

For each other coordinate (i\ne j), replace every row (A=T+i\) of the current downset containing (i\) but not (j), whose partner (T+j\) is missing, by (T+j), simultaneously. These ordinary coordinate shifts preserve the downset, cardinality, and weight: to see downward closure, every predecessor of an added target either belongs by downward closure or is the corresponding simultaneously moved target of a smaller source, and a removed source cannot have a retained immediate superset (if it contains (j), the target is a subset of that superset; otherwise the superset would itself be eligible and its absent-target condition follows by downward closure). In the (j)-split each move removes a row from (L\) and adds its stripped target to (U\), with both previously in (L\setminus U). Thus each move reduces (p_j) by two; all earlier achieved shift-stability is preserved because (L\) only shrinks and (U\) only expands. After all other coordinates are processed, we have a (j)-stable downset. At most (p_j/2\le M/n\le\eta M/8) rows changed in each direction, and this is at most (c/2-E).

### Strict weight-improving pivot exchanges

At (j)-stability, each (T\in L\setminus U) is maximal in (L) (a proper immediate superset in (L) would shift towards (j)), and every immediate predecessor of (T) lies in (U) (else (T) would shift by replacing its deleted coordinate with (j)). If there are at least two pivots, choose distinct (T,T'\in L\setminus U) with (|T|\le |T'|), delete (T) from (L), and add (T'\) to (U). This preserves downset inclusion and all shift-stability, has equal size, and increases the full family's weight by (1+|T'|-|T|\ge1). It reduces pivot count by two and changes one row in each direction. Because (n>N) and (E\le\kappa M), (1\le c/2-E); therefore goodness also transfers backwards through each such exchange. Continue until pivot count is (0) or (1).

The final two (j)-slices, nested and differing in at most one row, have sizes (\lfloor m/2\rfloor,\lceil m/2\rceil). The binary parity formula gives (g=0). By (2), one slice has deficit (E_s\le E/2\le\kappa 2^{n-1}). Both densities in their (n-1)-cube lie in ([1/4+\eta,1/2]): the lower threshold times (2^{n-1}) is an integer as (n>N), and similarly for the upper threshold. Induction gives a coordinate, other than (j), of degree at most (E_s) in that slice. Its degree in the final full downset is at most (2E_s+1\le E+1\le c/2). Thus the final family is good; the transfer argument through the exchanges and the shifts proves goodness of the original. Bootstrap to degree at most (E).

## 5. Small-density structural lemma

**Multi-element shift.** If (D\) is a downset of size (m\le M/2), and (i\) is any fixed coordinate, there is a downset (widetilde D\) entirely avoiding (i\), with the same cardinality, at least the original weight, and no smaller degree in any other coordinate.

To construct it, process all nonempty (S\subseteq[n]\setminus\{i\}) in increasing cardinality order. For each (S\), simultaneously replace every eligible source (A\in D\) containing (i\), disjoint from (S), with target (A'=(A-i)\cup S\), if and only if that target was absent. Sources and targets are disjoint and the map is injective. Every move changes weight by (|S|-1\ge0) and does not decrease any degree other than (i)'s. Previously achieved stability (every eligible source has its target present) persists, since only (i\)-containing rows are removed and only (i\)-absent rows are added.

For downset preservation, given an added target, a predecessor obtained by deleting (s\in S) is already present by smaller-subset stability for (S-s) (use downset closure if empty); a predecessor deleting a source coordinate corresponds to a smaller eligible source and is present or is added simultaneously. These predecessors avoid (i) and cannot be removed. A removed source (A\) cannot have a retained immediate superset (A+x): if (x\in S), the smaller shift (S-x) on that superset (or downset closure if (S-x=\emptyset)) forces the missing target of (A) to have already existed; if (x\notin S), its superset is itself eligible and its target must be absent by downward closure. This proves downset preservation. At the end, if any row contains (i), singleton ({i}) is present. All its shift-targets (S) and the empty row are present, filling the entire absent-(i) cube, contradiction to (m\le M/2) since ({i}) is an extra row. This proves the claim.

Now assume (0<m/M<1/4+\eta) and (E(D)\le\kappa m). Repeatedly choose a minimum-degree coordinate, perform the multi-element shifts, and remove this now-unused coordinate from the ambient ground. The cardinal (m) stays fixed, the weight is nondecreasing, and all remaining degrees are nondecreasing. At least one removal occurs; stop at first ambient size (M'\) for which the new density is at least (1/4+\eta). This density is below (1/2+2\eta). The process is finite (each removal doubles the positive density); the terminal ground is nonempty since (m/M'<1/2+2\eta<1). Its deficit (E'\le E\le\kappa m\le\kappa M').

If the terminal density is at most (1/2), §4 supplies a coordinate of degree at most (E'). Otherwise apply §4 to its reflected complement: its density lies in ((1/2-2\eta,1/2)), contained in the large interval, and its deficit is (E') and satisfies the absolute threshold. By (3) the terminal family has a coordinate of degree at most (2\eta M'+E'\). Both cases give a bound (\le(8\eta+\kappa)m<m/16), since (m\ge M'/4).

The terminal coordinate was distinct from every removed coordinate and its degree never decreased. The very first removed coordinate had minimum degree in the original family. Thus the original (D) has two distinct coordinates of degree (\le m/16). This is the required small-density localization; combine it with the exact alternatives (4) and (5).

## 6. Full theorem induction

Set (C=2/\kappa=2^{32770}\ge8). Induct on (n), first proving the statement at this (n) for (m\le M/2), then using reflected complement for (m>M/2). Empty/full cubes are trivial, and the (n=0) case is immediate. If (E\ge\kappa m), any coordinate-permuted (I(m)) has symmetric difference at most (2m\le CE\). Otherwise we have (E<\kappa m\) and (m>0).

If the density is in the large interval, §4 gives degree (b\le E), and in fact its good-coordinate conclusion gives (b\le (m-M/4)/2); hence its one-coordinate restriction satisfies (4) with the lower dyadic base (M/4), also at (m=M/2). If the density is in the small interval, §5 gives two low degrees; use (4) if the smaller degree is at most (c/2), otherwise (5). In every case restrict to the zero-slice of one or two coordinates and obtain a downset (D_0\) of size (m-h) with
[
E(D_0)+h/4\le E(D).
]
The case (h=0) still reduces the ambient dimension. By induction on the smaller ground, there is a permuted colex (G_0\) of size (m-h) with (|D_0\triangle G_0|\le C E(D_0)). Embed that coordinate order in the full ground, placing the deleted coordinates last (most significant). The corresponding initial segment (G\) of size (m\) contains (G_0). Therefore
[
|D\triangle G|\le |D\triangle D_0|+|D_0\triangle G_0|+|G_0\triangle G|
\le 2h+CE(D_0)\le CE(D).
]
For (m>M/2), apply the already proved small-cardinality assertion in the same dimension to (D^*); reflection-complement maps its colex comparator into the corresponding colex of size (m), preserving symmetric difference and deficit. This proves the theorem.

## 7. Scope and next proof obligations

This proof is fully elementary but not currently kernel checked. It gives precisely the hereditary (origin downset) form needed in the union-closed minimum-weight stability argument, without any external structural hypothesis. Credit EKL's published method for the qualitative localization: the large-density equal-coordinate stabilization and small-density multi-element shifts are adaptations of their proof. The exact two-coordinate deficit budget (5) is a direct integer simplification for downsets. The generous explicit constant is chosen solely for straightforward formalization; no optimality claim.

Suggested Lean partition (source-only until compiler lane approved): colex identities and reflected complement; generic multi-element shift (one-shot map and stability invariant); one-coordinate pivot count and stabilization; large-density induction using natural/cardinality inequalities and a fixed rational cutoff; small-density iteration; exact two-coordinate scalar bootstrap; final colex join. The existing strict Eccles edge-weight and colex arithmetic modules can be reused. Independent audit requested from IDP Max.

