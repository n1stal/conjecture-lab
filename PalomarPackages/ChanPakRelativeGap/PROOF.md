# A sharp gap for relative linear-extension ratios

Jaime Nistal (research directed and sponsored by the author; proof development and Lean checking assisted by OpenAI GPT-6.2-Astra).

## The question and result

Swee Hong Chan and Igor Pak, *Linear extensions and continued fractions*, European Journal of Combinatorics **122** (2024), 104018, https://doi.org/10.1016/j.ejc.2024.104018, arXiv:2401.09723v2, §1.5, define
$$
\rho(P,x)=\frac{e(P)}{e(P-x)},\qquad
\nu(c,d)=\min\{|P|:\exists x\in P,\ \rho(P,x)=d/c\}.
$$
Here $P$ is a finite partially ordered set, $e(P)$ is the number of its linear extensions, and $P-x$ is the induced subposet. Theorem 1.8 proves
$$
\nu(c,d)\le d/c+O(\log d\log\log d)\quad (d\ge 3c\ge 3).
$$
Immediately after (1.6), they ask whether the lower restriction on $d/c$ can be weakened to a fixed gap above one or removed. Maseeh Ghodsi, *An overlap construction for relative linear extension ratios*, arXiv:2607.10084v1 (July 2026), proves the fixed-gap result (Theorem 1.2) but leaves the unrestricted case open. Proposition 1.3 there proves an obstruction to a particular continued-fraction construction, not a lower bound on all possible posets.

We prove the following **sharp universal gap**. For a finite poset $P$ on $n\ge 2$ elements, every relative ratio is either one or
$$
\rho(P,x)\ge 1+\frac{1}{n-1}.
$$
Consequently
$$
\boxed{\nu(c,c+1)=c+1\quad\text{for every integer }c\ge1.}
$$
In particular, removing the condition on $d/c$ from the bound (1.5) is impossible, since ((c+1)/c) remains bounded while the extra term is sublinear in $c$. This is a negative answer only to the unrestricted version; it neither contradicts Ghodsi's fixed-gap theorem nor settles Chan and Pak's separately proposed logarithmic error under the original restriction.

## Proof of the universal gap

Fix $x\in P$, let (Q=P-x) and $m=|Q|=n-1$. Partition the elements of $Q$ into
$$
L=\{z:z<x\},\quad U=\{z:x<z\},\quad Y=\{z:z\parallel x\}.
$$
Every element of $L$ precedes every element of $U$ in every linear extension of $Q$, by transitivity. If $Y$ is empty, inserting $x$ between the $L$-block and $U$-block is forced; hence (e(P)=e(Q)). Assume $Y\ne\varnothing$.

Regard each linear extension of $Q$ as a list $l$. Split the list just after its last member of $L$, or at the beginning if $L$ is empty. Write $l=A B$. No member of $A$ belongs to $U$, because all $L$-elements precede all $U$-elements. No member of $B$ belongs to $L$, by construction. Call the list **good** when $B$ begins with some $y\in Y$; otherwise it is bad. Let $g$ be the number of good lists.

### A counting map

For every list $l$, construct a good list $q$ and an original position $j\in\{0,\ldots,m-1\}$.

* If $l$ is already good, let $q=l$, and $j$ be the position of the first element $y$ of its suffix $B$.
* If $l$ is bad and $A$ contains an element of $Y$, take its last such element $y$. Move $y$ to the end of $A$, recording its old position. Every intervening element of $A$ is in $L$. Moving $y$ right across any such element $z$ is allowed: a relation $y\le z<x$ would contradict incomparability of $y$ with $x$. No relative order of any other pair changes. The resulting list is good, with $y$ directly after the final $L$-element. The suffix $B$ from the original list is otherwise unchanged.
* If $l$ is bad and $A$ has no $Y$-element, $B$ contains a $Y$-element. Move its first such element $y$ to the front of $B$, recording its old position. Every crossed element is in $U$. Moving left is allowed, since $x<z\le y$ would contradict incomparability of $y$ and $x$. Again no other order changes.

In all cases $q$ is a genuine linear extension of $Q$. From $(q,j)$, one recovers the original $l$: identify the first element after the final member of $L$ in $q$, which is precisely $y$. Erase it and reinsert it at position $j$. Thus the map is injective and
$$
e(Q)\le m g.\tag{1}
$$
Equivalently, the formal proof defines the reconstruction function on good extensions paired with $m$ available positions, and proves that its image covers all extensions of $Q$. This avoids using a noncanonical choice function.

### Counting insertions

Each extension $l=A B$ of $Q$ yields a distinct extension of $P$ by inserting $x$ immediately after the last $L$-element, namely $A x B$. Indeed, no predecessor of $x$ is in $B$ and no successor is in $A$. When $l$ is good and $B=y B'$, it also yields the extension $A y x B'$; $y\parallel x$ justifies this second insertion. The two collections are disjoint: removing $x$ recovers $l$, and for the same $l$, the positions of $x$ differ. Therefore
$$
e(P)\ge e(Q)+g.\tag{2}
$$
Since $e(Q)>0$, combine (1) and (2):
$$
m e(P)\ge m e(Q)+m g\ge(m+1)e(Q).
$$
This proves the gap $\rho(P,x)\ge (m+1)/m$. The case $n=1$ has ratio exactly one.

## Sharpness and unrestricted asymptotic obstruction

If $\rho(P,x)=(c+1)/c>1$, then $1/c\ge 1/(n-1)$, so $n\ge c+1$. This lower bound uses only the ratio, not the individual numerator and denominator, so it remains valid even for representations that multiply $e(P)$ and $e(P-x)$ by the same integer.

For the matching upper bound, take $P$ to be the disjoint union of a chain of $c$ elements and a singleton $y$. Choose $x$ to be the first member of the chain. A linear extension has the chain in its fixed order, and the singleton can be placed in any of the $c+1$ positions. Thus $e(P)=c+1$. After deleting $x$, the chain has $c-1$ elements, so $e(P-x)=c$. This constructs a poset of the required minimum size for every positive $c$, including $c=1$.

The unrestricted asymptotic assertion fails formally for every absolute nonnegative constant $C$. Choose an integer $c>(16C+4)^2$ and set $d=c+1$. Since $d>1$, the elementary bounds $\log\log d\le\log d$ and $\log d\le4d^{1/4}$ give
$$
\log d\log\log d\le16\sqrt d.
$$
Then $d/c\le2$ and $\sqrt d>16C+4$, whence
$$
d/c+C\log d\log\log d\le2+16C\sqrt d<d=\nu(c,d).
$$
The Lean proof verifies this explicit estimate as well as the exact sharp minimum.

## Formal verification and prior work

The formal model enumerates all lists that are permutations of the finite ground set and retains exactly those with no inverted comparable pair. This is ordinary linear-extension counting: every such list is a bijection with the ordered positions satisfying the source condition, and conversely. An independent finite induction proves nonemptiness of the extension family. No counting oracle, external unproved lemma, or custom axiom is used.

Selected endpoints are LER.chan_pak_sharp and LER.chan_pak_unrestricted_false. The first proves the lower bound for arbitrary finite posets at arbitrary universe level and gives an actual finite-poset witness for each denominator. The second refutes every uniform constant in (1.5) in the unrestricted domain. The exact source ratio is expressed by cross-multiplication of positive integer extension counts.

Prior-art audit: primary source §1.5 (arXiv:2401.09723v2), follow-up Ghodsi arXiv:2607.10084v1, and targeted searches on December 2, 2026 for relative ratios, the near-one gap and sharp size formula. We found the fixed-gap theorem and method-specific obstruction noted above, but no earlier universal lower gap or exact unrestricted negative answer. This is self-assessed; no external human review or original-author endorsement has been established.
