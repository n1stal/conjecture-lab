# The Erdős–Gyárfás balanced-colouring conjecture for sufficiently many colours: a candidate proof

**Prior work correction (3 December 2026).** Robert Sneiderman and OpenAI GPT-6.2 Astra’s [27 November 2026 cutoff manuscript](https://github.com/Robby955/erdos-617-fixed-cases/blob/cutoff-2026-11-27/cutoff/README.md) already establishes a stronger explicit cutoff, $r\ge 2^{143}$, with an [end-to-end Lean statement](https://github.com/Robby955/erdos-617-fixed-cases/blob/cutoff-2026-11-27/cutoff/proof/ThirdPruningCutoff.lean) and reports replay in three kernels. It reports fixed cases through $r=12$, including Winter/Kara and Terpstra’s contributions. Thus the eventual-$r$ theorem is **not new**; this notebook preserves an alternative candidate argument, not a new solved claim. The remaining finite interval is $13\le r<2^{143}$ according to that source. We have not independently replayed their complete proof.

**Jaime Nistal, with proof development and checking assisted by OpenAI Codex. Working draft, 3 December 2026.** This is a mathematical manuscript for scrutiny, not a Lean certificate or a peer-reviewed result. A separate AI-assisted mathematical audit of the argument and this consolidated version found no fatal gap; this is not human review. No historical priority claim is made. It gives no explicit threshold. It does **not** claim a solution of Erdős problem 617 for every integer $r\ge3$.

**Proposed theorem.** There is an integer $r_0$ such that for every $r\ge r_0$, every colouring of the edges of $K_{r^2+1}$ with $r$ colours has an $(r+1)$-vertex set missing at least one colour.

Erdős and Gyárfás asked for this assertion for **every** $r\ge3$ [1, Conjecture 1]; they proved $r=3,4$. Xia and Szeider [2] proved $r=5$ using a sparsest-colour reduction and certified enumeration. No computation over values of $r$ is used below. The starting point is also a sparsest colour, but the argument requires the edge constraints imposed by *all the other colours on every subset*, not only on sets of size $r+1$. One genuinely nonclassical external input is the localized independence inequality of Abiad, Kumar and Pragada [3, Theorem 3.1]. The argument for unique-neighbour cliques is elementary; related exact matching obstructions in balanced colourings already occur in [4]. The hereditary edge cap, full-clique attachment restriction, and bounded-independence exclusion were established in an earlier independent research investigation [5]; in particular it gives $r<\\min(256a^6,4096a^5)$ for minimal defects. Section 7 supplies an alternative bounded-$a$ argument. The distinctive step of this alternative argument is its bridge for **unbounded** $a$, not the bounded-independence case. No new eventual theorem or historical priority is claimed.

### Outline

Work along a putative sequence of counterexamples. In a sparsest colour, choose a minimal set $W$ with $|W|>r\alpha(W)$. If $a=\alpha(W)$, then $|W|=ar+1$ but $W$ has no $r$-clique. We aim to pack $a$ cliques into $W$ with **total deficit $o(r)$**, meaning that the sizes add up to $ar-o(r)$. A packing this close to equality leads to a contradiction by a two-target counting argument (§6). Most of $W$ lies in coarse cliques of size above $0.9r$. A slowly growing prefix contains the cliques where exceptional edges or deficits concentrate. The remaining cliques have individually small exceptional mass. A nearly optimal auxiliary colouring of the remainder produces independent sets that extend through those small-mass cliques, and supplies the missing pieces of the improved packing. Sections 3–5 establish this when $a$ grows; §7 handles bounded $a$ separately.

## 1. Exact inequalities in a hypothetical counterexample

An edge colouring is *balanced* here if every colour graph has independence number at most $r$. Suppose such colourings exist for an unbounded sequence of $r$. Pass to an increasing sequence. Notation $o(\cdot),O(\cdot)$ refers to this sequence; all estimates over families of vertices, parts or labels at a given $r$ are uniform unless specified otherwise. We may pass to subsequences. Write $G$ for a globally sparsest colour graph, $V$ for its vertex set, and $e(T)$ for the number of $G$-edges on $T$. Then $2e(V)\le r(r^2+1)$.

**Hereditary edge cap.** If $t=lr+s$ with $0\le s<r$ and $|T|=t$, each other hue consumes at least $r\binom l2+ls$ pairs in $T$: apply Turán's theorem to its complement, whose clique number is at most $r$. Consequently
$$
 2e(T)\le lr^2+l(l-2)r+2ls+s(s-1). \tag{1}
$$
In particular, a set of $r+u$ vertices, $0\le u\le r$, has at least $(r-1)u$ **nonedges** of $G$. A clique of size $r+1$ in any hue is impossible. For any $r$-clique in one hue, each exterior vertex has at most one neighbour of that hue in the clique: the other $r-1$ hues must all occur among its $r$ edges to the clique.

Choose an inclusion-minimal $W$ with $|W|>r\alpha(G[W])$; such a set exists since $|V|=r^2+1$. Write $a=\alpha(G[W])$. Removing one vertex proves $|W|=ar+1$. For any nonempty independent $I\subset W$, its nonneighbour set $W\setminus N_W[I]$ has independence at most $a-|I|$, so minimality gives
$$ |N_W[I]|\ge r|I|+1. \tag{2}$$
Thus the minimum $W$-degree is at least $r$. If $a=r$, then $W=V$ and $G$ is $r$-regular. Brooks' theorem implies $G$ is $r$-colourable (no $K_{r+1}$; $r\ge3$), impossible on $r^2+1$ vertices of independence at most $r$. Hence $a<r$. There is no $r$-clique $C$ in $W$: minimality supplies an independent $a$-set in $W\setminus C$, and each of its vertices has at most one neighbour in $C$. As $a<r$, the set extends into $C$.

Put $w_v=d_W(v)-r+1\ge1$. We need the global bound
$$\sum_{v\in W}w_v\le r^2+1. \tag{3}$$
Let $R=V\setminus W$, $b=r-a$, so $|R|=br$. For $v\in R$ put $c_v=|N(v)\cap W|$, $x_v=d_R(v)+1$. Every independent $I\subset R$ has $\sum_{v\in I}(1-c_v/r)_+\le b$: discard members with $c_v\ge r$; if more than $b$ remain, their common nonneighbour set in $W$ has independence at most $r-|I|<a$. Minimality then shows their union of neighbours in $W$ has size at least $r(|I|-b)+1$. In a random ordering of $R$, its vertices earlier than every neighbour form an independent set. Taking expectations gives $\sum_{R}(1-c_v/r)_+/x_v\le b$. For $x>0,c\ge0$ one has
$$
 (1-c/r)_+/x\ \ge\ 2/r-(x+2c)/r^2.
$$
For $c\le r$, the difference times $r^2x$ is $(r-x)^2+c(2x-r)\ge0$ (if $x<r/2$, minimize at $c=r$); for $c>r$ the right side is negative. Summation gives $2e(R)+2e(W,R)\ge br(r-1)$. Subtract this from the global edge budget to get (3).

Let $c(v)$ denote the largest order of a $G[W]$-clique through $v$. The localized Caro–Wei inequality [3] gives
$$
 a\ge\sum_{v\in W}\frac{2}{d_W(v)+c(v)+1}\ge
 \frac{2|W|^2}{2r|W|+\sum_{v\in W}(w_v-(r-c(v)))}.
$$
Thus $\sum_{v\in W}(r-c(v))\le \sum_{v\in W} w_v-2|W|/a=O(r^2)$.

## 2. Coarse disjoint cliques

Let $H=W\setminus\{v:w_v>0.01r\}$. By (3), $O(r)$ vertices are deleted and their total degree in $W$ is $O(r^2)$. Two nonadjacent vertices $u,v$ of $H$ have at most $w_u+w_v-1\le0.02r$ common neighbours by (2). Distinct maximal cliques of $G[H]$ of order $>0.9r$ cannot intersect: maximality supplies nonadjacent vertices exclusive to the two cliques, so the intersection has size at most $0.02r$, whereas the union of intersecting cliques lies in the closed neighbourhood of a single vertex of $H$, of size at most $1.01r$. All but $O(r)$ vertices of $W$ belong to such a clique. Indeed, for all but $O(r)$ members of $H$, $c(v)>0.96r$ and at most $0.05r$ neighbours were deleted, by the two degree and clique deficit estimates. Its surviving clique has size $>0.9r$.

Call these disjoint cliques $C_1,\ldots,C_m$, their sizes $r-d_i$. Each $d_i\ge1$, and each vertex has at most $0.11r$ neighbours outside its own clique in $W$. They have an independent transversal (one vertex per part, no edges between selected vertices), so $m\le a$. We shall repeatedly use the following sufficient criterion: if all lists can be truncated to $s$ choices in distinct parts and cross degree is at most $\Delta$, sample independently from the lists. Each conflicting-edge event has probability $s^{-2}$ and shares choice variables with at most $2s\Delta$ such events. The symmetric Lovász local lemma applies if $e(2s\Delta+1)<s^2$. In particular, for $\Delta\le0.11r$, lists of size at least $0.65r$ suffice for large $r$.

Write $m=a-h$, $R_0=W\setminus\bigcup_i C_i$, and $D=\sum d_i$. Then $|R_0|=hr+D+1=O(r)$, hence $h=O(1)$ and $D=O(r)$. Pass to a subsequence with fixed $h$. Define $\beta_i=e(C_i,W\setminus C_i)/r^2$. The sum of all $\beta_i$ is $O(1)$: by (3), $2e(W)\le(r-1)|W|+O(r^2)$, and the $m$ internal cliques contribute at least $m r(r-1)-2rD$ to this doubled edge count, leaving $O(r^2)$.

We also record a capacity bound. For a clique $C$ of size $r-d$ and a set of $t$ outsiders, there are at most $dr+t^2$ edges between the two whenever $t\le r+d$. For $t\le d$ this is immediate; otherwise apply (1) to their union and subtract the clique edges (or count its at least $(t-d)(r-1)$ nonedges). In particular, if $d/r=o(1)$, at most $O((d+1)/\tau)$ vertices have at least $\tau r$ neighbours in $C$ when $(d+1)/(r\tau^2)=o(1)$: take $t=\lceil3(d+1)/\tau\rceil$ in the cap. If $\eta\to0$, the number with at least $(1-\eta)r$ neighbours is at most $(1+o(1))d$, uniformly for such cliques: test $t=\lfloor(1+\epsilon)d\rfloor+1$ for each fixed $\epsilon>0$.

## 3. A near-optimal colouring of the exceptional vertices

Suppose first $a\to\infty$. Sort the coarse cliques by decreasing $b_i=\beta_i+d_i/r+1/r$, of bounded total sum. By diagonal extraction each fixed $b_i$ converges to a decreasing summable sequence $b_i^*$. Choose $k\to\infty$ slowly with $k\le m/2$, $k^2=o(r)$, $k b_{k+1}=o(1)$ and
$$ \lim_{M\to\infty}\limsup_r\sum_{M<i\le k}b_i=0. \tag{4}$$
Indeed, require the errors in the first $k+1$ coordinates to be uniformly $o(1/k)$; for a decreasing summable sequence $k b_{k+1}^*\to0$. Call the first $k$ parts the *prefix* and their union $P$. The others, indexed by $L$, are the *small-mass* parts. Set $\delta_*=\max_{j\in L}(d_j+1)/r$ and $\beta_*=\max_{j\in L}\beta_j$. Both are $o(1/k)$. Put $b=h+k$.

Fix a threshold $\eta r$ of allowed misses, with $\eta\to0$ specified below. From $R_0\cup P$ remove every vertex having at least $(1-\eta)r$ neighbours in some $C_j$, $j\in L$, and assign it to one such part. Write $k_j$ for the resulting count and $U$ for the remaining vertices. The capacity bound gives $k_j\le(1+o(1))d_j$. Consequently
$$ |U|=br+1+\sum_{j\in L}(d_j-k_j)\ge br-o(r), \qquad |U|\le(k+O(1))r. \tag{5}$$

Choose $\tau\to0$ slowly with $k\delta_*/\tau^2\to0$. Add edges in $R_0\cup P$ between vertices both having at least $\tau r$ neighbours in the same $C_j$, $j\in L$. The number added is $O(\tau^{-2}\sum_{L}(d_j+1)^2)=o(r^2/k)$. Every subset of order $n'\le(k+O(1))r$ has original average degree at most $r+O(k+1)$, by (1) (use $s(s-1)\le rs$ for its remainder). At order $n'\ge r/2$ the added average degree is $o(r/k)$; smaller orders need no bound. Thus the augmented graph and every induced subgraph have degeneracy at most $r+f_r$, $f_r=o(r/k)$, independently of $\eta$.

Pick $\ell\to\infty$ with $\max(1,|f_r|,r\sum_L\beta_j^2)\ll\ell\ll r/k$, possible since $\sum_L\beta_j^2=O(\beta_*)$. Greedily colour the augmented graph on $U$ with $q=\lceil r+2\ell+\max(f_r,0)\rceil=r+o(r/k)$ labels in reverse degeneracy order, choosing uniformly among available colours. For two distinct vertices, the probability of a common label is at most $1/\ell$, by exposing the later vertex. For $X_{vj}=|N(v)\cap C_j|/r$, one has $\sum_{v\in U}X_{vj}\le r\beta_j$. Therefore there is a proper colouring whose total overlap charge
$$
 \sum_{S}\sum_{j\in L}\sum_{\substack{u,v\in S\\u\ne v}}X_{uj}X_{vj}
 \ \le\ (r^2/\ell)\sum_{j\in L}\beta_j^2=o(r). \tag{6}
$$
Here $S$ runs over the $q$ label classes, including empty classes. Put $Z_j(S)=\sum_{v\in S}X_{vj}$. Averaged over labels, $\sum_L\beta_j Z_j(S)\le(r/q)\sum_L\beta_j^2=o(1)$. Choose $\eta\to0$ sufficiently slowly that $\tau/\eta,\delta_*/\eta,\beta_*/\eta^2,(r/\ell)\sum_L\beta_j^2/\eta^4$ and $(r/q)\sum_L\beta_j^2/\eta^3$ all tend to zero. This choice precedes the removal defining $U$: its inputs came from the entire core and are independent of $U$. Markov's inequality now shows that all but $o(r)$ labels have overlap charge at most $\eta^4$ and $\sum_L\beta_j Z_j(S)\le\eta^3$; call these *good*. For a good label,
$$Z_j(S)\le\max_{v\in S}X_{vj}+\eta^2\quad(j\in L),$$
since the square of the difference is bounded by its ordered cross-product sum in (6) (empty maximum zero).

Each good label extends by a transversal through all $C_j$, $j\in L$. After excluding its neighbours, all lists have size at least $\eta r/2$ by the removal criterion. Parts with residual list $<0.7r$ have $Z_j>0.2$ for large $r$, hence their total $\sum\beta_j$ is $O(\eta^3)=o(\eta^2)$. Sample independent uniform representatives from these short lists: the expected number of conflicts is at most $r^2\sum\beta_j/(\eta r/2)^2=o(1)$ and the expected sum of their external degrees is at most $r^2\sum\beta_j/(\eta r/2)=o(r)$. There is a conflict-free choice deleting only $o(r)$ vertices from the remaining lists, by Markov's inequality. Those lists retain more than $0.65r$ choices and the transversal criterion finishes. Since $|L|=a-b$, every good label has at most $b$ members.

## 4. Exceptional labels cannot carry many raw vertices

We show that no collection of $o(r)$ labels contains $\Omega(r)$ vertices from $U\cap R_0$. Suppose otherwise: at least $\gamma r$ such vertices occur, with fixed $\gamma>0$. Delete those having $w_v>Ar$, $A=8/\gamma$; by (3) this costs less than $\gamma r/4$ for large $r$. Put $L_0=A+1$. Each remaining vertex has degree at most $L_0r$, and its prefix coordinates $p_i=|N(v)\cap C_i|/r$, $i\le k$, have sum $\le L_0$.

Set $T=2^{\lfloor40L_0\rfloor+3}(h+1)$. For each such $p$, some $t$ in the dyadic list $2(h+1),4(h+1),\ldots,T$ has
$$ |J(p,t)|<t-h,\qquad J(p,t)=\{i:p_i\ge1/(10t)\}. \tag{7}$$
In fact if every scale failed, each interval from $1/(20t)$ to $1/(10t)$, for successive $t$ excluding the last, contributes at least $(t-h)/(20t)\ge1/40$ to $\int_0^\infty\#\{i:p_i\ge u\}\,du=\sum_i p_i$, a contradiction.

By (4) choose a fixed $M$ with $\sum_{M<i\le k}\beta_i<\gamma/(40T)$ for all sufficiently large $r$. At most $10Tr\sum_{M<i\le k}\beta_i<\gamma r/4$ raw vertices have *any* such tail coordinate $\ge1/(10T)$, by summing all incidences. The remaining $\ge\gamma r/2$ vertices have $J$ in the fixed finite set $[M]$. Among the $o(r)$ labels, one therefore contains $t$ distinct vertices of a single common pattern $(t,J)$. They are independent. In each prefix part outside $J$ they jointly exclude at most $r/10$ vertices. In each small-mass part they have at most one attachment of size $\ge\tau r$ by the added edges, and no individual attachment of size $(1-\eta)r$. Thus each small-mass list has at least $\eta r/2$ choices, since $t\le T$ is fixed and $\tau=o(\eta)$. At most $5TL_0$ such lists have size $<0.7r$, by the total degree bound for these $t$ vertices. Their total normalized incident mass is $O(TL_0\beta_*)=o(\eta^2)$. Sample representatives there as in §3; all unignored lists afterward retain $>0.65r$ choices. The resulting independent set has size $t+m-|J|>a$. This proves the nonconcentration claim.

There are only $o(r)$ bad labels. Each meets each prefix clique in at most one vertex; its excess above $b=k+h$ is therefore at most its number of raw vertices. The nonconcentration claim bounds total excess above $b$, over **all** labels, by $o(r)$, since good labels have no excess. As $qb=br+o(r)$, (5) now implies
$$|U|=br+o(r),\qquad \sum_{j\in L} k_j=\sum_{j\in L}d_j+o(r). \tag{8}$$
The total shortfall below $b$ over all labels is also $o(r)$, hence all but $o(r)$ labels have exactly $b$ members.

For fixed $\rho>0$, let $t_j$ count all vertices **outside** $C_j$ with at least $\rho r$ neighbours in $C_j$, excluding those assigned to $C_j$. The capacity bound of §2 gives $t_j=O_\rho(d_j+1)$. Applying it to the $k_j+t_j$ vertices gives
$$
 (1-\eta)k_j+\rho t_j\le d_j+(k_j+t_j)^2/r.
$$
Summing, (8) gives $\rho\sum t_j=o(r)$ since $\sum(d_j+1)^2/r=o(r)$, uniformly as needed for this fixed $\rho$. By a diagonal choice the same conclusion $\sum t_j=o(r)$ holds with some $\rho=\rho_r\to0$. In particular all but $o(r)$ vertices of $U$ meet every small-mass part in $<\rho r$ neighbours. Call these vertices *clean*. Among the $q$ labels, all but $o(r)$ are good, have size $b$, and contain only clean vertices. Call them *neutral*. For every neutral $S$, the joint neighbour set of $S$ in every small-mass part has size $o(r)$, uniformly: (6) and goodness bound $Z_j(S)$ by $\rho+\eta^2$.

## 5. From neutral labels to an accurate packing

Every clean vertex $v\in U$ meets every neutral label other than its own by a $G$-edge. Otherwise that label and $v$ form an independent $(b+1)$-set jointly excluding $o(r)$ vertices of each small-mass part. A transversal through those parts gives $a+1$, impossible.

Let $n(v)$ count the distinct labels in the open $U$-neighbourhood of $v$. We need **absolute**, rather than relative, counting errors:
$$
 \sum_{v\in U}\big(q-n(v)\big)=o(r^2),\qquad
 \sum_{v\in U}\big(d_U(v)-n(v)\big)=o(r^2). \tag{9}
$$
Dirty vertices cost at most $q$ each in the first assertion, hence $o(r^2)$ total. Clean raw vertices cost $o(r)$ each by neutral domination, and there are $O(r)$ of them. If $v$ is clean and lies in prefix clique $C_i$, put $u_i=|C_i\setminus U|$. Its own remaining clique supplies $r-d_i-u_i-1$ distinct neighbour labels. Together with neutral domination this gives
$$q-n(v)\le(q-r)+\min\{o(r),d_i+u_i+1\},$$
with uniform error. Since each removed prefix vertex has at least $(1-\eta)r$ edges to an assigned small-mass part, $u_i/r\le\beta_i/(1-\eta)$. From (4), the sums of $(d_i+u_i+1)/r$ over the prefix have uniformly vanishing tails. Splitting at fixed $M$ and then letting $M\to\infty$ gives
$$\sum_{i\le k}\min\{o(1),(d_i+u_i+1)/r\}=o(1).$$
There are at most $r$ vertices per part, and $(q-r)|U|=o(r^2)$, which proves the first bound in (9). Also (1) gives $2e(U)\le r|U|+o(r^2)$: use the average bound $r+O(k+1)$ and $k^2=o(r)$. Subtracting the sum of distinct-label counts now gives the second bound in (9), since $d_U(v)\ge n(v)$ and $q\ge r$. In particular,
$$2e(U)=r|U|+o(r^2)=br^2+o(r^2). \tag{10}$$

Only $o(r)$ vertices outside $U$ have at least $r/10$ neighbours in $U$. If a subsequence had at least $\epsilon' r$ of them, add $\lfloor\epsilon r\rfloor$ such vertices for a fixed $0<\epsilon<\min(\epsilon',1/10)$. The new order is $(b+\epsilon+o(1))r$; (1) gives a doubled edge count at most $(b+\epsilon^2+o(1))r^2$, because $b^2=o(r)$. But (10) and the added edges give at least $(b+\epsilon/5-o(1))r^2$, impossible.

For $j\in L$ let $F_j=C_j\cup\{\text{vertices assigned to }C_j\}$. Delete from these groups the $o(r)$ vertices with $\ge r/10$ neighbours in $U$ or a $\rho r$ attachment to a different small-mass part, the latter incidences having been counted at the end of §4. Every remaining $F_j$ is a clique. Indeed, a nonadjacent pair $x,y$ in it can meet at most $r/5$ labels in $U$, so some neutral $S$ avoids both. Then $S,x,y$ can be extended through **every other** small-mass part, since they jointly forbid only $o(r)$ vertices in each of them. This gives $b+2+(a-b-1)=a+1$ independent vertices. The surviving groups are all nonempty since their original $C_j$ have size $(1-o(1))r$ and deletions total $o(r)$ globally.

It remains to account for $U$ itself. For a label $S$, mark every vertex $v\in U$ having either zero or more than one neighbour in $S$. Summing the marks over all labels costs at most the two sums in (9): a missing label counts once and a multiplicity $d\ge2$ counts at most its excess $d-1$. Some neutral $S$ therefore has $o(r)$ marks. For each $t\in S$, take $t$ and all clean vertices of $U\setminus S$ whose *unique* neighbour in $S$ is $t$. These $b$ nonempty disjoint sets cover $U$ except for $o(r)$ vertices. Each is a clique: if $x,y$ assigned to $t$ are nonadjacent, then $(S\setminus\{t\})\cup\{x,y\}$ is an independent $(b+1)$-set forbidding $o(r)$ vertices in each small-mass part, and again extends to $a+1$. Combining the two families produces exactly $a$ disjoint genuine cliques leaving $o(r)$ vertices of $W$ uncovered. As $|W|=ar+1$, their total deficit is $o(r)$.

## 6. Absorbing a packing with sublinear total deficit

Suppose $W$ has $a$ disjoint cliques $C_i$ of sizes $r-d_i$ and $D=\sum d_i=o(r)$. These symbols now refer to this new packing. Necessarily $d_i\ge1$, $a\le D$ and the number of leftover vertices is $D+1$. Applying (1) to two cliques and subtracting internal edges gives
$$e(C_i,C_j)\le r+d_i d_j-d_i-d_j \qquad (d_i+d_j\le r). \tag{11}$$
Thus each part sends at most $ar+d_iD=o(r^2)$ edges into the other parts, uniformly. This remains true as long as the total deficit is $O(D)$. In fact, writing $D_{\max}$ for that bound and $z=a/r+(D_{\max}/r)^2=o(1)$, all but $\sqrt z\,r$ vertices per part have cross degree at most $\sqrt z\,r$. Hence for a fixed sufficiently slowly vanishing $\lambda\gg\sqrt z$, *any* lists of at least $\lambda r$ points in these parts have an independent transversal, even if some parts are omitted: discard the high-degree points and apply the criterion of §2 with lists truncated to $\lfloor\lambda r/2\rfloor$.

First delete from the packing vertices having at least $r/8$ neighbours in some *other* part. The capacity bound of §2 gives $O(d_i+1)$ such outsiders per target part, hence deletions total $O(D)$. For example, $16d_i$ outsiders would violate $dr+t^2$ when $t=16d_i$ and $d_i=o(r)$, so the total deficit throughout may be bounded by $17D$. Refresh $d_i$ after changes. Each clique vertex initially has $<r/8$ neighbours in any other current clique. Absorb leftover vertices as follows. Call a clique a target of $x$ when it contains at least $r/8$ neighbours of $x$. While some leftover has at most one target, choose such an $x$. If a leftover has no target it immediately extends through all parts by the transversal criterion. If its sole target $C_i$ contains a vertex $y$ nonadjacent to $x$, fix $x,y$ and extend them through all other parts: $x$ forbids $<r/8$ in each and $y$ forbids $<r/4$ in each. The latter bound holds throughout, because at most $17D+1=o(r)$ vertices are ever inserted and every newly inserted vertex at the time of insertion has only one target. Both extensions are contradictions. Otherwise insert $x$ into its unique target, to which it is completely adjacent. If the insertion creates an $r$-clique we are done by §1; otherwise repeat. Each insertion decreases the number of leftovers, and that number remains one more than the sum of current deficits.

We reach a contradiction or every remaining leftover has at least two targets. It must also have one part in which it misses fewer than $\lambda r$ vertices, else it extends through all parts. This part is a target. For each leftover choose that target and another, distinct one. The total number it misses in its two chosen parts is at most $(7/8+o(1))r$. Draw an edge between the two target labels for each leftover; parallel edges are possible. There are $1+\sum d_i$ edges. Choose an inclusion-minimal set of labels $J$ containing more edges than its sum of deficits. Retain exactly $B=1+\sum_{i\in J}d_i$ internal edges. Each label $i\in J$ has retained degree $g_i\ge d_i+1$, or removing it would still leave an overfull proper subset. We have $B=o(r)$.

For each $i$, adjoin to $C_i$ the vertices represented by its incident retained edges. This set has order $r+g_i-d_i$, between $r+1$ and $2r$. It has at least $(r-1)(g_i-d_i)$ nonedges by (1). The nonedges are either endpoint misses or pairs among the $g_i$ outsiders. Summing and using $\sum g_i=2B$ yields
$$
 (r-1)(B+1)\le (7/8+o(1))rB+\sum_{i\in J}\binom{g_i}{2}
 \le (7/8+o(1))rB+B^2.
$$
This is impossible since $B=o(r)$. Thus the accurate packing of §5 cannot exist.

## 7. The case of bounded independence inside the minimal set

It remains to exclude a sequence with $a$ bounded; otherwise a subsequence has $a\to\infty$, already excluded. On $W$ choose a different hue $H$ with the fewest edges among the $r-1$ other hues. Write $n=ar+1$. As $\delta(G[W])\ge r$,
$$
 2e(H)\le n(a-1)r/(r-1),\qquad E=2e(H)-(a-1)n=O(a^2)\ \text{from above}.
$$
Every $H$-clique has size at most $a$ and $\alpha(H)\le r$. Writing $c_H(v)$ for its local clique order, [3] and Cauchy–Schwarz give
$$
 r\ge \frac{2n^2}{2an+E-\sum_v(a-c_H(v))}.
$$
Hence $\sum(a-c_H)\le E-2n/r=O(a^2)$ and $\sum(d_H-c_H+1)=E+\sum(a-c_H)=O(a^2)$. Both are sums of nonnegative integers. All but $O(a^2)$ vertices have closed $H$-neighbourhood exactly a clique of order $a$. A maximal disjoint packing of $H$-cliques of size $a$ misses only $O(a^2)$ vertices: any missed vertex $u$ with such a neighbourhood has a neighbour $v$ in a selected clique, and charges a distinct external incidence at $v$. The available incidences are bounded by $\sum(d_H-c_H+1)=O(a^2)$ since selected vertices have $c_H=a$.

Thus there are $r-O(a)$ disjoint $G$-independent sets of size $a$. Applying (1) on $W$ itself ($l=a,s=1$) gives $\sum_{v\in W} w_v\le (a^2-a-1)r+2a+1=O(a^2r)$. One of these maximum independent sets $A$ therefore has $\sum_A w_v=O(a^2)$. Every vertex outside $A$ has a neighbour in it. The total number of neighbours in $A$ counted beyond the first per outside vertex equals $\sum_A w_v-1=O(a^2)$ by counting incidences. For each $t\in A$, its unique neighbours together with $t$ form a $G$-clique, else replace $t$ by two nonadjacent private neighbours. These $a$ disjoint cliques leave $O(a^2)=o(r)$ vertices outside, contradicting §6.

This exhausts all sequences with $r\to\infty$ and proves the proposed eventual statement, subject to independent verification of this working argument. It yields neither a certified threshold nor the original all-$r$ conclusion.

### References and precise dependencies

1. P. Erdős and A. Gyárfás, [*Split and balanced colorings of complete graphs*](https://www.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf), Discrete Mathematics 200 (1999), 79–86, Conjecture 1, p. 80.
2. H. Xia and S. Szeider, [*Erdős–Gyárfás Balanced Five-Colorings*](https://arxiv.org/abs/2610.24484), arXiv:2610.24484 (2026). Finite-case precedent; not invoked as a lemma.
3. A. Abiad, H. Kumar and S. Pragada, [*Localization of the Caro–Wei bound and its applications to bipartiteness*](https://arxiv.org/html/2609.00210v1#S3), Theorem 3.1: $\alpha(G)\ge\sum_v 2/(d(v)+c(v)+1)$ for every finite simple graph. Used in §§1 and 7.
4. Cinna Davis, [*Erdős–Gyárfás balanced coloring conjecture*](https://itsdavis.com/solved-conjectures/docs/erdos-gyarfas-balanced-coloring/), earlier finite-case structural analyses. Context, not a premise of the proof.
5. [*Independent investigation of Erdős Problem 617*](https://erdosproblems.ai/wiki/research/erdos_617/independent/small_independence_and_packing_obstructions), Erdős Problems research wiki, updated October 13, 2026, §§1–4 and Appendix A. Earlier hereditary edge bound and bounded-independence exclusion; the paper below does not rely on the wiki result as a lemma.

Classical inputs: Turán's theorem in its exact finite form (§1); Brooks' maximum-degree colouring theorem (§1); and the symmetric Lovász local lemma, in the form $ep(D+1)\le1$ for bad events of probability at most $p$ and dependency degree at most $D$ (§§2, 3, 4 and 6). The needed weighted independence estimate is proved in §1 by a random ordering. The prefix compactness step uses only diagonal subsequence extraction for bounded real coordinates, and §4 uses finite pigeonholing, not convergence of probability measures. No numerical search, mechanical proof or claim of peer review is implicit.
