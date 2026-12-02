# Optimal additive constant in Verkama's k-connectivity inversion bound

## Statement

For every integer $k\ge1$, every permutation $\pi$ of $n$ elements whose inversion graph is ordinarily $k$-vertex-connected satisfies
$$
\operatorname{inv}(\pi)\ge\frac{k+1}{2}n-k.
$$
The coefficient is the one in Theorem A of Emil Verkama, [Permutation patterns and higher connectivity in inversion graphs](https://arxiv.org/abs/2611.17237), and the additive constant $k$ is the conjectured improvement in Section 6, immediately before Problem 6.1. The source proved $C=\binom{k+1}{2}$. We prove the conjectured $C=k$ for every $k$, with equality for $K_{k,k}$ at $n=2k$. This resolves the optimization of Theorem A, not the other optimization questions of Problem 6.1.

## Proof

Put $G=G_\pi$, and denote by $p(v)=\pi^{-1}(v)$ the position of a value $v$. An inversion is an edge of $G$. Since ordinary $k$-connectivity implies minimum degree at least $k$, if $n\le2k$ then
$$
2|E(G)|\ge kn\ge(k+1)n-2k.
$$
Assume now that $n>2k$.

Let $A$ be the smallest $k$ values and $B$ the largest $k$ values. By finite set-form Menger's theorem there are $k$ pairwise vertex-disjoint paths $P_1,\ldots,P_k$ from $A$ to $B$, each with exactly one vertex in $A$ and exactly one in $B$. Their simplicity and pairwise disjointness imply that all of $A\cup B$ occurs as endpoints. Let $H$ be the union of their vertices, $C=A\cup B$, and $R=V(G)\setminus H$. We use the inherited graph on any of these vertex subsets.

**Path spanning lemma.** If a vertex $v$ lies strictly between the value of the start and end of a path, then either it occurs on the path or it has a neighbor on it. Indeed, a path avoiding $v$ must contain consecutive vertices $x<v<y$ as it first crosses the value of $v$. If neither is adjacent to $v$, then $p(x)<p(v)<p(y)$, contradicting the edge $xy$. This argument does not require monotone paths.

For every vertex $v\in H\setminus C$, the spanning lemma gives a neighbor on each of the other $k-1$ paths, while the simple path containing $v$ has two distinct neighbors of $v$. Hence $d_H(v)\ge k+1$.

Let $a_*$ be the member of $A$ whose position is rightmost, and $b_*$ the member of $B$ whose position is leftmost. We show that $d_H(a_*),d_H(b_*)\ge k$. For $a_*$, its own path has at least one neighbor, because its endpoints lie in disjoint sets. Consider any other path $P_i$, with bottom endpoint $a_i$ and top endpoint $b_i$. If $a_i>a_*$, the choice of $a_*$ implies $p(a_i)<p(a_*)$, so $a_i$ is adjacent to $a_*$. If $a_i<a_*$, the values satisfy $a_i<a_*<b_i$, so the spanning lemma supplies an adjacent point. Thus $a_*$ has a neighbor on every path. The argument for $b_*$ is symmetric. This is the crucial use of two extremal endpoints with sufficiently high degree already inside $H$.

Define the good set
$$
U=(H\setminus C)\cup\{a_*,b_*\}.
$$
Every vertex $v\in U$ has degree in $H$ at least $k+1$ if it is not an endpoint and at least $k$ if it is an endpoint. Its total degree therefore additionally counts all edges from it to $R$. Other path endpoints have total degree at least $k$ by connectivity.

**Charging outside vertices.** Every vertex $w\in R$ has a neighbor in $U$. It lies strictly between $A$ and $B$ in value order, so the spanning lemma guarantees a neighbor $v$ somewhere in $H$. If $v\notin C$, it belongs to $U$. If $v\in A$, then $v<w$ and adjacency means $p(w)<p(v)\le p(a_*)$. Consequently $w$ is also adjacent to $a_*$. If $v\in B$, then $w<v$ and $p(b_*)\le p(v)<p(w)$, so $w$ is also adjacent to $b_*$. Hence the number $e(U,R)$ of edges between the good set and the outside is at least $|R|$.

Now add degrees in the full graph. Every path-internal vertex contributes at least $k+1$, every endpoint at least $k$, and the vertices of $U$ also contribute the incidence counts of all their edges to $R$. Every outside vertex has degree at least $k$. Therefore
$$
\begin{aligned}
2|E(G)|&=\sum_{v\in V(G)}d_G(v)\\
&\ge(k+1)|H|-|C|+e(U,R)+k|R|\\
&\ge(k+1)(|H|+|R|)-2k\\
&=(k+1)n-2k.
\end{aligned}
$$
Since $|E(G)|=\operatorname{inv}(\pi)$, the desired inequality follows.

For sharpness, the permutation $(k+1,k+2,\ldots,2k,1,2,\ldots,k)$ has inversion graph $K_{k,k}$. After deleting fewer than $k$ vertices at least one vertex in each part remains, and the remaining complete bipartite graph is connected. Thus the graph is $k$-connected. It has exactly $k^2$ inversions, so equality holds at $n=2k$. No smaller additive constant can be valid for every $n$. $\square$

## Verification and attribution

The proof is formalized in Lean 4.36.0 with Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Source definitions explicitly use subtraction-free comparisons of value and inverse-position for inversion graph adjacency, and ordinary vertex-$k$-connectivity means $k<n$ with connected induced complement after each deletion of fewer than $k$ vertices.

Menger's theorem is a previously formalized, Apache 2.0-licensed prerequisite, included in `MengerCertificates.lean`. It is adapted by trureturing from Juan Pablo Traverso Gianini's jtraverso/menger-hamiltonian commit 35c5f684f9bfbd244bd0999ce725623ab571adb6. We copied the checked trureturing receiver at commit 1ed0b1ed34a812cf5e301ddb47dc02739ac3e6be, path D5/S3/Combinatorics/Graph/Walks/MengerCertificates.lean. Its original copyright and source attribution are retained; the license text is included as `MENGER-LICENSE.txt`. No originality is claimed for Menger itself or the source's disjoint-path construction. The new result is the endpoint charging argument and its sharp all-$k$ bound.

* `KConnectBase.lean`: precise definitions, minimum degree, inversion degree-sum and separator bound.
* `KConnectPaths.lean`: path geometry, internal neighbors and endpoint-set cardinalities.
* `KConnectPathDegree.lean`: sum of neighborhoods over disjoint paths.
* `KConnectCount.lean`: general good-vertex charge lemma.
* `KConnectMain.lean`: all-$k$ bound.
* `KConnectSharp.lean`: equality family $K_{k,k}$.
* `Challenge.lean` and `Solution.lean`: exact selected statements, with the standalone Challenge importing only pinned Mathlib.

Selected theorem names: `VerkamaKConnected.result` and `VerkamaKConnected.sharpness`.
