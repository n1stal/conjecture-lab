> Companion proof. This document records the earlier result and its original scope. The present package selects the [fixed-dimensional minimizer result](MINIMIZER.md); for the previously selected theorem see the named source modules rather than the current Solution wrapper.

# The smallest excess cannot increase with dimension

**Jaime Nistal, with Codex.** Companion proof to [the sharp uniform variance gap](PROOF.md). The letters $h_i$, $V$, $r(P)$ and the Sylvester sequence are as in that proof. Here $V=\sum_i h_i$ is the normalized volume, and $r(P)$ is the variance minus $n/12$.

## 1. Statement

Let $r_n$ be the infimum of $r(P)$ over all $n$-dimensional reflexive lattice polytopes. Write $K_0=1$, $K_{j+1}=K_j(K_j+1)$, $t_j=1/(K_j+1)$, and
\[
 T_j=\sum_{i<j}t_i^2-\frac1{K_j^2},\qquad
 F_n=\frac{1-T_{n-1}}{12}\quad(n\ge2).
\]
The shifted Sylvester simplex of dimension $n$ in the [companion proof](PROOF.md) has excess $F_n$.

**Theorem.** For every $n\ge2$,
\[
 F_{n+1}\ \le\ r_n\ \le\ F_n .
\tag{1}
\]
In particular $r_{n+1}\le r_n$ for every $n\ge1$. The upper endpoint exceeds the lower endpoint in (1) by exactly $1/(6K_n)$. Combined with the sharp uniform result, the sequence converges to $c_*=0.05149496554045766\ldots$ from above.

The underlying question is [Antoine Douai, Conjecture 3.12(1)](https://arxiv.org/html/2611.41076v1#S3.SS3). The conclusion is not that $r_n=F_n$: equality in the upper bound is the separate fixed-dimensional issue in part (2). For $n\ge4$ the displayed family maximizes normalized volume according to [Balletti, Kasprzyk and Nill, Corollary 1.2](https://arxiv.org/abs/1611.02455).

## 2. A short proof of (1) from the published volume theorem

This argument explains the main new step. The formal proof in §§3–4 avoids assuming the published volume theorem, making all dependencies explicit.

Let $P$ have dimension $n\ge4$, normalized volume $V$ and $W=12V r(P)$. If $I_1=\sum_i i h_i$ and $I_2=\sum_i i^2 h_i$, the mean of the reflexive $h^*$-distribution is $n/2$. Consequently
\[
  nV=2I_1,\qquad W=12I_2-2(3n+1)I_1 .
\tag{2}
\]
In particular $W$ and $nV$ are even integers. Put $H=K_n$. The paper cited above gives $V\le 2K_{n-1}^2<2H$.

Let $A_n=H(1-T_n)$. From $T_{j+1}-T_j=2/K_{j+1}$ we get $A_1=2$ and $A_{j+1}=(K_j+1)A_j-2$. All $A_j$ are even, and $K_j$ is even for $j\ge1$. Thus
\[
 A_j\equiv 2j \pmod 4\qquad(j\ge1).
\]
Equation (2) now implies
\[
               A_n V-WH\equiv0\pmod 4.                       \tag{3}
\]
If $W/V<A_n/H$, the positive integer in (3) is at least four. Hence
\[
 1-T_n-\frac WV\ \ge\ \frac4{HV}\ \ge\ \frac2{H^2}.        \tag{4}
\]
On the other hand, $\sum_{i\ge n} t_i=1/H$, by the telescoping identity $t_i=1/K_i-1/K_{i+1}$. Positivity gives
\[
 1-T_n-12c_*=\frac1{H^2}+\sum_{i\ge n}t_i^2\ \le\ \frac2{H^2}.
\tag{5}
\]
Since $W/V=12r(P)>12c_*$ by the companion theorem, (4) and (5) contradict each other. This proves the claimed lower bound; the upper bound comes from the explicit $n$-simplex. The formal argument below proves the needed $V\le2H$ for any purported violation, in **all** dimensions $n\ge2$, without using any general volume bound or low-dimensional enumeration.

## 3. A volume bound only for potential violations

Use the companion proof's normalized support Hessian and residue score $\kappa$. A putative violation $12r(P)<1-T_n$ requires a positive balanced affinely independent circuit of facet normals with score $\kappa>T_n$: the Hessian argument gives $12r(P)\ge1-\kappa$ and convexity reduces its test to such circuits. Write $d+1$ for the number of normals, $d\le n$, and $b_0\ge\dots\ge b_d>0$ for their balanced weights of total one. Their square sum is at least their score.

We record the strengthened form of the rounding argument from the companion proof. When $\kappa>T_n$ it forces $d=n$ and, with $K=K_{n-1}$, the window
\[
 \frac K{K+1}t_i<b_i\le t_i \qquad(0\le i<n-1).            \tag{6}
\]
Here are the quantitative details. During the prefix induction suppose $k\le d$, $2\le k<n$ and the earlier weights satisfy $b_i\le t_i$ for $i<k$. The comparison vector is $(t_0,\dots,t_{k-1},1/K_k,0,\dots)$. If a prefix weight fails the lower window at step $k$, the squared-norm deficit from this comparison vector is at least
\[
 D=\frac{K_{k-1}-1}{(K_{k-1}+1)K_k(K_k+1)}.
\]
Indeed at the failing index the deficit in cumulative mass is at least $1/((K_{k-1}+1)(K_k+1))$; the smallest adjacent drop before or at the last nonzero entry is $(K_{k-1}-1)/K_k$. The partial-sum summation-by-parts estimate in the companion proof multiplies these two bounds. Set $L=K_{k-1}\ge2$, $B=K_k=L(L+1)$. Since $L(L-1)\ge2$,
\[
 D\ge \frac2{B^2(B+1)}
   =\frac1{B^2}-\frac1{(B+1)^2}+\frac1{(B(B+1))^2}.
\]
It follows that the square sum is at most $T_{k+1}\le T_n$, a contradiction. At $k=1$ the failure gives $b_0\le1/3$, so $\sum b_i^2\le1/3=T_2$.

Without such a failure, the interior-lattice-point rounding argument either gives the next upper bound $b_k\le t_k$ or forces the entire comparison vector. The latter is impossible for $k<d$ because $b_{k+1}>0$. If $k=d$, the exact comparison vector has its first and last normals congruent modulo two. The residue penalty subtracts at least $2b_0b_d=1/K_d$ from its square sum. As $K_d\ge2$, its score is at most $T_d$. If $d<n$ and the exact vector has not occurred, the upper bounds imply $b_d\ge 1/K_d>t_d$, again impossible at the last step. This proves (6).

Put $R=1-\sum_{i<n-1}b_i=b_{n-1}+b_n$. For $n\ge3$, (6) and $\sum_{i<n-1}t_i=1-1/K$ give $R\le 2/(K+1)$. Further, $K t_{n-2}=K_{n-2}\ge2$, so every leading $b_i$ is at least $R$. Starting with the leading weights $t_i$ and remainder $1/K$, decrease each leading weight to $b_i$ and add its deficit to the remainder. The product of all these factors cannot decrease: moving $\delta$ from $b_i+\delta$ to a current remainder $r\le R\le b_i$ changes the two-factor product by $\delta(b_i-r)\ge0$. Since $\prod_{i<n-1}t_i=1/K$,
\[
  R\prod_{i<n-1}b_i\ \ge\ K^{-2}.
\]
As $b_{n-1}\ge R/2$, the product of the first $n$ weights is at least $1/(2K^2)>1/(2K_n)$. For $n=2$, (6) instead gives $1/3<b_0\le1/2$, and $b_1\ge(1-b_0)/2\ge1/4$. Thus $b_0b_1>1/12=1/(2K_2)$, as required.

## 4. From the circuit to the actual volume

Let $u_0,\ldots,u_n$ be the full-dimensional circuit normals. The square integer matrix with rows $u_0,\ldots,u_{n-1}$ is nonsingular: any linear dependence among these rows would supply an additional affine dependence among the $n+1$ normals after using their positive balanced relation. Its determinant therefore has absolute value at least one.

For $x\in P$ set $y_i=1-\langle u_i,x\rangle$ for $i<n$. Then $y_i\ge0$. The remaining inequality $\langle u_n,x\rangle\le1$ and the relation $\sum b_i u_i=0$ imply $\sum_{i<n}b_i y_i\le1$. The affine transformation expands volume by an absolute determinant at least one; its image lies in a coordinate simplex of normalized volume $1/\prod_{i<n}b_i$. Hence $V\le 1/\prod_{i<n}b_i\le2K_n$. Equations (2)–(5) now exclude the violation. This argument uses neither the volume theorem of Balletti–Kasprzyk–Nill nor a classification of reflexive polytopes. In dimension one the segment's excess is $1/6$, and the explicit two-dimensional simplex has excess $1/12$; this gives the first comparison.

The Lean files are [MonotoneCut.lean](MonotoneCut.lean), [MonotoneRigidity.lean](MonotoneRigidity.lean), [MonotoneProduct.lean](MonotoneProduct.lean), [MonotoneCircuit.lean](MonotoneCircuit.lean), [CircuitVolume.lean](CircuitVolume.lean), [MonotoneGeometry.lean](MonotoneGeometry.lean), [MonotoneIntegral.lean](MonotoneIntegral.lean), [MonotoneFarey.lean](MonotoneFarey.lean), and [MonotoneActual.lean](MonotoneActual.lean). The final declarations are **DouaiSharp.next_simplex_lower** and **DouaiSharp.douai_monotone**.


## 5. Why each minimum is attained and is rational

The distinction between an infimum and an attained minimum matters here. In classical polytope theory, fixed-dimensional finiteness already follows from Hensley and [Lagarias–Ziegler](https://doi.org/10.4153/CJM-1991-058-4); the rational attainment is not new by itself. Here is how the formalization discharges this part without presupposing a finiteness theorem.

For each fixed circuit size, the positive barycentric coordinates satisfying the lattice rounding law have a common positive lower bound. If a sequence approached a probability vector with a zero coordinate, apply simultaneous pigeonhole approximation to its positive coordinates. There is a positive integer $M$ and nonnegative integers $a_i$, zero off that support, with $\sum_i a_i=M$ and $a_i<(M+1)b_i$ on the positive support. Indeed approximate $Mb_i$ to within less than both half the smallest positive coordinate and $1/(2d)$, where $d$ is the support size, so rounding their sum returns precisely $M$. The strict inequalities persist on nearby positive probability vectors, including at the formerly zero entries where $a_i=0$. The lattice rounding law forces $a_i=M b_i$ for each such positive vector, impossible at any missing entry. Compactness therefore gives the lower bound. Take the minimum over the finitely many possible support sizes in dimension $n$.

For each nonzero facet normal $u$ there is a positive balanced affinely independent circuit containing it. First obtain a balanced relation positive at $u$ from the interior of the polar normal hull; split affinely dependent relations into a convex combination of balanced relations with smaller supports, at each step retaining one positive at $u$. If its weight is at least $\epsilon_n$, the other support inequalities bound $\langle u,x\rangle$ below by $-1/\epsilon_n$ throughout $P$. The normals span, so $n$ linearly independent integral normals send $P$ into the rectangle $[-1/\epsilon_n,1]^n$; their nonzero determinant has absolute value at least one. This bounds $V$ by a constant depending only on the dimension. No explicit sharp value of this new coarse bound is required.

Take an integer $B$ above that volume bound. Each $V$ is a positive integer at most $B$, and by (2), $12V r(P)$ is an integer. It follows that $12B!r(P)$ is a positive integer. The nonempty set of these positive integers has a least element, yielding a polytope attaining $r_n$ and a positive rational equal to that minimum. The one-dimensional case is the segment with excess $1/6$.

The supporting modules are [RoundingCompact.lean](RoundingCompact.lean), [CircuitCoverage.lean](CircuitCoverage.lean), [ReflexiveVolumeBound.lean](ReflexiveVolumeBound.lean), [MonotoneRational.lean](MonotoneRational.lean) and [MonotoneComplete.lean](MonotoneComplete.lean). The standalone selected statement is [DouaiProblem.douai_conjecture_3_12_1](Solution.lean).
