# It suffices to test spin alignment on real spin singlets

**Working reduction, 3 December 2026. Not a solution, not checked in Lean.** This note concerns the qubit von Neumann entropy question in [Leditzky, Leung, Siddhu, Smith and Smolin, §6.4, equations (95)–(96)](https://arxiv.org/abs/2202.08380). It makes no claim about priority.

A branch retains an arbitrary state on a subset of qubits and replaces the other sites with a fixed density matrix $Q$. The branches have a fixed probability distribution but the retained states need not be compatible. Let $H$ be their mixture and let $H_0$ be the output when every retained site is set to the same chosen top eigenvector of $Q$. The question is whether $S(H)\ge S(H_0)$.

**Reduction.** It is enough to prove the inequality for arbitrary numbers of physical qubits with $Q=I/2$, when every retained vector has real computational amplitudes and is a *spin singlet*: it is fixed by $U^{\otimes m}$ for every $U\in SU(2)$ on its $m$ retained spins. These vectors need not be products of two-spin singlets. Arbitrary superpositions in the many-body singlet space are essential.

**1. Remove biased noise exactly.** Write $Q=2q_{\min}(I/2)+(1-2q_{\min})P_0$, with $P_0$ the top ray. Expand this mixture independently on every erased site. Whenever the second term is selected, mark that site as additionally retained and pin it at $P_0$. All remaining erasures are now completely mixed. When multiple terms have the same retained scope they give an admissible mixed retained state; entropy concavity extends a theorem for independent pure choices to mixtures. The new aligned mixture is exactly the old $H_0$, since the extra retained sites already carry $P_0$. This step is specific to qubits (or special higher-dimensional spectra), not a claim about arbitrary qudit noise.

**2. Make all retained vectors singlets at sublinear entropy cost.** Take $k$ copies of the flat-noise instance, comprising $N=kn$ physical qubits. Split the branches into the two classes according to the parity of their retained-qubit count. The aligned entropy can change by at most $\log 2$ on average under this conditioning.

In each class, average the output over $U^{\otimes N}$, with $U$ Haar-random in $SU(2)$. This twirl costs at most $\log r_N=O(\log N)$ entropy: it has Kraus rank $r_N\le\sum_{j\le N/2}(2j+1)^2=O(N^3)$ by the total-spin decomposition. Because erased qubits have state $I/2$, the twirl within each branch acts just on the retained state. In spin sector $j$, that state is now completely mixed on the $(2j+1)$-dimensional spin space and arbitrary on its multiplicity space.

Choose one fixed register of $L=N$ or $N+1$ **ordinary qubits**, with parity matching this class. Every branch always retains all $L$. This register contains a copy of each spin $j$ that the class can require. Pair the retained spin-$j$ space with its register counterpart in their pure maximally entangled singlet; independently decompose the multiplicity density into pure states. This realizes every twirled branch as the marginal of a mixture of genuine pure singlets on its full extended retained set. Although $L$ may be large, only *one copy* of each spin is occupied in the register, so its entropy is bounded by $\log\sum_j(2j+1)=O(\log N)$.

If the singlet comparison holds, the entropy of this extension is at least its aligned entropy. Its aligned state is precisely the parity-class aligned state on the original qubits tensored with $P_0^{\otimes L}$: there is no extra aligned entropy to subtract. Subadditivity, the twirling bound, and the one-bit parity cost therefore give $kS(H)\ge kS(H_0)-O(\log(kn))$. Divide by $k$ and let $k\to\infty$.

**3. Make the singlets real.** Complex conjugation preserves the qubit singlet subspace, since $U^*$ still ranges over $SU(2)$. The real and imaginary parts of a singlet are therefore real singlets. Take $k$ copies of a complex-singlet instance and realify its output with a single extra real two-level system:
$$
\mathcal R(X)=\frac12\begin{pmatrix}\operatorname{Re}X&-\operatorname{Im}X\\
\operatorname{Im}X&\operatorname{Re}X\end{pmatrix}.
$$
This preserves tensoring with real erased noise and increases entropy by exactly $\log 2$. Encode that two-level system in two orthogonal **real four-qubit singlets**, again always retained. Each resulting real branch density is supported on real singlets, so it decomposes into such pure vectors. Applying the real-singlet comparison gives $kS(H)+\log 2\ge kS(H_0)$. Taking $k\to\infty$ finishes the reduction.

**Unresolved step.** Even at white noise, knowing a retained state is a singlet leaves an arbitrary and potentially large multiplicity space. Its uncontrolled entanglement is precisely where a new inequality is needed. This does not prove the original entropy comparison, spectral majorization, or an equality for channel capacity.
