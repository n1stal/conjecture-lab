# Optimal error-free modular-box conversion with one-sided adaptive order

**Jaime Nistal, Conjecture Lab, 4 December 2026**  
Companion to the nonlocality finiteness research. AI-assisted mathematical research and formal verification.

## Model and statement

Let $x,y\in\{0,1\}$ be the external inputs. The mod-$d$ target has outputs $A,B\in\mathbb Z_d=\mathbb Z/d\mathbb Z$ and mass $1/d$ on $B=A+xy$, zero elsewhere. Each resource is a standard independent binary PR box, with binary inputs $u,v$, binary outputs $\alpha,\beta$, and mass $1/2$ on $\beta=\alpha\oplus uv$. Each resource has a distinct shared label, and each local end is queried at most once. A party's next label, input or stopping decision may depend only on its external input, previous local answers and ordinary classical random tape. No message is exchanged. The supply is countable, and the cost is the number of distinct resources actually queried by at least one party, not the sum of the two local query counts. An admitted exact conversion terminates almost surely.

**Theorem 1**. *For every $d\ge2$, the minimum expected resource cost of exact mod-$d$ simulation from binary PR boxes is $$
 E_d=\sum_{n=0}^{\infty}\frac{2^n\bmod d}{2^n}.$$ The lower bound holds individually at every external input pair, including arbitrary ordinary shared and private random tapes. A deterministic local strategy attains it at every input pair. Bob uses increasing labels and supplies only $y$. Alice may use an adaptive local order, delaying at most one label. Their stopping depth $N$ agrees without communication and satisfies $$\Pr(N>n)=\frac{2^n\bmod d}{2^n}.$$ For $d=1$ the target is trivial and its cost is zero.*

The quantity above is the known Knuth--Yao optimum for classical discrete uniform random generation [Knuth–Yao (1976)](https://arxiv.org/abs/1304.1916), explicitly given in [Lumbroso, §2.1 Eq. (3)](https://arxiv.org/abs/1304.1916). The main issue here is attaining it in a genuine nonlocal simulation with the required support, rather than generating a single uniform random variable.

## The universal lower bound

Fix the ordinary shared and both private random tapes in advance. Every forbidden cell of the exact target is an average of nonnegative cell probabilities. Hence for almost every fixed tape all four support constraints still hold. The corresponding conditional law is nonsignalling: the local marginals of independent nonsignalling copies remain unaffected by the remote input under local adaptive query trees, and almost-sure stopping gives the limit of the finite-prefix cylinder laws. Equivalently, on either side one may preallocate independent uniform labelled bits and reveal them along that party's locally chosen sequence.

Write $p_x(a)$ and $q_y(b)$ for the fixed-tape marginals. The four perfect support relations give $$p_0(a)=q_0(a)=p_1(a)=q_1(a),\qquad p_1(a)=q_1(a+1).$$ Cyclic translation invariance and normalization force all these marginals to be uniform on $\mathbb Z_d$.

On her fixed external input, Alice's successive fresh chronological resource answers are independent fair bits, including when their distinct labels are chosen adaptively. A halted leaf can be padded with independent dummy bits for counting after $n$ queries. Each output event already determined by that time is a union of depth-$n$ cylinders of mass $2^{-n}$. Its probability is at most its eventual probability $1/d$. Thus at most $\lfloor2^n/d\rfloor$ of the $2^n$ cylinders may have halted at any one particular output. For the number $N_A$ of Alice's calls we obtain $$\Pr(N_A>n)\ge 1-\frac{d\lfloor2^n/d\rfloor}{2^n}
               =\frac{2^n\bmod d}{2^n}.$$ The distinct resource count is at least $N_A$. Summing nonnegative tails, then integrating over the ordinary tape law, proves the lower bound, with no bound on the number of queries in advance and no restriction on the two local orders. The same proof uses either external Alice input. Put $r_n=2^n\bmod d$; since $0\le r_n<d$, the series is finite.

## The reflected residual-word tree

Let $P_0$ be the one-element list containing the empty word. Given an ordered list $P_n=(w_0,\ldots,w_{r-1})$ of residual binary words of length $n$, form the reflected lift $$L=(w_0 0,\ldots,w_{r-1}0,w_{r-1}1,\ldots,w_0 1).$$ Retain the first $c=2r\bmod d$ words as $P_{n+1}$ and mark the remaining suffix $A_{n+1}$ accepted. Since $r<d$, the suffix has either zero or exactly $d$ words. By induction $|P_n|=r_n$, the words are distinct, and adjacent words within either list differ in exactly one bit. The reflected lift preserves adjacency: the middle join is between two copies of the last old word, distinguished only by the newly appended bit. Every earlier prefix of a later accepted word was residual, so accepted leaves at distinct depths are prefix-incomparable.

The exact probability of acceptance at depth $n+1$ under a uniform labelled bit tape is $$
 a_n=\frac{|A_{n+1}|}{2^{n+1}}
     =\frac{r_n}{2^n}-\frac{r_{n+1}}{2^{n+1}}.$$ Consequently $\sum_n a_n=1$ and the remaining mass after depth $n$ is $r_n/2^n$, as desired for the optimum. We next implement the required nonlocal relation on these very leaves, without spending additional resource queries.

## Alternating matchings and the cyclic output

Colour every edge of the full reflected lift by the parity of its *absolute* lower index. The colours are retained upon passing to the accepted suffix. For $x\in\{0,1\}$ let $t_x$ swap the endpoints of each colour-$x$ edge within the suffix, fixing unmatched vertices. An edge crossing the residual/accepted cut is removed.

Use relative indices $i=0,\ldots,d-1$ in a nonempty accepted suffix. If its absolute first index $c$ is even, label its vertices by $$\ell(i)=
 \begin{cases}
 0,&i=0,\\
 (i+1)/2,&i\text{ odd},\\
 d-i/2,&i>0\text{ even}.
 \end{cases}$$ If $c$ is odd, use $-\ell(i)$ in $\mathbb Z_d$ instead. These are bijective labels. In the even case $t_0t_1$ travels through the increasing odd indices and returns through decreasing even indices, then zero; it is a single $d$-cycle. The odd case interchanges the colours, hence reverses the cycle. With the appropriate labels in either case, $$
 \ell(t_0t_1(i))=\ell(i)+1\pmod d.$$ The symbolic identity also follows directly from the displayed formula.

For an accepted Alice word $\alpha$, we want Bob's chronological word to be $\alpha$ if $y=0$, and $t_x(\alpha)$ if $y=1$. Every matching edge changes only one bit. It is *not* enough to choose that bit after observing the full word: Alice must choose the resource input before obtaining that particular output. The next section is the actual local causal implementation.

## One delayed bit suffices

At stage $n$, Alice's state is one of the following.

-   **Known:** one residual rank $i<r_n$, unmatched in colour $x$. All $n$ labels have been queried with input zero.

-   **Waiting:** an adjacent pair $i,i+1$ in the residual list of colour $x$, differing only in one unread label $t<n$. All other labels below $n$ have been queried with zero input. Alice knows both possible ranks and the value of bit $t$ at the lower endpoint, but not its actual returned bit.

-   **Done:** an accepted depth and rank. Every label below that depth was queried exactly once. All inputs were zero except the sole delayed label queried with input one when the desired matching swaps the word.

Initially she is in the known state at rank zero and stage zero.

The fresh bit $b=0$ sends old rank $i$ to $i$, and $b=1$ sends it to $2r_n-1-i$. An old edge with lower rank $i$ lifts to lower rank $i$ or $2r_n-2-i$, preserving parity. Its two lifted endpoints still differ at the old unread label. The only potential new edge at an unmatched old vertex is the middle join, of colour $(r_n-1)\bmod2$.

#### Known state.

Unless that join creates an edge of colour $x$, query the fresh label with input zero. The resulting rank is unmatched in the full lift; retain it as known if residual, or halt if accepted. If the join creates the selected-colour edge, delay the fresh bit: its two possible endpoints are already known. Process the pending pair by the rule below.

#### Waiting state.

Query the fresh label with input zero and lift both candidates. Their lower rank is $i$ in the forward half or $2r_n-2-i$ in the reverse half. In the latter case complement the stored lower-endpoint value of the unread bit. Their edge persists with the same colour; there is still exactly one unread label.

#### Resolve a pending lifted pair.

Let $c=r_{n+1}$ be the cut and $i$ the lower endpoint.

  Position of pair   Delayed query   Next state
  ------------------ --------------- ---------------
  $i+1<c$            none            waiting
  $c\le i$           input one       done
  $i<c=i+1$          input zero      known or done

In the last two rows read the delayed bit and identify the actual endpoint by comparison with the stored lower-endpoint value. In the middle row both endpoints are accepted; for $y=1$, querying with input one flips exactly the bit differing across the matching edge. In the last row the cut removes the edge; the query with input zero ensures that no word crosses the acceptance boundary. If the actual endpoint is residual, it is now unmatched and known.

The rule is inductive. A waiting edge remains adjacent and of the same colour upon a lift. A known unmatched vertex can acquire only the specified middle join. Removing the cut edge leaves both endpoints unmatched in their two respective lists. Thus the stated properties hold at every stage. Each transition is a finite local instruction tree: it chooses the resource label and input before reading its bit. There is never a simultaneous need for two unread labels. A terminal Alice word of length $n$ uses exactly the labels $0,\ldots,n-1$ once, and no other label. The prefix partition implies every accepted word terminates at precisely its acceptance depth.

Bob sequentially queries $0,1,\ldots$, supplying the same external input $y$ every time, and halts at the first accepted chronological prefix of his own tape. This is an actual one-sided adaptive local wiring. In particular, the joint law may be generated from independent preallocated fair Bob bits, with the Alice answer to a locally selected label being the bit xor the product of her chosen input and $y$. The local input choice precedes that answer, so there is no circular query dependence. Equivalently every pair of compatible finite terminal branches has the product of the independent per-label resource masses.

For every accepted Alice word, the invariant says that her sole possible input-one bit is exactly the bit changed by $t_x$ in that group. Thus Bob's corresponding word is the original accepted word at $y=0$, and its matching image at $y=1$. Both have the same depth. A compatible purported earlier Bob halt would be a proper accepted prefix of that matching image, and a later halt would have the image as an earlier accepted prefix. Both are precluded by the prefix partition. No postselection is required: the local stopping events are automatically synchronized.

## Exact joint law and optimality

Alice outputs the label $\ell(i)$ of her accepted rank. Bob outputs $\ell(j)$ for $y=0$ and $\ell(t_0(j))$ for $y=1$, using his own accepted rank $j$. For $y=0$ the ranks are equal; for $y=1,x=0$ the two $t_0$'s cancel; for $x=y=1$, the alternating-cycle identity gives $B=A+1$. Hence every compatible terminal pair obeys $B=A+xy$.

At any nonempty accepted group at depth $n+1$, each of its $d$ words has a unique compatible Bob word. They use the same $n+1$ labels, and each per-label PR factor equals $1/2$. The terminal pair probability is therefore $2^{-n-1}$. All incompatible terminal pairs contribute zero. Each output label appears once in each group. By the accepted-mass identity, the unconditional terminal cell mass is $a_n/d$ on the support. Summing over $n$ gives exactly the mod-$d$ target, with total mass one.

Every compatible terminal pair at depth $n+1$ uses precisely $n+1$ distinct boxes. Its stopping distribution thus has the required tail. Its mean is $$\sum_{n=0}^\infty(n+1)a_n
 =\lim_{M\to\infty}
   \left(\sum_{n=0}^{M-1}\frac{r_n}{2^n}
                    -\frac{Mr_M}{2^M}\right)
 =E_d.$$ By the universal lower bound, this proves Theorem [1](#thm:main){reference-type="ref" reference="thm:main"}. For illustration $E_3=8/3$ (matching the earlier crossed two-box rejection protocol), $E_5=18/5$, and $E_{2^k}=k$. The proof is all-$d$, not a computation of finite cases.

## Relation to earlier work and causal order

Mixed-radix carry and finite approximate interconversion were studied by Barrett et al. [Barrett et al. (2005)](https://doi.org/10.1103/PhysRevA.71.022101). Bodor, Kálmán and Koniorczyk [Bodor, Kálmán and Koniorczyk (2022)](https://arxiv.org/abs/2201.09554v2) proved exact finite-expected interconversion of the two-input extremal modular family using crossed queries. Their Section IV asks about exact interconversion without a crossed wiring and useful three-box protocols whose order depends on earlier outputs. Their binary-to-ternary mean $8/3$ is prior; we neither claim it as new nor conflate their interconversion with the classical sampling problem.

A complementary result in the same research notebook gives the exact criterion for a predetermined common definite order of heterogeneous modular resources $q_0,q_1,\ldots$: simulation of the mod-$d$ target is possible in that order if and only if $d$ divides some initial product $\prod_{j<n}q_j$, even allowing arbitrary ordinary tapes and unbounded-in-advance almost-sure stopping. In particular a non-dyadic target cannot be realized from binary PR resources in a common fixed order. The one-sided adaptive construction here uses variable orders while Bob has no adaptive input dependence. It is important not to identify this statement with an indefinite quantum causal process.

The asked-for three-box phenomenon occurs already at $d=5$. With Alice's external input one, she queries label zero first. If its answer is zero she queries label one next; if its answer is one, the middle join delays label one and she queries label two first. There is no acceptance before depth three. At that depth the five accepted words give simultaneous success probability $5/8$. For a fixed three-box heralded round, fill any still delayed label on the residual branch with input zero and mark that branch failure. Bob supplies $y$ in increasing order; the residual words are then unchanged while the accepted words are permuted within their group. The flags are perfectly synchronized. This is a useful output-dependent-order three-box protocol with an exact mod-5 conditional law. Repeating only the failed rounds gives exact conversion, although its mean is worse than the full optimal procedure. This finite illustration is a mathematical consequence of the construction, not a separate principal formal result.

The formula above was already known for classical uniform sampling. The nonlocal exact attainment, including one-sided output-dependent order, is the content here. A bounded primary literature search found no previous theorem determining the all-target expected PR optimum. No exhaustive historical-priority assertion is made. In particular, nothing here asserts the quantum realizability of PR boxes.

## Verification and scope 

The accompanying Lean source uses actual causal local instruction trees with literal label/input/output traces, the reflected prefix partition, the symbolic alternating cycle, and the product of per-label PR probabilities on compatible actual terminal branches. It proves the invariant, no repeated labels, exact shared stopping depth, unique physical joint terminal branch, exact joint distribution, total accepted mass one, and distinct resource mean. The endpoint is `OptimalModPR.optimal_exact_modular_conversion`. The lower theorem `ordinary_seed_expected_lower_at_input` uses arbitrary ordinary probability-measure tapes; perfect support forces almost-everywhere uniform local marginals and the dyadic chronological halt-count lower bound. Its projection from a general physically valid raw infinite protocol uses the local cylinder argument in Section 2, not a separate Lean implementation of every possible infinite raw wiring. We give both that mathematical bridge and the checked probability model explicitly. The finite explanatory reference script is for readability and is not a substitute for the symbolic proof.

#### Research disclosure.

The research, formal proof, mathematical audits and exposition were produced with assistance from OpenAI Codex agents. This is a grouped companion to the existing finiteness study, not a new count of that result.

## References

- D. E. Knuth and A. C. Yao, *The complexity of nonuniform random number generation*, in *Algorithms and Complexity: New Directions and Recent Results*, Academic Press (1976), 357–428.
- J. Lumbroso, *Optimal discrete uniform generation from coin flips, and applications*, [arXiv:1304.1916](https://arxiv.org/abs/1304.1916) (2013).
- J. Barrett et al., *Nonlocal correlations as an information-theoretic resource*, Phys. Rev. A 71, 022101 (2005), [DOI](https://doi.org/10.1103/PhysRevA.71.022101).
- A. Bodor, O. Kálmán and M. Koniorczyk, *Error-free interconversion of nonlocal boxes*, Phys. Rev. A 106, 012223 (2022), [DOI](https://doi.org/10.1103/PhysRevA.106.012223), [arXiv v2](https://arxiv.org/abs/2201.09554v2).
