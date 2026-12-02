# Source and priority audit (2026-12-02)

Original primary source: Rafael Miyazaki, Cosmin Pohoata, Michael Zheng,
Chromatic Polynomial Evaluation Spectra, https://arxiv.org/abs/2512.19600v1,
Section 6, PDF zero-index page 18 (printed page 19), Conjecture 6.1.
The source defines S_n(q) using all n-vertex graphs (unrestricted),
and asks whether |S_n(−1)| is superexponential. Its own main theorem
provides exponential growth even in planar graphs. Section 6
explicitly leaves the superexponential all-graph question open.
Our common clique is allowed, and we make no claim of a superexponential
planar spectrum (indeed the number of unlabelled planar graphs is only
exponential). The unrelated spanning-tree spectrum Conjecture 6.2
is not claimed here.

The authors' current publication pages still point to the December 2025
preprint: https://pohoatza.wordpress.com/research/ and
https://mx-xz.github.io/publications. Searches by exact title, all
authors plus Conjecture 6.1, chromatic evaluation spectrum
superexponential growth, acyclic-orientation spectrum, and
shared-clique/prime-factor constructions produced the source, related
polynomial evaluations, and no matching later solution. MathDB's
matching entry (tag chromatic-polynomials, title "Superexponential
chromatic evaluation spectrum at -1") listed open and zero solutions
at the check. Searches of current results catalogues including
itsdavis, Trureturing, aiXiv, Hexagon, OpenAI math catalogue and
related listings likewise did not locate an exact resolution.
These checks cannot establish exhaustive historical priority.

The elementary combinatorial facts used here are standard: clique
colorings are injections; condition on fixed clique colors,
count each independent pair by removing the diagonal, and multiply
independent choices. The central-binomial prime-power bound is the
classical elementary argument for a weak lower bound on the number
of primes. The Lean proof imports and applies Mathlib's established
exact binomial-factorization inequality, not a new number-theory
result. The new step is the shared-clique pair factor range with
small residue exclusions, enabling a superlinear pool of primes
and (by unique factorization) factorial-scale distinct evaluations.
The earlier equivalence at −1 with acyclic orientation counts is
due to Richard P. Stanley, Acyclic orientations of graphs,
Discrete Math. 5 (1973), 171–178; it is acknowledged, not proved
or assumed for the direct chromatic-polynomial result.

Related source work on the spanning-tree spectrum (Chan–Kontorovich–Pak,
Alon–Bucić–Gishboliner, and the authors' Conjecture 6.2) concerns a
different invariant and does not establish the chromatic spectrum
result. No claim is made to solve that separate conjecture.

Independent source and mathematical audit passed: second worker
checked exact original scope, all palette counts, factor interval,
prime lower and omitted residues, unique factorization and all-n
quantitative proof, and separately searched for earlier results.
No matching prior solution located by either check.
