# Which picking orders are fair for every Borda profile?

**Jaime Nistal, with Codex.** This note resolves the structural classification
in [Conjecture 4.4 of Anholcer, Bartkowiak, Bosek and Grytczuk](https://arxiv.org/html/2611.41596v1#S4).
They already proved that the displayed orders work and counted them. The
new part is that **there are no others**, for any number of agents at least three.

## Setting and theorem

A word says which of the n agents chooses at each of m turns. Each agent
ranks all goods strictly, assigns scores m through 1, and takes her favorite
remaining good. Values of sets are additive. A word is universal if, for every
such profile, no agent envies another agent's bundle after *any* one good
is removed from the other bundle. Comparisons are between all agents.

Use one-based turn indices. For n ≥ 3:

1. At length 2n, a universal word consists of two permutations. Relabel
   agents so that the second permutation is n, n−1, …, 1. Agent a must
   appear at a position at most a+1 in the first permutation. Conversely
   every word with these properties is universal.
2. At length 2n−1, the universal words are exactly the relabellings of
   n, 1, 2, …, n−1, n−1, …, 2, 1: a singleton picks first; the other
   agents pick once, then once in reverse.

Together with the source's Proposition 4.3, the numbers of labelled words
are respectively n!·2^(n−1) and n!. The formal theorem proves the two
structural equivalences, not a separate enumeration theorem.

## Two preference tests

Label goods by the turns at which they are taken. With the chronological
ranking, the score of turn t is m+1−t. Every sincere observer gets at least
this much at her own turn t: when she chooses, m+1−t goods remain.

For a fixed observer, a ranking can occur exactly when each of her own goods
outranks every later good. Necessity follows from sincerity. Conversely,
give all other agents chronological rankings. Induction over the turns
then realizes exactly the specified picking sequence. This is the admissible
ranking idea in the source's Lemma 2.1.

An empty bundle cannot face any bundle of size at least two: positive
scores give a strict violation. A singleton cannot face a bundle of size
at least three when m ≥ 5. To see the latter, rank the singleton's good
and two of the rival's goods first, in their chronological order, followed
by all other goods in chronological order. This ranking is admissible for
the singleton. Her score is at most m; the two selected rival goods are
each worth at least m−2. Remove some third rival good: the two together
are worth at least 2(m−2)>m.

Finally, suppose an agent owning at least two goods picked some good
*before the observer's first pick*. Move that earlier good to first
place in the observer's chronological ranking. This is admissible; the
scores of *all* her own later goods stay exactly chronological. Deleting a
different rival good retains the promoted score m. Thus her chronological
total must be at least m. For a singleton at position p this forces p=1;
for a pair p<q this forces
`p+q ≤ m+2`. This is the r=1 witness of the source's Corollary 6.2.

## Even length

Let m=2n. Positivity forbids empty bundles because m>n. If there were a
singleton, the average size of two would force a bundle of size at least
three, contradicting the singleton test. Thus everyone picks twice.

For every agent except the first picker, the earlier-rival test gives
p+q≤m+2; the first picker's bound is automatic since p=1 and q≤m.
If an agent first picked at p≥n+1, the second turn would be at q≥n+2,
contradicting p+q≤2n+2. Hence every agent appears within the first n
turns, so both halves are permutations. Relabel the second half in reverse
order: agent a's second turn is q=2n+1−a. The bound becomes p≤a+1.

Conversely, any agent in such a word gets at least 2(m+1)−(p+q)≥m.
After deletion, every rival has only one good, worth at most m. This
proves universality.

## Odd length

Let m=2n−1. All bundles are nonempty; there is a singleton by the average,
and by the singleton test no bundle has more than two goods. The total
forces exactly one singleton. She takes turn 1, since an earlier pair
owner would force her to be at turn 1 anyway. The first pair owner starts
at turn 2, so p+q≤m+2 for that pair automatically. Every other pair has
an earlier pair owner, so the same bound holds for every pair.

The n−1 pairs partition turns 2 through m. The average of their sums p+q
is exactly m+2: the turns form consecutive integers with endpoints 2 and
m. Because no pair exceeds that average, **each** pair has p+q=m+2.
There is just one possible pairing of the remaining turns: 2 pairs with m,
3 with m−1, and so on. This gives the claimed snake.

Conversely, the singleton takes her highest-valued good, worth m, and
each pair gets at least 2(m+1)−(m+2)=m. Any rival bundle after deletion
is empty or a single good worth at most m. This proves universality.

## Formal verification and scope

[Solution.lean](Solution.lean) checks both equivalences for every n≥3.
It also formally counts the labelled universal drafts: n!·2^(n−1) at length 2n and n! at length 2n−1. For the even count, choose the second-half order (n! possibilities). Relative to it, choose a permutation f of zero-based labels satisfying f(i)≤i+1. The first value is 0 or 1. Remove it and reduce the other labels in order: the remaining permutation satisfies the same constraint, and either initial choice can be reconstructed. This gives 2^(n−1) possibilities. In the odd case a choice of ordering of the first n agents determines all remaining turns uniquely. Both parameterizations are verified as bijections in Lean.

The proof uses zero-based positions (the pair bound becomes p+q≤m). The actual
formal fair-draft predicate quantifies over simultaneous bijective
valuations of the m goods onto the integers 1 through m, under sincere
choices at each turn. The ranking witnesses and the bridge from observer
orders to genuine profiles are proved, not additional assumptions.

This establishes the source's conjectured classification at its two named
lengths. It does not assert that fixed drafts work at arbitrary lengths,
or that general additive preferences always admit an EFX allocation.

The current arXiv record was checked on December 2, 2026 (only v1). A bounded exact-title, conjecture-number, arXiv-ID and public proof-index search did not identify a prior resolution of the classification. No independent human review or author endorsement is claimed.
