# Which Borda drafts are always fair?

Lean proof of both directions of [Conjecture 4.4](https://arxiv.org/html/2611.41596v1#S4)
of Anholcer, Bartkowiak, Bosek and Grytczuk, for every number of agents at
least three. See [the written proof](PROOF.md). This is a classification of
**fixed picking orders** for a specified preference model, not a resolution of
general EFX allocation.

- `Borda.lean`: finite drafts, observer-admissible orders and Borda scores.
- `Profiles.lean`: equivalence with simultaneous, genuinely bijective
  positive-Borda valuations and sincere choices at every turn.
- `Witnesses.lean`: necessary tests, adversarial profiles and sufficiency.
- `Classification.lean`: first-round and position-sum classification.
- `Counting.lean`, `Labelled.lean`, `OddLabelled.lean`: exact labelled-word enumerations via bijections.
- `Solution.lean`: both equivalences and both exact counts.
- `Challenge.lean`: comparator reference, containing the two intentional
  placeholders for the statement. The solution does not import it.

With the pinned toolchain and Mathlib:

```sh
lake exe cache get
lake build Solution
lake env lean -DwarningAsError=true Solution.lean
```

The solution theorems `Borda.Draft.conjecture_4_4` and `Borda.Draft.conjecture_4_4_counts` use only
`propext`, `Classical.choice`, and `Quot.sound`.
