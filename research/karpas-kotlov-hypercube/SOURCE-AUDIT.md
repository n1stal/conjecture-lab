# Exact fresh replay and literal source audit

All six source modules passed Lean 4.36.0 with warnings treated as errors, against pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The fresh replay used a new empty output directory and the copied source; all six object hashes are identical to the staged check. No source contains an axiom/constant/opaque declaration, sorry, admit, or native_decide.

|Module|SHA-256 source|SHA-256 both objects|
|---|---|---|
|KotlovCube|`6a7b78113f846663d0dfea8f7c069ba96b7759f720ed1f1becc198a13786eddb`|`e3c73f038a7951ca723593115fffa36ab6ed32a26b8790920ce0e1951ecb6c89`|
|KotlovClifford|`362d491fdf22ac656723014beccf11b2754639864a07663e551320d14deb218c`|`ca1b4f4b97c2decf1f427a74b601c432ca64e03e565e06ce36a8e51157a0a36f`|
|KotlovWords|`9509ab58f4478690190df86579fcf51bffcefeb3b3d80662c748fcbc80579c58`|`3c42c1a8d558a67ae53fe3e32c93975eb2c81cf7f0947f8685d43c596cafb25d`|
|KotlovConfinement|`17c2482c69ece228fb5d309752751f863571aa491947e3234511bce00b2efbe6`|`0cdc238ae3c4c4cdd23be490d3ed7211da0e54729401fc4653ed6208329fe968`|
|KotlovGeneric|`61468d7b3e3bf6f1314767afa667d7d944939bced2be8cbc97b56307f0c24be1`|`999df788b55af78d441b18f5eee513bc6a2184bb2796da06830a9aea8dd6543f`|
|KotlovFinal|`9f13907dd45365ff36c72653a29882a6b6020774ff04f4de8694493f0722ba74`|`2bed8ae69d84e7a7d37ab9ffd8d664c0789c51383abe5744a0c6199dd4968ddb`|

The reachable local dependency graph contains 6 modules and 6 edges, with 20 direct distinct official Mathlib imports.

## Literal endpoint

```lean
theorem karpas_first_kotlov_generalization (n k : ℕ)
    (hn : k<n) (hk : 1≤k) (S : Finset (Vertex n))
    (hS : S.card < 2^(n-k)) :
    ∃ x∈Sᶜ, ∀ J : Finset (Fin n), J.card=k →
      ∃ z : Vertex n, ∀ I : Finset (Fin n), I⊆J →
        flipSet I z ∈ component Sᶜ x
```

Vertex n is Fin n → Bool. flipSet toggles exactly the selected coordinate set. component is the filter of undeleted vertices reachable by the reflexive-transitive closure of genuine one-coordinate edges from the indicated surviving anchor. HasDirection enumerates k distinct coordinates by an embedding and then every actual subset of them; direction_as_set converts this to all actual k-member Finsets. The endpoint does not assume an abstract operator, graph property, missing-orientation witness or external theorem beyond pinned Mathlib.

Both final axiom lines:

```text
'KotlovOrientation.karpas_first_kotlov_generalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotlovOrientation.all_orientations_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Two independent internal mathematical audits checked the exact first MO conjecture and each proof step: signed permutations and diagonal specialization, simultaneous nonzero polynomial product, strict dimension count, norm confinement without assuming cancellation absent, and suffix-closed induction. They found no gap. The original question was unanswered when accessed; targeted principal-source searches found no subsequent exact resolution. The prior-work review is bounded, not a guarantee of priority. The stronger second conjecture is not established.
