module
public import DecisionModel
public import Solution
@[expose] public section
namespace HypergraphActivities

variable {m : ℕ}

theorem read_prefix (D : DecisionTree m) (h g : HTree m) (i : ℕ)
    (hp : ∀ j < i, ∃ e, (readDecision D h)[j]? = some e ∧
      (readDecision D g)[j]? = some e ∧ h e = g e) :
    (readDecision D h)[i]? = (readDecision D g)[i]? := by
  induction D generalizing i with
  | leaf => rfl
  | node e children ih =>
    cases i with
    | zero => rfl
    | succ k =>
      obtain ⟨f,hf,_,hfg⟩ := hp 0 (Nat.zero_lt_succ k)
      have he : e=f := by simpa [readDecision] using hf
      subst f
      simp only [readDecision,List.getElem?_cons_succ]
      rw [hfg]
      apply ih (g e) k
      intro j hj
      obtain ⟨f,h₁,h₂,h₃⟩ := hp (j+1) (Nat.succ_lt_succ hj)
      simp only [readDecision,List.getElem?_cons_succ] at h₁ h₂
      rw [hfg] at h₁
      exact ⟨f,h₁,h₂,h₃⟩

theorem actual_tree_compatible {n m : ℕ} (G : Graph n m) (D : DecisionTree m)
    (F : HTree m → Equiv.Perm (Fin m)) (hD : decisionOrder G D F) : ctCompatible G F := by
  intro h g hh hg i hp
  have heq := read_prefix D h g i.val (by
    intro j hj
    let jf : Fin m := ⟨j,lt_trans hj i.isLt⟩
    have hjf : jf < i := hj
    obtain ⟨he,hval⟩ := hp jf hjf
    refine ⟨F h jf,hD h hh jf,?_,hval⟩
    rw [he]
    exact hD g hg jf)
  rw [hD h hh i,hD g hg i] at heq
  exact Option.some.inj heq

/-- The literal adaptive-decision-tree formulation of Problem 62 is false, even
if arbitrary integer-indexed branching (and arbitrary unused branches) is allowed. -/
theorem tothmeresz_problem62_no_decision_tree :
    ∃ (G : Graph 5 4) (rot : Dart 5 4 → Dart 5 4) (base : Dart 5 4),
      (incGraph G).Connected ∧ RibbonValid G rot base ∧
      ¬ ∃ (D : DecisionTree 4) (F : HTree 4 → Equiv.Perm (Fin 4)),
        decisionOrder G D F ∧ realizesEmbedding G rot base F := by
  refine ⟨G,rot,base,connected_G,valid_ribbon,?_⟩
  rintro ⟨D,F,hD,hF⟩
  exact no_compatible_order ⟨F,actual_tree_compatible G D F hD,hF⟩

#print axioms tothmeresz_problem62_no_decision_tree
end HypergraphActivities
