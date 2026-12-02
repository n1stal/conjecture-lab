module
public import QuantumOriginal

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
variable {d:ℕ}

def SlackGood (O:DotIso (Site d)) (e:ℕ) : Prop :=
  ∀ i T,min d T.card≤projRank O i T+e

def slackProjBad (O:DotIso (Site d)) (e:ℕ) (i:Fin 3) (T:Finset (Site d)) : Prop :=
  ¬ min d T.card≤projRank O i T+e

def slackProjectionExp (d e:ℕ) : ℕ := 2*d*d+d-e^2+imgFiberExp d

def RadicalBad (O:DotIso (Site d)) (e l:ℕ)
    (m:Setting (Site d)) (i j:Fin 3) : Prop :=
  i≠j ∧ (changed m i).card≤2*d ∧ SlackGood O e ∧
  l≤Module.finrank K (LinearMap.ker (compression O i j (changed m i) (typeClass m j)))

def RadicalGood (O:DotIso (Site d)) (e l:ℕ) : Prop :=
  ∀ m i j,¬ RadicalBad O e l m i j

theorem slack_bad_intersect (O:DotIso (Site d)) (e:ℕ) (i:Fin 3) (T:Finset (Site d))
    (h:slackProjBad O e i T) :
    d-min d T.card+e≤Module.finrank K
      (imageBlock O i⊓supportSpace Tᶜ : Submodule K (Vec (Site d))) := by
  have hr:=rank_restrict_inf (imageBlock O i) T
  change projRank O i T+Module.finrank K (imageBlock O i⊓supportSpace Tᶜ : Submodule K (Vec (Site d)))=
    Module.finrank K (imageBlock O i) at hr
  rw [imageBlock_finrank] at hr
  unfold slackProjBad at h
  omega

theorem intersection_exp_slack (d e t s:ℕ) (ht:t≤3*d) (hsd:s≤d)
    (hsU:s≤3*d-t) (hs:d-min d t+e≤s) :
    s*(3*d-t-s)+s+(d-s)*(3*d-d)+(d-s)≤2*d*d+d-e^2 := by
  have hw:e≤s:=by omega
  have hts:d+e≤t+s:=by omega
  have hineq:e*e≤s*(t+s-d):=Nat.mul_le_mul hw (by omega)
  have ht' : 3*d-t-s+s+t=3*d:=by omega
  have hs' : d-s+s=d:=by omega
  have ht'' : 3*d-d=2*d:=by omega
  have htd:t+s-d+d=t+s:=by omega
  have hgeom:s*(3*d-t-s)+s+(d-s)*(3*d-d)+(d-s)+s*(t+s-d)=2*d*d+d := by
    rw [ht'']
    nlinarith [congrArg (fun k:ℕ=>s*k) ht',congrArg (fun k:ℕ=>2*d*k) hs',
      congrArg (fun k:ℕ=>s*k) htd]
  simpa [pow_two] using (show s*(3*d-t-s)+s+(d-s)*(3*d-d)+(d-s)≤2*d*d+d-e*e by omega)

theorem slack_projection_event_count (e:ℕ) (i:Fin 3) (T:Finset (Site d)) :
    Nat.card {O:DotIso (Site d) // slackProjBad O e i T}≤2^(slackProjectionExp d e) := by
  classical
  let A := {O:DotIso (Site d) // slackProjBad O e i T}
  by_cases hA:Nonempty A
  · let O₀:=Classical.choice hA
    let s:=d-min d T.card+e
    let U:=supportSpace Tᶜ
    have hbound:=slack_bad_intersect O₀.val e i T O₀.property
    have hsd:s≤d := hbound.trans ((Submodule.finrank_mono inf_le_left).trans_eq (imageBlock_finrank O₀.val i))
    have hsU:s≤Module.finrank K U:=hbound.trans (Submodule.finrank_mono inf_le_right)
    have ht:T.card≤3*d:=by simpa [Site] using card_le_univ T
    let B:Type _ := {C:DimSpace (Vec (Site d)) d //
      s≤Module.finrank K (C.val⊓U : Submodule K (Vec (Site d)))}
    let f:A→B:=fun O=>⟨⟨imageBlock O.val i,imageBlock_finrank O.val i⟩,
      slack_bad_intersect O.val e i T O.property⟩
    have hfib:∀ C:B,Nat.card {O:A // f O=C}≤2^(imgFiberExp d) := by
      intro C
      let g:{O:A // f O=C}→{O:DotIso (Site d) // imageBlock O i=C.val.val}:=fun O=>⟨O.val.val,
        congrArg (fun c:B=>c.val.val) O.property⟩
      have hi:Function.Injective g:=by
        intro O O' h
        have he:O.val.val=O'.val.val:=congrArg (fun x:{O:DotIso (Site d) // imageBlock O i=C.val.val}=>x.val) h
        exact Subtype.ext (Subtype.ext he)
      exact (Nat.card_le_card_of_injective g hi).trans (imageBlock_fiber_le i _)
    have hcount:=card_fiber_le f (2^(imgFiberExp d)) hfib
    have hB:=intersection_count_upper U d s hsd hsU (by rw [ambient_rank];omega)
    rw [support_finrank,card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hB hsU
    rw [ambient_rank] at hB
    have he:=intersection_exp_slack d e T.card s ht hsd hsU (by rfl)
    have hb':Nat.card B≤2^(2*d*d+d-e^2):=hB.trans (Nat.pow_le_pow_right (by decide) he)
    exact hcount.trans (by unfold slackProjectionExp;rw [pow_add];exact Nat.mul_le_mul_right _ hb')
  · have hzero:Nat.card A=0:=Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hA))
    change Nat.card A≤_
    simp [hzero]

theorem test_remainder_small (O:DotIso (Site d)) (e l:ℕ) (he:SlackGood O e)
    (hl:RadicalGood O e l) (m:Setting (Site d)) (i:Fin 3) (hi:(changed m i).card≤2*d) :
    Module.finrank K (LinearMap.range (rem O m i))<l := by
  obtain ⟨j,hij⟩:=exists_other i
  rw [rem_range_eq O m i j hij]
  by_contra hn
  exact hl m i j ⟨hij,hi,he,by omega⟩

theorem test_far_dim (O:DotIso (Site d)) (e l:ℕ) (he:SlackGood O e)
    (hl:RadicalGood O e l) (m:Setting (Site d)) (i:Fin 3)
    (hi:(changed m i).card≤2*d) (hfar:d≤(changed m i).card) :
    Module.finrank K (test O m)<l+e := by
  have hr:=test_remainder_small O e l he hl m i hi
  have hk:=rem_ker_dim O m i
  have hdim:=LinearMap.finrank_range_add_finrank_ker (rem O m i)
  have hp:=he i (changed m i)
  rw [min_eq_left hfar] at hp
  omega

end
end QuantumCover
