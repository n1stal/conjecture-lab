module
public import QHitFiberPower
public import Mathlib.Data.Fintype.Sigma
@[expose] public section
namespace QHit
open Finset Polynomial Classical
open scoped BigOperators
noncomputable section
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

abbrev ProjectiveLine (K V:Type*) [hK:Field K] [hV:AddCommGroup V] [hM:Module K V] :=
  {L:Submodule K V // Module.finrank K L=1}

instance lineTypeFinite : Finite (ProjectiveLine K V) := by
  let : Finite (Submodule K V) := Finite.of_injective ((↑) : Submodule K V→Set V) SetLike.coe_injective
  infer_instance

noncomputable instance lineTypeFintype : Fintype (ProjectiveLine K V) := Fintype.ofFinite _

omit [Fintype K] in
theorem line_eq_of_mem {L:ProjectiveLine K V} {v:V} (hv:v≠0) (hm:v∈L.val) :
    line (K:=K) v=L.val := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem v L.val).mpr hm
  · rw [line,finrank_span_singleton hv,L.property]

def lineGroupEquiv : {v:V // v≠0} ≃ Σ L:ProjectiveLine K V,{w:V // w∈L.val ∧ w≠0} where
  toFun x := ⟨⟨line (K:=K) x.val,finrank_span_singleton x.property⟩,
    ⟨x.val, Submodule.subset_span (Set.mem_singleton x.val), x.property⟩⟩
  invFun x := ⟨x.2.val,x.2.property.2⟩
  left_inv x := rfl
  right_inv x := by
    rcases x with ⟨L,w,hw,h0⟩
    have hL := line_eq_of_mem (K:=K) (L:=L) h0 hw
    have hL' : (⟨line (K:=K) w,finrank_span_singleton h0⟩:ProjectiveLine K V)=L :=
      Subtype.ext hL
    apply Sigma.ext hL'
    apply (Subtype.heq_iff_coe_eq ?_).2
    · rfl
    · intro z
      change (z∈line (K:=K) w ∧ z≠0) ↔ (z∈L.val ∧ z≠0)
      rw [hL]

def lineNonzeroEquiv (L:ProjectiveLine K V) : {w:V//w∈L.val∧w≠0} ≃ {w:L.val//w≠0} where
  toFun w := ⟨⟨w.val,w.property.1⟩,fun h=>w.property.2 (congrArg Subtype.val h)⟩
  invFun w := ⟨w.val.val,w.val.property,fun h=>w.property (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem lineNonzeroCard (L:ProjectiveLine K V) :
    Fintype.card {w:V // w∈L.val∧w≠0}=Fintype.card K-1 := by
  classical
  rw [Fintype.card_congr (lineNonzeroEquiv L),Fintype.card_subtype_compl (fun w:L.val=>w=0)]
  have hl : Fintype.card L.val=Fintype.card K := by
    rw [←Nat.card_eq_fintype_card,card_submodule,L.property,pow_one]
  rw [hl]
  simp

theorem sum_line_nonzero {M:Type*} [AddCommMonoid M] (g:Submodule K V→M) :
    (∑ v:V, if v=0 then 0 else g (line v)) =
       (Fintype.card K-1) • (∑ L:ProjectiveLine K V,g L.val) := by
  classical
  calc
    _ = ∑ x:{v:V//v≠0},g (line x.val) := by
      calc
        _ = ∑ v:V, if v≠0 then g (line v) else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv:v=0 <;> simp [hv]
        _ = _ := by
          rw [←Finset.sum_filter (·≠0)]
          exact Finset.sum_subtype _ (fun _=>by simp) (fun v=>g (line v))
    _ = ∑ x:Σ L:ProjectiveLine K V,{w:V//w∈L.val∧w≠0},g x.1.val := by
      exact Fintype.sum_equiv (lineGroupEquiv (K:=K) (V:=V)) _ _ (fun x=>rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const,Finset.card_univ,lineNonzeroCard]
      rw [Finset.smul_sum]

#print axioms sum_line_nonzero
end
end QHit
