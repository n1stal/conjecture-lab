module
public import BE1974OrdinaryDrawsInclude

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 500000

lemma drawProb_repeat_pair_le (P:Finset ℕ) (k:ℕ) (hP:0<harmMass P)
    (i j:Fin k) (p:ℕ) (hp:p∈P) :
    drawProb P k (fun f=>i≠j ∧ f i=p ∧ f j=p)≤drawWeight P p^2 := by
  classical
  by_cases hij:i=j
  · have he : drawProb P k (fun f=>i≠j ∧ f i=p ∧ f j=p)=drawProb P k (fun _=>False) :=
      drawProb_congr (fun _ _=>by simp [hij])
    rw [he,drawProb_empty]
    positivity
  · let K : Finset (Fin k) := {i,j}
    have he : ∀f∈drawSupport P k,(i≠j ∧ f i=p ∧ f j=p)↔∀c∈K,f c=p := by
      intro f hf
      simp [K,hij]
    rw [drawProb_congr he,drawProb_fixed_slots P k hP K (fun _=>p) (fun _ _=>hp)]
    simp [K,hij,pow_two]

lemma drawProb_repeat_le (P:Finset ℕ) (k:ℕ) (hP:0<harmMass P) :
    drawProb P k (fun f=>¬Function.Injective f)≤
      (k:ℝ)^2/(harmMass P)^2*∑p∈P,((p:ℝ)⁻¹)^2 := by
  classical
  let T : Finset ((Fin k×Fin k)×ℕ) := (Finset.univ:Finset (Fin k×Fin k)) ×ˢ P
  let E : (Fin k×Fin k)×ℕ→(Fin k→ℕ)→Prop :=
    fun ijp f=>ijp.1.1≠ijp.1.2 ∧ f ijp.1.1=ijp.2 ∧ f ijp.1.2=ijp.2
  have hcover : ∀f∈drawSupport P k,¬Function.Injective f→∃t∈T,E t f := by
    intro f hf hn
    have hex : ∃i j:Fin k,i≠j∧f i=f j := by
      by_contra h
      apply hn
      intro i j hij
      by_contra hne
      exact h ⟨i,j,hne,hij⟩
    obtain ⟨i,j,hij,he⟩ := hex
    refine ⟨((i,j),f i),?_ ,hij,rfl,he.symm⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_drawSupport.mp hf i⟩
  have hsum : (∑p∈P,drawWeight P p^2)=(∑p∈P,((p:ℝ)⁻¹)^2)/(harmMass P)^2 := by
    simp only [drawWeight,div_eq_mul_inv,mul_pow,inv_pow,←Finset.sum_mul]
  calc
    _ ≤ drawProb P k (fun f=>∃t∈T,E t f) := drawProb_mono hP hcover
    _ ≤ ∑t∈T,drawProb P k (E t) := drawProb_union_le P k hP T E
    _ ≤ ∑t∈T,drawWeight P t.2^2 := by
      apply Finset.sum_le_sum
      intro t ht
      exact drawProb_repeat_pair_le P k hP t.1.1 t.1.2 t.2 (Finset.mem_product.mp ht).2
    _ = (k:ℝ)^2*(∑p∈P,drawWeight P p^2) := by
      unfold T
      rw [Finset.sum_product]
      simp [nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,pow_two]
    _ = _ := by rw [hsum]; ring

/-- A finite union bound, not a distribution conditioned on distinctness. -/
lemma pairProb_no_repeat_lower (P Q:Finset ℕ) (k l:ℕ)
    (hP:0<harmMass P) (hQ:0<harmMass Q) :
    1-pairProb P Q k l (fun f g=>Function.Injective f ∧ Function.Injective g)≤
      (k:ℝ)^2/(harmMass P)^2*(∑p∈P,((p:ℝ)⁻¹)^2)+
      (l:ℝ)^2/(harmMass Q)^2*(∑p∈Q,((p:ℝ)⁻¹)^2) := by
  rw [←pairProb_compl P Q k l hP hQ]
  have he : pairProb P Q k l (fun f g=>¬(Function.Injective f∧Function.Injective g))=
      pairProb P Q k l (fun f g=>¬Function.Injective f∨¬Function.Injective g) := by
    apply pairProb_congr
    intro f hf g hg
    tauto
  rw [he]
  calc
    _ ≤ pairProb P Q k l (fun f _=>¬Function.Injective f)+
        pairProb P Q k l (fun _ g=>¬Function.Injective g) := pairProb_or_le P Q k l hP hQ _ _
    _ = drawProb P k (fun f=>¬Function.Injective f)+drawProb Q l (fun g=>¬Function.Injective g) := by
      rw [pairProb_left P Q k l hQ,pairProb_right P Q k l hP]
    _ ≤ _ := add_le_add (drawProb_repeat_le P k hP) (drawProb_repeat_le Q l hQ)

end BenkoskiErdos1974
