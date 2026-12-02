module

public import DouaiFanAlgebra
public import EhrhartFormula

@[expose] public section
namespace Douai
open Finset Polynomial
open scoped BigOperators

def JetEq (p q : ℚ[X]) : Prop := ∀ k : ℕ, k<3 → p.coeff k=q.coeff k

theorem jet_refl (p:ℚ[X]) : JetEq p p := fun _ _=>rfl
theorem jet_symm {p q:ℚ[X]} (h:JetEq p q) : JetEq q p := fun k hk=>(h k hk).symm
theorem jet_trans {p q r:ℚ[X]} (h:JetEq p q) (h':JetEq q r) : JetEq p r :=
  fun k hk=>(h k hk).trans (h' k hk)

theorem jet_add {p q r s:ℚ[X]} (h:JetEq p q) (h':JetEq r s) : JetEq (p+r) (q+s) := by
  intro k hk
  rw [coeff_add,coeff_add,h k hk,h' k hk]

theorem jet_mul {p q r s:ℚ[X]} (h:JetEq p q) (h':JetEq r s) : JetEq (p*r) (q*s) := by
  intro k hk
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have has := Finset.mem_antidiagonal.mp hij
  rw [h ij.1 (by omega), h' ij.2 (by omega)]

theorem jet_sum {I:Type*} (s:Finset I) (f g:I→ℚ[X])
    (h:∀ i∈s,JetEq (f i) (g i)) : JetEq (∑ i∈s,f i) (∑ i∈s,g i) := by
  intro k hk
  rw [finsetSum_coeff,finsetSum_coeff]
  exact sum_congr rfl (fun i hi=>h i hi k hk)

theorem jet_prod {I:Type*} (s:Finset I) (f g:I→ℚ[X])
    (h:∀ i∈s,JetEq (f i) (g i)) : JetEq (∏ i∈s,f i) (∏ i∈s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [JetEq]
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact jet_mul (h i (mem_insert_self _ _)) (ih fun j hj=>h j (mem_insert_of_mem hj))

theorem jet_cancel_left {p q r:ℚ[X]} (hp:p.coeff 0≠0) (h:JetEq (p*q) (p*r)) : JetEq q r := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have heq := h k hk
    rw [coeff_mul,coeff_mul] at heq
    let s := Finset.antidiagonal k
    have hmem:(0,k)∈s := by simp [s]
    rw [←sum_erase_add s _ hmem,←sum_erase_add s _ hmem] at heq
    have hsum :
      (∑ ij∈s.erase (0,k),p.coeff ij.1*q.coeff ij.2) =
      (∑ ij∈s.erase (0,k),p.coeff ij.1*r.coeff ij.2) := by
      apply sum_congr rfl
      intro ij hij
      have hparts := mem_erase.mp hij
      have htot:=mem_antidiagonal.mp hparts.2
      have hlt:ij.2<k := by
        by_contra hn
        have he:ij=(0,k) := Prod.ext (by omega) (by omega)
        exact hparts.1 he
      rw [ih ij.2 hlt (by omega)]
    rw [hsum] at heq
    have hmul : p.coeff 0*q.coeff k=p.coeff 0*r.coeff k := by linarith
    exact mul_left_cancel₀ hp hmul

noncomputable def normalDen (b:ℕ) : ℚ[X] := ∑ j∈range b,((1:ℚ[X])-X)^j

theorem X_mul_normalDen (b:ℕ) : X*normalDen b=1-((1:ℚ[X])-X)^b := by
  have he:=geom_sum_mul_neg ((1:ℚ[X])-X) b
  rw [show (1:ℚ[X])-(1-X)=X by ring,mul_comm] at he
  exact he

theorem normalDen_coeff_zero (b:ℕ) : (normalDen b).coeff 0=(b:ℚ) := by
  rw [coeff_zero_eq_eval_zero]
  change Polynomial.evalRingHom (0:ℚ) (normalDen b) = _
  unfold normalDen
  rw [map_sum]
  simp

theorem factor_jet (b:ℕ) (hb:b≠0) :
    JetEq (normalDen b*normalizedJet b) (((1:ℚ[X])-X)^b) := by
  intro k hk
  have h:=normalized_factor_jet b hb (k+1) (by omega)
  rw [←X_mul_normalDen,mul_assoc,←mul_sub,coeff_X_mul,coeff_sub] at h
  exact sub_eq_zero.mp h

theorem prod_normalDen_nonzero {I:Type*} (s:Finset I) (b:I→ℕ) (hb:∀ i∈s,b i≠0) :
    (∏ i∈s,normalDen (b i)).coeff 0≠0 := by
  rw [coeff_zero_eq_eval_zero,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [←coeff_zero_eq_eval_zero,normalDen_coeff_zero]
  exact_mod_cast hb i hi

theorem face_factor {I:Type*} [DecidableEq I] (s f:Finset I) (hsub:f⊆s)
    (b:I→ℕ) :
    (∏ i∈s,if i∈f then ((1:ℚ[X])-X)^(b i) else 1-((1:ℚ[X])-X)^(b i)) =
      X^(s.card-f.card) * ((∏ i∈f,((1:ℚ[X])-X)^(b i))*
      (∏ i∈s\f,normalDen (b i))) := by
  rw [Finset.prod_ite]
  have hf:s.filter (·∈f)=f := by ext i; simp only [mem_filter]; exact ⟨fun h=>h.2,fun h=>⟨hsub h,h⟩⟩
  have hf':s.filter (·∉f)=s\f := by ext i; simp
  rw [hf,hf']
  simp_rw [←X_mul_normalDen]
  rw [prod_mul_distrib,prod_const,card_sdiff_of_subset hsub]
  ring

theorem face_jet {I:Type*} [DecidableEq I] (s f:Finset I) (hsub:f⊆s)
    (b:I→ℕ) (hb:∀ i∈s,b i≠0) :
    JetEq ((∏ i∈s,normalDen (b i))*coneJet f b)
      ((∏ i∈f,((1:ℚ[X])-X)^(b i))*(∏ i∈s\f,normalDen (b i))) := by
  unfold coneJet
  have hden := prod_sdiff (f:=fun i=>normalDen (b i)) hsub
  rw [←hden]
  have he :
      ((∏ i∈s\f,normalDen (b i))*(∏ i∈f,normalDen (b i)))*(∏ i∈f,normalizedJet (b i)) =
      (∏ i∈f,(normalDen (b i)*normalizedJet (b i)))*(∏ i∈s\f,normalDen (b i)) := by
    rw [prod_mul_distrib]
    ring
  rw [he]
  apply jet_mul _ (jet_refl _)
  exact jet_prod _ _ _ (fun i hi=>factor_jet _ (hb i (hsub hi)))

noncomputable def allFaceJet {I:Type*} (faces:Finset (Finset I)) (d:ℕ) (b:I→ℕ) : ℚ[X] :=
  ∑ f∈faces, X^(d-f.card)*coneJet f b

/-- The exact cleared polynomial identity implies equality through quadratic
order of the numerator evaluated at (1-X) and the actual stratum jet sum. -/
theorem cleared_formula_jet {I:Type*} [DecidableEq I] (s:Finset I) (faces:Finset (Finset I))
    (d:ℕ) (b:I→ℕ) (hb:∀ i∈s,b i≠0) (hf:∀ f∈faces,f⊆s ∧ f.card≤d)
    (H:ℚ[X]) (hEq:(∏ i∈s,(1-(X:ℚ[X])^(b i)))*H=(1-X)^d*
      (∑ f∈faces,∏ i∈s,if i∈f then X^(b i) else 1-X^(b i))) :
    JetEq (H.comp (1-X)) (allFaceJet faces d b) := by
  classical
  let φ:=Polynomial.compRingHom ((1:ℚ[X])-X)
  have he:=congrArg φ hEq
  simp only [map_mul,map_prod,map_sub,map_one,map_pow,map_sum] at he
  have hX:φ X=1-X:=X_comp
  rw [hX,show (1:ℚ[X])-(1-X)=X by ring] at he
  have hmap : ∀ f:Finset I, ∀ i:I,
      φ (if i∈f then (X:ℚ[X])^(b i) else 1-X^(b i)) =
        if i∈f then ((1:ℚ[X])-X)^(b i) else 1-((1:ℚ[X])-X)^(b i) := by
    intro f i
    split <;> simp [hX,map_pow,map_sub]
  simp_rw [hmap] at he
  have hden :
      (∏ i∈s,(1-((1:ℚ[X])-X)^(b i))) =
      X^s.card * (∏ i∈s,normalDen (b i)) := by
    simp_rw [←X_mul_normalDen]
    rw [prod_mul_distrib,prod_const]
  rw [hden,mul_assoc,mul_sum] at he
  have hnum :
      (∑ f∈faces,(X:ℚ[X])^d * ∏ i∈s,if i∈f then ((1:ℚ[X])-X)^(b i) else 1-((1:ℚ[X])-X)^(b i)) =
      X^s.card * (∑ f∈faces, X^(d-f.card)*
        ((∏ i∈f,((1:ℚ[X])-X)^(b i))*(∏ i∈s\f,normalDen (b i)))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro f hfm
    obtain ⟨hsub,hcard⟩ := hf f hfm
    have hc:f.card≤s.card:=card_le_card hsub
    rw [face_factor s f hsub b]
    simp only [←mul_assoc,←pow_add]
    have hexp : d+(s.card-f.card)=s.card+(d-f.card) := by omega
    rw [hexp]
  rw [hnum] at he
  have hx:(X:ℚ[X])^s.card≠0:=pow_ne_zero _ X_ne_zero
  have he' := mul_left_cancel₀ hx he
  apply jet_cancel_left (prod_normalDen_nonzero s b hb)
  change JetEq ((∏ i∈s,normalDen (b i))*φ H) _
  rw [he',allFaceJet,mul_sum]
  apply jet_sum _ _ _
  intro f hfm
  have hsub := (hf f hfm).1
  have hh := jet_mul (jet_refl (X^(d-f.card))) (face_jet s f hsub b hb)
  -- Rearrange factors so the common denominator sits beside the cone jet.
  rw [mul_left_comm (∏ i∈s,normalDen (b i))]
  exact jet_symm hh

#print axioms cleared_formula_jet
end Douai

