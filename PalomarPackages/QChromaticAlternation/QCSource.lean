module
public import QCPartPoly
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section
open Finset Function Polynomial
namespace QC
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]

def qcTerm (q:ℝ) (f:V→V) (W:Finset V) : ℝ :=
  if MarkCover W f then (q-1)^(W.card-(parts f).card)/
    (∏ a:PartType f,qInt q (partWeight f a)) else 0

def qChi (q:ℝ) (es:List (Edge V)) : ℝ[X] :=
  Polynomial.C (q^(Fintype.card V)) * (∑ A∈es.toFinset.powerset, Polynomial.C ((-1:ℝ)^A.card) *
    (∑ W:Finset V,Polynomial.C (qcTerm q (finalClass id es A) W)*X^W.card))

theorem qChi_coeff (q:ℝ) (es:List (Edge V)) (j:ℕ) :
    (qChi q es).coeff j=q^Fintype.card V*
      ∑ W:Finset V,if W.card=j then
        ∑ A∈es.toFinset.powerset,(-1:ℝ)^A.card*qcTerm q (finalClass id es A) W else 0 := by
  classical
  unfold qChi
  rw [Polynomial.coeff_C_mul]
  congr 1
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W _
  by_cases hj:W.card=j
  · simp [hj]
  · have hj':j≠W.card:=Ne.symm hj
    simp [hj,hj']

lemma mark_component_eval (q:ℝ) (hq:0<q) (hql:q<1) (t:ℕ) (f:V→V) :
    ∑ W:Finset V,qcTerm q f W*(qInt q t)^W.card =
      ∏ a:PartType f,qInt (q^(partWeight f a)) t := by
  classical
  let x:=qInt q t
  have hsum : (∑ W:Finset V,qcTerm q f W*x^W.card) =
      ∑ W:{W:Finset V // MarkCover W f},
        (q-1)^(W.val.card-(parts f).card)*x^W.val.card/(∏ a:PartType f,qInt q (partWeight f a)) := by
    unfold qcTerm
    simp_rw [ite_mul,zero_mul,div_mul_eq_mul_div]
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (fun _=>by simp) _
  change (∑ W:Finset V,qcTerm q f W*x^W.card)=_
  rw [hsum]
  calc
    _ = ∑ W:{W:Finset V // MarkCover W f}, ∏ a:PartType f,
        (q-1)^((coverChoice f W a).val.card-1)*x^(coverChoice f W a).val.card/
          qInt q (partWeight f a) := by
      apply Finset.sum_congr rfl
      intro W _
      rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum,coverChoice_card,coverChoice_excess]
    _ = ∏ a:PartType f,∑ B:MarkChoice f a,
        (q-1)^(B.val.card-1)*x^B.val.card/qInt q (partWeight f a) :=
      coverChoice_sum_product f (fun a B=>(q-1)^(B.val.card-1)*x^B.val.card/qInt q (partWeight f a))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro a _
      exact part_factor_at_qInt q hq hql t f a

instance {D:Type*} [DecidableEq D] (f:V→V) (g:V→D) : Decidable (Coarser f g) :=
  inferInstanceAs (Decidable (∀ x y, f x=f y → g x=g y))

lemma compatible_finite_sum (q:ℝ) (t:ℕ) (f:V→V) :
    (∑ g:V→Fin t,if Coarser f g then q^(∑v:V,((g v).val+1)) else 0) =
      q^Fintype.card V*∏ a:PartType f,qInt (q^(partWeight f a)) t := by
  classical
  rw [←Finset.sum_filter]
  have hh : (∑ g ∈ univ.filter (fun g:V→Fin t=>Coarser f g),q^(∑v:V,((g v).val+1))) =
      ∑ g:{g:V→Fin t // Coarser f g},q^(∑v:V,((g.val v).val+1)) :=
    Finset.sum_subtype _ (fun _=>by simp) _
  rw [hh]
  calc
    _ = ∑ c:PartType f→Fin t,q^(∑v:V,((c (partOf f v)).val+1)) := by
      exact Fintype.sum_equiv (compatibleEquiv f) _ _ (fun g=>by
        have he:((compatibleEquiv f).symm (compatibleEquiv f g)).val = g.val :=
          congrArg Subtype.val ((compatibleEquiv f).left_inv g)
        change ((compatibleEquiv f g) ∘ partOf f) = g.val at he
        rw [←he]
        rfl)
    _ = ∑ c:PartType f→Fin t,q^Fintype.card V*
        ∏ a:PartType f,(q^(partWeight f a))^(c a).val := by
      apply Finset.sum_congr rfl
      intro c _
      have hs : (∑ v:V,((c (partOf f v)).val+1)) =
        (∑ v:V,(c (partOf f v)).val)+Fintype.card V := by
        simp [Finset.sum_add_distrib]
      rw [hs,pow_add,mul_comm]
      congr 1
      have h := sum_mul_classWeight (fun _ : V=>1) f (fun a=>(c a).val)
      simp only [one_mul,classWeight_one] at h
      rw [h,←Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro a _
      rw [pow_mul]
    _ = _ := by
      rw [←Finset.mul_sum,←Fintype.prod_sum (fun a:PartType f =>fun i:Fin t=>(q^(partWeight f a))^i.val)]
      congr 1
      apply Finset.prod_congr rfl
      intro a _
      rw [Fin.sum_univ_eq_sum_range]
      rfl

lemma final_compatible_iff {D:Type*} (es:List (Edge V)) (A:Finset (Edge V))
    (hA:A⊆es.toFinset) (g:V→D) :
    Coarser (finalClass id es A) g ↔ EdgeCompatible id A g := by
  rw [final_spec]
  constructor
  · rintro ⟨_,h⟩ e he
    exact h e (List.mem_toFinset.mp (hA he)) he
  · intro h
    exact ⟨fun x y he=>congrArg g he,fun e _ he=>h e he⟩

theorem qChi_eval (q:ℝ) (hq:0<q) (hql:q<1) (es:List (Edge V)) (t:ℕ) :
    (qChi q es).eval (qInt q t) =
      ∑ g:V→Fin t,if Proper id es.toFinset g then q^(∑v:V,((g v).val+1)) else 0 := by
  classical
  unfold qChi
  simp only [eval_mul,eval_C,eval_finsetSum,eval_pow,eval_X]
  simp_rw [mark_component_eval q hq hql t]
  rw [Finset.mul_sum]
  calc
    _ = ∑ A∈es.toFinset.powerset,(-1:ℝ)^A.card *
        (∑ g:V→Fin t,if EdgeCompatible id A g then q^(∑v:V,((g v).val+1)) else 0) := by
      apply Finset.sum_congr rfl
      intro A hA
      have hh := compatible_finite_sum q t (finalClass id es A)
      simp_rw [final_compatible_iff es A (mem_powerset.mp hA)] at hh
      rw [hh]
      ring
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      exact signed_bad_subset id es.toFinset g _

#print axioms qChi_coeff
#print axioms qChi_eval
end
end QC
