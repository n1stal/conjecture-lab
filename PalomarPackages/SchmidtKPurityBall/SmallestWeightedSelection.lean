module
public import UniformHoleMargin
public import RelativeConeBall

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 700000
variable {K:Type*}[Fintype K][DecidableEq K]

/-- Finite minimizer selection, valid with arbitrary real ties. -/
theorem select_smallest (f:K→ℝ)(k:ℕ)(s:Finset K)(hk:k≤s.card):
    ∃w:Finset K,w⊆s∧w.card=k∧∀i∈w,∀j∈s,j∉w → f i≤f j:=by
  induction k generalizing s with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ k ih =>
    have hs:s.Nonempty:=Finset.card_pos.mp (by omega)
    obtain ⟨p,hp,hmin⟩:=exists_min_image s f hs
    have hk':k≤(s.erase p).card:=by rw [card_erase_of_mem hp];omega
    obtain ⟨w,hws,hwc,hwmin⟩:=ih (s.erase p) hk'
    have hpn:p∉w:=fun e=>(mem_erase.mp (hws e)).1 rfl
    refine ⟨insert p w,?_,?_,?_⟩
    · exact insert_subset_iff.mpr ⟨hp,hws.trans (erase_subset _ _)⟩
    · rw [card_insert_of_notMem hpn,hwc]
    · intro i hi j hj hjw
      rcases mem_insert.mp hi with rfl|hi'
      · exact hmin j hj
      · have hne:j≠p:=fun e=>hjw (mem_insert.mpr (Or.inl e))
        exact hwmin i hi' j (mem_erase.mpr ⟨hne,hj⟩) (fun e=>hjw (mem_insert_of_mem e))

/-- Weighted variational principle for the k smallest entries. Weights
may be arbitrary in [0,1] with total mass exactly k. -/
theorem smallest_weighted_sum (f p:K→ℝ)(w:Finset K)
    (horder:∀i∈w,∀j∉w,f i≤f j)
    (hp:∀i,0≤p i)(hp1:∀i,p i≤1)(ht:∑i,p i=(w.card:ℝ)):
    ∑i∈w,f i≤∑i,f i*p i:=by
  by_cases he:w=∅
  · rw [he,card_empty,Nat.cast_zero] at ht
    have e:∀i,p i=0:=fun i=>(sum_eq_zero_iff_of_nonneg (fun j _=>hp j)).mp ht i (mem_univ _)
    simp [he,e]
  have hn:w.Nonempty:=nonempty_iff_ne_empty.mpr he
  obtain ⟨t,htw,htmax⟩:=exists_max_image w f hn
  have htmin(j:K)(hj:j∈wᶜ):f t≤f j:=horder t htw j (mem_compl.mp hj)
  have bal:(∑i∈w,(1-p i))=∑j∈wᶜ,p j:=by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    rw [←sum_add_sum_compl w] at ht
    linarith
  have h1:(∑i∈w,f i*(1-p i))≤f t*(∑i∈w,(1-p i)):=by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (htmax i hi) (sub_nonneg.mpr (hp1 i))
  have h2:f t*(∑j∈wᶜ,p j)≤∑j∈wᶜ,f j*p j:=by
    rw [Finset.mul_sum]
    exact sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right (htmin j hj) (hp j)
  have e:(∑i∈w,f i*(1-p i))=(∑i∈w,f i)-(∑i∈w,f i*p i):=by
    simp [mul_sub,Finset.sum_sub_distrib]
  rw [e,bal] at h1
  rw [←sum_add_sum_compl w]
  linarith

end
end SchmidtCollar
#print axioms SchmidtCollar.smallest_weighted_sum
