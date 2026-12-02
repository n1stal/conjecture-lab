module
public import FreeBasis
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharZero K]

theorem basis_linearIndependent (chain:Bool):LinearIndependent (S K) (basisVec (K:=K) chain) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let A := (univ:Finset (Fin 4)).filter (fun j=>g j≠0)
  have hA:A.Nonempty:=⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let m := A.min' hA
  have hm:m∈A:=min'_mem A hA
  have hm0:g m≠0 := (mem_filter.mp hm).2
  have hrow:=congrFun hg m
  have hs : (∑ j:Fin 4,g j • basisVec chain j) m = ∑ j:Fin 4,g j * basisVec chain j m := by
    exact Finset.sum_apply m (univ:Finset (Fin 4)) (fun j=>g j • basisVec chain j)
  rw [hs] at hrow
  change _ = 0 at hrow
  rw [sum_eq_single m] at hrow
  · exact (mul_ne_zero hm0 (diag_nonzero chain m)) hrow
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt|hgt
    · have hj0:g j=0 := by
        by_contra hj0
        have hjA:j∈A:=mem_filter.mpr ⟨mem_univ _,hj0⟩
        have hu:m ≤ j:=min'_le A j hjA
        exact (not_le_of_gt hlt) hu
      simp [hj0]
    · rw [basis_upper_zero chain j m hgt,mul_zero]
  · intro hm'
    exact False.elim (hm' (mem_univ _))

def prefixZero (z:Vectors K)(k:ℕ):Prop := ∀ i:Fin 4,i.val < k→z i=0

theorem strip_pivot (chain:Bool)(z:Vectors K)(hz:logarithmic chain z)(i:Fin 4)(h:prefixZero z i.val):
    ∃ c:S K,logarithmic chain (z-c•basisVec chain i) ∧ prefixZero (z-c•basisVec chain i) (i.val+1) := by
  obtain ⟨c,hc⟩:=log_dvd_diag chain z hz i (fun j hj=>h j hj)
  refine ⟨c,(logModule chain).sub_mem hz ((logModule chain).smul_mem c (basis_log chain i)),?_⟩
  intro j hj
  have hj':j.val ≤ i.val:=by omega
  by_cases he:j=i
  · subst j
    change z i-c*basisVec chain i i=0
    rw [hc]; ring
  · have hl:j < i:=by
      have hn:j.val≠i.val:=fun h=>he (Fin.ext h)
      omega
    change z j-c*basisVec chain i j=0
    rw [basis_upper_zero chain i j hl,h j hl,mul_zero,sub_zero]

theorem basis_span (chain:Bool):span (S K) (Set.range (basisVec (K:=K) chain))=logModule chain := by
  apply le_antisymm
  · exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact basis_log chain i)
  · intro z hz
    have aux : ∀ n:ℕ,n ≤ 4→∀ y:Vectors K,logarithmic chain y→prefixZero y (4-n)→
        y∈span (S K) (Set.range (basisVec (K:=K) chain)) := by
      intro n
      induction n with
      | zero =>
        intro _ y _ hp
        have he:y=0:=by funext i; exact hp i (by omega)
        rw [he]; exact zero_mem _
      | succ n ih =>
        intro hn y hy hp
        let i:Fin 4:=⟨4-(n+1),by omega⟩
        obtain ⟨c,hlog,hpre⟩:=strip_pivot chain y hy i hp
        have heq:i.val+1=4-n:=by dsimp [i]; omega
        rw [heq] at hpre
        have hm := ih (by omega) _ hlog hpre
        have hb : basisVec (K:=K) chain i∈span (S K) (Set.range (basisVec (K:=K) chain)) := subset_span ⟨i,rfl⟩
        have hs: y-c•basisVec chain i+c•basisVec chain i∈span (S K) (Set.range (basisVec (K:=K) chain)) :=
          add_mem hm (smul_mem _ c hb)
        rwa [sub_add_cancel] at hs
    exact aux 4 (by decide) z hz (by intro i hi; omega)

/-- Actual free logarithmic module with a homogeneous basis of degrees 1,2,2,2. -/
theorem free_exponents (chain:Bool):
    LinearIndependent (S K) (basisVec (K:=K) chain) ∧
    span (S K) (Set.range (basisVec (K:=K) chain))=logModule chain ∧
    (∀ i j:Fin 4,(basisVec (K:=K) chain i j).IsHomogeneous (degreeVec i)) :=
  ⟨basis_linearIndependent chain,basis_span chain,basis_homogeneous chain⟩

#print axioms free_exponents
end
end LWWFree
