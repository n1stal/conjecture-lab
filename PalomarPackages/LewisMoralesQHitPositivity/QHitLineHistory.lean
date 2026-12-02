module
public import QHitLineStep
@[expose] public section
namespace QHit
open Finset Polynomial Classical
open scoped BigOperators
noncomputable section

def commonScale (q m n:ℕ):ℚ :=
  (∏j∈range m, ((q:ℚ)^n-(q:ℚ)^j))/((q:ℚ)-1)^m

theorem commonScale_succ {q m n:ℕ} (hq:1<q)(hn:0<n) :
    commonScale q (m+1) n*((q:ℚ)-1) =
      ((q:ℚ)^n-1)*(q:ℚ)^m*commonScale q m (n-1) := by
  have hq1 : (q:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega:q≠1))
  have hp : (∏ j∈range m, ((q:ℚ)^n-(q:ℚ)^(j+1))) =
       (q:ℚ)^m*(∏ j∈range m, ((q:ℚ)^(n-1)-(q:ℚ)^j)) := by
    calc
      _ = ∏ j∈range m, (q:ℚ)*((q:ℚ)^(n-1)-(q:ℚ)^j) := by
        apply prod_congr rfl
        intro j _
        nth_rw 1 [←show n-1+1=n by omega]
        rw [pow_succ,pow_succ]
        ring
      _ = _ := by rw [prod_mul_distrib,prod_const,card_range]
  unfold commonScale
  rw [prod_range_succ',pow_zero,hp,pow_succ]
  field_simp

variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

def scaledHit {m:ℕ} (U:Fin m→Submodule K V):ℚ[X] :=
  C (commonScale (Fintype.card K) m (Module.finrank K V))*rowPoly U

def lineHistoryTerm {m:ℕ} (U:Fin (m+1)→Submodule K V)(L:ProjectiveLine K V):ℚ[X] :=
  letI := lineQuotFintype L.val
  let Q := (scaledHit (lineImageRows (tail U) L.val)).comp (C ((Fintype.card K:ℚ)⁻¹)*X)
  C ((Fintype.card K:ℚ)^(containedCount (tail U) L.val)) *
    (if L.val≤U 0 then X*Q else Q)

theorem lineHistoryTerm_eq {m:ℕ} (U:Fin (m+1)→Submodule K V)(L:ProjectiveLine K V):
    C (commonScale (Fintype.card K) m (Module.finrank K V-1)) *
      (if L.val≤U 0 then X*lineQuotientPoly (tail U) L.val else lineQuotientPoly (tail U) L.val) =
        lineHistoryTerm U L := by
  let := lineQuotFintype L.val
  unfold lineHistoryTerm scaledHit
  have hdim : Module.finrank K (V⧸L.val)=Module.finrank K V-1 := by
    have h:=L.val.finrank_quotient_add_finrank
    rw [L.property] at h
    omega
  rw [hdim,lineQuotientPoly_comp_eq (tail U) L.val L.property,mul_comp,C_comp]
  split_ifs <;> ring

/-- Explicit projective-line recursion for the original normalized q-hit count.
  The scalar q^m compensates for the variable rescaling t/q. -/
theorem scaledHit_line_history {m:ℕ} (U:Fin (m+1)→Submodule K V)
    (hm:m<Module.finrank K V) :
    scaledHit U = C ((Fintype.card K:ℚ)^m)*∑ L:ProjectiveLine K V,lineHistoryTerm U L := by
  let q:=Fintype.card K
  let n:=Module.finrank K V
  have hq:1<q:=Fintype.one_lt_card
  have hqden:(q:ℚ)^n-1≠0 := by
    have h:=weight_den_pos (q:=q) (n:=n) (r:=0) hq (by omega)
    simpa only [pow_zero] using h.ne'
  have hCast : ((q-1:ℕ):ℚ)=(q:ℚ)-1 := by exact_mod_cast (Nat.cast_sub (by omega:1≤q))
  apply mul_left_cancel₀ (show C ((q:ℚ)^n-1)≠(0:ℚ[X]) from C_ne_zero.mpr hqden)
  calc
    _ = C (commonScale q (m+1) n) *
        (C ((q:ℚ)^n-1)*rowPoly U) := by
      unfold scaledHit
      change C ((q:ℚ)^n-1)*(C (commonScale q (m+1) n)*rowPoly U)=_
      ring
    _ = C (commonScale q (m+1) n*((q:ℚ)-1)) *
      ∑ L:ProjectiveLine K V, if L.val≤U 0 then X*lineQuotientPoly (tail U) L.val else lineQuotientPoly (tail U) L.val := by
      rw [rowPoly_line_step U hm,nsmul_eq_mul]
      change C (commonScale q (m+1) n) * (((q-1:ℕ):ℚ[X]) * _) = _
      rw [show ((q-1:ℕ):ℚ[X])=C (((q-1:ℕ):ℚ)) by simp,hCast,map_mul]
      ring
    _ = C ((q:ℚ)^n-1)*(C ((q:ℚ)^m)*
        ∑ L:ProjectiveLine K V,C (commonScale q m (n-1)) *
          (if L.val≤U 0 then X*lineQuotientPoly (tail U) L.val else lineQuotientPoly (tail U) L.val)) := by
      rw [commonScale_succ hq (by omega),C_mul,C_mul,←mul_sum]
      ring
    _ = _ := by
      congr 2
      apply sum_congr rfl
      intro L _
      exact lineHistoryTerm_eq U L

#print axioms scaledHit_line_history
end
end QHit
