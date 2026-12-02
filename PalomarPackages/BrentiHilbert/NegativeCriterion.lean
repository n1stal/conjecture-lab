module
public import InitialResidual
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
open Polynomial Finset
namespace BrentiHilbert

theorem B_eq_shift (d : ℕ) (s : ℤ) :
    B d s=shift (FMPAlgebra.chooseP 0 d) (d+s) := by
  apply FMPAlgebra.eval_nat_ext
  intro t
  simp only [B,shift,eval_comp,eval_X,eval_add,eval_C,FMPAlgebra.chooseP_eval,Int.cast_add,
    Int.cast_natCast,Int.cast_zero,add_zero]

theorem shift_deg (P : ℚ[X]) (a : ℤ) : (shift P a).natDegree=P.natDegree := by
  unfold shift
  rw [natDegree_comp,natDegree_X_add_C,mul_one]

theorem shift_lc (P : ℚ[X]) (a : ℤ) :
    (shift P a).leadingCoeff=P.leadingCoeff := by
  unfold shift
  rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),leadingCoeff_X_add_C,one_pow,mul_one]

theorem shift_coeff_of_deg_le (P : ℚ[X]) (a : ℤ) (d : ℕ) (h : P.natDegree≤d) :
    (shift P a).coeff d=P.coeff d := by
  rcases eq_or_lt_of_le h with he|hlt
  · rw [← he,← shift_deg P a,coeff_natDegree,shift_lc,shift_deg,coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt hlt,coeff_eq_zero_of_natDegree_lt]
    rw [shift_deg]
    exact hlt

theorem B_deg (d : ℕ) (s : ℤ) : (B d s).natDegree=d := by
  rw [B_eq_shift,shift_deg,FMPAlgebra.chooseP_natDegree]

theorem B_top_coeff (d : ℕ) (s : ℤ) :
    (B d s).coeff d=(d.factorial:ℚ)⁻¹ := by
  have h:=congrArg leadingCoeff (FMPAlgebra.chooseP_scaled d)
  rw [leadingCoeff_mul,leadingCoeff_C,(monic_descPochhammer ℚ d).leadingCoeff] at h
  have hf : (d.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hc:=coeff_natDegree (p:=B d s)
  rw [B_deg] at hc
  rw [hc,B_eq_shift,shift_lc]
  rw [inv_eq_one_div]
  apply (eq_div_iff hf).mpr
  rwa [mul_comm]

theorem B_coeff_above (d j : ℕ) (s : ℤ) (h : d<j) : (B d s).coeff j=0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [B_deg]
  exact h

theorem top_deg_le (d a : ℕ) : (top d a).natDegree≤d := by
  unfold top
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [B_deg]

theorem HilbertAt_deg_le {d : ℕ} {P : ℚ[X]} (h : HilbertAt d P) : P.natDegree≤d := by
  induction d generalizing P with
  | zero =>
    obtain ⟨a,rfl⟩:=h
    simp
  | succ d ih =>
    obtain ⟨a,R,hR,rfl⟩:=h
    apply le_trans (natDegree_add_le _ _)
    apply max_le
    · exact top_deg_le _ _
    · rw [shift_deg]
      exact le_trans (ih hR) (by omega)

theorem top_coeff (d a : ℕ) :
    (top d a).coeff d=(a:ℚ)*(d.factorial:ℚ)⁻¹ := by
  simp [top,B_top_coeff,nsmul_eq_mul]

theorem HilbertAt_high_nonneg {d : ℕ} {P : ℚ[X]} (h : HilbertAt d P) : 0≤P.coeff d := by
  cases d with
  | zero =>
    obtain ⟨a,rfl⟩:=h
    simp
  | succ d =>
    obtain ⟨a,R,hR,rfl⟩:=h
    have hd:=HilbertAt_deg_le hR
    rw [coeff_add,top_coeff,coeff_eq_zero_of_natDegree_lt,add_zero]
    · positivity
    · rw [shift_deg]
      omega

theorem descent_top_coeff (d : ℕ) {m : ℕ} (u : Fin m→ℕ) :
    (descentPoly d u).coeff d=(m:ℚ)*(d.factorial:ℚ)⁻¹ := by
  simp [descentPoly,B_top_coeff,nsmul_eq_mul]

theorem below_diff_coeff (d : ℕ) {m : ℕ} (u : Fin m→ℕ) :
    (descentPoly (d+1) u-top (d+1) m).coeff d=
       ((Fintype.card (Tri m):ℚ)-(↑(∑ i:Fin m,u i):ℚ))*(d.factorial:ℚ)⁻¹ := by
  unfold descentPoly top
  have hb : ∀ a:ℕ,B (d+1) (-(a:ℤ))=B (d+1) 0-∑ j∈range a,B d (-(j:ℤ)) := by
    intro a
    have h := B_diff_down d 0 a
    simp only [zero_sub] at h
    exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp h).symm)
  rw [sum_congr rfl (fun i _=>hb (u i)),sum_congr rfl (fun i _=>hb i)]
  simp [sum_sub_distrib,nsmul_eq_mul,B_top_coeff]
  rw [← sum_mul, ← sum_mul]
  rw [show (∑ x:Fin m,(x.val:ℚ))=∑ i∈range m,(i:ℚ)
      from Fin.sum_univ_eq_sum_range (fun i:ℕ=>(i:ℚ)) m]
  ring

theorem large_descents_not_hilbert (d : ℕ) {m : ℕ} (u : Fin m→ℕ)
    (h : Fintype.card (Tri m)<∑ i:Fin m,u i) :
    ¬HilbertAt (d+1) (descentPoly (d+1) u) := by
  intro H
  obtain ⟨a,R,hR,hP⟩:=H
  have hdeg:=HilbertAt_deg_le hR
  have hh:=congrArg (fun P:ℚ[X]=>P.coeff (d+1)) hP
  rw [descent_top_coeff,coeff_add,top_coeff,coeff_eq_zero_of_natDegree_lt,add_zero] at hh
  · have hn : ((d+1).factorial:ℚ)⁻¹≠0 := by positivity
    have he : (m:ℚ)=a := mul_right_cancel₀ hn hh
    have hm:m=a := by exact_mod_cast he
    subst a
    have hx : descentPoly (d+1) u-top (d+1) m=shift R (-(m:ℤ)) := by rw [hP]; ring
    have hy:=congrArg (fun P:ℚ[X]=>P.coeff d) hx
    rw [below_diff_coeff,shift_coeff_of_deg_le R _ d hdeg] at hy
    have hneg : (((Fintype.card (Tri m):ℚ)-(↑(∑ i:Fin m,u i):ℚ))*(d.factorial:ℚ)⁻¹)<0 := by
      apply mul_neg_of_neg_of_pos
      · exact sub_neg.mpr (by exact_mod_cast h)
      · positivity
    exact (not_lt_of_ge (HilbertAt_high_nonneg hR)) (hy ▸ hneg)
  · rw [shift_deg]
    omega

#print axioms large_descents_not_hilbert
end BrentiHilbert
