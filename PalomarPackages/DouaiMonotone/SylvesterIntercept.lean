module
public import InterceptSupport
public import SharpSylvester

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp Finset Matrix Classical

def sylM (k:ℕ) : ℕ := 2*den (k+1)
def sylD (k:ℕ) (i:Fin (k+2)) : ℕ :=
  if i.val<k+1 then den i.val+1 else sylM k

theorem sylD_regular (k:ℕ) (i:Fin (k+1)) : sylD k i.castSucc=den i.val+1 := by
  simp [sylD,i.isLt]

theorem sylD_last (k:ℕ) : sylD k (Fin.last (k+1))=sylM k := by
  simp [sylD]

theorem sylD_pos (k:ℕ) (i:Fin (k+2)) : 0<sylD k i := by
  unfold sylD
  split
  · omega
  · exact Nat.mul_pos (by norm_num) (den_pos _)

theorem sylD_regular_dvd (k:ℕ) (i:Fin (k+1)) : sylD k i.castSucc∣den (k+1) := by
  rw [sylD_regular]
  have h:(den i.val+1)∣den (i.val+1) := by
    rw [den]
    exact dvd_mul_left _ _
  exact dvd_trans h (den_dvd (by omega))

theorem sylD_dvd (k:ℕ) (i:Fin (k+2)) : sylD k i∣sylM k := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · rw [sylD_last]
  · exact dvd_trans (sylD_regular_dvd k j) (dvd_mul_left _ _)

theorem syl_inv_sum (k:ℕ) :
    (∑ i:Fin (k+2),(sylD k i:ℝ)⁻¹)=1-(sylM k:ℝ)⁻¹ := by
  rw [Fin.sum_univ_castSucc,sylD_last]
  have hh:∑ i:Fin (k+1),(sylD k i.castSucc:ℝ)⁻¹=pref term (k+1) := by
    simp_rw [sylD_regular,Nat.cast_add,Nat.cast_one]
    unfold pref
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _=>by simp [term,one_div])
  rw [hh,term_pref]
  unfold sylM
  push_cast
  have hK:0<(den (k+1):ℝ):=by exact_mod_cast den_pos (k+1)
  field_simp
  ring

theorem syl_sum_upper (k:ℕ) : (∑ i:Fin (k+2),sylM k/sylD k i)+1=sylM k := by
  have hM:0<(sylM k:ℝ):=by exact_mod_cast Nat.mul_pos (by norm_num : 0<2) (den_pos (k+1))
  suffices h: (∑ i:Fin (k+2),((sylM k/sylD k i:ℕ):ℝ))+1=(sylM k:ℝ) by exact_mod_cast h
  have he:∀ i:Fin (k+2),((sylM k/sylD k i:ℕ):ℝ)=(sylM k:ℝ)*(sylD k i:ℝ)⁻¹ := by
    intro i
    have hp:((sylM k/sylD k i:ℕ):ℝ)*(sylD k i:ℝ)=(sylM k:ℝ):=by
      exact_mod_cast Nat.div_mul_cancel (sylD_dvd k i)
    have hn:(sylD k i:ℝ)≠0:=by exact_mod_cast (sylD_pos k i).ne'
    rw [←hp,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  simp_rw [he]
  rw [←mul_sum,syl_inv_sum]
  field_simp
  ring

/-- Explicit finite-dimensional Sylvester shifted-intercept family. -/
def sylvesterData (k:ℕ) : InterceptData (Fin (k+2)) where
  d:=sylD k
  M:=sylM k
  positive:=sylD_pos k
  Mpos:=Nat.mul_pos (by norm_num) (den_pos _)
  divides:=sylD_dvd k
  sumUpper:=syl_sum_upper k

#print axioms sylvesterData
end DouaiBarycentric

