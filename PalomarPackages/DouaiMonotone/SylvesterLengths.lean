module
public import SylvesterIntercept
public import LatticeLength

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp Finset Matrix Classical
open InterceptData

theorem lower_length_one {n:ℕ} {i j:Fin n} (hne:i≠j) :
    DouaiSharp.latticeLength (lower i) (lower j)=1 := by
  unfold DouaiSharp.latticeLength
  have hd:(Finset.univ.gcd (fun r:Fin n=>(lower i r-lower j r).natAbs))∣
      ((lower i i-lower j i).natAbs) := Finset.gcd_dvd (Finset.mem_univ i)
  have he:(lower i i-lower j i).natAbs=1 := by simp [lower,hne]
  rw [he] at hd
  exact Nat.dvd_one.mp hd

theorem sylUpper_last (k:ℕ) :
    (sylvesterData k).upper (Fin.last (k+1))=1 := by
  unfold InterceptData.upper
  change ((sylM k/sylD k (Fin.last (k+1)):ℕ):ℤ)=1
  have hp:0<sylM k:=Nat.mul_pos (by norm_num) (den_pos _)
  rw [sylD_last,Nat.div_self hp]
  norm_num

theorem sylUpper_regular_even (k:ℕ) (i:Fin (k+1)) :
    (2:ℤ)∣(sylvesterData k).upper i.castSucc := by
  unfold InterceptData.upper
  change (2:ℤ)∣((sylM k/sylD k i.castSucc:ℕ):ℤ)
  unfold sylM
  rw [Nat.mul_div_assoc 2 (sylD_regular_dvd k i),Nat.cast_mul]
  exact dvd_mul_right _ _

theorem upper_lower_length_regular (k:ℕ) (i:Fin (k+1)) :
    DouaiSharp.latticeLength (sylvesterData k).upper (lower i.castSucc)=1 := by
  unfold DouaiSharp.latticeLength
  let j:=Fin.last (k+1)
  have hne:j≠i.castSucc:=by
    intro h
    have hh:=congrArg Fin.val h
    simp [j] at hh
    omega
  have hd:(Finset.univ.gcd (fun r:Fin (k+2)=>((sylvesterData k).upper r-lower i.castSucc r).natAbs))∣
      (((sylvesterData k).upper j-lower i.castSucc j).natAbs):=Finset.gcd_dvd (Finset.mem_univ j)
  have he:((sylvesterData k).upper j-lower i.castSucc j).natAbs=1:=by
    rw [show j=Fin.last (k+1) from rfl,sylUpper_last]
    simp [lower,hne,j]
  rw [he] at hd
  exact Nat.dvd_one.mp hd

theorem upper_lower_length_last (k:ℕ) :
    DouaiSharp.latticeLength (sylvesterData k).upper (lower (Fin.last (k+1)))=2 := by
  unfold DouaiSharp.latticeLength
  let j:=Fin.last (k+1)
  let f:Fin (k+2)→ℕ:=fun r=>((sylvesterData k).upper r-lower j r).natAbs
  have hf:f j=2 := by
    unfold f j
    rw [sylUpper_last]
    simp [lower]
  have h₁:Finset.univ.gcd f∣2 := by have hh := Finset.gcd_dvd (f:=f) (Finset.mem_univ j); rwa [hf] at hh
  have h₂:2∣Finset.univ.gcd f := by
    apply Finset.dvd_gcd
    intro i _
    refine Fin.lastCases ?_ (fun r=>?_) i
    · change 2∣f j
      rw [hf]
    · have hne:r.castSucc≠j:=by
        intro h
        have hh:=congrArg Fin.val h
        simp [j] at hh
        omega
      unfold f
      rw [show lower j r.castSucc=0 from by simp [lower,hne],sub_zero]
      have hd:=sylUpper_regular_even k r
      have hh:=Int.natAbs_dvd_natAbs.mpr hd
      simpa using hh
  exact Nat.dvd_antisymm h₁ h₂

theorem latticeLength_symm_fin {n:ℕ} (u z:Fin n→ℤ) :
    DouaiSharp.latticeLength u z=DouaiSharp.latticeLength z u := by
  unfold DouaiSharp.latticeLength
  congr 1
  funext i
  rw [←Int.natAbs_neg,neg_sub]

#print axioms lower_length_one
#print axioms upper_lower_length_regular
#print axioms upper_lower_length_last
end DouaiBarycentric

