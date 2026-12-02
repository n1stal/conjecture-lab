module
public import WangPhaseShift
@[expose] public section
namespace WangRegular
noncomputable def centered (m:ℕ)(i:Fin (2*m+1)):ℝ := coneProfile m (cycDist i 0)
theorem distance_zero_val (m:ℕ)(i:Fin (2*m+1)):
    cycDist i 0=min i.val (2*m+1-i.val):=by simp [cycDist]
theorem next_val (m:ℕ)(hm:1≤m)(i:Fin (2*m+1)):
    (i+1).val=if i.val=2*m then 0 else i.val+1:=by
  rw [Fin.val_add_eq_ite,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<2*m+1)]
  split <;> split <;> omega
theorem prev_val (m:ℕ)(hm:1≤m)(i:Fin (2*m+1)):
    (i-1).val=if i.val=0 then 2*m else i.val-1:=by
  have H:=Fin.intCast_val_sub_eq_sub_add_ite i (1:Fin (2*m+1))
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<2*m+1)] at H
  by_cases h:i.val=0
  · have e:¬ ((1 : Fin (2*m+1)) ≤ i) := by rw [Fin.le_iff_val_le_val,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<2*m+1),h];omega
    simp only [e,ite_false] at H
    simp only [h,ite_true]
    omega
  · have e : (1 : Fin (2*m+1)) ≤ i := by rw [Fin.le_iff_val_le_val,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<2*m+1)];omega
    simp only [e,ite_true] at H
    simp only [h,ite_false]
    omega
theorem cone_second_interior (m k:ℕ)(hk:1≤k)(hkm:k<m):
    2*coneProfile m k+coneProfile m (k+1)+coneProfile m (k-1)=0:=by
  have hp : (-1:ℝ)^k=(-1:ℝ)^(k-1)*(-1):=by
    rw [←pow_succ,show k-1+1=k by omega]
  unfold coneProfile
  rw [pow_succ,hp]
  push_cast [Nat.cast_sub (show k≤m by omega),Nat.cast_sub (show k+1≤m by omega),
    Nat.cast_sub (show k-1≤m by omega),Nat.cast_sub hk]
  ring
theorem cone_second_zero (m:ℕ)(hm:1≤m):
    2*coneProfile m 0+coneProfile m 1+coneProfile m 1=2:=by
  simp only [coneProfile,pow_zero,pow_one,Nat.sub_zero,one_mul,Nat.cast_sub hm,Nat.cast_one]
  ring
theorem cone_center (m:ℕ):coneProfile m m=0:=by simp [coneProfile]
theorem cone_endpoint (m:ℕ)(hm:1≤m):coneProfile m (m-1)=(-1:ℝ)^(m-1):=by
  unfold coneProfile
  rw [show m-(m-1)=1 by omega,Nat.cast_one,mul_one]
set_option maxHeartbeats 1000000 in
theorem profile_curvature (m:ℕ)(hm:1≤m)(i:Fin (2*m+1)):
    2*centered m i+centered m (i+1)+centered m (i-1)=
      if i.val=0 then 2 else if i.val=m ∨ i.val=m+1 then (-1:ℝ)^(m-1) else 0 :=by
  simp only [centered,distance_zero_val,next_val m hm,prev_val m hm]
  have hlt:=i.isLt
  by_cases h0:i.val=0
  · have a:min i.val (2*m+1-i.val)=0:=by omega
    have b:min (if i.val=2*m then 0 else i.val+1)
        (2*m+1-(if i.val=2*m then 0 else i.val+1))=1:=by split <;> omega
    have c:min (if i.val=0 then 2*m else i.val-1)
        (2*m+1-(if i.val=0 then 2*m else i.val-1))=1:=by split <;> omega
    rw [a,b,c]
    simp only [h0,ite_true]
    exact cone_second_zero m hm
  by_cases hM:i.val=m
  · have a:min i.val (2*m+1-i.val)=m:=by omega
    have b:min (if i.val=2*m then 0 else i.val+1)
        (2*m+1-(if i.val=2*m then 0 else i.val+1))=m:=by split <;> omega
    have c:min (if i.val=0 then 2*m else i.val-1)
        (2*m+1-(if i.val=0 then 2*m else i.val-1))=m-1:=by split <;> omega
    rw [a,b,c,cone_center,cone_endpoint m hm]
    simp [hM,show m≠0 by omega]
  by_cases hMp:i.val=m+1
  · have a:min i.val (2*m+1-i.val)=m:=by omega
    have b:min (if i.val=2*m then 0 else i.val+1)
        (2*m+1-(if i.val=2*m then 0 else i.val+1))=m-1:=by split <;> omega
    have c:min (if i.val=0 then 2*m else i.val-1)
        (2*m+1-(if i.val=0 then 2*m else i.val-1))=m:=by split <;> omega
    rw [a,b,c,cone_center,cone_endpoint m hm]
    simp [hMp]
  by_cases low:i.val<m
  · have a:min i.val (2*m+1-i.val)=i.val:=by omega
    have b:min (if i.val=2*m then 0 else i.val+1)
        (2*m+1-(if i.val=2*m then 0 else i.val+1))=i.val+1:=by split <;> omega
    have c:min (if i.val=0 then 2*m else i.val-1)
        (2*m+1-(if i.val=0 then 2*m else i.val-1))=i.val-1:=by split <;> omega
    rw [a,b,c]
    simp only [h0,hM,hMp,or_self,ite_false]
    exact cone_second_interior m i.val (by omega) low
  · let k:=2*m+1-i.val
    have a:min i.val (2*m+1-i.val)=k:=by dsimp [k];omega
    have b:min (if i.val=2*m then 0 else i.val+1)
        (2*m+1-(if i.val=2*m then 0 else i.val+1))=k-1:=by dsimp [k];split <;> omega
    have c:min (if i.val=0 then 2*m else i.val-1)
        (2*m+1-(if i.val=0 then 2*m else i.val-1))=k+1:=by dsimp [k];split <;> omega
    rw [a,b,c,add_right_comm]
    simp only [h0,hM,hMp,or_self,ite_false]
    exact cone_second_interior m k (by dsimp[k];omega) (by dsimp[k];omega)
#print axioms profile_curvature
end WangRegular
