module
public import OscBlocks
@[expose] public section
namespace Oscillation

def host (N:ℕ) : Block := ⟨N,0⟩
def coeff (N:ℕ) (b:Block) : ℤ :=
  (capSingle (host N) b false false:ℤ) - capSingle (host N) b true false -
    capSingle (host N) b false true + capSingle (host N) b true true

theorem ev_stride {a p:ℕ} (ha:3≤a) : stride (evenBlock a p)=2*a := by
  unfold stride
  change (if 2*a-2≤2 ∨ (2*a-2)%2=1 then 2*a-2+1 else 2*a-2+2)=2*a
  split_ifs <;> omega

theorem od_stride {a p:ℕ} (ha:2≤a) : stride (oddBlock a p)=2*a := by
  unfold stride
  change (if 2*a-1≤2 ∨ (2*a-1)%2=1 then 2*a-1+1 else 2*a-1+2)=2*a
  split_ifs <;> omega

theorem ev_start {a p:ℕ} (ha:3≤a) (hp:p<2) :
    firstStart 0 0 (evenBlock a p)=p := by
  unfold firstStart
  change (if 2*a-2≤2 ∨ p=(0+0)%2 then 0 else 0+1)=p
  split_ifs <;> omega

theorem od_start {a p:ℕ} (ha:2≤a) (hp:p<2) :
    firstStart 0 0 (oddBlock a p)=p := by
  unfold firstStart
  change (if 2*a-1≤2 ∨ p=(0+0)%2 then 0 else 0+1)=p
  split_ifs <;> omega

theorem flag_bound (l t:Bool) : l.toNat+t.toNat≤2 := by cases l <;> cases t <;> decide

theorem capEven_even (m a p:ℕ) (hm:2≤m) (ha:3≤a) (hp:p<2) (l t:Bool) :
    capSingle (host (2*m)) (evenBlock a p) l t =
      (m+(if p=0 then 1 else 0)-(l.toNat+t.toNat))/a := by
  unfold capSingle host
  rw [ev_stride ha]
  change (2*m+2*a-(2*a-2)-firstStart 0 0 (evenBlock a p)-2*(l.toNat+t.toNat))/(2*a)=_
  rw [ev_start ha hp,←Nat.div_div_eq_div_mul]
  have hf:=flag_bound l t
  congr 1
  split_ifs <;> omega

theorem capEven_odd (m a p:ℕ) (hm:2≤m) (ha:3≤a) (hp:p<2) (l t:Bool) :
    capSingle (host (2*m+1)) (evenBlock a p) l t =
      (m+1-(l.toNat+t.toNat))/a := by
  unfold capSingle host
  rw [ev_stride ha]
  change (2*m+1+2*a-(2*a-2)-firstStart 0 0 (evenBlock a p)-2*(l.toNat+t.toNat))/(2*a)=_
  rw [ev_start ha hp,←Nat.div_div_eq_div_mul]
  have hf:=flag_bound l t
  congr 1
  omega

theorem capOdd_even (m a p:ℕ) (hm:2≤m) (ha:2≤a) (hp:p<2) (l t:Bool) :
    capSingle (host (2*m)) (oddBlock a p) l t =
      (m-(l.toNat+t.toNat))/a := by
  unfold capSingle host
  rw [od_stride ha]
  change (2*m+2*a-(2*a-1)-firstStart 0 0 (oddBlock a p)-2*(l.toNat+t.toNat))/(2*a)=_
  rw [od_start ha hp,←Nat.div_div_eq_div_mul]
  have hf:=flag_bound l t
  congr 1
  omega

theorem capOdd_odd (m a p:ℕ) (hm:2≤m) (ha:2≤a) (hp:p<2) (l t:Bool) :
    capSingle (host (2*m+1)) (oddBlock a p) l t =
      (m+(if p=0 then 1 else 0)-(l.toNat+t.toNat))/a := by
  unfold capSingle host
  rw [od_stride ha]
  change (2*m+1+2*a-(2*a-1)-firstStart 0 0 (oddBlock a p)-2*(l.toNat+t.toNat))/(2*a)=_
  rw [od_start ha hp,←Nat.div_div_eq_div_mul]
  have hf:=flag_bound l t
  congr 1
  split_ifs <;> omega

theorem edge_coeff (N:ℕ) (hN:3≤N) : coeff N edge=c2 N := by
  have hcap (l t:Bool) : capSingle (host N) edge l t=(N+1-2*(l.toNat+t.toNat))/3 := by
    unfold capSingle host edge stride firstStart
    simp
  unfold coeff
  rw [hcap,hcap,hcap,hcap]
  have h := edgeCoeff N hN
  unfold D at h
  norm_num at *
  omega

theorem coeff_even_even (m a:ℕ) (hm:2≤m) (ha:3≤a) :
    coeff (2*m) (evenBlock a 0)+coeff (2*m) (evenBlock a 1)=
      indD a (m+1)-indD a (m-1) := by
  unfold coeff
  simp only [capEven_even m a _ hm ha (by omega : 0<2),
    capEven_even m a _ hm ha (by omega : 1<2)]
  norm_num
  have h:=staggered a m hm
  unfold D at h
  norm_num at h
  omega

theorem coeff_odd_even (m a:ℕ) (hm:2≤m) (ha:2≤a) :
    coeff (2*m) (oddBlock a 0)+coeff (2*m) (oddBlock a 1)=
      2*(indD a m-indD a (m-1)) := by
  unfold coeff
  simp only [capOdd_even m a _ hm ha (by omega : 0<2),
    capOdd_even m a _ hm ha (by omega : 1<2)]
  norm_num
  have h:=sameCost a m hm
  unfold D at h
  omega

theorem coeff_even_odd (m a:ℕ) (hm:2≤m) (ha:3≤a) :
    coeff (2*m+1) (evenBlock a 0)+coeff (2*m+1) (evenBlock a 1)=
      2*(indD a (m+1)-indD a m) := by
  unfold coeff
  simp only [capEven_odd m a _ hm ha (by omega : 0<2),
    capEven_odd m a _ hm ha (by omega : 1<2)]
  norm_num
  have h:=sameCost a (m+1) (by omega)
  unfold D at h
  have h1:m+1-1=m:=by omega
  have h2:m+1-2=m-1:=by omega
  rw [h1,h2] at h
  norm_num at h
  omega

theorem coeff_odd_odd (m a:ℕ) (hm:2≤m) (ha:2≤a) :
    coeff (2*m+1) (oddBlock a 0)+coeff (2*m+1) (oddBlock a 1)=
      indD a (m+1)-indD a (m-1) := by
  unfold coeff
  simp only [capOdd_odd m a _ hm ha (by omega : 0<2),
    capOdd_odd m a _ hm ha (by omega : 1<2)]
  norm_num
  have h:=staggered a m hm
  unfold D at h
  norm_num at h
  omega

#print axioms coeff_even_even
#print axioms coeff_odd_odd
#print axioms edge_coeff
end Oscillation
