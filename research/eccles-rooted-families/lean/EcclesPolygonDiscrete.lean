import EcclesColexDigits
import EcclesPolygonGates

/-! No real logarithms, integration, or external inequalities. Discrete
dyadic hull of x log₂ x, used only at integer arguments. Alternative source
pending strict elaboration; the original entropy route remains untouched. -/
namespace EcclesDimensionFree.PolyBackup
noncomputable section
open EcclesDimensionFree.Elem
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def pot (n : ℕ) : ℝ := if n=0 then 0 else
  (n.log2:ℝ)*(n:ℝ)+cell ((2:ℝ)^n.log2) n

@[simp] theorem pot_zero : pot 0=0 := by simp [pot]
@[simp] theorem pot_one : pot 1=0 := by norm_num [pot,cell]

private theorem positive_log_mono {n m:ℕ} (hn:0<n) (hm:n≤m) :
    n.log2≤m.log2 := by
  apply (Nat.le_log2 (by omega : m≠0)).mpr
  exact (Nat.log2_self_le (by omega)).trans hm

private theorem scale_bounds {n k j:ℕ} (hn:0<n) (h:n.log2=k+j) :
    (2:ℝ)^j*2^k≤(n:ℝ) ∧ (n:ℝ)≤2*((2:ℝ)^j*2^k) := by
  have a:=Nat.log2_self_le (show n≠0 by omega)
  have b:=(Nat.lt_log2_self (n:=n)).le
  rw [h,pow_add] at a
  rw [h,pow_succ,pow_add] at b
  have a' : (2:ℝ)^k*2^j≤n:=by exact_mod_cast a
  have b' : (n:ℝ)≤(2:ℝ)^k*2^j*2:=by exact_mod_cast b
  constructor <;> nlinarith only [a',b']

private theorem pot_relative {n k j:ℕ} (hn:0<n) (h:n.log2=k+j) :
    pot n=(k:ℝ)*n+(j:ℝ)*n+cell ((2:ℝ)^j*2^k) n := by
  simp only [pot,ite_eq_right (show n≠0 by omega),h,Nat.cast_add,pow_add]
  rw [mul_comm ((2:ℝ)^k) (2^j),add_mul]

private theorem split_scaled (j d:ℕ) (hrel:d=j ∨ d=j+1)
    (S a b:ℝ) (hS:0≤S) (hb:S≤b) (hb':b≤2*S) (hba:b≤a)
    (ha:(2:ℝ)^j*S≤a) (ha':a≤2*((2:ℝ)^j*S))
    (hm:(2:ℝ)^d*S≤a+b) (hm':a+b≤2*((2:ℝ)^d*S)) :
    min b (5/8*(a-b)) ≤ (d:ℝ)*(a+b)+cell ((2:ℝ)^d*S) (a+b)-
       ((j:ℝ)*a+cell ((2:ℝ)^j*S) a)-cell S b-2*b := by
  by_cases small:j≤2
  · rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · rcases hrel with rfl|rfl
      · norm_num at ha ha' hm hm' ⊢
        have G:=split_0_0 S a b hS hb hb' (by linarith) (by linarith)
          (by linarith) (by linarith) hba
        norm_num at G
        exact G
      · norm_num at ha ha' hm hm' ⊢
        have G:=split_0_1 S a b hS hb hb' (by linarith) (by linarith)
          (by linarith) (by linarith) hba
        norm_num at G
        exact G
    · rcases hrel with rfl|rfl
      · norm_num at ha ha' hm hm' ⊢
        have G:=split_1_1 S a b hS hb hb' (by linarith) (by linarith)
          (by linarith) (by linarith) hba
        norm_num at G
        exact G
      · norm_num at ha ha' hm hm' ⊢
        have G:=split_1_2 S a b hS hb hb' (by linarith) (by linarith)
          (by linarith) (by linarith) hba
        norm_num at G
        exact G
    · rcases hrel with rfl|rfl
      · norm_num at ha ha' hm hm' ⊢
        have G:=split_2_2 S a b hS hb hb' (by linarith) (by linarith)
          (by linarith) (by linarith) hba
        norm_num at G
        exact G
      · norm_num at ha ha' hm hm' ⊢
        have G:=split_2_3 S a b hS hb hb' (by linarith) (by linarith)
          (by linarith) (by linarith) hba
        norm_num at G
        exact G
  · have j3 : (3:ℝ)≤j:= by exact_mod_cast (show 3≤j by omega)
    have b0 : 0≤b:= hS.trans hb
    have H:=mul_nonneg (sub_nonneg.mpr j3) b0
    have Hc:=(cell_bounds S b hS hb hb').2
    apply (min_le_left _ _).trans
    rcases hrel with hd|hd
    · subst d
      have hI:=inc_same ((2:ℝ)^j*S) a b b0
      nlinarith only [hI,H,Hc,b0]
    · subst d
      have he: (2:ℝ)^(j+1)*S=2*(2^j*S):=by rw [pow_succ,mul_comm ((2:ℝ)^j) 2,mul_assoc]
      rw [he] at hm ⊢
      push_cast
      have hI:=inc_jump ((2:ℝ)^j*S) a b (by positivity) hm ha'
      nlinarith only [hI,H,Hc,b0]

/-- Difference tent needed by the fixed/free downset recurrence. -/
theorem pot_split (a b:ℕ) (hb:0<b) (hba:b≤a) :
    min (b:ℝ) (5/8*((a:ℝ)-b)) ≤ pot (a+b)-pot a-pot b-2*b := by
  have ha:0<a:=by omega
  have hm:0<a+b:=by omega
  let k:=b.log2
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (positive_log_mono hb hba)
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (positive_log_mono hb (show b≤a+b by omega))
  change a.log2=k+j at hj
  change (a+b).log2=k+d at hd
  have low:=positive_log_mono ha (show a≤a+b by omega)
  have high:(a+b).log2<a.log2+2:=by
    apply (Nat.log2_lt (by omega)).mpr
    have hh:=Nat.lt_log2_self (n:=a)
    rw [show a.log2+2=(a.log2+1)+1 by omega, pow_succ]
    omega
  have rel:d=j ∨ d=j+1:=by omega
  have a₀:=scale_bounds ha hj
  have b₀:=scale_bounds (k := k) (j := 0) hb (by simp [k])
  have m₀:=scale_bounds hm hd
  simp only [pow_zero,one_mul] at b₀
  push_cast at m₀
  have H:=split_scaled j d rel (2^k) a b (by positivity) b₀.1 b₀.2
    (by exact_mod_cast hba) a₀.1 a₀.2 m₀.1 m₀.2
  have A:=pot_relative ha hj
  have B:=pot_relative (k := k) (j := 0) hb (by simp [k])
  have M:=pot_relative hm hd
  simp only [Nat.cast_zero,pow_zero,zero_mul,one_mul,add_zero] at B
  push_cast at M
  rw [A,B,M]
  nlinarith only [H]

private theorem top_scaled (d:ℕ)(S x:ℝ)(hS:0≤S)(hx:S≤x)(hx':x≤2*S)
    (ht:x≤(2:ℝ)^d*S):
    (d:ℝ)*x+cell (2^d*S) (2^d*S+x)-cell S x-2*x≤5/12*((2:ℝ)^d*S) := by
  by_cases h:4≤d
  · exact top_large d S x hS hx hx' h
  · rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
    · simpa using top_0 S x hS hx hx' (by simpa using ht)
    · simpa using top_1 S x hS hx hx' (by simpa using ht)
    · norm_num at ht ⊢
      linarith only [top_2 S x hS hx hx' ht]
    · norm_num at ht ⊢
      linarith only [top_3 S x hS hx hx' ht]

@[simp] theorem pot_pow (k:ℕ) : pot (2^k)=(k:ℝ)*(2:ℝ)^k := by
  have h : (0:ℝ)≤2^k:=by positivity
  simp only [pot,ite_eq_right (by positivity : 2^k≠0),Nat.log2_two_pow,Nat.cast_pow,
    Nat.cast_ofNat,cell]
  rw [max_eq_left (by linarith)]
  simp

/-- The non-dyadic remainder in the colex decomposition costs ≤5/12 of its leading power. -/
theorem pot_top (k t:ℕ) (ht:t<2^k) :
    pot (2^k+t)≤(k:ℝ)*(2:ℝ)^k+pot t+2*(t:ℝ)+(5/12)*(2:ℝ)^k := by
  by_cases z:t=0
  · subst t;simp only [Nat.add_zero,pot_pow,pot_zero,Nat.cast_zero,mul_zero,add_zero]
    have h : 0≤(5/12:ℝ)*2^k:=by positivity
    linarith
  have mt:0<2^k+t:=by positivity
  have a0:0<(2:ℕ)^k:=by positivity
  have logt:t.log2≤k:=by simpa using positive_log_mono (Nat.pos_of_ne_zero z) ht.le
  obtain ⟨d,kd⟩:=Nat.exists_eq_add_of_le logt
  have lm:(2^k+t).log2=k := by
    have l:k≤(2^k+t).log2:=(Nat.le_log2 (by omega)).mpr (by omega)
    have u:(2^k+t).log2<k+1:=(Nat.log2_lt (by omega)).mpr (by rw [pow_succ];omega)
    omega
  have hr:(2:ℝ)^k=2^d*2^t.log2 :=by rw [kd,pow_add,mul_comm]
  have u:=scale_bounds (k := t.log2) (j := 0) (Nat.pos_of_ne_zero z) (by simp)
  simp only [pow_zero,one_mul] at u
  have tt':(t:ℝ)≤2^d*2^t.log2 :=by rw [←hr];exact_mod_cast ht.le
  have B:=top_scaled d (2^t.log2) t (by positivity) u.1 u.2 tt'
  have fm : pot (2^k+t)=(k:ℝ)*((2:ℝ)^k+t)+cell ((2:ℝ)^k) ((2:ℝ)^k+t):=by
    simp only [pot,ite_eq_right (show 2^k+t≠0 by omega),lm,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  have ft:=pot_relative (k := t.log2) (j := 0) (Nat.pos_of_ne_zero z) (by simp)
  simp only [Nat.cast_zero,pow_zero,one_mul,zero_mul,add_zero] at ft
  have kdr : (k:ℝ)=(t.log2:ℝ)+d :=by exact_mod_cast kd
  have K:=congrArg (fun w:ℝ=>w*(t:ℝ)) kdr
  rw [fm,ft,hr]
  nlinarith only [B,K]

theorem pot_colex (m:ℕ) : pot m-2*(W m:ℝ)≤(5/12)*(m:ℝ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih=>
    by_cases hz:m=0
    · subst m;simp [W]
    let k:=m.log2
    let a:=2^k
    let t:=m-a
    have ha:0<a:=by dsimp [a];positivity
    have ham:a≤m:=Nat.log2_self_le hz
    have ht:t<a := by have H:=Nat.lt_log2_self (n:=m);rw [pow_succ] at H;change t<2^m.log2;dsimp [t,a,k];omega
    have stm:t<m :=by dsimp [t];omega
    have eq:a+t=m:=by dsimp [t];omega
    have S:=pot_top k t ht
    have C : W (a+t)=W a+W t+t := W_top k t ht.le
    have D:2*(W a:ℝ)=(k:ℝ)*(2:ℝ)^k:=by exact_mod_cast W_pow k
    have IH:=ih t stm
    change pot (a+t)≤(k:ℝ)*(2:ℝ)^k+pot t+2*(t:ℝ)+5/12*(2:ℝ)^k at S
    rw [←eq,C]
    push_cast
    have castA:(a:ℝ)=2^k:=by push_cast [a];rfl
    nlinarith only [D,IH,S,castA]

#print axioms pot_split
#print axioms pot_colex
end
end EcclesDimensionFree.PolyBackup
