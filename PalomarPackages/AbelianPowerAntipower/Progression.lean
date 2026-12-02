module
public import CubeAlgebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.WLOG
@[expose] public section
namespace AbelianDichotomy
open scoped BigOperators
variable {A:Type*} [hA:AddCommGroup A]

def AddPower (f:ℕ→A) (m:ℕ) : Prop :=
  ∃ t n:ℕ, 0<n ∧ ∀ i j:Fin m, blockDelta f t n i.val=blockDelta f t n j.val

def AddAnti (f:ℕ→A) (k:ℕ) : Prop :=
  ∃ t n:ℕ, 0<n ∧ Function.Injective (fun i:Fin k => blockDelta f t n i.val)

theorem progression_linear (g:ℕ→A) (N:ℕ)
    (h:∀ r<N,g (r+2)-g (r+1)=g (r+1)-g r) :
    ∀ i≤N+1,g i=g 0+i • (g 1-g 0) := by
  have step : ∀ r≤N,g (r+1)-g r=g 1-g 0 := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      exact (h r (by omega)).trans (ih (by omega))
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hs:=step i (by omega)
    calc
      g (i+1)=g i+(g (i+1)-g i) := by abel
      _ = g 0+(i+1) • (g 1-g 0) := by
        rw [hs, ih (by omega), add_nsmul, one_nsmul, add_assoc]

theorem blockDelta_group (f:ℕ→A) (t n i p:ℕ) :
    blockDelta f t (p*n) i = ∑ j ∈ Finset.range p, blockDelta f t n (i*p+j) := by
  have telescoping (a:ℕ) : ∀ p:ℕ,
      (∑ j∈Finset.range p,blockDelta f t n (a+j)) =
        f (t+(a+p)*n)-f (t+a*n) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ,ih,blockDelta]
      have e : a + (p + 1) = a + p + 1 := by omega
      rw [e]
      abel
  rw [telescoping,blockDelta]
  rw [show (i+1)*(p*n)=(i*p+p)*n by ring,
      show i*(p*n)=(i*p)*n by ring]

theorem progression_power_local (f:ℕ→A) (k m t n:ℕ) (_hn:0<n)
    (hNoAnti:¬Function.Injective (fun i:Fin k=>blockDelta f t n i.val))
    (h:∀ r<k*m+k,blockDelta f t n (r+2)-blockDelta f t n (r+1)=
      blockDelta f t n (r+1)-blockDelta f t n r) :
    ∃ p:ℕ,0<p ∧ p<k ∧ ∀ i j:Fin m,blockDelta f t (p*n) i.val=blockDelta f t (p*n) j.val := by
  classical
  let g : ℕ→A := blockDelta f t n
  let d := g 1 - g 0
  have hlin : ∀ i≤k*m+k+1,g i=g 0+i • d := progression_linear g _ h
  have hrep := hNoAnti
  rw [Function.not_injective_iff] at hrep
  obtain ⟨a,b,hab,hne⟩ := hrep
  have hval : a.val ≠ b.val := fun h=>hne (Fin.ext h)
  have hper : ∃ p:ℕ,0<p ∧ p<k ∧ p • d=0 := by
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (Ne.symm hval) (by omega)
    refine ⟨b.val-a.val,by omega,by omega,?_⟩
    have ha:=hlin a.val (by omega)
    have hb:=hlin b.val (by omega)
    change g a.val=g b.val at hab
    rw [ha,hb,add_right_inj] at hab
    have hba : b.val = a.val+(b.val-a.val) := by omega
    rw [hba,add_nsmul] at hab
    exact (add_left_cancel (show a.val • d + (b.val-a.val) • d =
      a.val • d+0 from hab.symm.trans (add_zero _).symm))
  obtain ⟨p,hp,hpk,hzero⟩:=hper
  refine ⟨p,hp,hpk,?_⟩
  intro i j
  rw [blockDelta_group,blockDelta_group]
  apply Finset.sum_congr rfl
  intro s hs
  have hsm : s<p := Finset.mem_range.mp hs
  have hib : i.val*p+s≤k*m+k+1 := by
    have H : i.val*p≤k*m := by
      rw [Nat.mul_comm i.val p]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hjb : j.val*p+s≤k*m+k+1 := by
    have H : j.val*p≤k*m := by
      rw [Nat.mul_comm j.val p]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  change g (i.val*p+s)=g (j.val*p+s)
  rw [hlin _ hib,hlin _ hjb,add_nsmul,add_nsmul,
    Nat.mul_comm i.val p,Nat.mul_comm j.val p,mul_nsmul,mul_nsmul,hzero]
  simp

theorem progression_power (f:ℕ→A) (k m t n:ℕ) (hn:0<n)
    (hNoAnti:∀ t n,0<n → ¬Function.Injective (fun i:Fin k=>blockDelta f t n i.val))
    (h:∀ r<k*m+k,blockDelta f t n (r+2)-blockDelta f t n (r+1)=
      blockDelta f t n (r+1)-blockDelta f t n r) : AddPower f m := by
  obtain ⟨p,hp,_,he⟩:=progression_power_local f k m t n hn (hNoAnti t n hn) h
  exact ⟨t,p*n,Nat.mul_pos hp hn,he⟩

end AbelianDichotomy
