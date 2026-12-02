module
public import QuantumSelection
public import Mathlib.Combinatorics.SimpleGraph.Basic
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
universe u
variable {V:Type u} [fV:Fintype V] [dV:DecidableEq V]

def delta (v:V):Vec V:=Pi.single v 1

@[simp] theorem dot_delta_left (v:V) (x:Vec V):dotForm (delta v) x=x v := by
  simp [dot_apply,delta,Pi.single_apply,ite_mul]

@[simp] theorem dot_delta_right (v:V) (x:Vec V):dotForm x (delta v)=x v := by
  rw [dot_symm,dot_delta_left]

def diagonalLin (a:Vec V):EndVec V where
  toFun x v:=a v*x v
  map_add' x y:=by ext v;simp [mul_add,Pi.add_apply]
  map_smul' r x:=by ext v;simp [Pi.smul_apply,smul_eq_mul,mul_left_comm]

@[simp] theorem diagonalLin_apply (a x:Vec V) (v:V):diagonalLin a x v=a v*x v:=rfl

def axis (m:Fin 3) (x z:K):K := if m=axisZero then z else if m=1 then x else x+z

def pairTestMap (X Z:EndVec V) (m:Setting V):EndVec V where
  toFun x v:=axis (m v) (X x v) (Z x v)
  map_add' x y:=by
    ext v
    by_cases h:m v=0
    · simp [axis,h,Pi.add_apply]
    · by_cases h':m v=1
      · simp [axis,h',Pi.add_apply]
      · simp [axis,h,h',Pi.add_apply];abel
  map_smul' r x:=by
    ext v
    by_cases h:m v=0
    · simp [axis,h,Pi.smul_apply]
    · by_cases h':m v=1
      · simp [axis,h',Pi.smul_apply]
      · simp [axis,h,h',Pi.smul_apply,smul_eq_mul,mul_add]

def pairTest (X Z:EndVec V) (m:Setting V):Submodule K (Vec V) :=
  LinearMap.ker (pairTestMap X Z m)

theorem mem_pairTest (X Z:EndVec V) (m:Setting V) (x:Vec V):
    x∈pairTest X Z m ↔ ∀ v,axis (m v) (X x v) (Z x v)=0 :=
  ⟨fun h v=>congrFun (LinearMap.mem_ker.mp h) v,fun h=>LinearMap.mem_ker.mpr (funext h)⟩

def adjWeight (G:SimpleGraph V) (v w:V):K:=by
  classical
  exact if G.Adj v w then 1 else 0

def graphAction (G:SimpleGraph V):EndVec V where
  toFun x v:=∑ w,adjWeight G v w*x w
  map_add' x y:=by ext v;simp [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' r x:=by
    ext v
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]
    apply sum_congr rfl
    intro w _
    ring

@[simp] theorem graphAction_apply (G:SimpleGraph V) (x:Vec V) (v:V):
    graphAction G x v=∑ w,adjWeight G v w*x w:=rfl

def graphTest (G:SimpleGraph V) (m:Setting V):Submodule K (Vec V) :=
  pairTest (LinearMap.id) (graphAction G) m

def graphCovers (G:SimpleGraph V) (a b c:Setting V):Prop :=
  graphTest G a⊔graphTest G b⊔graphTest G c=⊤

def swapPerm (b:Bool):Equiv.Perm (Fin 3):=if b then Equiv.swap 0 1 else Equiv.refl _
def shearPerm (a:K):Equiv.Perm (Fin 3):=if a=1 then Equiv.swap 0 2 else Equiv.refl _

theorem axis_swap (b:Bool) (m:Fin 3) (x z:K):
    axis (swapPerm b m) (if b then z else x) (if b then x else z)=axis m x z := by
  cases b <;> fin_cases m <;> fin_cases x <;> fin_cases z <;> decide

theorem axis_shear (a:K) (m:Fin 3) (x z:K):
    axis (shearPerm a m) x (z+a*x)=axis m x z := by
  fin_cases a <;> fin_cases m <;> fin_cases x <;> fin_cases z <;> decide

def relabelSetting (b:V→Bool) (a:Vec V):Setting V≃Setting V where
  toFun m v:=shearPerm (a v) (swapPerm (b v) (m v))
  invFun m v:=(swapPerm (b v)).symm ((shearPerm (a v)).symm (m v))
  left_inv m:=by funext v;simp
  right_inv m:=by funext v;simp

theorem relabel_inj (b:V→Bool) (a:Vec V) (m n:Setting V) (v:V):
    relabelSetting b a m v=relabelSetting b a n v ↔ m v=n v := by
  exact (Equiv.apply_eq_iff_eq _).trans (Equiv.apply_eq_iff_eq _)

theorem vec_linear_expansion (x:Vec V):x=∑ w,x w • delta w := by
  ext v
  simp [delta,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem k_ne_one_zero : ∀ x:K,x≠1→x=0:=by decide

theorem graphAction_of_matrix (A:EndVec V)
    (hsym:∀v w,A (delta w) v=A (delta v) w)
    (hdiag:∀v,A (delta v) v=0): ∃ G:SimpleGraph V,graphAction G=A := by
  classical
  let G:SimpleGraph V:={
    Adj v w:=A (delta w) v=1
    symm:=⟨fun v w h=>by rw [←hsym v w]; exact h⟩
    loopless:=⟨fun v h=>by rw [hdiag v] at h; exact zero_ne_one h⟩ }
  refine ⟨G,?_⟩
  apply LinearMap.ext
  intro x
  ext v
  rw [graphAction_apply]
  conv_rhs => rw [vec_linear_expansion x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro w _
  have hW:adjWeight G v w=A (delta w) v := by
    by_cases h:A (delta w) v=1
    · have hG:G.Adj v w:=h
      simp [adjWeight,hG,h]
    · have hG:¬G.Adj v w:=h
      have hz:A (delta w) v=0:=k_ne_one_zero _ h
      simp [adjWeight,hG,hz]
  rw [hW,mul_comm]

-- Realize every injective isotropic parameterization by an actual simple graph,
-- using local swaps and diagonal shears only.
theorem graph_realize_pair (X Z:EndVec V)
    (hjoint:∀x,X x=0→Z x=0→x=0) (hiso:isotropicPair X Z):
    ∃ (G:SimpleGraph V) (e:Vec V≃ₗ[K] Vec V) (b:V→Bool) (a:Vec V),
      ∀ m:Setting V,(pairTest X Z m).map e.toLinearMap=graphTest G (relabelSetting b a m) := by
  classical
  obtain ⟨b,hb⟩:=exists_injective_localPick X Z hjoint hiso
  let e:Vec V≃ₗ[K] Vec V:=LinearEquiv.ofBijective (localPick X Z b)
    ⟨hb,(LinearMap.injective_iff_surjective).mp hb⟩
  let A:EndVec V:=(localPick Z X b).comp e.symm.toLinearMap
  have he:∀x,e x=localPick X Z b x:=fun _=>rfl
  have hA:∀x,A (e x)=localPick Z X b x:=by intro x;simp [A]
  have hsym:∀v w,A (delta w) v=A (delta v) w:=by
    intro v w
    have h:=isotope_swap X Z b hiso (e.symm (delta v)) (e.symm (delta w))
    rw [←he,←he,←hA,←hA] at h
    simp only [LinearEquiv.apply_symm_apply,dot_delta_left,dot_delta_right] at h
    have h' := zmod2_add_self (A (delta v) w)
    exact add_right_cancel (h.trans h'.symm)
  let a:Vec V:=fun v=>A (delta v) v
  let A':EndVec V:=A+diagonalLin a
  have hsym':∀v w,A' (delta w) v=A' (delta v) w:=by
    intro v w
    simp only [A',LinearMap.add_apply,Pi.add_apply,diagonalLin_apply,hsym v w]
    by_cases h:v=w
    · subst w;rfl
    · simp [delta,h,Ne.symm h]
  have hdiag:∀v,A' (delta v) v=0:=by
    intro v
    simpa [A',a,delta,Pi.single_apply] using zmod2_add_self (A (delta v) v)
  obtain ⟨G,hG⟩:=graphAction_of_matrix A' hsym' hdiag
  refine ⟨G,e,b,a,?_⟩
  intro m
  have hAxis : ∀x v,axis (relabelSetting b a m v) (e x v) (graphAction G (e x) v)=
      axis (m v) (X x v) (Z x v) := by
    intro x v
    rw [hG]
    change axis (shearPerm (a v) (swapPerm (b v) (m v))) (e x v)
      (A (e x) v + a v*e x v)=_
    rw [axis_shear,hA x,he x]
    exact axis_swap (b v) (m v) (X x v) (Z x v)
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (mem_pairTest _ _ _ _).2
    intro v
    exact (hAxis x v).trans ((mem_pairTest _ _ _ _).1 hx v)
  · intro hy
    refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
    apply (mem_pairTest _ _ _ _).2
    intro v
    rw [←hAxis,e.apply_symm_apply]
    exact (mem_pairTest _ _ _ _).1 hy v

#print axioms graph_realize_pair
end
end QuantumCover
