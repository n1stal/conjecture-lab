module
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
@[expose] public section
namespace PureMulti
open Module Submodule Set
noncomputable section
variable (F:Type*) [Field F]

def auEval {m:ℕ} (i:Fin m) : (Fin m→F)→ₗ[F] F where
  toFun := fun x=>x i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def auCoordLeft (m k:ℕ)(hm:k<m) : Finset (Fin m) :=
  Finset.univ.map ⟨fun i:Fin (k-1)=>⟨i.val,by have := i.isLt; omega⟩,by
    intro a b h; apply Fin.ext; exact congrArg (fun i:Fin m=>i.val) h⟩

def auCoordRight (m k:ℕ)(hm:k<m) : Finset (Fin m) :=
  Finset.univ.map ⟨fun i:Fin (k-1)=>⟨i.val+1,by have := i.isLt; omega⟩,by
    intro a b h; apply Fin.ext; have hv := congrArg (fun i:Fin m=>i.val) h; change a.val+1=b.val+1 at hv; omega⟩

theorem auCoordLeft_card (m k:ℕ)(hm:k<m) : (auCoordLeft m k hm).card=k-1 := by
  simp [auCoordLeft]
theorem auCoordRight_card (m k:ℕ)(hm:k<m) : (auCoordRight m k hm).card=k-1 := by
  simp [auCoordRight]

theorem au_distinct_kernels (m k:ℕ)(hk:1<k)(hm:k<m) :
    ∃ V V':Submodule F (Fin m→F), finrank F V=k-1 ∧ finrank F V'=k-1 ∧ V≠V' ∧
      ∃ l:(Fin m→F)→ₗ[F] F,l≠0 ∧ V≤l.ker ∧ V'≤l.ker := by
  classical
  let S:=auCoordLeft m k hm
  let T:=auCoordRight m k hm
  let V:=Pi.spanSubset F (S:Set (Fin m))
  let V':=Pi.spanSubset F (T:Set (Fin m))
  let e:Fin m:=⟨k,hm⟩
  let z:Fin m:=⟨0,by omega⟩
  have hzS:z∈S:=by
    unfold S auCoordLeft
    apply Finset.mem_map.mpr
    exact ⟨⟨0,by omega⟩,Finset.mem_univ _,rfl⟩
  have hzT:z∉T:=by
    unfold T auCoordRight
    intro hz
    obtain ⟨i,_,hi⟩:=Finset.mem_map.mp hz
    have hval:=congrArg (fun i:Fin m=>i.val) hi
    change i.val+1=0 at hval
    omega
  have heS:e∉S:=by
    unfold S auCoordLeft
    intro he
    obtain ⟨i,_,hi⟩:=Finset.mem_map.mp he
    have hval:=congrArg (fun i:Fin m=>i.val) hi
    change i.val=k at hval
    have := i.isLt
    omega
  have heT:e∉T:=by
    unfold T auCoordRight
    intro he
    obtain ⟨i,_,hi⟩:=Finset.mem_map.mp he
    have hval:=congrArg (fun i:Fin m=>i.val) hi
    change i.val+1=k at hval
    have := i.isLt
    omega
  have hdim:finrank F V=k-1:=by
    dsimp [V]
    rw [Pi.dim_spanSubset]
    simpa [S] using auCoordLeft_card m k hm
  have hdim':finrank F V'=k-1:=by
    dsimp [V']
    rw [Pi.dim_spanSubset]
    simpa [T] using auCoordRight_card m k hm
  refine ⟨V,V',hdim,hdim',?_,auEval F e,?_,?_,?_⟩
  · intro h
    have hmem:Pi.single z (1:F)∈V:=by
      apply Pi.mem_spanSubset_iff.mpr
      intro j hj
      have hne:j≠z:=fun heq=>hj (heq.symm ▸ hzS)
      simp [hne]
    rw [h] at hmem
    have ho:=Pi.mem_spanSubset_iff.mp hmem z hzT
    simp at ho
  · intro h
    have ho := LinearMap.congr_fun h (Pi.single e (1:F):Fin m→F)
    simp [auEval] at ho
  · intro v hv
    rw [LinearMap.mem_ker]
    exact Pi.mem_spanSubset_iff.mp hv e heS
  · intro v hv
    rw [LinearMap.mem_ker]
    exact Pi.mem_spanSubset_iff.mp hv e heT

theorem au_score_nonzero {n:ℕ} (W:Submodule F (Fin n→F))(hW:0<finrank F W) :
    ∃ w:(Fin n→F)→ₗ[F] F,∃ x∈W,w x≠0 := by
  obtain ⟨x,hx⟩:=Module.finrank_pos_iff_exists_ne_zero.mp hW
  have hval:x.val≠0 := by
    intro h
    apply hx
    exact Subtype.ext h
  obtain ⟨i,hi⟩:∃i:Fin n,x.val i≠0:=by
    by_contra! h
    apply hval
    funext i
    exact h i
  exact ⟨auEval F i,x.val,x.property,hi⟩

#print axioms au_distinct_kernels
#print axioms au_score_nonzero
end
end PureMulti
