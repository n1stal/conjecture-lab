module
public import F12DynamicsCore
@[expose] public section
noncomputable section
open scoped BigOperators Matrix Kronecker
open Matrix
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

section LinearTensor
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem linVec_expansion {W:Type*} [AddCommGroup W] [Module ℝ W]
    (f:Vec ι→ₗ[ℝ] W) (a:Vec ι) :
    f a=∑ i,a i • f (Pi.single i 1) := by
  have h : a=∑ i,a i • Pi.single i (1:ℝ) := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hbj; simp [Pi.single_eq_of_ne hbj.symm]
    · simp
  conv_lhs => rw [h]
  simp

theorem lin_eq_of_span {V W:Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {s:Set V} (hs:Submodule.span ℝ s=⊤)
    {f g:V→ₗ[ℝ]W} (h:∀x∈s,f x=g x) : f=g := by
  have hh : s⊆LinearMap.ker (f-g) := by
    intro x hx; simp [LinearMap.mem_ker,h x hx]
  have hh' := Submodule.span_le.mpr hh
  rw [hs] at hh'
  apply LinearMap.ext; intro x
  have hm := hh' (by trivial : x∈(⊤:Submodule ℝ V))
  simpa [LinearMap.mem_ker,sub_eq_zero] using hm

theorem lin_eq_on_tensors {W:Type*} [AddCommGroup W] [Module ℝ W]
    {f g:Vec (ι×κ)→ₗ[ℝ]W} (h:∀(a:Vec ι)(b:Vec κ),f (tensor a b)=g (tensor a b)) :
    f=g := by
  apply lin_eq_of_span (span_products (s:=Set.univ) (t:=Set.univ) (by simp) (by simp))
  rintro _ ⟨a,_,b,_,rfl⟩; exact h a b

/-- Literal Kronecker action on the full real local-tomographic coefficient space. -/
def tenMap (A:Vec ι→ₗ[ℝ]Vec ι) (B:Vec κ→ₗ[ℝ]Vec κ) :
    Vec (ι×κ)→ₗ[ℝ]Vec (ι×κ) where
  toFun x := fun ij=>∑ kl:ι×κ,
    A (Pi.single kl.1 1) ij.1*B (Pi.single kl.2 1) ij.2*x kl
  map_add' x y := by ext ij; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by
    ext ij; simp [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro kl hkl; ring

theorem tenMap_tensor (A:Vec ι→ₗ[ℝ]Vec ι) (B:Vec κ→ₗ[ℝ]Vec κ) (a:Vec ι) (b:Vec κ) :
    tenMap A B (tensor a b)=tensor (A a) (B b) := by
  ext ⟨i,j⟩
  simp only [tenMap,LinearMap.coe_mk,AddHom.coe_mk,tensor,Fintype.sum_prod_type]
  rw [linVec_expansion A a,linVec_expansion B b]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  apply Finset.sum_congr rfl; intro l hl; ring

theorem tenMap_comp (A A':Vec ι→ₗ[ℝ]Vec ι) (B B':Vec κ→ₗ[ℝ]Vec κ) :
    (tenMap A B).comp (tenMap A' B')=tenMap (A.comp A') (B.comp B') := by
  apply lin_eq_on_tensors
  intro a b; simp [tenMap_tensor]
theorem tenMap_id : tenMap (LinearMap.id:Vec ι→ₗ[ℝ]Vec ι)
    (LinearMap.id:Vec κ→ₗ[ℝ]Vec κ)=LinearMap.id := by
  apply lin_eq_on_tensors; intro a b; simp [tenMap_tensor]

def tenEquiv (A:Vec ι≃ₗ[ℝ]Vec ι) (B:Vec κ≃ₗ[ℝ]Vec κ) :
    Vec (ι×κ)≃ₗ[ℝ]Vec (ι×κ) :=
  LinearEquiv.ofLinearMap (tenMap A.toLinearMap B.toLinearMap)
    (tenMap A.symm.toLinearMap B.symm.toLinearMap)
    (by rw [tenMap_comp]; simp [tenMap_id])
    (by rw [tenMap_comp]; simp [tenMap_id])
end LinearTensor

def lMap (U:Op Q) (z w:ℂ) : L→ₗ[ℝ]L := tenMap (qMap PB1 U) (rot z w)
def lEquiv (U:Op Q) (hU:Unitary U) (z w:ℂ) (hz:Circle z) (hw:Circle w) : L≃ₗ[ℝ]L :=
  tenEquiv (qEquiv PB1 U hU) (rotEquiv z w hz hw)

theorem lMap_gen (U:Op Q) (z w:ℂ) (u:Ket Q) (a b:ℂ) :
    lMap U z w (tensor (qcoord u) (gval a b)) =
      tensor (qcoord (U*ᵥu)) (gval (z*a) (w*b)) := by
  rw [lMap,tenMap_tensor,rot_gval]
  unfold qcoord; rw [qMap_proj]

theorem lMap_id : lMap 1 1 1=LinearMap.id := by
  simp [lMap,qMap_one,rot_one,tenMap_id]

theorem lMap_comp (U V:Op Q) (z w a b:ℂ) :
    (lMap U z w).comp (lMap V a b)=lMap (U*V) (z*a) (w*b) := by
  simp [lMap,tenMap_comp,qMap_comp,rot_comp]

theorem lMap_preserve (U:Op Q) (hU:Unitary U) (z w:ℂ) (hz:Circle z) (hw:Circle w) :
    ∀x∈omegaL,lMap U z w x∈omegaL := by
  apply hull_map
  rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨a,b,ha,hb,rfl⟩,rfl⟩
  rw [lMap_gen]
  exact subset_convexHull ℝ lGen ⟨_,⟨_,unitary_mulVec_unit hU hu,rfl⟩,
    _,⟨_,_,circle_mul hz ha,circle_mul hw hb,rfl⟩,rfl⟩

def AllowedLocal (T:L→ₗ[ℝ]L) : Prop :=
  ∃ (u:Ket Q) (z w:ℂ), UnitKet u ∧ Circle z ∧ Circle w ∧ T=lMap (su u) z w

theorem allowed_id : AllowedLocal LinearMap.id := by
  exact ⟨ketZp,1,1,ketZp_unit,circle_one,circle_one,by rw [su_one,lMap_id]⟩
theorem allowed_comp {A B:L→ₗ[ℝ]L} (hA:AllowedLocal A) (hB:AllowedLocal B) :
    AllowedLocal (A.comp B) := by
  rcases hA with ⟨u,z,w,hu,hz,hw,rfl⟩
  rcases hB with ⟨v,a,b,hv,ha,hb,rfl⟩
  refine ⟨su u*ᵥv,z*a,w*b,unitary_mulVec_unit (su_unitary u hu) hv,
    circle_mul hz ha,circle_mul hw hb,?_⟩
  rw [lMap_comp,su_comp]
theorem allowed_inv {T:L→ₗ[ℝ]L} (hT:AllowedLocal T) :
    ∃S:L→ₗ[ℝ]L,AllowedLocal S ∧ S.comp T=LinearMap.id ∧ T.comp S=LinearMap.id := by
  rcases hT with ⟨u,z,w,hu,hz,hw,rfl⟩
  refine ⟨lMap (su u)ᴴ (star z) (star w),?_,?_,?_⟩
  · refine ⟨_,_,_,su_inv_unit hu,circle_star hz,circle_star hw,?_⟩
    rw [su_inv]
  · rw [lMap_comp,(su_unitary u hu).1,(circle_star_mul hz).1,(circle_star_mul hw).1,lMap_id]
  · rw [lMap_comp,(su_unitary u hu).2,(circle_star_mul hz).2,(circle_star_mul hw).2,lMap_id]
theorem allowed_preserves {T:L→ₗ[ℝ]L} (hT:AllowedLocal T) :
    ∀x∈omegaL,T x∈omegaL := by
  rcases hT with ⟨u,z,w,hu,hz,hw,rfl⟩
  exact lMap_preserve _ (su_unitary u hu) _ _ hz hw

/-- Transitivity is on every actual extreme state, not merely a chosen pure subset. -/
theorem local_transitive {a b:L} (ha:a∈omegaL.extremePoints ℝ) (hb:b∈omegaL.extremePoints ℝ) :
    ∃T:L→ₗ[ℝ]L,AllowedLocal T ∧ T a=b := by
  rw [local_pure] at ha hb
  rcases ha with ⟨_,⟨u,hu,rfl⟩,_,⟨z,w,hz,hw,rfl⟩,rfl⟩
  rcases hb with ⟨_,⟨v,hv,rfl⟩,_,⟨a,b,ha,hb,rfl⟩,rfl⟩
  obtain ⟨p,hp,hpu⟩:=su_transitive hu hv
  obtain ⟨s,hs,hsz⟩:=circle_transitive hz ha
  obtain ⟨t,ht,htw⟩:=circle_transitive hw hb
  exact ⟨lMap (su p) s t,⟨p,s,t,hp,hs,ht,rfl⟩,
    by rw [lMap_gen,hpu,hsz,htw]⟩

/-- Regrouping is the literal real tensor coordinate permutation. -/
def pack : AB≃ₗ[ℝ]Vec (PP×(D×D)) where
  toFun x := fun p=> x ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun x := fun p=> x ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv x := by ext ⟨⟨i,j⟩,⟨k,l⟩⟩; rfl
  right_inv x := by ext ⟨⟨i,k⟩,⟨j,l⟩⟩; rfl
  map_add' x y:=rfl
  map_smul' r x:=rfl

def bMap (U:Op QQ) (z w z' w':ℂ) : AB→ₗ[ℝ]AB :=
  pack.symm.toLinearMap.comp ((tenMap (qMap PB2 U)
    (tenMap (rot z w) (rot z' w'))).comp pack.toLinearMap)

theorem pack_word (u:Ket QQ) (z w z' w':ℂ) :
    pack (jointWord u z w z' w')=tensor (qqcoord u) (tensor (gval z w) (gval z' w')) := by
  ext ⟨⟨r,s⟩,⟨i,j⟩⟩; simp [pack,jointWord,tensor]; ring

theorem bMap_gen (U:Op QQ) (z w z' w':ℂ) (u:Ket QQ) (a b a' b':ℂ) :
    bMap U z w z' w' (jointWord u a b a' b') =
      jointWord (U*ᵥu) (z*a) (w*b) (z'*a') (w'*b') := by
  apply pack.injective
  simp only [bMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [pack_word,pack_word,tenMap_tensor,tenMap_tensor,rot_gval,rot_gval]
  unfold qqcoord
  rw [qMap_proj]

theorem bMap_id : bMap 1 1 1 1 1=LinearMap.id := by
  simp [bMap,qMap_one,rot_one,tenMap_id]

theorem bMap_comp (U V:Op QQ) (z w z' w' a b a' b':ℂ) :
    (bMap U z w z' w').comp (bMap V a b a' b')=
      bMap (U*V) (z*a) (w*b) (z'*a') (w'*b') := by
  apply LinearMap.ext; intro x
  simp only [bMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  apply congrArg pack.symm
  change ((tenMap (qMap PB2 U) (tenMap (rot z w) (rot z' w'))).comp
    (tenMap (qMap PB2 V) (tenMap (rot a b) (rot a' b')))) (pack x) = _
  rw [tenMap_comp,qMap_comp,tenMap_comp,rot_comp,rot_comp]

theorem bMap_preserve (U:Op QQ) (hU:Unitary U) (z w z' w':ℂ)
    (hz:Circle z) (hw:Circle w) (hz':Circle z') (hw':Circle w') :
    ∀x∈joint,bMap U z w z' w' x∈joint := by
  apply hull_map
  rintro _ ⟨u,a,b,a',b',hu,ha,hb,ha',hb',rfl⟩
  rw [bMap_gen]
  exact subset_convexHull ℝ bGen ⟨_,_,_,_,_,unitary_mulVec_unit hU hu,
    circle_mul hz ha,circle_mul hw hb,circle_mul hz' ha',circle_mul hw' hb',rfl⟩

/-- Ordinary joint reversible maps (a genuine group of normalized state symmetries). -/
def AllowedJoint (T:AB→ₗ[ℝ]AB) : Prop :=
  (∀x∈joint,T x∈joint) ∧
  ∃S:AB→ₗ[ℝ]AB,(∀x∈joint,S x∈joint) ∧ S.comp T=LinearMap.id ∧ T.comp S=LinearMap.id

theorem bMap_allowed (U:Op QQ) (hU:Unitary U) (z w z' w':ℂ)
    (hz:Circle z) (hw:Circle w) (hz':Circle z') (hw':Circle w') :
    AllowedJoint (bMap U z w z' w') := by
  refine ⟨bMap_preserve _ hU _ _ _ _ hz hw hz' hw',bMap Uᴴ (star z) (star w) (star z') (star w'),?_ ,?_,?_⟩
  · exact bMap_preserve _ (unitary_star hU) _ _ _ _ (circle_star hz) (circle_star hw)
      (circle_star hz') (circle_star hw')
  · rw [bMap_comp,hU.1,(circle_star_mul hz).1,(circle_star_mul hw).1,
      (circle_star_mul hz').1,(circle_star_mul hw').1,bMap_id]
  · rw [bMap_comp,hU.2,(circle_star_mul hz).2,(circle_star_mul hw).2,
      (circle_star_mul hz').2,(circle_star_mul hw').2,bMap_id]

theorem tensor_word_eq (u v:Ket Q) (a b a' b':ℂ) :
    tensor (tensor (qcoord u) (gval a b)) (tensor (qcoord v) (gval a' b')) =
      jointWord (ktensor u v) a b a' b' := by
  ext ⟨⟨i,s⟩,⟨j,t⟩⟩
  simp [tensor,jointWord,qcoord_tensor]; ring

theorem joint_product_move (U V:Op Q) (z w z' w':ℂ) :
    tenMap (lMap U z w) (lMap V z' w') = bMap (U⊗ₖV) z w z' w' := by
  apply lin_eq_of_span (span_products lGen_span lGen_span)
  rintro _ ⟨_,⟨_,⟨u,hu,rfl⟩,_,⟨a,b,ha,hb,rfl⟩,rfl⟩,
    _,⟨_,⟨v,hv,rfl⟩,_,⟨a',b',ha',hb',rfl⟩,rfl⟩,rfl⟩
  rw [tenMap_tensor,lMap_gen,lMap_gen,tensor_word_eq,tensor_word_eq,bMap_gen,kron_mulVec]

theorem allowed_product_move {A B:L→ₗ[ℝ]L} (hA:AllowedLocal A) (hB:AllowedLocal B) :
    AllowedJoint (tenMap A B) := by
  rcases hA with ⟨u,z,w,hu,hz,hw,rfl⟩
  rcases hB with ⟨v,z',w',hv,hz',hw',rfl⟩
  rw [joint_product_move]
  exact bMap_allowed _ (unitary_kron (su_unitary u hu) (su_unitary v hv)) _ _ _ _ hz hw hz' hw'

#print axioms local_transitive
#print axioms allowed_product_move
end HybridGPT
