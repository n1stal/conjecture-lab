module
public import SupportBM
public import SupportLatticeChart

@[expose] public section

open Matrix MeasureTheory Set Finset
namespace DouaiSharp
noncomputable def realExtend {n:ℕ} (e:(Fin n→ℤ)≃ₗ[ℤ](Fin n→ℤ)) :
    (Fin n→ℝ)→ₗ[ℝ](Fin n→ℝ):= Matrix.toLin' ((Int.castRingHom ℝ).mapMatrix (LinearMap.toMatrix' e.toLinearMap))
theorem realExtend_abs_det {n:ℕ} (e:(Fin n→ℤ)≃ₗ[ℤ](Fin n→ℤ)) :
    |LinearMap.det (realExtend e)|=1 := by
  let A:=LinearMap.toMatrix' e.toLinearMap
  have H:IsUnit A.det:=by
    simpa [A] using (e.isUnit_det (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n)))
  rw [←LinearMap.det_toMatrix'];dsimp only [realExtend];rw [LinearMap.toMatrix'_toLin',←RingHom.map_det]
  change |(A.det:ℝ)|=1
  rcases Int.isUnit_iff.mp H with H|H <;> rw [H] <;> norm_num

theorem realExtend_preserves_volume {n:ℕ} (e:(Fin n→ℤ)≃ₗ[ℤ](Fin n→ℤ)) (S:Set (Fin n→ℝ)) :
    volume (realExtend e '' S)=volume S := by
  rw [Measure.addHaar_image_linearMap,realExtend_abs_det];simp
theorem realExtend_cast {n:ℕ} (e:(Fin n→ℤ)≃ₗ[ℤ](Fin n→ℤ)) (x:Fin n→ℤ) :
    realExtend e (fun i=>(x i:ℝ))=fun i=>(e x i:ℝ) := by
  ext i
  have H:=congrFun (LinearMap.toMatrix'_mulVec e.toLinearMap x) i
  change (∑j, (((LinearMap.toMatrix' e.toLinearMap) i j:ℤ):ℝ)*(x j:ℝ)) = _
  change (∑j, (LinearMap.toMatrix' e.toLinearMap) i j*x j)=_ at H
  exact_mod_cast H

def headEquiv (R:Type*) [Semiring R] (n:ℕ) : (Fin (n+1)→R)≃ₗ[R]R×(Fin n→R) where
  toFun x:=(x 0,Fin.tail x)
  invFun x:=Fin.cons x.1 x.2
  left_inv:=Fin.cons_self_tail
  right_inv x:= by ext <;> simp
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def headTwo (R:Type*) [Semiring R] (n:ℕ) : (Fin (n+2)→R)≃ₗ[R]R×(R×(Fin n→R)):=
  (headEquiv R (n+1)).trans ((LinearEquiv.refl R R).prodCongr (headEquiv R n))
theorem headPreserving (n:ℕ) : MeasurePreserving (headEquiv ℝ n) volume volume := by
  convert volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0 using 1
  ext x <;> simp [headEquiv,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Fin.tail_def]
theorem headTwo_preserving (n:ℕ) : MeasurePreserving (headTwo ℝ n) volume volume := by
  exact ((MeasurePreserving.id volume).prod (headPreserving n)).comp (headPreserving (n+1))

theorem real_map_ext_lattice {n:ℕ} {E:Type*} [AddCommGroup E] [Module ℝ E]
    {f g:(Fin n→ℝ)→ₗ[ℝ] E} (h:∀x:Fin n→ℤ, f (fun k=>(x k:ℝ))=g (fun k=>(x k:ℝ))) : f=g:=by
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro i
  have H:=h (Pi.single i 1)
  have he:(fun k=>(((Pi.single i 1 : Fin n→ℤ) k:ℤ):ℝ))=(Pi.single i 1 : Fin n→ℝ):=by
    ext k;by_cases hk:k=i <;> simp [hk]
  simpa only [he,Pi.basisFun_apply] using H

noncomputable def realExtendEquiv {n:ℕ} (e:(Fin n→ℤ)≃ₗ[ℤ](Fin n→ℤ)) :
    (Fin n→ℝ)≃ₗ[ℝ](Fin n→ℝ):=by
  apply LinearEquiv.ofLinearMap (realExtend e) (realExtend e.symm)
  · apply real_map_ext_lattice;intro x
    change realExtend e (realExtend e.symm _) = _
    rw [realExtend_cast,realExtend_cast,e.apply_symm_apply];rfl
  · apply real_map_ext_lattice;intro x
    change realExtend e.symm (realExtend e _) = _
    rw [realExtend_cast,realExtend_cast,e.symm_apply_apply];rfl

theorem realExtend_preserving {n:ℕ} (e:(Fin n→ℤ)≃ₗ[ℤ](Fin n→ℤ)):
    MeasurePreserving (realExtendEquiv e) volume volume:=by
  change MeasurePreserving (realExtend e) volume volume
  refine ⟨(realExtend e).continuous_of_finiteDimensional.measurable,?_⟩
  have hd:=realExtend_abs_det e
  have hne:LinearMap.det (realExtend e)≠0:=by intro he;rw [he,abs_zero] at hd;norm_num at hd
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne,abs_inv,hd];simp

noncomputable def productRealExtend {n:ℕ} (e:(Fin (n+2)→ℤ)≃ₗ[ℤ]ℤ×(ℤ×(Fin n→ℤ))) :
    (Fin (n+2)→ℝ)≃ₗ[ℝ] ℝ×(ℝ×(Fin n→ℝ)) :=
  (realExtendEquiv (e.trans (headTwo ℤ n).symm)).trans (headTwo ℝ n)
theorem productRealExtend_preserving {n:ℕ} (e:(Fin (n+2)→ℤ)≃ₗ[ℤ]ℤ×(ℤ×(Fin n→ℤ))) :
    MeasurePreserving (productRealExtend e) volume volume :=
  (headTwo_preserving n).comp (realExtend_preserving _)
theorem productRealExtend_cast {n:ℕ} (e:(Fin (n+2)→ℤ)≃ₗ[ℤ]ℤ×(ℤ×(Fin n→ℤ))) (x:Fin (n+2)→ℤ):
    productRealExtend e (fun i=>(x i:ℝ))=
      (((e x).1:ℝ),((e x).2.1:ℝ),fun k=>((e x).2.2 k:ℝ)) :=by
  change headTwo ℝ n (realExtend _ _) = _
  rw [realExtend_cast]
  have H:∀z:Fin (n+2)→ℤ, headTwo ℝ n (fun k=>(z k:ℝ)) =
      (((headTwo ℤ n z).1:ℝ),((headTwo ℤ n z).2.1:ℝ),fun k=>((headTwo ℤ n z).2.2 k:ℝ)):=by intro z;rfl
  rw [H];simp

/-- Shear to the two actual (not divided by their lattice gcd) support heights. -/
def heightShear {n:ℕ} (L:ℝ) (x:ℝ×(ℝ×(Fin n→ℝ))) :
    ℝ×(ℝ×(Fin n→ℝ)) := (x.1,x.1-L*x.2.1,x.2.2)
theorem height_shear_volume {n:ℕ} (L:ℝ) (hL:0<L) (T:Set (ℝ×(ℝ×(Fin n→ℝ))))
    (hT:MeasurableSet T) :
    volume (heightShear L ⁻¹' T) = ENNReal.ofReal L⁻¹ *volume T :=by
  let c:=ENNReal.ofReal L⁻¹
  have one:(∀s:ℝ,∀D:Set ℝ,volume ((fun t:ℝ=>s-L*t) ⁻¹' D)=c*volume D):=by
    intro s D
    let B:=(fun t:ℝ=>s+t) ⁻¹' D
    have eq: ((fun t:ℝ=>s-L*t) ⁻¹' D)=(((-L) • ·) ⁻¹' B):=by
      ext t;simp only [Set.mem_preimage,smul_eq_mul,neg_mul,B];rfl
    rw [eq,Measure.addHaar_preimage_smul volume (neg_ne_zero.mpr hL.ne')]
    simp [B,c,abs_of_pos hL,Module.finrank_self]
  have hm:Measurable (heightShear (n:=n) L):=by unfold heightShear;fun_prop
  have hA:=hm hT
  rw [Measure.volume_eq_prod ℝ (ℝ×(Fin n→ℝ)),Measure.prod_apply hA,Measure.prod_apply hT,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr;intro s
  rw [Measure.volume_eq_prod ℝ (Fin n→ℝ),Measure.prod_apply_symm (measurable_prodMk_left hA),
    Measure.prod_apply_symm (measurable_prodMk_left hT),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr;intro z
  exact one s ((fun t=> (s,t,z)) ⁻¹' T)

/-- Actual joint support-coordinate chart and its normalized Lebesgue
Jacobian, derived from the two input normals, not provided as an assumption. -/
theorem exists_measured_ridge_chart {n:ℕ} (u v w:Fin (n+2)→ℤ) (hne:u≠v)
    (hu:dotProduct u w=1) (hv:dotProduct v w=1) :
    ∃ (e:(Fin (n+2)→ℤ)≃ₗ[ℤ] ℤ×(ℤ×(Fin n→ℤ))),
      let f:=fun x=>heightShear (latticeLength u v:ℝ) (productRealExtend e x)
      (∀x, (f x).1 = dotProduct (fun i=>(u i:ℝ)) x ∧
           (f x).2.1 = dotProduct (fun i=>(v i:ℝ)) x) ∧
      ∀T:Set (ℝ×(ℝ×(Fin n→ℝ))),MeasurableSet T→
        volume (f ⁻¹' T) = ENNReal.ofReal ((latticeLength u v:ℝ)⁻¹)*volume T :=by
  obtain ⟨e,he⟩:=exists_ridge_unimodular_chart u v w hne hu hv
  refine ⟨e,?_⟩;dsimp only
  constructor
  · let E:=productRealExtend e
    let a:=(LinearMap.fst ℝ ℝ (ℝ×(Fin n→ℝ))).comp E.toLinearMap
    let b:=(LinearMap.fst ℝ ℝ (Fin n→ℝ)).comp ((LinearMap.snd ℝ ℝ (ℝ×(Fin n→ℝ))).comp E.toLinearMap)
    have h₁:a=dotProductBilin ℝ ℝ (fun i=>(u i:ℝ)):=by
      apply real_map_ext_lattice;intro x
      change (productRealExtend e _).1=∑i,(u i:ℝ)*(x i:ℝ)
      rw [productRealExtend_cast]
      simp only;norm_cast;exact (he x).1
    have h₂:a-(latticeLength u v:ℝ) • b=dotProductBilin ℝ ℝ (fun i=>(v i:ℝ)):=by
      apply real_map_ext_lattice;intro x
      change (productRealExtend e _).1-(latticeLength u v:ℝ)*(productRealExtend e (fun k=>(x k:ℝ))).2.1=∑i,(v i:ℝ)*(x i:ℝ)
      rw [productRealExtend_cast]
      simp only;norm_cast;exact (he x).2.symm
    intro x;exact ⟨congrFun (congrArg DFunLike.coe h₁) x,congrFun (congrArg DFunLike.coe h₂) x⟩
  · intro T hT
    have hL:0<(latticeLength u v:ℝ):=by exact_mod_cast length_pos hne
    have hm:Measurable (heightShear (n:=n) (latticeLength u v:ℝ)):=by unfold heightShear;fun_prop
    calc
      _=volume (heightShear (latticeLength u v:ℝ) ⁻¹' T):=
        (productRealExtend_preserving e).measure_preimage (hm hT).nullMeasurableSet
      _= _:=height_shear_volume _ hL T hT

noncomputable def shearEquiv {n:ℕ} (L:ℝ) (hl:L≠0) : (ℝ×(ℝ×(Fin n→ℝ)))≃ₗ[ℝ](ℝ×(ℝ×(Fin n→ℝ))) where
  toFun := heightShear L
  invFun x:=(x.1,(x.1-x.2.1)/L,x.2.2)
  left_inv x:=by rcases x with ⟨s,t,z⟩;simp [heightShear,hl]
  right_inv x:=by rcases x with ⟨s,t,z⟩;simp [heightShear];field_simp;ring
  map_add' x y:=by ext <;> simp [heightShear,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' t x:=by ext <;> simp [heightShear,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
end DouaiSharp
#print axioms DouaiSharp.shearEquiv
#print axioms DouaiSharp.exists_measured_ridge_chart
#print axioms DouaiSharp.height_shear_volume
#print axioms DouaiSharp.productRealExtend_preserving
#print axioms DouaiSharp.realExtend_preserves_volume
#print axioms DouaiSharp.headTwo_preserving
