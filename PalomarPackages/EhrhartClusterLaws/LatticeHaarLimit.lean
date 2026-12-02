module
public import LatticeSeparation
public import MixedHaar
@[expose] public section
open Finset Filter Set UnitAddTorus Complex MeasureTheory
open scoped Topology
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι]
def dotCircle (w:ι→ℤ)(x:UnitAddTorus ι):UnitAddCircle:=∑i,w i • x i
theorem mFourier_eq_dotCircle (w:ι→ℤ)(x:UnitAddTorus ι):
    mFourier w x=(AddCircle.toCircle (dotCircle w x):ℂ):=by
  classical
  have H (s:Finset ι):(∏i∈s,fourier (w i) (x i))=
      (AddCircle.toCircle (∑i∈s,w i • x i):ℂ):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s hi ih=>rw [prod_insert hi,sum_insert hi,ih,AddCircle.toCircle_add,Circle.coe_mul];rfl
  exact H univ
theorem mFourier_one_iff (w:ι→ℤ)(x:UnitAddTorus ι):
    mFourier w x=1 ↔ dotCircle w x=0:=by
  rw [mFourier_eq_dotCircle]
  constructor
  · intro h
    apply AddCircle.injective_toCircle one_ne_zero
    ext1
    simpa using h
  · rintro h
    simp [h]
def annihilator (N:Submodule ℤ (ι→ℤ)):AddSubgroup (UnitAddTorus ι) where
  carrier:={x|∀w∈N,dotCircle w x=0}
  zero_mem':=by intro w _;simp [dotCircle]
  add_mem':=by
    intro x y hx hy w hw
    simp only [dotCircle,Pi.add_apply,smul_add,sum_add_distrib]
    rw [show (∑i,w i • x i)=0 from hx w hw,show (∑i,w i • y i)=0 from hy w hw,add_zero]
  neg_mem':=by
    intro x hx w hw
    simp only [dotCircle,Pi.neg_apply,smul_neg,sum_neg_distrib]
    rw [show (∑i,w i • x i)=0 from hx w hw,neg_zero]
theorem annihilator_closed (N:Submodule ℤ (ι→ℤ)):IsClosed (annihilator N:Set (UnitAddTorus ι)):=by
  have h:(annihilator N:Set (UnitAddTorus ι))=⋂w:↥N,{x:UnitAddTorus ι|dotCircle w.val x=0}:=by
    ext x;change (∀w∈N,dotCircle w x=0)↔_;simp
  rw [h]
  apply isClosed_iInter
  intro w
  apply isClosed_eq _ continuous_const
  unfold dotCircle
  fun_prop
instance annihilatorCompact (N:Submodule ℤ (ι→ℤ)):CompactSpace (annihilator N):=
  isCompact_iff_compactSpace.mp (annihilator_closed N).isCompact
theorem double_annihilator (N:Submodule ℤ (ι→ℤ))(w:ι→ℤ):
    (∀x:annihilator N,mFourier w x.val=1) ↔ w∈N:=by
  constructor
  · intro h
    by_contra hn
    obtain ⟨x,hx,hbad⟩:=integer_lattice_separation N w hn
    exact hbad ((mFourier_one_iff w x).mp (h ⟨x,hx⟩))
  · intro hw x
    exact (mFourier_one_iff w x.val).mpr (x.property w hw)
noncomputable def annHaar (N:Submodule ℤ (ι→ℤ)):Measure (annihilator N):=Measure.addHaarMeasure ⊤
instance annHaarProb (N:Submodule ℤ (ι→ℤ)):IsProbabilityMeasure (annHaar N):=
  ⟨Measure.addHaarMeasure_self⟩
instance annHaarInv (N:Submodule ℤ (ι→ℤ)):(annHaar N).IsAddRightInvariant:=by
  unfold annHaar
  infer_instance
/-- Every sequence of finite-torus lattices has a subsequence whose normalized
point counts converge against all continuous tests to the Haar law on an
explicit annihilator. Membership in that annihilator becomes exact eventually. -/
theorem lattice_Haar_subsequence {d:ℕ}(L:ℕ→Submodule ℤ (Fin d→ℤ))
    [∀n,Fintype (annihilator (L n))]:
    ∃σ:ℕ→ℕ, StrictMono σ ∧ ∃M:Submodule ℤ (Fin d→ℤ),
    (∀ᶠ n in atTop,annihilator (L (σ n))≤annihilator M) ∧
    ∀f:C(UnitAddTorus (Fin d),ℂ),
      Tendsto (fun n=>torusAverage (annihilator (L (σ n))) 0 f) atTop
        (𝓝 (imageIntegral (annihilator M).subtype continuous_subtype_val (annHaar M) f)):=by
  obtain ⟨σ,hσ,M,stab,ev⟩:=stabilize_dual L
  refine ⟨σ,hσ,M,?_,?_⟩
  · filter_upwards [ev] with n hn
    exact fun x hx w hw=>hx w (hn hw)
  · intro f
    apply finite_groups_to_image_haar
    intro w
    filter_upwards [stab w] with n hn
    simpa only [AddSubgroup.subtype_apply,double_annihilator] using hn
#print axioms lattice_Haar_subsequence
end EhrhartCluster
