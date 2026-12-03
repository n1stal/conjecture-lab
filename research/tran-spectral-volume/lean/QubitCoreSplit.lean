module
public import QubitLocalMaps
public import QubitSpectralBuffer

@[expose] public section
open Matrix Finset Complex PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
variable {A B I K:Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq K]

theorem two_sep_add {X Y:Matrix (A×B) (A×B) ℂ} (hx:Separable X) (hy:Separable Y):Separable (X+Y):=by
  obtain ⟨m,u,x,y,hu,h⟩:=hx
  obtain ⟨n,v,z,t,hv,g⟩:=hy
  refine ⟨m+n,Fin.addCases u v,Fin.addCases x z,Fin.addCases y t,?_,?_⟩
  · intro i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa using hu j
    · simpa using hv j
  · rw [h,g,Fin.sum_univ_add];simp

theorem sub_univ_nonneg (e:I↪K) (F:K→ℝ) (hf:∀i,0≤F i):∑i,F (e i)≤∑j,F j:=by
  calc _=∑ j∈(univ.map e),F j:=by simp
       _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>hf j)

theorem sub_frob_le (e:I↪K) (X:Matrix K K ℂ):eFrob (X.submatrix e e)≤eFrob X:=by
  unfold eFrob
  calc _≤∑i,∑j,‖X (e i) j‖^2:=sum_le_sum fun i _=>sub_univ_nonneg e (fun j=>‖X (e i) j‖^2) (fun j=>sq_nonneg _)
       _≤_:=sub_univ_nonneg e (fun i=>∑j,‖X i j‖^2) (fun j=>sum_nonneg fun i _=>sq_nonneg _)

theorem arbitrary_reservoir (T:Finset B) (q:ℝ) (hq:0<q) (h1:q≤1)
    (E:Matrix (A×B) (A×B) ℂ) (he:E.IsHermitian) (hE:eFrob E≤q^2):Separable (resRaw T q E):=by
  have hh:(resFiltered T q E).IsHermitian:=by
    ext i j;change conj ((resCoeff T q j.2 i.2:ℝ)*E j i)=(resCoeff T q i.2 j.2:ℂ)*E i j
    rw [map_mul,conj_ofReal,resCoeff_symm T q j.2 i.2]
    congr 1;exact congrFun (congrFun he.eq i) j
  have hle:eFrob (resFiltered T q E)≤1:=by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    simpa only [mul_one] using (resFrob_bound T q hq h1 E).trans hE
  rw [raw_local _ _ hq.ne']
  apply separable_localD
  apply arbitrary_unit_ball (Matrix.isHermitian_one.add hh)
  simpa [add_sub_cancel_left] using hle

def locP (T:Finset B):Matrix (A×B) (A×B) ℂ:=fun i j=>if i=j ∧ i.2∈T then 1 else 0
theorem pt_locP (T:Finset B):(HildebrandPhysical.pt (locP (A:=A) T))=locP T:=by
   ext ⟨a,i⟩ ⟨b,j⟩;simp [HildebrandPhysical.pt,locP,Prod.mk.injEq,eq_comm]
theorem locP_coord (T:Finset B):locP (A:=A) T=coordinateP (univ ×ˢ T):=by
   ext i j;by_cases h:i=j <;> simp [locP,coordinateP,Matrix.diagonal_apply,h]
def core (U S:Finset B) (q:ℝ) (X:Matrix (A×B) (A×B) ℂ):Matrix (A×(↑S:Set B)) (A×(↑S:Set B)) ℂ:=
  bobPull Subtype.val (X-q^2 • locP (S\U))
def stail (U S:Finset B):Finset (↑(Uᶜ):Set B):=univ.filter fun j=>j.val∈S
def residual (U S:Finset B) (q:ℝ) (E:Matrix (A×B) (A×B) ℂ):Matrix (A×(↑(Uᶜ):Set B)) (A×(↑(Uᶜ):Set B)) ℂ:=
  resRaw (stail U S) q (bobPull Subtype.val E)

theorem residual_separable (U S:Finset B) (q:ℝ) (hq:0<q) (h1:q≤1) (E:Matrix (A×B) (A×B) ℂ)
    (he:E.IsHermitian) (hE:eFrob E≤q^2):Separable (residual U S q E):=by
  let f:(A×(↑(Uᶜ):Set B))↪(A×B):=⟨fun x=>(x.1,x.2.val),fun x y h=>Prod.ext (congrArg (fun t:A×B=>t.1) h) (Subtype.ext (congrArg (fun t:A×B=>t.2) h))⟩
  exact arbitrary_reservoir _ q hq h1 _ (he.submatrix f) ((sub_frob_le f E).trans hE)

theorem compensated_split (U S:Finset B) (hu:U⊆S) (q:ℝ) (X Z:Matrix (A×B) (A×B) ℂ)
    (hZ:∀i j,¬(i.2∈U ∧ j.2∈U)→Z i j=0)
    (hUL:∀i j,(i.2∈U ∧ j.2∉S) ∨ (j.2∈U ∧ i.2∉S)→X i j=0):
   X=bobExtend S (core U S q X)+bobExtend Uᶜ (residual U S q (X-1+Z)):=by
  ext i j
  by_cases eq:i=j
  · subst j
    by_cases iu:i.2∈U
    · have is:=hu iu
      simp [bobExtend,core,bobPull,locP,residual,resRaw,stail,iu,is]
    · have zz:=hZ i i (by simp [iu])
      by_cases is:i.2∈S <;> simp [bobExtend,core,bobPull,locP,residual,resRaw,stail,iu,is,zz,sub_eq_add_neg,Complex.real_smul]
  · have neq : ∀ {hi:i.2∈Uᶜ} {hj:j.2∈Uᶜ}, ((i.1,⟨i.2,hi⟩):A×(↑(Uᶜ):Set B))≠(j.1,⟨j.2,hj⟩) := by
      intro hi hj h;apply eq;exact congrArg (fun z:A×(↑(Uᶜ):Set B)=>(z.1,z.2.val)) h
    by_cases iu:i.2∈U <;> by_cases ju:j.2∈U <;> by_cases is:i.2∈S <;> by_cases js:j.2∈S
    all_goals try exact (is (hu iu)).elim
    all_goals try exact (js (hu ju)).elim
    all_goals try have zz:=hZ i j (by tauto)
    all_goals try have xx:=hUL i j (by tauto)
    all_goals simp_all [bobExtend,core,bobPull,locP,residual,resRaw,stail,Matrix.one_apply]

theorem compensated_core_entangled (U S:Finset B) (hu:U⊆S) (q:ℝ) (hq:0<q) (h1:q≤1)
    (X Z:Matrix (A×B) (A×B) ℂ) (he:(X-1+Z).IsHermitian) (hf:eFrob (X-1+Z)≤q^2) (hx:¬Separable X)
    (hZ:∀i j,¬(i.2∈U ∧ j.2∈U)→Z i j=0) (hUL:∀i j,(i.2∈U ∧ j.2∉S) ∨ (j.2∈U ∧ i.2∉S)→X i j=0):
    ¬Separable (core U S q X):=by
  intro h;apply hx;rw [compensated_split U S hu q X Z hZ hUL]
  exact two_sep_add (bobExtend_sep _ _ h) (bobExtend_sep _ _ (residual_separable U S q hq h1 _ he hf))
#print axioms compensated_core_entangled
end
end QubitCollar
