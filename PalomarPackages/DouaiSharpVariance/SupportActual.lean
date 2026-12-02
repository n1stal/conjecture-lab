module
public import SupportJacobian
public import SupportHV
public import SupportSlice
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
open scoped Topology Pointwise
namespace DouaiSharp
abbrev RC (n:ℕ):=ℝ × (ℝ × (Fin n→ℝ))
noncomputable def chartP {n:ℕ} (f:RC n→ₗ[ℝ]ℝ) : ℝ := f (1,0,0)
noncomputable def chartQ {n:ℕ} (f:RC n→ₗ[ℝ]ℝ) : ℝ := f (0,1,0)
noncomputable def chartU {n:ℕ} (f:RC n→ₗ[ℝ]ℝ) : Fin n→ℝ := fun i=>f (0,0,Pi.single i 1)
theorem chart_linear {n:ℕ} (f:RC n→ₗ[ℝ]ℝ) (x:RC n) :
    f x=chartP f*x.1 + (chartQ f*x.2.1 + dotProduct (chartU f) x.2.2):=by
  let g:=(LinearMap.inr ℝ ℝ (ℝ × (Fin n→ℝ))).comp (LinearMap.inr ℝ ℝ (Fin n→ℝ))
  have he: f.comp g=dotProductBilin ℝ ℝ (chartU f):=by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro k;rw [Pi.basisFun_apply];change chartU f k = dotProduct _ (Pi.single k 1)
    rw [dotProduct_single_one]
  have dec:x=x.1 • (1,0,0) + (x.2.1 • (0,1,0) + g x.2.2):=by ext <;> simp [g]
  have hx:=congrArg f dec
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hx
  have H:=congrArg (fun F:(Fin n→ℝ)→ₗ[ℝ]ℝ=>F x.2.2) he
  change f (g x.2.2)=dotProduct (chartU f) x.2.2 at H;rw [H] at hx
  simpa only [chartP,chartQ,mul_comm (f (1,0,0)),mul_comm (f (0,1,0))] using hx

noncomputable def trueChart {n:ℕ} (e:(Fin (n+2)→ℤ)≃ₗ[ℤ]ℤ×(ℤ×(Fin n→ℤ))) (L:ℝ) (hl:L≠0) :
    (Fin (n+2)→ℝ)≃ₗ[ℝ]RC n :=
  (productRealExtend e).trans (shearEquiv L hl)
noncomputable def chartForm {n:ℕ} (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n) (z:Fin (n+2)→ℤ) :
    RC n→ₗ[ℝ]ℝ := (dotProductBilin ℝ ℝ (castVec z)).comp g.symm.toLinearMap

theorem chart_transversal {n:ℕ} (B:Finset (Fin (n+2)→ℤ))
    (hB:∀u∈B,∃x:Fin (n+2)→ℝ,dotProduct (castVec u) x=1 ∧ ∀v∈B,v≠u→dotProduct (castVec v) x<1)
    {u v z:Fin (n+2)→ℤ} (hu:u∈B) (hv:v∈B) (hz:z∈B) (huv:u≠v) (hzu:z≠u) (hzv:z≠v)
    (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n)
    (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (gv:∀x,(g x).2.1=dotProduct (castVec v) x):
    let f:=chartForm g z
    chartU f≠0 ∨ 1-chartP f-chartQ f≠0:=by
  classical
  intro f;by_contra! h
  obtain ⟨U,off⟩:=h
  have ton:chartQ f=1-chartP f:=by linarith
  apply exposed_no_three_collinear B hB hu hv hz huv hzu hzv (chartP f)
  ext k
  let one:Fin (n+2)→ℝ:=Pi.single k 1
  have he:=chart_linear f (g one)
  change dotProduct (castVec z) (g.symm (g one))=_ at he
  rw [g.symm_apply_apply,gu,gv,U,zero_dotProduct,add_zero,ton] at he
  simpa only [one,dotProduct_single_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using he

def pairBody {n:ℕ} (A:Finset (Fin n→ℤ)) (u v:Fin n→ℤ) (a b:ℝ) : Set (Fin n→ℝ) :=
  {x|dotProduct (castVec u) x≤a ∧ dotProduct (castVec v) x≤b ∧
     ∀i∈A,i≠u→i≠v→dotProduct (castVec i) x≤1}
theorem pair_double_cover {n:ℕ} (A:Finset (Fin n→ℤ)) (u v:Fin n→ℤ) {a b:ℝ}
    (ha:a≤2) (hb:b≤2) : pairBody A u v a b ⊆ (2:ℝ) • bodyOn A:=by
  rintro x ⟨xu,xv,hw⟩
  refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩;intro i hi
  rw [dotProduct_smul,smul_eq_mul]
  by_cases hu:i=u
  · subst i;linarith
  by_cases hv:i=v
  · subst i;linarith
  linarith [hw i hi hu hv]

/-- Compact localization of both perturbed facets, without a common
combinatorial type assumption. -/
theorem chart_common_box {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ)
    (hc:IsCompact (bodyOn A)) (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n):
    ∃ (J:Set ℝ) (K:Set (Fin n→ℝ)), IsCompact J ∧ IsCompact K ∧ J∈𝓝 (1:ℝ) ∧
     ∀a≤(2:ℝ),∀b≤(2:ℝ),∀x∈pairBody A u v a b,
       (g x).1∈J ∧ (g x).2.1∈J ∧ (g x).2.2∈K:=by
  let C:=g '' ((2:ℝ) • bodyOn A)
  have hc':IsCompact C:=(hc.image (continuous_const_smul (2:ℝ))).image g.toLinearMap.continuous_of_finiteDimensional
  let J₁:Set ℝ:=Prod.fst '' C
  let J₂:Set ℝ:=(fun x:RC n=>x.2.1) '' C
  let K:Set (Fin n→ℝ):=(fun x:RC n=>x.2.2) '' C
  let J:=(J₁∪J₂)∪Icc 0 2
  have jn:J∈𝓝 (1:ℝ):=Filter.mem_of_superset (Icc_mem_nhds (by norm_num: (0:ℝ)<1) (by norm_num: (1:ℝ)<2)) Set.subset_union_right
  refine ⟨J,K,((hc'.image continuous_fst).union (hc'.image (continuous_fst.comp continuous_snd))).union isCompact_Icc,
     hc'.image (continuous_snd.comp continuous_snd),jn,?_⟩
  intro a ha b hb x hx
  have mem:g x∈C:=⟨x,pair_double_cover A u v ha hb hx,rfl⟩
  exact ⟨Or.inl (Or.inl ⟨_,mem,rfl⟩),Or.inl (Or.inr ⟨_,mem,rfl⟩),⟨_,mem,rfl⟩⟩

noncomputable def ridgeSection {n:ℕ} (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n)
    (A:Finset (Fin (n+2)→ℤ)) :Set (Fin n→ℝ):={z|g.symm (1,1,z)∈bodyOn A}

/-- The actual, unboxed support-volume derivative for an irredundant
H-polytope, in a full measured support coordinate chart. -/
theorem mixed_actual {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ)
    (au:u∈A) (av:v∈A) (hne:u≠v) (compact:IsCompact (bodyOn A))
    (exposed:∀u∈A,∃x:Fin (n+2)→ℝ,dotProduct (castVec u) x=1 ∧ ∀v∈A,v≠u→dotProduct (castVec v) x<1)
    (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n)
    (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (gv:∀x,(g x).2.1=dotProduct (castVec v) x)
    (c:ℝ) (cp:0<c)
    (jac:∀T:Set (RC n),MeasurableSet T→volume (g ⁻¹' T) = ENNReal.ofReal c*volume T) :
    HasDerivAt (fun b=>deriv (fun a=>(volume (pairBody A u v a b)).toReal) 1)
      (c*(volume (ridgeSection g A)).toReal) 1:=by
  classical
  obtain ⟨J,K,jc,kc,jn,hbox⟩:=chart_common_box A u v compact g
  let I:Type:=↥((A.erase u).erase v)
  let F:=fun i:I=>chartForm g (i.1)
  let p:=fun i:I=>chartP (F i)
  let q:=fun i:I=>chartQ (F i)
  let U:=fun i:I=>chartU (F i)
  have imem:∀i:I,i.1∈A ∧ i.1≠u ∧ i.1≠v:=by
    intro i;have h:=i.2;change i.1∈(A.erase u).erase v at h;simp only [mem_erase] at h;tauto
  have tran:∀i:I,U i≠0 ∨ 1-p i-q i≠0:=by
    intro i;obtain ⟨a,b,d⟩:=imem i
    exact chart_transversal A exposed au av a hne b d g gu gv
  have first:∀i:I,U i≠0 ∨ q i≠0 ∨ 1-p i≠0:=by
    intro i;have h:=tran i;by_cases h1:U i=0 <;> by_cases h2:q i=0 <;> simp_all
  let S:=fun b:ℝ=>(J×ˢ((J∩Iic b)×ˢK))∩
     {r:RC n|∀i:I,q i*r.2.1+dotProduct (U i) r.2.2≤1-p i*r.1}
  let T:=fun a b:ℝ=>S b∩(Prod.fst ⁻¹' Iic a)
  have Tmeas:∀a b,MeasurableSet (T a b):=by
    intro a b;apply MeasurableSet.inter _ (measurable_fst measurableSet_Iic)
    apply MeasurableSet.inter (jc.measurableSet.prod ((jc.measurableSet.inter measurableSet_Iic).prod kc.measurableSet))
    rw [show {r:RC n|∀i:I,q i*r.2.1+dotProduct (U i) r.2.2≤1-p i*r.1} =
      ⋂i:I,{r|q i*r.2.1+dotProduct (U i) r.2.2≤1-p i*r.1} by ext;simp]
    apply MeasurableSet.iInter;intro i
    exact measurableSet_le (by unfold dotProduct;fun_prop) (by fun_prop)
  have form:∀i:I,∀x:Fin (n+2)→ℝ,dotProduct (castVec i.1) x=
    p i*(g x).1+(q i*(g x).2.1+dotProduct (U i) (g x).2.2):=by
    intro i x;have H:=chart_linear (F i) (g x)
    change dotProduct (castVec i.1) (g.symm (g x))=_ at H;rwa [g.symm_apply_apply] at H
  have sset:∀a≤(2:ℝ),∀b≤(2:ℝ),pairBody A u v a b=g ⁻¹' T a b:=by
    intro a ha b hb;ext x;constructor
    · intro hx;obtain ⟨sj,tj,zk⟩:=hbox a ha b hb x hx
      obtain ⟨ua,vb,oth⟩:=hx
      refine ⟨⟨⟨sj,⟨tj,?_⟩,zk⟩,?_⟩,?_⟩
      · change (g x).2.1≤b;rw [gv];exact vb
      · intro i;obtain ⟨hi,ui,vi⟩:=imem i
        have h:=oth i.1 hi ui vi;rw [form i x] at h;linarith
      · change (g x).1≤a;rw [gu];exact ua
    · rintro ⟨⟨⟨_,⟨_,vb⟩,_⟩,oth⟩,ua⟩
      refine ⟨?_,?_,?_⟩
      · rw [←gu];exact ua
      · rw [←gv];exact vb
      · intro z za zu zv;let iz:I:=⟨z,mem_erase.mpr ⟨zv,mem_erase.mpr ⟨zu,za⟩⟩⟩
        have hh:=oth iz;change q iz*(g x).2.1+dotProduct (U iz) (g x).2.2≤1-p iz*(g x).1 at hh
        rw [show z=iz.1 from rfl,form iz x];linarith
  have valseq:∀a≤(2:ℝ),∀b≤(2:ℝ),(volume (pairBody A u v a b)).toReal=c*cutVolume (S b) a:=by
    intro a ha b hb;rw [sset a ha b hb,jac _ (Tmeas a b),ENNReal.toReal_mul,ENNReal.toReal_ofReal cp.le];rfl
  have sr:ridgeSection g A=K∩supportBody U (fun i=>1-p i*1-q i*1):=by
    ext z;let x:=g.symm (1,1,z)
    have Hx:g x=(1,1,z):=g.apply_symm_apply _
    have ux:dotProduct (castVec u) x=1:=by rw [←gu,Hx]
    have vx:dotProduct (castVec v) x=1:=by rw [←gv,Hx]
    have fo:∀i:I,dotProduct (castVec i.1) x=p i+(q i+dotProduct (U i) z):=by
      intro i;simpa only [Hx,mul_one] using form i x
    constructor
    · intro hz
      have hx:x∈bodyOn A:=hz
      have hp:x∈pairBody A u v 1 1:=⟨ux.le,vx.le,fun i hi _ _=>hx i hi⟩
      have mask:=(hbox 1 (by norm_num) 1 (by norm_num) x hp).2.2
      rw [Hx] at mask
      refine ⟨mask,fun i=>?_⟩
      have h:=hx i.1 (imem i).1;rw [fo i] at h
      change dotProduct (U i) z≤_;linarith
    · rintro ⟨_,hz⟩;change x∈bodyOn A;intro i hi
      by_cases ui:i=u
      · subst i;exact ux.le
      by_cases vi:i=v
      · subst i;exact vx.le
      let iz:I:=⟨i,mem_erase.mpr ⟨vi,mem_erase.mpr ⟨ui,hi⟩⟩⟩
      have H:=hz iz;change dotProduct (U iz) z≤1-p iz*1-q iz*1 at H
      rw [show i=iz.1 from rfl,fo iz];linarith
  have hd:=mixed_facet_volume_derivative U p q (fun _=>1) K kc.measurableSet kc.measure_lt_top.ne
    1 1 J jc.measurableSet jc.measure_lt_top.ne jn jn (by simpa using first) (Or.inl (by simpa using tran))
  change HasDerivAt (fun b=>deriv (fun a=>cutVolume (S b) a) 1) _ 1 at hd
  rw [sr]
  apply (hd.const_mul c).congr_of_eventuallyEq
  have ev:∀ᶠt:ℝ in 𝓝 1,t≤2:=Filter.Tendsto.eventually_le_const (by norm_num) tendsto_id
  filter_upwards [ev] with b hb
  have ea:(fun a=>(volume (pairBody A u v a b)).toReal)=ᶠ[𝓝 1](fun a=>c*cutVolume (S b) a):=
    ev.mono (fun a ha=>valseq a ha b hb)
  rw [ea.deriv_eq,deriv_const_mul_field]

/-- Actual positive (or lower-dimensional nonempty) intersection of two
true facets in the original H/V model. All chart and Jacobian hypotheses
of the analytic calculation are discharged; the section uses the complete
saturated tangent lattice. -/
theorem hv_mixed_incident {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals)
    (exposed:∀u∈A,∃x:Fin (n+2)→ℝ,dotProduct (castVec u) x=1 ∧ ∀v∈A,v≠u→dotProduct (castVec v) x<1)
    {u v:Fin (n+2)→ℤ} (au:u∈A) (av:v∈A) (hne:u≠v)
    (hface:∃x∈bodyOn A,dotProduct (castVec u) x=1 ∧ dotProduct (castVec v) x=1):
    ∃ (e:(Fin (n+2)→ℤ)≃ₗ[ℤ]ℤ×(ℤ×(Fin n→ℤ))) (hL:(latticeLength u v:ℝ)≠0),
      let g:=trueChart e (latticeLength u v:ℝ) hL
      (∀x, (g x).1 = dotProduct (castVec u) x ∧ (g x).2.1=dotProduct (castVec v) x) ∧
      HasDerivAt (fun b=>deriv (fun a=>(volume (pairBody A u v a b)).toReal) 1)
        ((latticeLength u v:ℝ)⁻¹*(volume (ridgeSection g A)).toReal) 1:=by
  obtain ⟨x,hx,ux,vx⟩:=hface
  rw [same] at hx
  obtain ⟨w,_,uw,vw⟩:=common_lattice_vertex P (sub au) (sub av) hx ux vx
  obtain ⟨e,hcoord,hjac⟩:=exists_measured_ridge_chart u v w hne uw vw
  have hL:0<(latticeLength u v:ℝ):=by exact_mod_cast length_pos hne
  refine ⟨e,hL.ne',hcoord,?_⟩
  apply mixed_actual A u v au av hne (same ▸ hv_compact P) exposed (trueChart e (latticeLength u v:ℝ) hL.ne') (fun x=>(hcoord x).1) (fun x=>(hcoord x).2)
    _ (inv_pos.mpr hL) hjac

theorem measurable_pairBody {n:ℕ} (A:Finset (Fin n→ℤ)) (u v:Fin n→ℤ) (a b:ℝ):
    MeasurableSet (pairBody A u v a b):=by
  classical
  have E:pairBody A u v a b = {x|dotProduct (castVec u) x≤a}∩
    ({x|dotProduct (castVec v) x≤b}∩bodyOn ((A.erase u).erase v)):=by
    ext x; simp [pairBody,bodyOn];intro _ _;constructor <;> intro H i h1 h2 h3
    · exact H i h3 h2 h1
    · exact H i h3 h2 h1
  rw [E,bodyOn_as_support]
  exact (measurableSet_le (by unfold dotProduct;fun_prop) measurable_const).inter
    ((measurableSet_le (by unfold dotProduct;fun_prop) measurable_const).inter (support_closed _ _).measurableSet)

/-- Genuinely disjoint facets: mixed derivative is zero on a neighbourhood,
from a uniform integer margin and finite-additivity of actual volumes. -/
theorem hv_mixed_disjoint {n:ℕ} (P:ReflexiveHV (Fin n)) (A:Finset (Fin n→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals)
    {u v:Fin n→ℤ} (au:u∈A) (av:v∈A)
    (hno:¬∃w∈P.vertices,dotProduct u w=1 ∧ dotProduct v w=1):
    HasDerivAt (fun b=>deriv (fun a=>(volume (pairBody A u v a b)).toReal) 1) 0 1:=by
  classical
  let V:=fun a b:ℝ=>(volume (pairBody A u v a b)).toReal
  let K:=pairBody A u v
  have finite:∀a≤(2:ℝ),∀b≤(2:ℝ),volume (K a b)≠⊤:=by
    intro a ha b hb
    have hc:IsCompact ((2:ℝ) • bodyOn A):=by rw [same];exact (hv_compact P).image (continuous_const_smul (2:ℝ))
    exact ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono (pair_double_cover A u v ha hb))
  let J:=Icc (3/4:ℝ) (5/4)
  have jn:J∈𝓝 (1:ℝ):=Icc_mem_nhds (by norm_num) (by norm_num)
  let R:ℝ:=5/4
  have alg:∀a∈J,∀b∈J,V a b=V a R+(V R b-V R R):=by
    intro a ha b hb
    have G:K a R∪K R b=K R R:=by
      ext x;constructor
      · rintro (⟨xu,xv,oth⟩|⟨xu,xv,oth⟩)
        · exact ⟨le_trans xu ha.2,xv,oth⟩
        · exact ⟨xu,le_trans xv hb.2,oth⟩
      · rintro ⟨xu,xv,oth⟩
        by_cases ua:dotProduct (castVec u) x≤a
        · exact Or.inl ⟨ua,xv,oth⟩
        right;refine ⟨xu,?_,oth⟩;by_contra! vx
        have hcap:∀i∈A,dotProduct (castVec i) x≤5/4:=by
          intro i hi;by_cases ui:i=u
          · subst i;exact xu
          by_cases vi:i=v
          · subst i;exact xv
          exact (oth i hi ui vi).trans (by norm_num)
        exact separated_facet_slabs P A same (sub au) (sub av) hno hcap
          ⟨ha.1.trans (not_le.mp ua).le,hb.1.trans vx.le⟩
    have E:K a R∩K R b=K a b:=by
      ext x;constructor
      · rintro ⟨⟨ua,_,oth⟩,⟨_,vb,_⟩⟩;exact ⟨ua,vb,oth⟩
      · rintro ⟨ua,vb,oth⟩;exact ⟨⟨ua,vb.trans hb.2,oth⟩,⟨ua.trans ha.2,vb,oth⟩⟩
    have eq:=measure_union_add_inter (μ:=volume) (K a R) (measurable_pairBody A u v R b)
    change volume (K a R∪K R b)+volume (K a R∩K R b)=volume (K a R)+volume (K R b) at eq
    rw [G,E] at eq
    have hR:R≤2:=by norm_num [R]
    have vals:=congrArg ENNReal.toReal eq
    rw [ENNReal.toReal_add (finite R hR R hR) (finite a (ha.2.trans hR) b (hb.2.trans hR)),
      ENNReal.toReal_add (finite a (ha.2.trans hR) R hR) (finite R hR b (hb.2.trans hR))] at vals
    change V R R+V a b=V a R+V R b at vals;linarith
  apply (hasDerivAt_const (1:ℝ) (deriv (fun a=>V a R) 1)).congr_of_eventuallyEq
  filter_upwards [jn] with b hb
  have he:(fun a=>V a b)=ᶠ[𝓝 1](fun a=>V a R+(V R b-V R R)):=by filter_upwards [jn] with a ha;exact alg a ha b hb
  rw [he.deriv_eq,deriv_add_const]
end DouaiSharp
#print axioms DouaiSharp.hv_mixed_disjoint
#print axioms DouaiSharp.hv_mixed_incident
#print axioms DouaiSharp.mixed_actual
#print axioms DouaiSharp.chart_common_box
#print axioms DouaiSharp.chart_transversal
