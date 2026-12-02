module
public import SupportGradient

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
open scoped Topology Pointwise
namespace DouaiSharp
def hPair {n:ℕ} (A:Finset (Fin n→ℤ)) (u v:Fin n→ℤ) (h:(Fin n→ℤ)→ℝ) (a b:ℝ):Set (Fin n→ℝ):=
  {x|dotProduct (castVec u) x≤a ∧ dotProduct (castVec v) x≤b ∧
     ∀i∈A,i≠u→i≠v→dotProduct (castVec i) x≤h i}
def hRidge {n:ℕ} (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n) (A:Finset (Fin (n+2)→ℤ))
    (u v:Fin (n+2)→ℤ) (h:(Fin (n+2)→ℤ)→ℝ):Set (Fin n→ℝ):=
  {z|g.symm (h u,h v,z)∈heightBody A h}
theorem hPair_update {n:ℕ} (A:Finset (Fin n→ℤ)) (u v:Fin n→ℤ) (hu:u∈A) (hv:v∈A) (ne:u≠v)
    (h:(Fin n→ℤ)→ℝ) (a b:ℝ):
    hPair A u v h a b=heightBody A (Function.update (Function.update h v b) u a):=by
  classical
  ext x;constructor
  · rintro ⟨xu,xv,H⟩ i hi
    by_cases eu:i=u
    · simpa [eu] using xu
    by_cases ev:i=v
    · simpa [ev,ne.symm] using xv
    simpa [Function.update_of_ne eu,Function.update_of_ne ev] using H i hi eu ev
  · intro hx;refine ⟨by simpa using hx u hu, by simpa [ne.symm] using hx v hv,?_⟩
    intro i hi eu ev;simpa [Function.update_of_ne eu,Function.update_of_ne ev] using hx i hi

theorem hPair_common_box {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ)
    (hc:IsCompact (bodyOn A)) (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n):
    ∃ (J:Set ℝ) (K:Set (Fin n→ℝ)), IsCompact J ∧ IsCompact K ∧ (∀x∈Ioo (0:ℝ) 2,J∈𝓝 x) ∧
      ∀h:(Fin (n+2)→ℤ)→ℝ,(∀i∈A,h i≤2)→∀a≤(2:ℝ),∀b≤(2:ℝ),∀x∈hPair A u v h a b,
       (g x).1∈J ∧ (g x).2.1∈J ∧ (g x).2.2∈K:=by
  let C:=g '' ((2:ℝ) • bodyOn A)
  have hc':IsCompact C:=(hc.image (continuous_const_smul (2:ℝ))).image g.toLinearMap.continuous_of_finiteDimensional
  let J₁:Set ℝ:=Prod.fst '' C
  let J₂:Set ℝ:=(fun x:RC n=>x.2.1) '' C
  let K:Set (Fin n→ℝ):=(fun x:RC n=>x.2.2) '' C
  let J:=(J₁∪J₂)∪Icc 0 2
  refine ⟨J,K,((hc'.image continuous_fst).union (hc'.image (continuous_fst.comp continuous_snd))).union isCompact_Icc,
     hc'.image (continuous_snd.comp continuous_snd),fun _ h=>mem_of_superset (Icc_mem_nhds h.1 h.2) subset_union_right,?_⟩
  intro h hh a ha b hb x hx
  have B:x∈heightBody A (fun _=>2):=by
    obtain ⟨xu,xv,oth⟩:=hx
    intro i hi;by_cases eu:i=u
    · simpa [eu] using xu.trans ha
    by_cases ev:i=v
    · simpa [ev] using xv.trans hb
    exact (oth i hi eu ev).trans (hh i hi)
  have mem:g x∈C:=⟨x,heightBody_double A (fun _ _=>le_rfl) B,rfl⟩
  exact ⟨Or.inl (Or.inl ⟨_,mem,rfl⟩),Or.inl (Or.inr ⟨_,mem,rfl⟩),⟨_,mem,rfl⟩⟩

theorem hPair_secondary {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (u v:Fin (n+2)→ℤ)
    (au:u∈A) (av:v∈A) (hne:u≠v) (compact:IsCompact (bodyOn A))
    (g:(Fin (n+2)→ℝ)≃ₗ[ℝ]RC n)
    (gu:∀x,(g x).1=dotProduct (castVec u) x)
    (gv:∀x,(g x).2.1=dotProduct (castVec v) x)
    (c:ℝ) (cp:0<c)
    (jac:∀T:Set (RC n),MeasurableSet T→volume (g ⁻¹' T) = ENNReal.ofReal c*volume T)
    (h:(Fin (n+2)→ℤ)→ℝ) (hbounds:∀i∈A,h i∈Ioo (0:ℝ) 2)
    (htrans:∀i∈A,i≠u→i≠v→let f:=chartForm g i
        chartU f≠0 ∨ h i-chartP f*h u-chartQ f*h v≠0):
    HasDerivAt (fun b=>gradEntry A u (Function.update h v b))
      (c*(volume (hRidge g A u v h)).toReal) (h v):=by
  classical
  obtain ⟨J,K,jc,kc,jn,hbox'⟩:=hPair_common_box A u v compact g
  have hbox:=hbox' h (fun i hi=>(hbounds i hi).2.le)
  let I:Type:=↥((A.erase u).erase v)
  let F:=fun i:I=>chartForm g (i.1)
  let p:=fun i:I=>chartP (F i)
  let q:=fun i:I=>chartQ (F i)
  let U:=fun i:I=>chartU (F i)
  have imem:∀i:I,i.1∈A ∧ i.1≠u ∧ i.1≠v:=by
    intro i;have h:=i.2;change i.1∈(A.erase u).erase v at h;simp only [mem_erase] at h;tauto
  have tran:∀i:I,U i≠0 ∨ h i.1-p i*h u-q i*h v≠0:=by
    intro i;obtain ⟨a,b,d⟩:=imem i;exact htrans i.1 a b d
  have first:∀i:I,U i≠0 ∨ q i≠0 ∨ h i.1-p i*h u≠0:=by
    intro i;have H:=tran i;by_cases h1:U i=0 <;> by_cases h2:q i=0 <;> simp_all
  let S:=fun b:ℝ=>(J×ˢ((J∩Iic b)×ˢK))∩
     {r:RC n|∀i:I,q i*r.2.1+dotProduct (U i) r.2.2≤h i.1-p i*r.1}
  let T:=fun a b:ℝ=>S b∩(Prod.fst ⁻¹' Iic a)
  have Tmeas:∀a b,MeasurableSet (T a b):=by
    intro a b;apply MeasurableSet.inter _ (measurable_fst measurableSet_Iic)
    apply MeasurableSet.inter (jc.measurableSet.prod ((jc.measurableSet.inter measurableSet_Iic).prod kc.measurableSet))
    rw [show {r:RC n|∀i:I,q i*r.2.1+dotProduct (U i) r.2.2≤h i.1-p i*r.1} =
      ⋂i:I,{r|q i*r.2.1+dotProduct (U i) r.2.2≤h i.1-p i*r.1} by ext;simp]
    apply MeasurableSet.iInter;intro i
    exact measurableSet_le (by unfold dotProduct;fun_prop) (by fun_prop)
  have form:∀i:I,∀x:Fin (n+2)→ℝ,dotProduct (castVec i.1) x=
    p i*(g x).1+(q i*(g x).2.1+dotProduct (U i) (g x).2.2):=by
    intro i x;have H:=chart_linear (F i) (g x)
    change dotProduct (castVec i.1) (g.symm (g x))=_ at H;rwa [g.symm_apply_apply] at H
  have sset:∀a≤(2:ℝ),∀b≤(2:ℝ),hPair A u v h a b=g ⁻¹' T a b:=by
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
        have hh:=oth iz;change q iz*(g x).2.1+dotProduct (U iz) (g x).2.2≤h iz.1-p iz*(g x).1 at hh
        rw [show z=iz.1 from rfl,form iz x];linarith
  have valseq:∀a≤(2:ℝ),∀b≤(2:ℝ),(volume (hPair A u v h a b)).toReal=c*cutVolume (S b) a:=by
    intro a ha b hb;rw [sset a ha b hb,jac _ (Tmeas a b),ENNReal.toReal_mul,ENNReal.toReal_ofReal cp.le];rfl
  have sr:hRidge g A u v h=K∩supportBody U (fun i=>h i.1-p i*h u-q i*h v):=by
    ext z;let x:=g.symm (h u,h v,z)
    have Hx:g x=(h u,h v,z):=g.apply_symm_apply _
    have ux:dotProduct (castVec u) x=h u:=by rw [←gu,Hx]
    have vx:dotProduct (castVec v) x=h v:=by rw [←gv,Hx]
    have fo:∀i:I,dotProduct (castVec i.1) x=p i*h u+(q i*h v+dotProduct (U i) z):=by
      intro i;simpa only [Hx] using form i x
    constructor
    · intro hz
      have hx:x∈heightBody A h:=hz
      have hp:x∈hPair A u v h (h u) (h v):=⟨ux.le,vx.le,fun i hi _ _=>hx i hi⟩
      have mask:=(hbox _ (hbounds u au).2.le _ (hbounds v av).2.le x hp).2.2
      rw [Hx] at mask
      refine ⟨mask,fun i=>?_⟩
      have h:=hx i.1 (imem i).1;rw [fo i] at h
      change dotProduct (U i) z≤_;linarith
    · rintro ⟨_,hz⟩;change x∈heightBody A h;intro i hi
      by_cases ui:i=u
      · subst i;exact ux.le
      by_cases vi:i=v
      · subst i;exact vx.le
      let iz:I:=⟨i,mem_erase.mpr ⟨vi,mem_erase.mpr ⟨ui,hi⟩⟩⟩
      have H:=hz iz;change dotProduct (U iz) z≤h iz.1-p iz*h u-q iz*h v at H
      rw [show i=iz.1 from rfl,fo iz];linarith
  have hd:=mixed_facet_volume_derivative U p q (fun i=>h i.1) K kc.measurableSet kc.measure_lt_top.ne
    (h u) (h v) J jc.measurableSet jc.measure_lt_top.ne (jn _ (hbounds u au)) (jn _ (hbounds v av)) first (Or.inl tran)
  change HasDerivAt (fun b=>deriv (fun a=>cutVolume (S b) a) (h u)) _ (h v) at hd
  rw [sr]
  apply (hd.const_mul c).congr_of_eventuallyEq
  have evu:∀ᶠt:ℝ in 𝓝 (h u),t≤2:=ge_mem_nhds (hbounds u au).2
  have evv:∀ᶠt:ℝ in 𝓝 (h v),t≤2:=ge_mem_nhds (hbounds v av).2
  filter_upwards [evv] with b hb
  have ea:(fun a=>HVolume A (Function.update (Function.update h v b) u a))=ᶠ[𝓝 (h u)](fun a=>c*cutVolume (S b) a):=by
    filter_upwards [evu] with a ha;unfold HVolume;rw [←hPair_update A u v au av hne];exact valseq a ha b hb
  unfold gradEntry;rw [Function.update_of_ne hne,ea.deriv_eq,deriv_const_mul_field]


end DouaiSharp
#print axioms DouaiSharp.hPair_secondary
