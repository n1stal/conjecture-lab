module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Finset MeasureTheory Set Matrix
open scoped BigOperators ENNReal NNReal
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2200000

abbrev Coords(N:ℕ):=Fin N→ℝ
def simplex(N:ℕ):Set (Coords N):={u|(∀i,0≤ u i)∧(∑i,u i)≤1}
def simplexMass(N:ℕ):ℝ:=volume.real (simplex N)
def slack{N:ℕ}(u:Coords N):ℝ:=1-∑i,u i
def bary{N:ℕ}(j:Option (Fin N))(u:Coords N):ℝ:=match j with
  | none=>slack u
  | some i=>u i

theorem simplex_closed(N:ℕ):IsClosed (simplex N):=by
  have e:simplex N=(⋂ i:Fin N,{u:Coords N|0≤ u i})∩{u:Coords N|(∑i,u i)≤1}:=by
    ext u;simp [simplex]
  rw [e]
  apply IsClosed.inter
  · apply isClosed_iInter;intro i
    exact isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (by fun_prop) continuous_const

theorem simplex_measurable(N:ℕ):MeasurableSet (simplex N):=(simplex_closed N).measurableSet

theorem simplex_measure_ne_top(N:ℕ):volume (simplex N)≠⊤:=by
  have sub:simplex N⊆Icc (0:Coords N) (1:Coords N):=by
    intro u hu
    refine ⟨hu.1,?_⟩
    intro i
    exact (single_le_sum (fun j _=>hu.1 j) (mem_univ i)).trans hu.2
  apply ne_top_of_le_ne_top _ (measure_mono sub)
  rw [Real.volume_Icc_pi]
  simp

theorem simplex_measure_pos(N:ℕ):0<volume (simplex N):=by
  let c:ℝ:=1/((N:ℝ)+1)
  have cpos:0<c:=by positivity
  have sub:Icc (0:Coords N) (fun _=>c)⊆simplex N:=by
    intro u hu
    refine ⟨hu.1,?_⟩
    have v:=sum_le_sum (s:=univ) (fun i _=>hu.2 i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
    apply v.trans
    dsimp [c]
    have hp:0<(N:ℝ)+1:=by positivity
    rw [mul_one_div,div_le_one hp]
    linarith
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [Real.volume_Icc_pi]
  simp only [Pi.zero_apply,sub_zero]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _=>(ENNReal.ofReal_pos.mpr cpos).ne')

theorem simplexMass_pos(N:ℕ):0<simplexMass N:=by
  unfold simplexMass Measure.real
  exact ENNReal.toReal_pos (ne_of_gt (simplex_measure_pos N)) (simplex_measure_ne_top N)

theorem bary_nonneg{N:ℕ}{u:Coords N}(hu:u∈simplex N)(i:Option (Fin N)):0≤ bary i u:=by
  cases i with
  | none=>exact sub_nonneg.mpr hu.2
  | some i=>exact hu.1 i

theorem slack_nonneg{N:ℕ}{u:Coords N}(hu:u∈simplex N):0≤ slack u:=sub_nonneg.mpr hu.2

theorem bary_continuous{N:ℕ}(j:Option (Fin N)):Continuous (bary j:Coords N→ℝ):=by
  cases j with
  | none=>change Continuous (fun u:Coords N=>1-∑i,u i);fun_prop
  | some i=>exact continuous_apply i

def diagScale{N:ℕ}(r:Coords N)(u:Coords N):Coords N:=fun i=>r i*u i

theorem diagScale_continuous{N:ℕ}(r:Coords N):Continuous (diagScale r):=by
  unfold diagScale;fun_prop

/-- Exact full-dimensional Lebesgue scaling, not a surrogate counting measure. -/
theorem diagScale_vol_preimage{N:ℕ}(r:Coords N)(hr:∀i,0<r i)
    {S:Set (Coords N)}(hS:MeasurableSet S):
    volume.real (diagScale r ⁻¹' S)=(∏i,r i)⁻¹*volume.real S:=by
  have dpos:0<∏i,r i:=prod_pos fun i _=>hr i
  have d:det (diagonal r)≠0:=by rw [Matrix.det_diagonal];exact ne_of_gt dpos
  have e:(Matrix.toLin' (diagonal r):Coords N→Coords N)=diagScale r:=by
    funext u i
    simp [Matrix.diagonal_toLin',LinearMap.pi_apply,LinearMap.smul_apply,diagScale]
  have hm:=Real.map_matrix_volume_pi_eq_smul_volume_pi d
  rw [e] at hm
  have he:volume (diagScale r ⁻¹' S)=ENNReal.ofReal ((∏i,r i)⁻¹)*volume S:=by
    rw [←Measure.map_apply (diagScale_continuous r).measurable hS,hm,
      Matrix.det_diagonal,abs_of_pos (inv_pos.mpr dpos)]
    rfl
  unfold Measure.real
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr dpos.le)]

theorem diagScale_const_vol{N:ℕ}(t:ℝ)(ht:0<t)
    {S:Set (Coords N)}(hS:MeasurableSet S):
    volume.real (diagScale (fun _=>t⁻¹) ⁻¹' S)=t^N*volume.real S:=by
  rw [diagScale_vol_preimage _ (fun _=>inv_pos.mpr ht) hS]
  simp

def simplexTail{N:ℕ}(j:Option (Fin N))(s:ℝ):Set (Coords N):=
  {u|u∈simplex N∧s≤ bary j u}

theorem simplexTail_measurable{N:ℕ}(j:Option (Fin N))(s:ℝ):
    MeasurableSet (simplexTail j s):=
  ((simplex_closed N).inter (isClosed_le continuous_const (bary_continuous j))).measurableSet

theorem simplexTail_none_eq{N:ℕ}{s:ℝ}(hs:0≤ s)(hs1:s<1):
    simplexTail (N:=N) none s=diagScale (fun _=>(1-s)⁻¹) ⁻¹' simplex N:=by
  let c:ℝ:=(1-s)⁻¹
  have cp:0<c:=inv_pos.mpr (by linarith)
  ext u
  change ((∀i,0≤ u i)∧(∑i,u i)≤1)∧s≤1-∑i,u i ↔
    (∀i,0≤ c*u i)∧(∑i,c*u i)≤1
  rw [←Finset.mul_sum]
  have e:c*(∑i,u i)≤1 ↔ (∑i,u i)≤1-s:=by
    dsimp [c]
    rw [←div_eq_inv_mul,div_le_one (by linarith:0<1-s)]
  rw [e]
  constructor
  · intro h;exact ⟨fun i=>mul_nonneg cp.le (h.1.1 i),by linarith [h.2]⟩
  · intro h
    exact ⟨⟨fun i=>nonneg_of_mul_nonneg_right (h.1 i) cp,by linarith [h.2]⟩,by linarith [h.2]⟩

theorem simplexTail_some_eq{N:ℕ}(i:Fin N){s:ℝ}(hs:0≤ s)(hs1:s<1):
    simplexTail (some i) s=
      (fun u:Coords N=>Pi.single i (-s)+u) ⁻¹'
        (diagScale (fun _=>(1-s)⁻¹) ⁻¹' simplex N):=by
  let v:Coords N:=Pi.single i (-s)
  let c:ℝ:=(1-s)⁻¹
  have cp:0<c:=inv_pos.mpr (by linarith)
  ext u
  change ((∀i,0≤ u i)∧(∑i,u i)≤1)∧s≤ u i ↔
    (∀j,0≤ c*(v j+u j))∧(∑j,c*(v j+u j))≤1
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  have vs:∑j,v j= -s:=by simp [v]
  rw [vs]
  have e:c*(-s+∑j,u j)≤1 ↔ (∑j,u j)≤1:=by
    dsimp [c]
    rw [←div_eq_inv_mul,div_le_one (by linarith:0<1-s)]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h
    refine ⟨fun j=>mul_nonneg cp.le ?_,h.1.2⟩
    by_cases e:j=i
    · subst j;simp [v];linarith [h.2]
    · simpa [v,Pi.single_apply,e] using h.1.1 j
  · intro h
    have hv(j:Fin N):0≤ v j+u j:=nonneg_of_mul_nonneg_right (h.1 j) cp
    have hi:s≤ u i:=by simpa [v,sub_nonneg,←sub_eq_add_neg,add_comm] using hv i
    refine ⟨⟨fun j=>?_,h.2⟩,hi⟩
    by_cases e:j=i
    · subst j;exact hs.trans hi
    · simpa [v,Pi.single_apply,e] using hv j

/-- Any single barycentric coordinate has the same exact polynomial tail. -/
theorem simplex_tail_volume{N:ℕ}(j:Option (Fin N)){s:ℝ}(hs:0≤ s)(hs1:s<1):
    volume.real (simplexTail j s)=(1-s)^N*simplexMass N:=by
  cases j with
  | none=>
    rw [simplexTail_none_eq hs hs1,diagScale_const_vol _ (by linarith) (simplex_measurable N)]
    rfl
  | some i=>
    rw [simplexTail_some_eq i hs hs1]
    unfold Measure.real
    rw [measure_preimage_add]
    exact diagScale_const_vol _ (by linarith) (simplex_measurable N)

#print axioms diagScale_vol_preimage
#print axioms simplex_tail_volume
#print axioms simplexMass_pos
end
end AbsoluteVolume
