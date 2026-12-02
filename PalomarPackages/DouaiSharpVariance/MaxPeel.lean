module
public import ActiveFaces
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

def localRep (s:Finset (LV D)) (c:↥s→ℝ) : RV D :=
  fun i=>∑ v:↥s,c v*(v.val i:ℝ)

omit [Fintype D] [DecidableEq D] in
theorem localRep_eq (s:Finset (LV D)) (c:LV D→ℝ) :
    localRep s (fun v=>c v.val)=rep s c := by
  ext i
  unfold localRep rep
  exact sum_attach s (fun v=>c v*(v i:ℝ))

noncomputable def extendLocal (s:Finset (LV D)) (c:↥s→ℝ) : LV D→ℝ := by
  classical
  exact fun v=>if h:v∈s then c ⟨v,h⟩ else 0

omit [DecidableEq D] in
theorem extendLocal_mem (s:Finset (LV D)) (c:↥s→ℝ) (v:↥s) :
    extendLocal s c v.val=c v := by
  unfold extendLocal
  rw [dite_eq_left v.property]

omit [DecidableEq D] in
theorem extendLocal_rep (s:Finset (LV D)) (c:↥s→ℝ) :
    rep s (extendLocal s c)=localRep s c := by
  rw [←localRep_eq]
  congr
  funext v
  exact extendLocal_mem s c v

omit [DecidableEq D] in
theorem scalar_localRep (s:Finset (LV D)) (c:↥s→ℝ) (l:RV D) :
    scalar l (localRep s c)=∑ v:↥s,c v*scalar l (castVec v.val) := by
  unfold scalar localRep castVec
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype D] [DecidableEq D] in
theorem continuous_localRep (s:Finset (LV D)) : Continuous (localRep s) := by
  apply continuous_pi
  intro i
  unfold localRep
  exact continuous_finsetSum _ (fun v _=>(continuous_apply v).mul continuous_const)

def CommonFeasible (s:Finset (LV D)) (x:RV D) : Set ((↥s→ℝ)×ℝ) :=
  {p | localRep s p.1=x ∧ 0≤p.2 ∧ ∀ v, p.2≤p.1 v}

omit [Fintype D] [DecidableEq D] in
theorem common_closed (s:Finset (LV D)) (x:RV D) :
    IsClosed (CommonFeasible s x) := by
  have h1 : IsClosed {p:(↥s→ℝ)×ℝ|localRep s p.1=x} :=
    isClosed_eq ((continuous_localRep s).comp continuous_fst) continuous_const
  have h2 : IsClosed {p:(↥s→ℝ)×ℝ|(0:ℝ)≤p.2} :=
    isClosed_le continuous_const continuous_snd
  have h3 : IsClosed (⋂ v:↥s,{p:(↥s→ℝ)×ℝ|p.2≤p.1 v}) :=
    isClosed_iInter (fun v=>isClosed_le continuous_snd ((continuous_apply v).comp continuous_fst))
  have he : CommonFeasible s x = {p |localRep s p.1=x} ∩
      ({p|(0:ℝ)≤p.2} ∩ ⋂ v:↥s,{p|p.2≤p.1 v}) := by
    ext p
    simp [CommonFeasible]
  rw [he]
  exact h1.inter (h2.inter h3)

omit [DecidableEq D] in
/-- Feasible coefficient vectors are bounded in a pointed cone by
a positive linear functional, so their feasible common amounts
form a compact problem, with no assumed attainment. -/
theorem common_compact (s:Finset (LV D)) (x:RV D) (hs:s.Nonempty)
    (l:RV D) (hl:∀ v∈s,0<scalar l (castVec v)) :
    IsCompact (CommonFeasible s x) := by
  classical
  let U : ℝ := 1+∑ v:↥s,|scalar l x / scalar l (castVec v.val)|
  let B : Set ((↥s→ℝ)×ℝ) := (Set.univ.pi fun _:↥s=>Set.Icc (0:ℝ) U) ×ˢ Set.Icc 0 U
  have hB : IsCompact B := (isCompact_univ_pi (fun _:↥s=>isCompact_Icc)).prod isCompact_Icc
  apply hB.of_isClosed_subset (common_closed s x)
  intro p hp
  change localRep s p.1=x ∧ 0≤p.2 ∧ ∀ v,p.2≤p.1 v at hp
  have hnon : ∀ v:↥s,0≤p.1 v := fun v=>le_trans hp.2.1 (hp.2.2 v)
  have hlp : ∀ v:↥s,0<scalar l (castVec v.val) := fun v=>hl v.val v.property
  have hup : ∀ v:↥s,p.1 v≤U := by
    intro v
    have ht : p.1 v*scalar l (castVec v.val)≤scalar l x := by
      rw [←hp.1,scalar_localRep]
      exact single_le_sum (fun r _=>mul_nonneg (hnon r) (hlp r).le) (mem_univ v)
    have hdiv := (le_div_iff₀ (hlp v)).mpr ht
    have hsum : |scalar l x / scalar l (castVec v.val)|≤
        ∑ r:↥s,|scalar l x / scalar l (castVec r.val)| :=
      single_le_sum (f := fun r : ↥s => |scalar l x / scalar l (castVec r.val)|) (fun _ _=>abs_nonneg _) (mem_univ v)
    have hh := le_abs_self (scalar l x / scalar l (castVec v.val))
    unfold U
    linarith
  have hU : p.2≤U := by
    obtain ⟨v,hv⟩ := hs
    exact le_trans (hp.2.2 ⟨v,hv⟩) (hup ⟨v,hv⟩)
  change p.1∈Set.univ.pi (fun _:↥s=>Set.Icc (0:ℝ) U) ∧ p.2∈Set.Icc 0 U
  exact ⟨Set.mem_pi.mpr (fun v _=>⟨hnon v,hup v⟩),⟨hp.2.1,hU⟩⟩

omit [DecidableEq D] in
/-- The maximum uniform coefficient of a cone-point with every ray
active exists and is strictly positive. -/
theorem maximum_common (s:Finset (LV D)) (x:RV D) (hs:s.Nonempty)
    (l:RV D) (hl:∀ v∈s,0<scalar l (castVec v))
    (hcpos:∃ c,Feasible s x c ∧ ∀ v∈s,0<c v) :
    ∃ (c:LV D→ℝ) (t:ℝ),Feasible s x c ∧ 0<t ∧ (∀ v∈s,t≤c v) ∧
      ∀ d:LV D→ℝ,Feasible s x d→∀ q:ℝ,0≤q→(∀ v∈s,q≤d v)→q≤t := by
  classical
  obtain ⟨c0,hc0,hp0⟩ := hcpos
  obtain ⟨v0,hv0,hmin⟩ := exists_min_image s c0 hs
  let p0 : (↥s→ℝ)×ℝ := (fun v=>c0 v.val,c0 v0)
  have hp : p0∈CommonFeasible s x := by
    change localRep s (fun v=>c0 v.val)=x ∧ 0≤c0 v0 ∧ ∀ v:↥s,c0 v0≤c0 v.val
    exact ⟨(localRep_eq s c0).trans hc0.2,(hp0 v0 hv0).le,fun v=>hmin v.val v.property⟩
  obtain ⟨p,hpmax,hmax⟩ := (common_compact s x hs l hl).exists_isMaxOn
    ⟨p0,hp⟩ continuous_snd.continuousOn
  change localRep s p.1=x ∧ 0≤p.2 ∧ ∀ v,p.2≤p.1 v at hpmax
  let c := extendLocal s p.1
  have htpos : 0<p.2 := lt_of_lt_of_le (hp0 v0 hv0) (hmax hp)
  refine ⟨c,p.2,⟨?_,?_⟩,htpos,?_,?_⟩
  · intro v hv
    have he := extendLocal_mem s p.1 ⟨v,hv⟩
    dsimp [c]
    rw [he]
    exact le_trans hpmax.2.1 (hpmax.2.2 ⟨v,hv⟩)
  · exact (extendLocal_rep s p.1).trans hpmax.1
  · intro v hv
    have he := extendLocal_mem s p.1 ⟨v,hv⟩
    dsimp [c]
    rw [he]
    exact hpmax.2.2 ⟨v,hv⟩
  · intro d hd q hq hqv
    let z : (↥s→ℝ)×ℝ := (fun v=>d v.val,q)
    have hz : z∈CommonFeasible s x :=
      ⟨(localRep_eq s d).trans hd.2,hq,fun v=>hqv _ v.property⟩
    exact hmax hz

#print axioms maximum_common
end DouaiBarycentric


