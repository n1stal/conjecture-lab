module
public import F12State
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open Set
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 4000000

section Compact
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weights (n:ℕ) : Set (Fin n → ℝ) := {w | (∀i,0≤w i) ∧ ∑ i,w i=1}

theorem weights_compact (n:ℕ) : IsCompact (weights n) := by
  have h : weights n = Set.Icc (0:Fin n→ℝ) 1 ∩ {w | ∑ i,w i=1} := by
    ext w
    change ((∀i,0≤w i) ∧ ∑ i,w i=1) ↔ ((0≤w ∧ w≤1) ∧ ∑ i,w i=1)
    constructor
    · rintro ⟨hn,hs⟩; refine ⟨⟨hn,?_⟩,hs⟩
      intro i
      calc
        w i ≤ ∑ j,w j := Finset.single_le_sum (fun j _=>hn j) (Finset.mem_univ i)
        _=1:=hs
    · rintro ⟨⟨hn,_⟩,hs⟩; exact ⟨hn,hs⟩
  rw [h]
  apply isCompact_Icc.inter_right
  exact isClosed_eq (continuous_finsetSum _ fun i _=>continuous_apply i) continuous_const

def paddedCombo (n:ℕ) (s : Set (Vec ι)) : Set (Vec ι) :=
  (fun wv : (Fin n→ℝ) × (Fin n→Vec ι) => ∑ i, wv.1 i • wv.2 i) ''
    (weights n ×ˢ (Set.univ.pi (fun _ : Fin n=>s)))

theorem sum_embed {κ α A:Type*} [Fintype κ] [Fintype α] [AddCommMonoid A]
    (e:κ ↪ α) (f:α→A) (hf:∀j∉Set.range e,f j=0) :
    ∑ j,f j=∑ i:κ,f (e i) := by
  classical
  calc
    ∑ j,f j = ∑ j∈Finset.univ.map e,f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hf
      simpa [Finset.mem_map] using hj
    _= _:=Finset.sum_map _ _ _

theorem paddedCombo_eq_hull {s : Set (Vec ι)} (hs:s.Nonempty) :
    paddedCombo (Module.finrank ℝ (Vec ι)+1) s=convexHull ℝ s := by
  classical
  let N := Module.finrank ℝ (Vec ι)+1
  change paddedCombo N s=_
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨w,v⟩,⟨hw,hv⟩,rfl⟩
    exact mem_convexHull_of_exists_fintype w v hw.1 hw.2 (fun i=>hv i (by simp)) rfl
  · intro x hx
    obtain ⟨κ,inst,z,w,hz,hi,hw,hws,hxw⟩:=eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card κ≤N :=
      hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
    obtain ⟨e⟩ : Nonempty (κ ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
    obtain ⟨x₀,hx₀⟩ := hs
    let W : Fin N→ℝ := Function.extend e w (fun _=>0)
    let Z : Fin N→Vec ι := Function.extend e z (fun _=>x₀)
    have hw_e (i:κ) : W (e i)=w i := e.injective.extend_apply _ _ _
    have hz_e (i:κ) : Z (e i)=z i := e.injective.extend_apply _ _ _
    have hout (j:Fin N) (hj:j∉Set.range e) : W j=0 :=
      Function.extend_apply' _ _ _ hj
    have hwpos (j:Fin N) : 0≤W j := by
      by_cases h:j∈Set.range e
      · obtain ⟨i,rfl⟩:=h; rw [hw_e]; exact le_of_lt (hw i)
      · rw [hout _ h]
    have hzmem (j:Fin N) : Z j∈s := by
      by_cases h:j∈Set.range e
      · obtain ⟨i,rfl⟩:=h; rw [hz_e]; exact hz ⟨i,rfl⟩
      · have he : Z j=x₀:=Function.extend_apply' _ _ _ h
        rwa [he]
    have hsW : ∑ j,W j=1 := by rw [sum_embed e W hout]; simp_rw [hw_e]; exact hws
    have hsZ : ∑ j,W j • Z j=x := by
      rw [sum_embed e (fun j=>W j • Z j) (by intro j hj; simp [hout j hj])]
      simp_rw [hw_e,hz_e]
      exact hxw
    refine ⟨(W,Z),⟨⟨hwpos,hsW⟩,?_⟩,hsZ⟩
    intro j _; exact hzmem j

/-- Finite-dimensional Caratheodory compactness, with zero padding to a fixed simplex. -/
theorem compact_hull {s : Set (Vec ι)} (hs:s.Nonempty) (hc:IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rw [←paddedCombo_eq_hull hs]
  apply ((weights_compact _).prod (isCompact_univ_pi fun _=>hc)).image
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
end Compact

section Topology
variable {ι : Type*} [Fintype ι]

theorem ket_sphere (u : Ket ι) :
    UnitKet u ↔ WithLp.toLp 2 u∈Metric.sphere (0:EuclideanSpace ℂ ι) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,←sq_eq_sq₀ (norm_nonneg _) (by norm_num:0≤(1:ℝ)),
    EuclideanSpace.norm_sq_eq]
  simp [UnitKet,norm2,Complex.sq_norm]

theorem unitKet_compact : IsCompact {u:Ket ι|UnitKet u} := by
  have h : {u:Ket ι|UnitKet u}=WithLp.ofLp '' Metric.sphere (0:EuclideanSpace ℂ ι) 1 := by
    ext u
    constructor
    · intro hu; exact ⟨WithLp.toLp 2 u,(ket_sphere u).mp hu,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact (ket_sphere _).mpr hv
  rw [h]
  exact (isCompact_sphere _ _).image (PiLp.continuous_ofLp _ _)

theorem ket_preconnected [Nonempty ι] : IsPreconnected {u:Ket ι|UnitKet u} := by
  have h : {u:Ket ι|UnitKet u}=WithLp.ofLp '' Metric.sphere (0:EuclideanSpace ℂ ι) 1 := by
    ext u; constructor
    · intro hu; exact ⟨WithLp.toLp 2 u,(ket_sphere u).mp hu,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact (ket_sphere _).mpr hv
  rw [h]
  have hr : 1<Module.rank ℝ (EuclideanSpace ℂ ι) := by
    rw [←Module.finrank_eq_rank,finrank_real_of_complex,finrank_euclideanSpace]
    have hc:=Fintype.card_pos (α:=ι)
    exact_mod_cast (show 1<2*Fintype.card ι by omega)
  exact (isPreconnected_sphere hr _ _).image _ (PiLp.continuous_ofLp _ _).continuousOn
end Topology

theorem circle_sphere : {z:ℂ|Circle z}=Metric.sphere 0 1 := by
  ext z
  rw [Set.mem_ofPred_eq,Metric.mem_sphere,dist_zero_right,Circle,Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h; rw [h]; norm_num

theorem circle_compact : IsCompact {z:ℂ|Circle z} := by
  rw [circle_sphere]; exact isCompact_sphere _ _
theorem circle_preconnected : IsPreconnected {z:ℂ|Circle z} := by
  rw [circle_sphere]
  exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _

theorem proj_continuous {ι:Type*} : Continuous (proj : Ket ι→Op ι) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun u:Ket ι=>u i*star (u j))
  exact (continuous_apply i).mul (continuous_apply j).star

theorem qcoord_continuous : Continuous qcoord :=
  (coordL PB1).continuous_of_finiteDimensional.comp proj_continuous
theorem qqcoord_continuous : Continuous qqcoord :=
  (coordL PB2).continuous_of_finiteDimensional.comp proj_continuous
theorem gval_continuous : Continuous (fun zw:ℂ × ℂ =>gval zw.1 zw.2) := by
  apply continuous_pi
  intro i; fin_cases i <;> simp [gval] <;> fun_prop

theorem lGen_image : lGen=(fun a : (Ket Q) × (ℂ × ℂ) =>
    tensor (qcoord a.1) (gval a.2.1 a.2.2)) ''
      ({u|UnitKet u} ×ˢ ({z|Circle z} ×ˢ {w|Circle w})) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨z,w,hz,hw,rfl⟩,rfl⟩; exact ⟨(u,z,w),⟨hu,hz,hw⟩,rfl⟩
  · rintro ⟨⟨u,z,w⟩,⟨hu,hz,hw⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,_,⟨z,w,hz,hw,rfl⟩,rfl⟩

theorem lGen_continuous : Continuous (fun a : (Ket Q) × (ℂ × ℂ) =>
    tensor (qcoord a.1) (gval a.2.1 a.2.2)) := by
  apply continuous_pi
  intro ij
  change Continuous (fun a : (Ket Q) × (ℂ × ℂ) =>
    qcoord a.1 ij.1*gval a.2.1 a.2.2 ij.2)
  exact ((continuous_apply ij.1).comp (qcoord_continuous.comp continuous_fst)).mul
    ((continuous_apply ij.2).comp (gval_continuous.comp continuous_snd))

theorem lGen_compact : IsCompact lGen := by
  rw [lGen_image]
  exact (unitKet_compact.prod (circle_compact.prod circle_compact)).image lGen_continuous
theorem lGen_preconnected : IsPreconnected lGen := by
  rw [lGen_image]
  exact (ket_preconnected.prod (circle_preconnected.prod circle_preconnected)).image _
    lGen_continuous.continuousOn
theorem lGen_nonempty : lGen.Nonempty :=
  ⟨_,⟨_,⟨ketZp,ketZp_unit,rfl⟩,_,⟨1,1,circle_one,circle_one,rfl⟩,rfl⟩⟩
theorem local_compact : IsCompact omegaL := compact_hull lGen_nonempty lGen_compact

theorem bGen_image : bGen=(fun a : (Ket QQ) × (ℂ × ℂ) × (ℂ × ℂ) =>
    jointWord a.1 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2) ''
    ({u|UnitKet u} ×ˢ (({z|Circle z}×ˢ{w|Circle w}) ×ˢ
      ({z|Circle z}×ˢ{w|Circle w}))) := by
  ext x
  constructor
  · rintro ⟨u,z,w,z',w',hu,hz,hw,hz',hw',rfl⟩
    exact ⟨(u,(z,w),(z',w')),⟨hu,⟨hz,hw⟩,hz',hw'⟩,rfl⟩
  · rintro ⟨⟨u,⟨z,w⟩,z',w'⟩,⟨hu,⟨hz,hw⟩,hz',hw'⟩,rfl⟩
    exact ⟨u,z,w,z',w',hu,hz,hw,hz',hw',rfl⟩

theorem bGen_compact : IsCompact bGen := by
  rw [bGen_image]
  apply (unitKet_compact.prod ((circle_compact.prod circle_compact).prod
    (circle_compact.prod circle_compact))).image
  apply continuous_pi
  intro ij
  unfold jointWord
  exact (((continuous_apply (ij.1.1,ij.2.1)).comp
    (qqcoord_continuous.comp continuous_fst)).mul
    ((continuous_apply ij.1.2).comp (gval_continuous.comp
      (continuous_fst.comp continuous_snd)))).mul
    ((continuous_apply ij.2.2).comp (gval_continuous.comp
      (continuous_snd.comp continuous_snd)))

theorem joint_compact : IsCompact joint :=
  compact_hull ⟨_,local_gen_tensor lGen_nonempty.choose_spec lGen_nonempty.choose_spec⟩ bGen_compact

/-- Strong irreducibility: no cover of pure states by two disjoint nonzero real
linear summands. Every nontrivial direct sum of positive cones with normalized
bases would give precisely such a cover. -/
def Irreducible : Prop :=
  ∀ U V : Submodule ℝ L, Disjoint U V → U≠⊥ → V≠⊥ →
    ¬omegaL.extremePoints ℝ ⊆ (U:Set L) ∪ (V:Set L)

theorem local_irreducible : Irreducible := by
  unfold Irreducible
  rw [local_pure]
  intro U V hd hU hV hcov
  have hUm : (lGen∩(U:Set L)).Nonempty := by
    by_contra h
    have hs : lGen⊆V := by
      intro x hx
      rcases hcov hx with hu|hv
      · exact False.elim (h ⟨x,hx,hu⟩)
      · exact hv
    have hh:=Submodule.span_le.mpr hs
    rw [lGen_span] at hh
    have htop : V=⊤:=top_unique hh
    rw [htop,disjoint_top] at hd
    exact hU hd
  have hVm : (lGen∩(V:Set L)).Nonempty := by
    by_contra h
    have hs : lGen⊆U := by
      intro x hx
      rcases hcov hx with hu|hv
      · exact hu
      · exact False.elim (h ⟨x,hx,hv⟩)
    have hh:=Submodule.span_le.mpr hs
    rw [lGen_span] at hh
    have htop : U=⊤:=top_unique hh
    rw [htop,top_disjoint] at hd
    exact hV hd
  obtain ⟨x,hx,hu,hv⟩:= isPreconnected_closed_iff.mp lGen_preconnected _ _
    (U.isClosed_of_finiteDimensional) (V.isClosed_of_finiteDimensional) hcov hUm hVm
  have hz : x=0 := by
    have hh : x∈(⊥:Submodule ℝ L):=(disjoint_iff_inf_le.mp hd) (show x∈U⊓V from ⟨hu,hv⟩)
    simpa using hh
  have hn:=lGen_norm hx
  rw [hz,map_zero] at hn
  norm_num at hn

#print axioms local_compact
#print axioms joint_compact
#print axioms local_irreducible
end HybridGPT
