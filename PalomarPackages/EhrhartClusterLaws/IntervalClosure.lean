module
public import IntervalLawLimit
public import Mathlib.Topology.ClusterPt
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster Filter Topology
open scoped Pointwise
namespace BraunQuestion
variable {d:ℕ}
def accumulationSet {X:Type*} [TopologicalSpace X] (A:Set X):Set X:={x|AccPt x (𝓟 A)}
theorem acc_closure {X:Type*} [TopologicalSpace X] [T1Space X] {A:Set X}{x:X}
    (h:AccPt x (𝓟 (closure A))):AccPt x (𝓟 A):=by
  rw [accPt_iff_nhds] at h ⊢
  intro U hU
  obtain ⟨V,hVU,hV,hx⟩:=mem_nhds_iff.mp hU
  obtain ⟨y,hy,hn⟩:=h V (hV.mem_nhds hx)
  obtain ⟨z,hz⟩:=mem_closure_iff.mp hy.2 (V∩{x}ᶜ) (hV.inter isOpen_compl_singleton)
    ⟨hy.1,hn⟩
  exact ⟨z,⟨hVU hz.1.1,hz.2⟩,hz.1.2⟩
theorem isClosed_accumulationSet {X:Type*} [TopologicalSpace X] [T1Space X] (A:Set X):
    IsClosed (accumulationSet A):=by
  rw [isClosed_iff_accPt]
  intro x hx
  exact acc_closure (hx.mono (principal_mono.mpr fun y hy=>AccPt.clusterPt hy |>.mem_closure))

/-- Countably parametrized explicit laws, each obtained from finitely many
integer base points and intervals with integer endpoints. -/
def intervalLaws (d:ℕ):Set (Fin (d+1)→ℝ):=
  {p|∃ r:ℕ,r+1=d ∧ ∃V:Finset ((Fin r→ℤ)×(Unit→ℤ)),
    0<volume.real (mixedHull (fun a:↥(layerKeys V)=>zcast a.val) (layerC V)) ∧
    p=(fun j=>explicitMixedLaw (fun a:↥(layerKeys V)=>a.val) (layerC V) j.val)}
theorem interval_laws_are_acc (d:ℕ):intervalLaws d⊆accumulationSet (laws d):=by
  rintro p ⟨r,hr,V,hV,rfl⟩
  let m:Model d :=
    { r:=r,J:=Unit,cardJ:=inferInstance,posJ:=inferInstance,dim:=by simp [←hr]
      Y:=layerKeys V,C:=layerC V,compact:=layerC_compact V,convex:=layerC_convex V,
      nonempty:=layerC_nonempty V,pos:=hV }
  apply ((solved d).1 _).mpr
  refine ⟨m,?_⟩
  rw [vector_matches]
  rfl
theorem bounded_families {I:Type*} {R J:Type} [Fintype I] [Fintype R] [Fintype J]
    (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i)):
    ∃A B:ℕ,(∀i j,-(A:ℤ)≤b i j ∧ b i j≤A) ∧ (∀i,∀x∈C i,∀j,-(B:ℝ)≤x j ∧ x j≤B):=by
  obtain ⟨U,hU⟩:=((Set.finite_range fun i=>zcast (b i)).isCompact.isBounded).exists_norm_le
  obtain ⟨A,hA⟩:=exists_nat_ge U
  obtain ⟨W,hW⟩:=((isCompact_iUnion cp).isBounded).exists_norm_le
  obtain ⟨B,hB⟩:=exists_nat_ge W
  refine ⟨A,B,?_,?_⟩
  · intro i j
    have hh:|((b i j):ℝ)|≤(A:ℝ):=(norm_le_pi_norm (zcast (b i)) j).trans ((hU _ ⟨i,rfl⟩).trans hA)
    have hd:=abs_le.mp hh
    exact ⟨by exact_mod_cast hd.1,by exact_mod_cast hd.2⟩
  · intro i x hx j
    have hh:|x j|≤(B:ℝ):=(norm_le_pi_norm x j).trans ((hW _ (mem_iUnion.mpr ⟨i,hx⟩)).trans hB)
    exact abs_le.mp hh
theorem model_interval_closure (m:Model d):m.vector ∈ closure (intervalLaws d):=by
  classical
  let _:=m.cardJ
  let _:Nonempty m.J:=m.posJ
  let k:=Fintype.card m.J-1
  have hk:Fintype.card m.J=k+1:=by dsimp [k];have h:Fintype.card m.J>0:=Fintype.card_pos;omega
  have hdim:m.r+k+1=d:=by have h:=m.dim;omega
  let e:m.J≃Fin k⊕Unit := (Fintype.equivFin m.J).trans
    (Fintype.equivFinOfCardEq (α:=Fin k⊕Unit) (by simpa using hk.symm)).symm
  let f:Fin (m.r+k)⊕Unit≃Fin d:=Fintype.equivFinOfCardEq (by simpa using hdim)
  let b:=fun i:↥m.Y=>i.val
  obtain ⟨A,B,hA,hB⟩:=bounded_families b m.C m.compact
  let V:=fun n:ℕ=>splitRounded e b m.C m.compact (n+1)
  let p:=fun n:ℕ=>fun j:Fin (d+1)=>explicitMixedLaw (fun a:↥(layerKeys (V n))=>a.val) (layerC (V n)) j.val
  have lim:Tendsto p atTop (𝓝 m.vector):=by
    rw [vector_matches]
    apply tendsto_pi_nhds.mpr
    intro j
    exact split_law_limit e f b m.C m.compact m.convex m.nonempty m.pos A B hA hB j.val
  apply mem_closure_of_tendsto lim
  have hvol:=split_scaled_volume_limit e f b m.C m.compact m.convex m.nonempty
  filter_upwards [hvol.eventually_const_lt m.pos] with n hn
  refine ⟨m.r+k,hdim,V n,?_,rfl⟩
  have hpos : 0<volume.real (mixedHull (fun a:↥(layerKeys (V n))=>zcast a.val) (layerC (V n))) *
      ((n+1:ℕ):ℝ)⁻¹^(k+1):=hn
  exact pos_of_mul_pos_left hpos (by positivity)
theorem interval_closure_classification (d:ℕ):
    accumulationSet (laws d)=closure (intervalLaws d) :=by
  apply subset_antisymm
  · intro p hp
    obtain ⟨m,rfl⟩:=((solved d).1 p).mp hp
    exact model_interval_closure m
  · exact (isClosed_accumulationSet _).closure_subset_iff.mpr (interval_laws_are_acc d)
#print axioms interval_closure_classification
end BraunQuestion
