module
public import BraunDefinitions
public import Classification
@[expose] public section
open Set Filter Topology MeasureTheory Finset EhrhartCluster
open scoped Pointwise
namespace BraunQuestion
variable {d:ℕ}
def toModel (m:EhrhartCluster.MixedModel d):Model d:=
  ⟨m.r,m.J,m.cardJ,m.posJ,m.dim,m.Y,m.C,m.compact,m.convex,m.nonempty,m.pos⟩
def fromModel (m:Model d):EhrhartCluster.MixedModel d:=
  ⟨m.r,m.J,m.cardJ,m.posJ,m.dim,m.Y,m.C,m.compact,m.convex,m.nonempty,m.pos⟩
theorem slices_correct {r:ℕ}{J:Type}[Fintype J](Y:Finset (Fin r→ℤ))(C:↥Y→Set (J→ℝ))(m:ℕ):
    slices Y C m=mixedSum (fun i:↥Y=>i.val) C m:=by
  classical
  apply tsum_eq_sum
  intro a ha
  have E:{v:J→ℝ|(castZ a,v)∈(m:ℝ) • body Y C}=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    exact ha (in_base (fun i:↥Y=>i.val) m C (a,x) h)
  rw [E,measureReal_empty]
theorem vector_matches (m:Model d):m.vector=(fromModel m).distVec:=by
  let _:=m.cardJ
  funext j
  change coeff d j (slices m.Y m.C)/_=explicitMixedLaw (fun i:↥m.Y=>i.val) m.C j
  rw [show slices m.Y m.C=(fun t:ℕ=>mixedSum (fun i:↥m.Y=>i.val) m.C t) from funext (slices_correct m.Y m.C)]
  simp only [explicitMixedLaw,Fintype.card_fin,←m.dim]
  rfl
theorem laws_matches (d:ℕ):laws d=actualLaws d:=by
  have E(S:Finset (Fin d→ℤ)):prob S=distribution S:=by
    funext j
    simp only [prob,distribution,standardHStar,Fintype.card_fin]
    rfl
  ext p
  simp only [laws,actualLaws,Set.mem_ofPred_eq,E]
  rfl
theorem rounded_matches {r:ℕ}{J:Type}[Fintype J](Y:Finset (Fin r→ℤ))(C:↥Y→Set (J→ℝ))(q:ℕ)(hq:0<q):
   rounded Y C q=roundedPoly (fun i:↥Y=>i.val) C q:=by
  rw [roundedPoly,mixedHull_grid_raw,LinearMap.image_convexHull]
  change convexHull ℝ _=convexHull ℝ _
  congr 1
  ext p;constructor
  · intro hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    obtain ⟨x,hx,he⟩:=hi.2
    refine ⟨(castZ i.val,gridLift q (gridFloor q x)),mem_iUnion.mpr ⟨i,rfl,_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    refine Prod.ext hi.1.symm ?_
    funext j
    change (q:ℝ)*((⌊(q:ℝ)*x j⌋:ℝ)/q)=p.2 j
    rw [←congrFun he j];field_simp
  · rintro ⟨⟨a,y⟩,hp,rfl⟩
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    obtain ⟨z,⟨x,hx,rfl⟩,rfl⟩:=hi.2
    refine mem_iUnion.mpr ⟨i,hi.1,x,hx,?_⟩
    funext j
    change (⌊(q:ℝ)*x j⌋:ℝ)=(q:ℝ)*((⌊(q:ℝ)*x j⌋:ℝ)/q)
    field_simp
theorem model_realizes (m:Model d):m.realizes:=by
  let _:=m.cardJ;let _:Nonempty m.J:=m.posJ
  let b:=fun i:↥m.Y=>i.val
  obtain ⟨integ,grow,lim⟩:=constructive_cluster_laws b m.C m.compact m.convex m.nonempty m.pos Fintype.card_pos
  refine ⟨fun n=>by change latticePolytope (rounded m.Y m.C (n+1));rw [rounded_matches _ _ _ (by omega)];exact integ n,?_,?_⟩
  · simpa only [rounded_matches _ _ _ (Nat.zero_lt_succ _)] using grow
  · apply tendsto_pi_nhds.mpr;intro j
    rw [vector_matches]
    apply (lim j.val).congr'
    filter_upwards with n
    change _=pairProb (d:=d) (rounded m.Y m.C (n+1)) j
    rw [rounded_matches _ _ _ (by omega)]
    simp only [normalizedHStar,Fintype.card_fin,←m.dim,pairProb]
    rfl
theorem solved (d:ℕ):
    (∀p:Fin (d+1)→ℝ, AccPt p (𝓟 (laws d)) ↔ ∃m:Model d,p=m.vector) ∧ ∀m:Model d,m.realizes:=by
  refine ⟨?_,model_realizes⟩
  intro p
  rw [laws_matches,ehrhart_cluster_classification]
  constructor
  · rintro ⟨m,rfl⟩;exact ⟨toModel m,(vector_matches (toModel m)).symm⟩
  · rintro ⟨m,h⟩;exact ⟨fromModel m,h.trans (vector_matches m)⟩
#print axioms solved
end BraunQuestion
