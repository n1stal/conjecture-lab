module
public import FlattenCoordinates
public import Mathlib.Data.Set.Finite.Powerset
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology
open scoped Pointwise
namespace EhrhartCluster
variable {d:ℕ}
abbrev DistVec (d:ℕ):=Fin (d+1)→ℝ
noncomputable def distribution (S:Finset (ZVec d)):DistVec d:=fun j=>standardHStar (vertexHull S) j.val
noncomputable def shapeLaw (G:Set (UnitAddTorus (Fin d)))(U:Set (Fin d→ℝ)):DistVec d:=fun j=>
  ehrhartDifference d j.val (fun m=>(Nat.card {x:Fin d→ℝ//x∈(m:ℝ) • convexHull ℝ U ∧ reduceTor x∈G}:ℝ))/
   ((d.factorial:ℝ)*(Nat.card G*(volume.real (convexHull ℝ U))))
theorem framed_distribution {S:Finset (ZVec d)}{A:Matrix (Fin d) (Fin d) ℤ}{U}
    (h:NormalFrame S A U):
    distribution S=shapeLaw (annihilator (rowLattice A):Set _) U:=by
  funext j
  have E(m:ℕ):Nat.card (latticePoints ((m:ℝ) • vertexHull S))=Nat.card (bodyPoints (annihilator (rowLattice A)) ((m:ℝ) • convexHull ℝ U)):=by
    rw [←h.2.2.2.2.2]
    change Nat.card (latticePoints ((m:ℝ) • ((A.map Int.cast).toLin' '' convexHull ℝ U)))=_
    rw [smul_image_linear]
    exact Nat.card_congr (actualGridEquiv _ h.1 _)
  have V:=physical_real_volume A h.1 (convexHull ℝ U)
  rw [h.2.2.2.2.2] at V
  simp only [distribution,standardHStar,shapeLaw,Fintype.card_fin,E,V]
  rfl
def boundedTorsion (d B:ℕ):Set (UnitAddTorus (Fin d)):=Set.univ.pi (fun _=>{z:UnitAddCircle|B.factorial • z=0})
theorem boundedTorsion_finite (d B:ℕ):(boundedTorsion d B).Finite:=
  Set.Finite.pi (fun _=>AddCircle.finite_torsion (1:ℝ) (Nat.factorial_pos B))
theorem boundedTorsion_includes (A:Matrix (Fin d) (Fin d) ℤ)(dn:A.det≠0)(B:ℕ)(hb:A.det.natAbs≤B):
  (annihilator (rowLattice A):Set _)⊆boundedTorsion d B:=by
  rintro x hx i _
  have g:=hx (A.det • Pi.single i 1) (det_row_mem A i)
  have g':A.det.natAbs • x i=0:=by
    rw [natAbs_nsmul_eq_zero];simpa [dotCircle,Pi.single_apply,Pi.smul_apply,sum_ite_eq',eq_comm] using g
  obtain ⟨q,hq⟩:=Nat.dvd_factorial (Int.natAbs_pos.mpr dn) hb
  change B.factorial • x i=0
  rw [hq,Nat.mul_comm,mul_smul,g',smul_zero]
def cloudWindow (d B:ℕ):Set (Fin d→ℝ):=normCube d∩reduceTor ⁻¹' boundedTorsion d B
theorem cloudWindow_finite (d B:ℕ):(cloudWindow d B).Finite:=by
  let T:=tileAddress '' normCube d
  let G:=boundedTorsion d B
  have f:((fun p:(Fin d→ℤ)×UnitAddTorus (Fin d)=>cubeLift (zcast p.1) p.2) '' (T×ˢG)).Finite:=
    ((tile_address_finite _ (normCube_compact d)).prod (boundedTorsion_finite d B)).image _
  apply f.subset
  rintro x ⟨xx,gg⟩
  exact ⟨(tileAddress x,reduceTor x),⟨⟨x,xx,rfl⟩,gg⟩,cubeLift_reduce _ _ ((tile_address_iff _ _).mpr rfl)⟩
theorem finite_bounded_distributions (d:ℕ)(B:ℝ):
  {p:DistVec d | ∃S:Finset (ZVec d),0<volume.real (vertexHull S) ∧ volume.real (vertexHull S)≤B ∧ distribution S=p}.Finite:=by
  classical
  obtain ⟨N,hN⟩:=exists_nat_ge (B/volume.real (refSimplex d))
  let T:=boundedTorsion d N;let K:=cloudWindow d N
  have f:((fun v:Set (UnitAddTorus (Fin d))×Set (Fin d→ℝ)=>shapeLaw v.1 v.2) '' ((𝒫 T)×ˢ (𝒫 K))).Finite:=
    ((boundedTorsion_finite d N).powerset.prod (cloudWindow_finite d N).powerset).image _
  apply f.subset
  rintro p ⟨S,hpos,hb,rfl⟩
  obtain ⟨S',hz,hv,hs⟩:=rebase_vertices S hpos
  obtain ⟨A,U,frm⟩:=normalize_vertices S' hz (hv ▸ hpos)
  have vol:=physical_real_volume A frm.1 (convexHull ℝ U)
  rw [frm.2.2.2.2.2,hv,torus_card_det _ frm.1] at vol
  have le:volume.real (refSimplex d)≤volume.real (convexHull ℝ U):=
    measureReal_mono (convexHull_mono frm.2.2.2.1) (frm.2.1.isCompact_convexHull ℝ).measure_ne_top
  have bd:A.det.natAbs≤N:=by
    have H:(A.det.natAbs:ℝ)*volume.real (refSimplex d)≤B:=(mul_le_mul_of_nonneg_left le (by positivity)).trans (vol ▸ hb)
    exact_mod_cast ((le_div_iff₀ (refSimplex_pos d)).mpr H).trans hN
  have inc:=boundedTorsion_includes A frm.1 N bd
  refine ⟨((annihilator (rowLattice A):Set (UnitAddTorus (Fin d))),U),⟨inc,fun x hx=>⟨frm.2.2.1 hx,inc (frm.2.2.2.2.1 x hx)⟩⟩,?_⟩
  exact (framed_distribution frm).symm.trans (funext fun j=>hs j.val)
#print axioms finite_bounded_distributions
end EhrhartCluster
