module
public import RidgeFacet
@[expose] public section
namespace DouaiSharp
open DouaiStellar DouaiStar DouaiBarycentric MeasureTheory Set ENNReal Finset Matrix Classical
open scoped Pointwise
noncomputable section
variable {k:ℕ}
theorem ridgeMatrix_lattice_lower_body (P:ReflexiveHV (Fin (k+2))) (A:Finset (Fin (k+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals)
    (exp:∀u∈A,exposedAt A u)
    {u z:Fin (k+2)→ℤ} (hu:u∈A) (hz:z∈A) (hne:u≠z)
    (p:Fin (k+1)→Fin (k+2)→ℤ)
    (hp:∀i,castVec (p i)∈bodyOn P.normals)
    (hpu:∀i,dotProduct u (p i)=1) (hpz:∀i,dotProduct z (p i)=1)
    (ha:AffineIndependent ℝ (fun i=>castVec (p i))) :
    1≤ridgeMatrix A u z*(latticeLength u z:ℝ)*((k+2).factorial:ℝ)*HVolume A (fun _=>1) := by
  have hcompact:IsCompact (bodyOn A):=same ▸ hv_compact P
  obtain ⟨e,hcoord,hjac⟩:=exists_measured_ridge_chart u z (p (Fin.last k)) hne (hpu _) (hpz _)
  have hL:0<(latticeLength u z:ℝ):=by exact_mod_cast length_pos hne
  let g:=trueChart e (latticeLength u z:ℝ) hL.ne'
  have gu:∀x,(g x).1=dotProduct (castVec u) x:=fun x=>(hcoord x).1
  have gz:∀x,(g x).2.1=dotProduct (castVec z) x:=fun x=>(hcoord x).2
  let q:Fin (k+1)→Fin k→ℤ:=fun i=>(e (p i)).2.2
  have hcoords (i:Fin (k+1)) : g (castVec (p i))=(1,1,castVec (q i)):=by
    have h1:dotProduct (castVec u) (castVec (p i))=1:=by
      change (∑j,(u j:ℝ)*(p i j:ℝ))=1
      exact_mod_cast hpu i
    have h2:dotProduct (castVec z) (castVec (p i))=1:=by
      change (∑j,(z j:ℝ)*(p i j:ℝ))=1
      exact_mod_cast hpz i
    apply Prod.ext
    · exact (gu _).trans h1
    · apply Prod.ext
      · exact (gz _).trans h2
      · change (heightShear _ (productRealExtend e (fun j=>(p i j:ℝ)))).2.2=_
        rw [productRealExtend_cast]
        rfl
  have hq:∀i,castVec (q i)∈ridgeSection g A:=by
    intro i
    change g.symm (1,1,castVec (q i))∈bodyOn A
    rw [←hcoords i,g.symm_apply_apply]
    intro v hv
    exact hp i v (sub hv)
  have hAI:=affineIndependent_ridge_tail p q g hcoords ha
  have hvol:=lattice_simplex_volume_lower (ridgeSection g A)
    (ridgeSection_convex A g) (ridgeSection_finite A g hcompact) q hq hAI
  have hsec:=sec_from_chart A u z hu hz hne hcompact exp g gu gz _ (inv_pos.mpr hL) hjac
  obtain ⟨harea,hridge⟩:=scale_pos A hcompact
  have hV:0<HVolume A (fun _=>1):=volume_base_pos A hcompact
  have hfact:((k+2).factorial:ℝ)=((k+2:ℕ):ℝ)*((k+1:ℕ):ℝ)*(k.factorial:ℝ):=by
    rw [Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  have he:ridgeMatrix A u z*(latticeLength u z:ℝ)*((k+2).factorial:ℝ)*HVolume A (fun _=>1)=
      (k.factorial:ℝ)*(volume (ridgeSection g A)).toReal := by
    rw [ridgeMatrix,hessianEntry,ite_eq_right hne.symm,hsec,hfact]
    unfold ridgeScale areaScale
    field_simp [hL.ne',hV.ne']
  rw [he]
  exact hvol

theorem ridgeMatrix_lattice_lower_linear (P:ReflexiveHV (Fin (k+2))) (A:Finset (Fin (k+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals)
    (exp:∀u∈A,exposedAt A u)
    {u z:Fin (k+2)→ℤ} (hu:u∈A) (hz:z∈A) (hne:u≠z)
    (p:Fin (k+1)→Fin (k+2)→ℤ)
    (hp:∀i,castVec (p i)∈bodyOn P.normals)
    (hpu:∀i,dotProduct u (p i)=1) (hpz:∀i,dotProduct z (p i)=1)
    (hi:LinearIndependent ℝ (fun i=>castVec (p i))) :
    1≤ridgeMatrix A u z*(latticeLength u z:ℝ)*((k+2).factorial:ℝ)*HVolume A (fun _=>1) :=
  ridgeMatrix_lattice_lower_body P A sub same exp hu hz hne p hp hpu hpz hi.affineIndependent

#print axioms ridgeMatrix_lattice_lower_body
#print axioms ridgeMatrix_lattice_lower_linear
end
end DouaiSharp
