module
public import RidgeSurplus
public import TipLine
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
noncomputable section
variable {n:ℕ}

lemma linearIndependent_height_one (u:Fin n→ℤ) (p:Fin n→Fin n→ℤ)
    (hfix:∀i,scalar (castVec u) (castVec (p i))=1)
    (ha:AffineIndependent ℝ (fun i=>castVec (p i))) :
    LinearIndependent ℝ (fun i=>castVec (p i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let f:=scalarMap (castVec u)
  have hh:=congrArg f hc
  rw [map_sum,map_zero] at hh
  simp only [map_smul] at hh
  change ∑i:Fin n,c i*scalar (castVec u) (castVec (p i))=0 at hh
  simp only [hfix,mul_one] at hh
  apply (affineIndependent_iff_of_fintype ℝ _).mp ha c hh
  rw [Finset.weightedVSub_eq_linear_combination univ hh]
  exact hc

lemma normal_eq_of_linearlyIndependent_tips (u z:Fin n→ℤ) (p:Fin n→Fin n→ℤ)
    (hi:LinearIndependent ℝ (fun i=>castVec (p i)))
    (hfix:∀i,scalar (castVec u) (castVec (p i))=scalar (castVec z) (castVec (p i))) : u=z := by
  classical
  have hdim:Fintype.card (Fin n)=Module.finrank ℝ (Fin n→ℝ):=by
    rw [Module.finrank_fintype_fun_eq_card]
  have htop:Submodule.span ℝ (Set.range (fun i:Fin n=>castVec (p i)))=⊤:=
    hi.span_eq_top_of_card_eq_finrank' hdim
  have he:scalarMap (castVec u)=scalarMap (castVec z):=
    LinearMap.ext_on_range htop hfix
  funext j
  have hh:=congrArg (fun f:(Fin n→ℝ)→ₗ[ℝ]ℝ=>f (Pi.single j 1)) he
  change scalar (castVec u) (Pi.single j 1)=scalar (castVec z) (Pi.single j 1) at hh
  change dotProduct (castVec u) (Pi.single j 1)=dotProduct (castVec z) (Pi.single j 1) at hh
  rw [dotProduct_single_one,dotProduct_single_one] at hh
  change (u j:ℝ)=(z j:ℝ) at hh
  exact_mod_cast hh

theorem supporting_normal_mem_linear (P:ReflexiveHV (Fin n)) (u:Fin n→ℤ)
    (hy:∀p∈P.vertices,scalar (castVec u) (castVec p)≤1)
    (p:Fin n→Fin n→ℤ)
    (hp:∀i,castVec (p i)∈bodyOn P.normals)
    (hfix:∀i,scalar (castVec u) (castVec (p i))=1)
    (hi:LinearIndependent ℝ (fun i=>castVec (p i))) :
    u∈P.normals := by
  classical
  obtain ⟨c,hc,hs,hr⟩:=polar_combo P (castVec u) hy
  have hex:∃ z∈P.normals,0<c z:=by
    by_contra hn
    push Not at hn
    have h0:∑ z∈P.normals,c z=0:=by
      apply sum_eq_zero
      intro z hz
      exact le_antisymm (hn z hz) (hc z hz)
    rw [hs] at h0
    norm_num at h0
  obtain ⟨z,hz,hpos⟩:=hex
  have hzf:∀i,scalar (castVec z) (castVec (p i))=1:=by
    intro i
    have HE:=congrArg (scalarMap (castVec (p i))) hr
    rw [map_sum] at HE
    simp only [map_smul] at HE
    change ∑a∈P.normals,c a*scalar (castVec (p i)) (castVec a)=scalar (castVec (p i)) (castVec u) at HE
    simp_rw [scalar_comm_fin (castVec (p i))] at HE
    rw [hfix] at HE
    have hz0:∑a∈P.normals,c a*(1-scalar (castVec a) (castVec (p i)))=0:=by
      simp_rw [mul_sub,mul_one]
      rw [sum_sub_distrib,hs,HE,sub_self]
    have nn:∀a∈P.normals,0≤c a*(1-scalar (castVec a) (castVec (p i))):=fun a ha=>
      mul_nonneg (hc a ha) (sub_nonneg.mpr (hp i a ha))
    have heq:=single_le_sum nn hz
    rw [hz0] at heq
    have heq0:=le_antisymm heq (nn z hz)
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hpos.ne') |>.symm
  have hzu:=normal_eq_of_linearlyIndependent_tips u z p hi (fun i=>(hfix i).trans (hzf i).symm)
  exact hzu ▸ hz

/-- Any integral supporting normal with n affinely independent integral
boundary points is an actual listed facet normal, even when the
boundary points are not listed vertices. -/
theorem supporting_normal_mem (P:ReflexiveHV (Fin n)) (u:Fin n→ℤ)
    (hy:∀p∈P.vertices,scalar (castVec u) (castVec p)≤1)
    (p:Fin n→Fin n→ℤ)
    (hp:∀i,castVec (p i)∈bodyOn P.normals)
    (hfix:∀i,scalar (castVec u) (castVec (p i))=1)
    (ha:AffineIndependent ℝ (fun i=>castVec (p i))) :
    u∈P.normals :=
  supporting_normal_mem_linear P u hy p hp hfix (linearIndependent_height_one u p hfix ha)

#print axioms supporting_normal_mem
end
end DouaiSharp
