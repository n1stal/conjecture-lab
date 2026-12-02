module
public import FullSharedCover

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

/-- Every nonzero-bend full smooth wall lies over a genuine
codimension-two ridge with exactly two active irredundant normals;
a strict interior witness is an explicit normalized sum of wall rays. -/
theorem ridgeStrict_of_wall (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    (hstrict:∀ v∈P.normals,FacetStrict P v)
    {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.Nonempty)
    {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z)
    (hne:u≠z) :
    RidgeStrict P u z := by
  let h:ℤ:=∑ r∈w,P.heightZ r
  have hp:∀ r∈w,0<P.heightZ r:=fun r hr=>heightZ_mem_pos P F hray N.left_present (mem_insert_of_mem hr)
  have hpos:0<h:=sum_pos hp hw
  let y:RV (Dim k):=(h:ℝ)⁻¹ • rep w (fun _=>1)
  have hpair (v:L k) (hV:∀ r∈w,dotI v r=P.heightZ r):
      scalar (castVec v) y=1 := by
    unfold y
    rw [scalar_smul,scalar_rep]
    simp only [one_mul,←cast_dotI]
    have he:∑ r∈w,(dotI v r:ℝ)=(h:ℝ) := by
      unfold h
      push_cast
      exact sum_congr rfl (fun r hr=>by rw [hV r hr])
    rw [he,inv_mul_cancel₀]
    exact_mod_cast ne_of_gt hpos
  refine ⟨y,hpair u (fun r hr=>(hu.2 r (mem_insert_of_mem hr)).symm),
    hpair z (fun r hr=>(hz.2 r (mem_insert_of_mem hr)).symm),?_⟩
  intro v hv hvu hvz
  have hex:∃ r∈w,dotI v r<P.heightZ r := by
    by_contra! hh
    have he:∀ r∈w,dotI v r=P.heightZ r:=fun r hr=>le_antisymm (P.dot_le_height r hv) (hh r hr)
    exact (wall_only_two_normals P F hray N hu hz hne hv (hstrict v hv) he).elim hvu hvz
  obtain ⟨r,hr,hlt⟩:=hex
  have hsum:∑ s∈w,dotI v s<h :=
    sum_lt_sum (fun s hs=>P.dot_le_height s hv) ⟨r,hr,hlt⟩
  unfold y
  rw [scalar_smul,scalar_rep]
  simp only [one_mul,←cast_dotI]
  have hpos':0<(h:ℝ):=by exact_mod_cast hpos
  rw [←div_eq_inv_mul]
  apply (div_lt_iff₀ hpos').mpr
  rw [one_mul]
  exact_mod_cast hsum

/-- Exact nonzero-bend wall/strict-ridge correspondence, in both
directions and including coverage of the full common radial cone. -/
theorem ridge_wall_correspondence (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (hstrict:∀ v∈P.normals,FacetStrict P v)
    {u z:L k} (hu:u∈P.normals) (hz:z∈P.normals) (hne:u≠z) :
    RidgeStrict P u z↔(fullShared P F u z).Nonempty := by
  constructor
  · intro hr
    obtain ⟨y,hy,hzy,hys⟩:=hr
    have hxu:y∈MaxDomain P u := by
      intro v hv
      rw [hy]
      by_cases hvu:v=u
      · simp [hvu,hy]
      by_cases hvz:v=z
      · simp [hvz,hzy]
      exact (hys v hv hvu hvz).le
    have hxz:y∈MaxDomain P z := by
      intro v hv
      rw [hzy]
      have hh:=hxu v hv
      rwa [hy] at hh
    obtain ⟨f,hf,_⟩:=fullShared_cover P F hray hprof hu hz (hstrict u hu) (hstrict z hz) hne ⟨y,hy,hzy,hys⟩ hxu hxz
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    obtain ⟨N,hp,hq⟩:=fullShared_is_wall P F hf
    have hn:f.Nonempty := card_pos.mp (by rw [(mem_filter.mp hf).2];omega)
    exact ridgeStrict_of_wall P F hray hstrict N hn hp hq hne

#print axioms ridgeStrict_of_wall
#print axioms ridge_wall_correspondence
end DouaiBarycentric


