module
public import WallOnlyTwo

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

def coneS (s:Finset (L k)) : Set (RV (Dim k)) :=
  {x|InCone s x}

theorem rep_eq_combo (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    (s:Finset (L k)) (c:L k→ℝ) :
    rep s c=combo F.ray s c := by
  ext i
  unfold rep combo
  simp [hray]

theorem fanCone_iff_dual (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {s:Finset (L k)} (hs:s∈F.maxCones) (x:RV (Dim k)) :
    x∈coneS s↔∀ r∈s,0≤dotR (F.dual s r) x := by
  constructor
  · rintro ⟨c,hc⟩ r hr
    rw [←hc.2,rep_eq_combo F hray,F.coeff_combo hs hr]
    exact hc.1 r hr
  · intro h
    let c:L k→ℝ := fun r=>dotR (F.dual s r) x
    refine ⟨c,⟨h,?_⟩⟩
    rw [rep_eq_combo F hray]
    exact F.reconstruct s hs x

theorem dotR_continuous (u:L k) : Continuous (dotR u) := by
  unfold dotR
  exact continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_apply i))

theorem fanCone_closed (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {s:Finset (L k)} (hs:s∈F.maxCones) :
    IsClosed (coneS s) := by
  have he:coneS s=⋂ r∈s,{x:RV (Dim k)|0≤dotR (F.dual s r) x} := by
    ext x
    rw [fanCone_iff_dual F hray hs]
    simp
  rw [he]
  exact isClosed_iInter (fun r=>isClosed_iInter (fun _=>isClosed_le continuous_const (dotR_continuous _)))

theorem subCone_closed (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {s f:Finset (L k)} (hs:s∈F.maxCones) (hf:f⊆s) :
    IsClosed (coneS f) := by
  have he:coneS f=coneS s∩⋂ r∈s,{x:RV (Dim k)|r∉f→dotR (F.dual s r) x=0} := by
    ext x
    constructor
    · intro hx
      change InCone f x at hx
      obtain ⟨c,hc⟩:=hx
      refine ⟨inCone_mono hf ⟨c,hc⟩,?_⟩
      simp only [Set.mem_iInter,Set.mem_ofPred_eq]
      intro r hr hn
      let d:L k→ℝ:=fun v=>if v∈f then c v else 0
      have hrep:rep s d=x := by unfold d;rw [rep_extend s f hf,hc.2]
      rw [←hrep,rep_eq_combo F hray,F.coeff_combo hs hr]
      simp [d,hn]
    · rintro ⟨hx,hzero⟩
      have hd:∀ r∈s,0≤dotR (F.dual s r) x := (fanCone_iff_dual F hray hs x).mp hx
      simp only [Set.mem_iInter,Set.mem_ofPred_eq] at hzero
      let d:L k→ℝ:=fun r=>dotR (F.dual s r) x
      refine ⟨d,fun r hr=>hd r (hf hr),?_⟩
      rw [rep_restrict s f hf d (fun r hr hn=>hzero r hr hn),rep_eq_combo F hray]
      exact F.reconstruct s hs x
  rw [he]
  apply IsClosed.inter (fanCone_closed F hray hs)
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro _
  by_cases hr:r∈f
  · simp [hr]
  · simp only [hr,not_false_eq_true,true_implies]
    exact isClosed_eq (dotR_continuous _) continuous_const

theorem normalProfile_scalar_max (P:ReflexiveHV (Dim k)) {s:Finset (L k)}
    {u:L k} (hu:NormalProfile P s u) {x:RV (Dim k)} (hx:x∈coneS s) :
    ∀ z∈P.normals,scalar (castVec z) x≤scalar (castVec u) x := by
  obtain ⟨c,hc⟩:=hx
  intro z hz
  rw [←hc.2,scalar_rep,scalar_rep]
  apply sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (hc.1 v hv)
  rw [←cast_dotI,←cast_dotI,←hu.2 v hv]
  exact_mod_cast P.dot_le_height v hz

/-- Complete smooth fan, in the exact closed cone interpretation. -/
theorem fanCone_cover (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    (x:RV (Dim k)) : ∃ s∈F.maxCones,x∈coneS s := by
  obtain ⟨s,hs,c,hcn,hrep⟩:=F.complete x
  refine ⟨s,hs,c,hcn,?_⟩
  rwa [rep_eq_combo F hray]

/-- A full-dimensional cone cannot carry two distinct support
profiles. -/
theorem normalProfile_unique (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {s:Finset (L k)} (hs:s∈F.maxCones)
    {u v:L k} (hu:NormalProfile P s u) (hv:NormalProfile P s v) : u=v := by
  funext i
  let e:L k:=fun j=>if j=i then 1 else 0
  have he:dotI (u-v) e=u i-v i := by simp [dotI,e,mul_ite]
  have hrec:∀ j:Dim k,∑ r∈s,dotZ (F.dual s r) e*r j=e j:=by
    intro j
    simpa [hray] using reconstructZ F s hs e j
  have hz:dotI (u-v) e=0 := by
    unfold dotI
    conv_lhs=>arg 2;ext j;rw [←hrec j]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro r hr
    have hzero:dotI (u-v) r=0 := by
      rw [dotI_sub_left,←hu.2 r hr,←hv.2 r hr,sub_self]
    have hh:∑ j:Dim k,(u-v) j*(dotZ (F.dual s r) e*r j)
        =dotZ (F.dual s r) e*dotI (u-v) r := by
      unfold dotI
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [hh,hzero,mul_zero]
  rw [he] at hz
  exact sub_eq_zero.mp hz

#print axioms fanCone_closed
#print axioms subCone_closed
#print axioms normalProfile_unique
end DouaiBarycentric


