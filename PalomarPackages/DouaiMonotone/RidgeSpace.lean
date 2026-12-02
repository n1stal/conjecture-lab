module
public import ProfileCover

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

def scalarMap {D:Type*} [Fintype D] (u:RV D) : RV D→ₗ[ℝ] ℝ where
  toFun x:=scalar u x
  map_add' x y:=scalar_add u x y
  map_smul' a x:=scalar_smul u x a

def ridgeSpace (u z:L k) : Submodule ℝ (RV (Dim k)) :=
  (scalarMap (castVec u-castVec z)).ker

theorem ridgeSpace_mem (u z:L k) (x:RV (Dim k)) :
    x∈ridgeSpace u z↔scalar (castVec u) x=scalar (castVec z) x := by
  change scalar (castVec u-castVec z) x=0↔_
  unfold scalar
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero]

theorem ridgeSpace_dim {u z:L k} (hne:u≠z) :
    Module.finrank ℝ (ridgeSpace u z)=k+1 := by
  let f:=scalarMap (castVec u-castVec z)
  have he:f.range=⊤ := by
    apply LinearMap.range_eq_top.mpr
    obtain ⟨i,hi⟩ : ∃ i:Dim k,u i≠z i := by
      by_contra! h
      exact hne (funext h)
    intro t
    let x:RV (Dim k):=fun j=>if j=i then t/((u i:ℝ)-(z i:ℝ)) else 0
    refine ⟨x,?_⟩
    change scalar (castVec u-castVec z) x=t
    have hne':(u i:ℝ)-(z i:ℝ)≠0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hi)
    unfold scalar x
    simp only [Pi.sub_apply,castVec,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    field_simp
  have hr:=LinearMap.finrank_range_add_finrank_ker f
  rw [he] at hr
  have htop:Module.finrank ℝ (↥(⊤:Submodule ℝ ℝ))=1 := by
    rw [←Module.finrank_self ℝ]
    exact LinearEquiv.finrank_eq Submodule.topEquiv
  rw [htop,Module.finrank_pi] at hr
  change 1+Module.finrank ℝ (ridgeSpace u z)=Fintype.card (Dim k) at hr
  have hcard:Fintype.card (Dim k)=k+2 := by simp [Dim,Coord,Fintype.card_sum]
  rw [hcard] at hr
  omega

noncomputable def rayMap (s:Finset (L k)) : (↥s→ℝ)→ₗ[ℝ] RV (Dim k) where
  toFun c:=∑ r:↥s,c r • castVec r.val
  map_add' c d:=by simp [add_smul,sum_add_distrib]
  map_smul' a c:=by
    change (∑ r:↥s,(a*c r) • castVec r.val)=a • ∑ r:↥s,c r • castVec r.val
    rw [smul_sum]
    exact sum_congr rfl (fun r _=>(smul_smul a (c r) _).symm)

theorem rayMap_rep (s:Finset (L k)) (c:L k→ℝ) :
    rayMap s (fun r=>c r.val)=rep s c := by
  ext i
  change (∑ r:↥s,c r.val • castVec r.val) i=∑ r∈s,c r*(r i:ℝ)
  rw [Finset.sum_apply]
  exact sum_attach s (fun r=>c r*(r i:ℝ))

theorem rayMap_into_ridge (u z:L k) (s:Finset (L k))
    (hs:∀ r∈s,dotI u r=dotI z r) (c:↥s→ℝ) :
    rayMap s c∈ridgeSpace u z := by
  rw [ridgeSpace_mem]
  let d:L k→ℝ:=fun r=>if h:r∈s then c ⟨r,h⟩ else 0
  have hd:(fun r:↥s=>d r.val)=c := by funext r;simp [d,r.property]
  rw [←hd,rayMap_rep,scalar_rep,scalar_rep]
  exact sum_congr rfl (fun r hr=>by rw [←cast_dotI,←cast_dotI,hs r hr])

/-- A shared face with at most k rays is nowhere dense inside
the (k+1)-dimensional common support hyperplane. -/
theorem small_cone_nowhere_ridge {u z:L k} (hne:u≠z) (s:Finset (L k))
    (hcard:s.card≤k) (hs:∀ r∈s,dotI u r=dotI z r) :
    IsNowhereDense {x:ridgeSpace u z| (x.val:RV (Dim k))∈coneS s} := by
  let f: (↥s→ℝ)→ₗ[ℝ] (ridgeSpace u z):=
    (rayMap s).codRestrict _ (rayMap_into_ridge u z s hs)
  let V:=f.range
  have hclosed:IsClosed (V:Set (ridgeSpace u z)):=V.isClosed_of_finiteDimensional
  have hproper:V≠⊤ := by
    intro he
    have hh:=LinearMap.finrank_range_le f
    change Module.finrank ℝ V≤Module.finrank ℝ (↥s→ℝ) at hh
    rw [he] at hh
    have htop : Module.finrank ℝ (↥(⊤:Submodule ℝ (ridgeSpace u z)))=k+1 := by
      rw [←ridgeSpace_dim hne]
      exact LinearEquiv.finrank_eq Submodule.topEquiv
    rw [htop,Module.finrank_pi] at hh
    simp at hh
    omega
  have hnow:IsNowhereDense (V:Set (ridgeSpace u z)) := by
    apply hclosed.isNowhereDense_iff.mpr
    apply Set.not_nonempty_iff_eq_empty.mp
    exact fun h=>hproper (V.eq_top_of_nonempty_interior' h)
  apply hnow.mono
  intro x hx
  obtain ⟨c,hc⟩:=hx
  refine ⟨fun r=>c r.val,?_⟩
  apply Subtype.ext
  change rayMap s (fun r=>c r.val)=x.val
  rw [rayMap_rep,hc.2]

#print axioms ridgeSpace_dim
#print axioms small_cone_nowhere_ridge
end DouaiBarycentric


