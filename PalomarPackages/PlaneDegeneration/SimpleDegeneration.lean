module
public import Flag
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) {inf:Option L} {M N:Matroid P}

theorem simple_rank3_eq (hvalid:G.valid inf) (hM:G.orig inf M) (hNM:weakLE N M)
    (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N) (h3:hasThree N)
    (hs:∀ x y:P,x∈G.visible inf → y∈G.visible inf → x≠y → N.Indep ({x,y}:Set P)) :
    N=M := by
  classical
  apply Matroid.ext_indep (hN.trans hM.1.symm)
  intro X _
  refine ⟨hNM X,?_⟩
  intro hX
  let I := (Set.toFinite X).toFinset
  have hXI : (I:Set P)=X := by simp [I]
  rw [←hXI] at hX ⊢
  have hI := G.orig_ground_subset hM hX
  have hc := G.orig_indep_size hM hX
  by_cases h0:I.card=0
  · have h := Finset.card_eq_zero.mp h0
    simp [h]
  by_cases h1:I.card=1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h1
    have hxv : x∈G.visible inf := hI (by simp [hx])
    simpa [hx] using hl x hxv
  by_cases h2:I.card=2
  · obtain ⟨x,y,hxy,hxyI⟩ := Finset.card_eq_two.mp h2
    have hxv := hI (show x∈I by simp [hxyI])
    have hyv := hI (show y∈I by simp [hxyI])
    simpa [hxyI] using hs x y hxv hyv hxy
  have h3I : I.card=3 := by omega
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp h3I
  have hxv := hI (show x∈I by simp [he])
  have hyv := hI (show y∈I by simp [he])
  have hzv := hI (show z∈I by simp [he])
  have hnc : ¬G.collinear inf x y z := by
    rintro ⟨l,_,hxl,hyl,hzl⟩
    exact G.triple_not_indep_of_line hM hxy hxz hyz hxl hyl hzl (by simpa [he] using hX)
  by_contra hnot
  have hxyn := hs x y hxv hyv hxy
  have hzF : z∈clFin N ({x,y}:Finset P) := by
    by_contra hzF
    have hzi := triple_indep_of_outside hxyn (by simpa [hN] using hzv) hzF
    exact hnot (by simpa [he] using hzi)
  let F := clFin N ({x,y}:Finset P)
  have hF : F ⊆ G.visible inf := G.clFin_ground hN
  have hxF : x∈F := clFin_contains (by simpa using hxyn.subset_ground) (by simp)
  have hyF : y∈F := clFin_contains (by simpa using hxyn.subset_ground) (by simp)
  have hclosed : ∀ l:L,∀ a b:P,a∈F→b∈F→a≠b→a∈G.slice inf l→b∈G.slice inf l→G.slice inf l⊆F := by
    intro l a b ha hb hab hal hbl
    have hind := hs a b (hF ha) (hF hb) hab
    exact (G.line_in_cl hM hNM hN hab hind hal hbl).trans
      (clFin_mono_closed (by simp [Finset.insert_subset_iff,ha,hb] : ({a,b}:Finset P)⊆F))
  have hFe : F=G.visible inf := G.closed_spanning hvalid F hF hclosed x y z hxF hyF hzF hxy hxz hyz hnc
  obtain ⟨w,hw,hwF⟩ := G.rank3_outside_pair hN h3 hxy
  apply hwF
  change w∈F
  rw [hFe]
  exact hw
#print axioms simple_rank3_eq
end PlaneDeg.Plane
