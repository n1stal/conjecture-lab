import UniformGeneratingReductionWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklWeighted
variable {V:Type} [Fintype V] [DecidableEq V]

/-- For a permutation-stable generating class in which every tuple uses
every source row, its finite join closure equals its coordinatewise
upper closure. The proof uses one transposition for each target slot. -/
theorem generated_eq_upper_of_surjective (F:Finset (Finset V)) {m:ℕ} (hm:0<m)
    (L:Finset (Fin m→↥F))
    (hp:∀ a∈L,∀ σ:Equiv.Perm (Fin m),a∘σ∈L)
    (hs:∀ a∈L,Function.Surjective a)
    (b:Fin m→↥F) :
    b∈generatedTuples F L ↔ ∃ a∈L,∀ j,(a j).val⊆(b j).val := by
  classical
  constructor
  · intro hb
    obtain ⟨S,hS,hne,he⟩:=(Finset.mem_filter.mp hb).2
    obtain ⟨a,ha⟩:=hne
    refine ⟨a,hS ha,fun j x hx=>?_⟩
    rw [he j]
    exact Finset.mem_biUnion.mpr ⟨a,ha,hx⟩
  · rintro ⟨a,ha,hsub⟩
    choose l hl using fun j:Fin m=>(hs a ha) (b j)
    let g (j:Fin m):Fin m→↥F := a∘Equiv.swap j (l j)
    have hg (j:Fin m):g j∈L:=hp a ha (Equiv.swap j (l j))
    have hdiag (j:Fin m):g j j=b j := by simp [g,hl]
    have hbelow (j r:Fin m):(g j r).val⊆(b r).val := by
      by_cases hj:r=j
      · subst r; rw [hdiag]
      · by_cases hr:r=l j
        · subst r
          have hh:(g j (l j)).val=(a j).val := by simp [g]
          rw [hh]
          exact (hsub j).trans ((congrArg Subtype.val (hl j)).symm ▸ hsub (l j))
        · have he : Equiv.swap j (l j) r=r := Equiv.swap_apply_of_ne_of_ne hj hr
          simpa [g,he] using hsub r
    let S:=Finset.univ.image g
    have hS:S⊆L:=by intro z hz; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hz; exact hg j
    have hn:S.Nonempty:= (show (Finset.univ:Finset (Fin m)).Nonempty from ⟨⟨0,hm⟩,Finset.mem_univ _⟩).image _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨S,hS,hn,?_⟩⟩
    intro r
    ext x
    simp only [S,Finset.mem_biUnion,Finset.mem_image,true_and,Finset.mem_univ]
    constructor
    · intro hx; exact ⟨g r,⟨r,rfl⟩,by rwa [hdiag]⟩
    · rintro ⟨z,⟨j,rfl⟩,hx⟩
      exact hbelow j r hx

#print axioms generated_eq_upper_of_surjective
end FranklWeighted
