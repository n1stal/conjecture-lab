module
public import OneOrientation

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem oriented_diag (b g:Bool) (u:J→ℂ) : oriented b u u = oriented g u u := by
  cases b <;> cases g <;> rfl

theorem saturating_tiles_dyad_or_pt {H:Matrix (I×J) (I×J) ℂ}
    (hH : H.IsHermitian) (hb : SongChen.BP H) (he : (H*H).trace.re=H.trace.re^2)
    (htr : ∀ i j:I, i≠j → (tile H i j).trace=0) :
    ∃ q:I×J→ℂ, H=dyad q q ∨ H=HildebrandPhysical.pt (dyad q q) := by
  obtain ⟨u,c,b,hor,hd,hn,ht⟩ := diagonal_tiles hH hb he htr
  have hc (i j:I) (hi:u i≠0) (hj:u j≠0) : c i j≠0 := by
    intro hh; have h:=hn i j hi hj; simp [hh] at h
  obtain ⟨s,g,hs,hg⟩ := phaseGram_global (phaseGram_of_tiles hH hb he hor ht) hc hd
  have tiles (i j:I) : tile H i j=(s i*conj (s j)) • oriented g (u i) (u j) := by
    rw [ht]
    by_cases hi : u i=0
    · cases h:b i j <;> cases g <;> simp [oriented,dyad,hi]
    by_cases hj : u j=0
    · cases h:b i j <;> cases g <;> simp [oriented,dyad,hj]
    rw [hs _ _ hi hj]
    by_cases hij:i=j
    · subst j; rw [oriented_diag (b i i) g]
    · rw [hg i j hi hj hij]
  cases g with
  | true =>
    refine ⟨fun p=>s p.1*u p.1 p.2,Or.inl ?_⟩
    ext ⟨i,a⟩ ⟨j,b⟩
    have hij:=congrFun (congrFun (tiles i j) a) b
    change H (i,a) (j,b)=_ at hij
    rw [hij]; simp [oriented,Matrix.smul_apply]; ring
  | false =>
    refine ⟨fun p=>conj (s p.1)*u p.1 p.2,Or.inr ?_⟩
    ext ⟨i,a⟩ ⟨j,b⟩
    have hij:=congrFun (congrFun (tiles i j) a) b
    change H (i,a) (j,b)=_ at hij
    rw [hij]; simp [oriented,Matrix.smul_apply,HildebrandPhysical.pt]; ring

theorem ptRight_firstFrame (U:Matrix I I ℂ) (H : Matrix (I×J) (I×J) ℂ) :
    SongChen.ptRight (firstFrame U H)= Uᴴ*(SongChen.ptRight H)*U := by
  have b (a:J) (i j:I) := congrFun (congrFun (block_firstFrame U H a a) i) j
  ext i j
  change (∑ a, firstFrame U H (i,a) (j,a))=_
  simp only [Matrix.of_apply] at b
  simp only [b,Matrix.mul_apply,SongChen.ptRight,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ k, ∑ a:J, ∑ l, star (U l i)*H (l,a) (k,a)*U k j := by
      rw [sum_comm]; rfl
    _ = _ := by
      apply sum_congr rfl; intro k _; rw [sum_comm]; rfl

theorem ptRight_hermitian {H : Matrix (I×J) (I×J) ℂ} (hH:H.IsHermitian) :
    (SongChen.ptRight H).IsHermitian := by
  ext i j; simp only [conjTranspose_apply,SongChen.ptRight,star_sum]; apply sum_congr rfl
  intro a _; exact hH.apply (i,a) (j,a)

#print axioms saturating_tiles_dyad_or_pt
end
end PPTBoundary

