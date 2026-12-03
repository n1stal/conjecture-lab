module
public import Tiles

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def oriented (b:Bool) (u v:J→ℂ) : Matrix J J ℂ := if b then dyad u v else dyad v u
def flin (b:Bool) (x y:ℂ) : ℂ := if b then conj x*y else conj y*x
theorem eval_oriented (b:Bool) (s:ℂ) (u v x:J→ℂ) :
    ses (s • oriented b u v) x x = s*flin b (linf u x) (linf v x) := by
  cases b <;> simp [oriented,flin,ses_dyadm]
theorem oriented_symm (b:Bool) (u v:J→ℂ) :
    (oriented b u v)ᴴ=oriented b v u := by
  cases b <;> ext a c <;> simp [oriented,conjTranspose_apply,mul_comm]

/-- Diagonalizing the input trace marginal forces orthogonal active output rays;
off-diagonal tiles are phase-multiplied directed dyads. -/
theorem diagonal_tiles {H : Matrix (I×J) (I×J) ℂ} (hH : H.IsHermitian)
    (hb : SongChen.BP H) (he : (H*H).trace.re=H.trace.re^2)
    (htr : ∀ i j:I, i≠j → (tile H i j).trace=0) :
    ∃ (u:I→J→ℂ) (c:I→I→ℂ) (b:I→I→Bool),
    (∀ i j, i≠j → linf (u i) (u j)=0) ∧
    (∀ i, u i≠0 → c i i=1) ∧
    (∀ i j, u i≠0 → u j≠0 → normSq (c i j)=1) ∧
    ∀ i j, tile H i j=c i j • oriented (b i j) (u i) (u j) := by
  obtain ⟨u,hu,hm⟩ := tile_moduli hH hb he
  have sub (i j:I) : ∃ (s:ℂ) (b:Bool),
      (i≠j → linf (u i) (u j)=0) ∧ (i=j → u i≠0 → s=1) ∧
      (u i≠0 → u j≠0 → normSq s=1) ∧ tile H i j=s • oriented b (u i) (u j) := by
    by_cases hii : i=j
    · subst j; exact ⟨1,true,by simp,by simp,by simp,by simp [oriented,hu]⟩
    by_cases hi : u i=0
    · have hz := hm i j; rw [hi] at hz
      refine ⟨0,true,?_,by simp [hii],by simp [hi],?_⟩
      · simp [hi,linf]
      · rw [pure_pair_zero_l hz,zero_smul]
    by_cases hj : u j=0
    · have hz := hm i j; rw [hj] at hz
      refine ⟨0,true,?_,by simp [hii],by simp [hj],?_⟩
      · simp [hj,linf]
      · rw [pure_pair_zero_r hz,zero_smul]
    obtain ⟨orth,s,hs,ho⟩:=pure_pair_trace_zero (hm i j) (htr _ _ hii) hi hj
    rcases ho with ho|ho
    · exact ⟨s,true,fun _=>orth,by simp [hii],fun _ _ => hs,ho⟩
    · exact ⟨s,false,fun _=>orth,by simp [hii],fun _ _ => hs,ho⟩
  choose c b hc using sub
  exact ⟨u,c,b,fun i j=>(hc i j).1,fun i=>(hc i i).2.1 rfl,
    fun i j=>(hc i j).2.2.1, fun i j=>(hc i j).2.2.2⟩

/-- Arbitrary coordinates on the nonzero orthogonal output rays. -/
def dualVector (u:I→J→ℂ) (t:I→ℂ) : J→ℂ :=
  ∑ i, (t i / linf (u i) (u i)) • u i

theorem dualVector_values {u:I→J→ℂ} (hor : ∀ i j, i≠j → linf (u i) (u j)=0)
    (t:I→ℂ) (i:I) (hi:u i≠0) : linf (u i) (dualVector u t)=t i := by
  have heu : linf (u i) (u i)≠0 := linf_self_ne_zero _ hi
  simp only [dualVector,linf,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  change (∑ j, t j/linf (u j) (u j)*linf (u i) (u j))=t i
  rw [Finset.sum_eq_single i]
  · exact div_mul_cancel₀ _ heu
  · intro j _ hj; simp [hor i j (Ne.symm hj)]
  · simp

end
end PPTBoundary

