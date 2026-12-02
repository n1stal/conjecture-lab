module

public import NegativeScalar

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def harmonicR (n:ℕ):ℚ:=∑j∈range n,1/(j+1:ℚ)
def negSR (n:ℕ):ℚ:=((n-2:ℕ):ℚ)*harmonicR (n-2)/(((n-2:ℕ):ℚ)+1)
def negER (n:ℕ):ℚ:=1/((n:ℚ)-negSR n)
def negLR (n:ℕ):ℚ:=1-negER n
def negNR (n:ℕ)(c:ℚ):ℚ:=(n:ℚ)-2-c+negER n
def negTermR (n d:ℕ):ℚ:=((n-d-1:ℕ):ℚ)^2/(((d:ℚ)-negLR n)*((n-d:ℕ):ℚ))
def negTailR (n:ℕ):ℚ:=∑d∈Ico 2 (n-1),negTermR n d
def negAR (n:ℕ):ℚ:=((n:ℚ)-1)*negER n-623/1000-((n:ℚ)-2)*(623/1000)^2/negNR n (623/1000)-
    ((623/1000:ℚ)*(1+623/1000)/negNR n (623/1000))^2*negTailR n

theorem neg_finite0 : ∀ i:Fin 32,3≤ i.val→negAR i.val< 0:=by
  decide +kernel

theorem neg_finite1 : ∀ i:Fin 32, negAR (32+i.val)< 0:=by
  decide +kernel

theorem cast_harmonicR (n:ℕ):(harmonicR n:ℝ)=harmonic n:=by
  unfold harmonicR
  rw [harmonic_range]
  push_cast
  rfl

theorem cast_negSR (n:ℕ):(negSR n:ℝ)=negS n:=by
  unfold negSR negS exactS
  push_cast
  rw [cast_harmonicR]

theorem cast_negER (n:ℕ):(negER n:ℝ)=negEPS n:=by
  unfold negER negEPS
  push_cast
  rw [cast_negSR]

theorem cast_negLR (n:ℕ):(negLR n:ℝ)=negLambda n:=by
  unfold negLR negLambda
  push_cast
  rw [cast_negER]

theorem cast_negNR (n:ℕ)(c:ℚ):(negNR n c:ℝ)=negDen n (c:ℝ):=by
  unfold negNR negDen
  push_cast
  rw [cast_negER]

theorem cast_negTermR (n d:ℕ):(negTermR n d:ℝ)=negTerm n d:=by
  unfold negTermR negTerm
  push_cast
  rw [cast_negLR]

theorem cast_negTailR (n:ℕ):(negTailR n:ℝ)=negTailSum n:=by
  unfold negTailR negTailSum
  push_cast
  simp_rw [cast_negTermR]

theorem cast_negAR (n:ℕ):(negAR n:ℝ)=negA n cNeg:=by
  unfold negAR negA cNeg
  push_cast
  rw [cast_negER,cast_negNR,cast_negTailR]
  norm_num

theorem negA_finite {n:ℕ}(hn:3≤ n)(hN:n< 64):negA n cNeg< 0:=by
  have hR:negAR n< 0:=by
    by_cases h:n< 32
    · exact neg_finite0 ⟨n,h⟩ hn
    · let i:Fin 32:=⟨n-32,by omega⟩
      have hh:=neg_finite1 i
      have he:32+i.val=n:=by dsimp[i];omega
      rwa [he] at hh
  have h:=show (negAR n:ℝ)< 0 by exact_mod_cast hR
  rwa [cast_negAR] at h

#print axioms negA_finite
end
end Pancake
