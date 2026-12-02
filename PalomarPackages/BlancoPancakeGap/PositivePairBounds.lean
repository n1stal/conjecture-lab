module

public import PairM3Scalar
public import PairM5Scalar
public import PositivePairFinite

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem cast_gapTRat (c e:ℚ)(d:ℕ):
    (gapTRat c e d:ℝ)=gapT (c:ℝ) (e:ℝ) d:=by
  simp [gapTRat,gapT]
theorem cast_gapDRat (n:ℕ)(c e b:ℚ)(d:ℕ):
    (gapDRat n c e b d:ℝ)=gapD n (c:ℝ) (e:ℝ) (b:ℝ) d:=by
  unfold gapDRat gapD
  push_cast
  rw [cast_gapTRat]
theorem cast_gapQRat (n:ℕ)(c e b:ℚ)(d:ℕ):
    (gapQRat n c e b d:ℝ)=gapQ n (c:ℝ) (e:ℝ) (b:ℝ) d:=by
  unfold gapQRat gapQ
  push_cast
  rw [cast_gapDRat]

theorem cast_centerRat (n:ℕ)(c e b:ℚ):
    (centerRat n c e b:ℝ)=(e:ℝ)-(c:ℝ)+(b:ℝ)+
      ∑d∈Ico 2 n,((e:ℝ)-gapQ n (c:ℝ) (e:ℝ) (b:ℝ) d)/(1+(e:ℝ)-gapQ n (c:ℝ) (e:ℝ) (b:ℝ) d):=by
  unfold centerRat
  push_cast
  simp_rw [cast_gapQRat]

theorem center3_all {n:ℕ}(hn:2≤ n):
    0≤ eps3 n-1/2+ 1+∑d∈Ico 2 n,(eps3 n-q3 n d)/(1+ eps3 n-q3 n d):=by
  by_cases hl:128≤ n
  · exact center3_large hl
  · let i:Fin 128:=⟨n,by omega⟩
    have h:=finite_center3 i hn
    have hR:0≤(centerRat n (1/2) (1/(4*(n:ℚ))) 1:ℝ):=by exact_mod_cast h
    rw [cast_centerRat] at hR
    simp only [Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] at hR
    exact hR

theorem center5_all {n:ℕ}(hn:2≤ n):
    0≤ eps5 n-31/100+ 0+∑d∈Ico 2 n,(eps5 n-q5 n d)/(1+ eps5 n-q5 n d):=by
  by_cases hl:128≤ n
  · exact center5_large hl
  · let i:Fin 128:=⟨n,by omega⟩
    have h:=finite_center5 i hn
    have hR:0≤(centerRat n (31/100) (13/(20*(n:ℚ))) 0:ℝ):=by exact_mod_cast h
    rw [cast_centerRat] at hR
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero] at hR
    exact hR

theorem pair3_lower {n:ℕ}(hn:2≤ n)(v:PairState n→ℝ):
    (1-eps3 n)*pairNorm v≤ pairEnergy (1/2) v+ boundaryBonus v:=by
  have h:=pair_adjstar_schur hn (1/2) (eps3 n) 1 (by norm_num) v
    (fun d hd=>t3_nonneg (by omega) (mem_Ico.mp hd).1)
    (fun d hd=>by linarith [D3_ge (show 0< n by omega) (mem_Ico.mp hd).1])
    (fun d hd=>by
      have hq:gapQ n (1/2) (eps3 n) 1 d≤ 1/6:=(q3_bounds (by omega) (mem_Ico.mp hd).1).2
      linarith [eps3_pos (show 0< n by omega)])
    (center3_all hn)
  simpa using h

theorem pair5_lower {n:ℕ}(hn:2≤ n)(v:PairState n→ℝ):
    (1-eps5 n)*pairNorm v≤ pairEnergy (31/100) v:=by
  have h:=pair_adjstar_schur hn (31/100) (eps5 n) 0 (by norm_num) v
    (fun d hd=>by linarith [t5_nonneg (show 0< n by omega) (mem_Ico.mp hd).1])
    (fun d hd=>by linarith [D5_ge (show 0< n by omega) (mem_Ico.mp hd).1])
    (fun d hd=>by
      have hq:gapQ n (31/100) (eps5 n) 0 d≤ 1/5:=(q5_bounds (by omega) (mem_Ico.mp hd).1).2
      linarith [eps5_pos (show 0< n by omega)])
    (center5_all hn)
  simpa using h

#print axioms pair3_lower
#print axioms pair5_lower
end
end Pancake
