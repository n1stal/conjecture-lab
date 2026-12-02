module

public import FiveBetaData

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
def gammaLowerN : ℕ→ℕ
 | 16 => 74768000
 | 17 => 74768000
 | 18 => 74768000
 | 19 => 74768000
 | 20 => 74768000
 | 21 => 74768000
 | 22 => 74768000
 | 23 => 74768000
 | 24 => 74768000
 | 25 => 74768000
 | 26 => 74768000
 | 27 => 74768000
 | 28 => 74768000
 | 29 => 74768000
 | 30 => 90000000
 | _ => 0
theorem finite_five_ratio_integer : ∀ n:Fin 31,17≤ n.val→(n.val-1)*betaUpperN n.val <
    (n.val-4)*betaLowerN (n.val-1)+4*min (betaLowerN (n.val-1)) (gammaLowerN (n.val-1)):=by
  decide +kernel
noncomputable section
theorem finite_five_ratio {n:ℕ}(hn:17≤ n)(hN:n≤ 30):
    ((n:ℝ)-1)*((betaUpperN n:ℝ)/100000000) <
      ((n:ℝ)-4)*((betaLowerN (n-1):ℝ)/100000000)+
      4*min ((betaLowerN (n-1):ℝ)/100000000) ((gammaLowerN (n-1):ℝ)/100000000):=by
  let i:Fin 31:=⟨n,by omega⟩
  have h:=finite_five_ratio_integer i hn
  change (n-1)*betaUpperN n < (n-4)*betaLowerN (n-1)+4*min (betaLowerN (n-1)) (gammaLowerN (n-1)) at h
  have hR: (((n-1:ℕ):ℝ)*(betaUpperN n:ℝ))<(((n-4:ℕ):ℝ)*(betaLowerN (n-1):ℝ))+
    4*((min (betaLowerN (n-1)) (gammaLowerN (n-1)):ℕ):ℝ):=by exact_mod_cast h
  rw [Nat.cast_sub (by omega :1≤ n),Nat.cast_sub (by omega :4≤ n),Nat.cast_one,Nat.cast_ofNat,Nat.cast_min] at hR
  have he:min ((betaLowerN (n-1):ℝ)/100000000) ((gammaLowerN (n-1):ℝ)/100000000)=
      min (betaLowerN (n-1):ℝ) (gammaLowerN (n-1):ℝ)/100000000:=by
    rw [min_div_div_right (by norm_num:0≤(100000000:ℝ))]
  rw [he]
  linarith
#print axioms finite_five_ratio
end
end Pancake
