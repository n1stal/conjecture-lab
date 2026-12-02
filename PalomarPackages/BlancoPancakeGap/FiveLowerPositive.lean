module

public import FiveLowerBridge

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
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem positive31_lower_real {n:ℕ}(hn:3≤ n)(c:ℝ)(hc:0≤ c)(hc1:c≤ 31/100)(x:Fin n→ℝ):
    (1-1/(4*(n:ℝ)))*realNorm x≤ realEnergyC c x:=by
  let a:Fin n:=⟨0,by omega⟩
  let b:Fin n:=⟨n-1,by omega⟩
  let e:ℝ:=1/(4*(n:ℝ))
  let lam:ℝ:=1-e
  have hne:a≠b:=by intro h;have he:=congrArg Fin.val h;dsimp[a,b] at he;omega
  have hs:(x a-x b)^2≤ realUnsigned x:=(single_le_sum (fun (i:Fin n) _=>sq_nonneg (x i-x b)) (mem_univ a)).trans (unsigned_star_energy (by omega) x)
  have hS:=mul_le_mul_of_nonneg_left hs hc
  have he:0< e:=by unfold e;positivity
  have hmid:0≤∑i∈(univ.erase a).erase b,((1-c)*(i.val+1:ℝ)-lam)*(x i)^2:=by
    apply sum_nonneg
    intro i hi
    have hi0:1≤ i.val:=by
      have h0:i≠a:=(mem_erase.mp (mem_erase.mp hi).2).1
      by_contra h
      exact h0 (Fin.ext (by dsimp[a];omega))
    have hiR:(1:ℝ)≤ i.val:=by exact_mod_cast hi0
    have hmul:=mul_le_mul_of_nonneg_right (show (69/100:ℝ)≤ 1-c by linarith) (show 0≤(i.val+1:ℝ) by positivity)
    apply mul_nonneg _ (sq_nonneg _)
    dsimp [lam]
    linarith
  have hW:(1-c)*realWeight x-lam*realNorm x=
      ∑i:Fin n,((1-c)*(i.val+1:ℝ)-lam)*(x i)^2:=by
    unfold realWeight realNorm
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have hE:=sum_erase_add (univ:Finset (Fin n)) (fun i=>((1-c)*(i.val+1:ℝ)-lam)*(x i)^2) (mem_univ a)
  have hE2:=sum_erase_add (univ.erase a) (fun i=>((1-c)*(i.val+1:ℝ)-lam)*(x i)^2) (mem_erase.mpr ⟨Ne.symm hne,mem_univ b⟩)
  have ha:(a.val:ℝ)=0:=by simp [a]
  have hb:(b.val:ℝ)+1=n:=by dsimp [b];rw [Nat.cast_sub (by omega :1≤ n),Nat.cast_one];ring
  rw [ha] at hE
  rw [hb] at hE2
  have hnR:(3:ℝ)≤ n:=by exact_mod_cast hn
  have hC:c^2≤(31/100:ℝ)^2:=pow_le_pow_left₀ hc hc1 2
  have hCE:c^2/e=4*(n:ℝ)*c^2:=by unfold e;field_simp
  have hres:0≤(1-c)*(n:ℝ)+c-lam-c^2/e:=by
    rw [hCE]
    have hM:=mul_le_mul_of_nonneg_left hC (show 0≤ 4*(n:ℝ) by positivity)
    have hM2:=mul_le_mul_of_nonneg_right (show (69/100:ℝ)≤ 1-c by linarith) (show 0≤(n:ℝ)-1 by linarith)
    dsimp [lam]
    nlinarith only [hM,hM2,he,hnR]
  have hPair:0≤(1-lam)*(x a)^2+((1-c)*(n:ℝ)+c-lam)*(x b)^2-2*c*x a*x b:=by
    have hSq:0≤ e*(x a-c*x b/e)^2:=mul_nonneg he.le (sq_nonneg _)
    have hR:=mul_nonneg hres (sq_nonneg (x b))
    have hEq:(1-lam)*(x a)^2+((1-c)*(n:ℝ)+c-lam)*(x b)^2-2*c*x a*x b=
      e*(x a-c*x b/e)^2+((1-c)*(n:ℝ)+c-lam-c^2/e)*(x b)^2:=by dsimp[lam];field_simp [he.ne'];ring
    rw [hEq]
    exact add_nonneg hSq hR
  rw [realEnergyC_mix_pos]
  change lam*realNorm x≤_
  nlinarith only [hS,hmid,hW,hE,hE2,hPair]

theorem positive31_lower {n:ℕ}(hn:3≤ n)(c:ℝ)(hc:0≤ c)(hc1:c≤ 31/100):
    1-1/(4*(n:ℝ))≤ naturalBeta n c:=by
  apply naturalBeta_bound_of_form _ _ (by omega)
  intro v
  rw [naturalEnergyC_parts,naturalNorm_parts]
  have h1:=positive31_lower_real hn c hc hc1 (fun i=>(v i).re)
  have h2:=positive31_lower_real hn c hc hc1 (fun i=>(v i).im)
  linarith

theorem betaLower_pos_bound_integer : ∀i:Fin 30,9≤ i.val→4*i.val*betaLowerN i.val ≤ (4*i.val-1)*100000000:=by
  decide +kernel

theorem beta_lower_pos_finite {n:ℕ}(hn:9≤ n)(hN:n≤ 29):
    (betaLowerN n:ℝ)/100000000≤ naturalBeta n a5:=by
  apply le_trans _ (positive31_lower (by omega) a5 (by linarith [a5_bounds.1]) (by linarith [a5_bounds.2]))
  let i:Fin 30:=⟨n,by omega⟩
  have h:=betaLower_pos_bound_integer i hn
  change 4*n*betaLowerN n≤(4*n-1)*100000000 at h
  have hR:(4*(n:ℝ))*(betaLowerN n:ℝ)≤((4*n-1:ℕ):ℝ)*100000000:=by exact_mod_cast h
  rw [Nat.cast_sub (by omega :1≤ 4*n),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hR
  apply (div_le_iff₀ (by norm_num :0<(100000000:ℝ))).mpr
  apply (mul_le_mul_iff_of_pos_right (show 0< 4*(n:ℝ) by positivity)).mp
  have hEq:(1-1/(4*(n:ℝ)))*100000000*(4*(n:ℝ))=((4*(n:ℝ))-1)*100000000:=by field_simp
  rw [hEq]
  nlinarith only [hR]

#print axioms beta_lower_pos_finite
end
end Pancake
