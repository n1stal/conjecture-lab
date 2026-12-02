module

public import PancakeNaturalGeneral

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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
set_option maxHeartbeats 2000000

theorem naturalEnergy_half_parts {n:ℕ}(v:Fin n→ℂ):
    naturalEnergy (1/2) v=
      (realWeight (fun i=>(v i).re)+realUnsigned (fun i=>(v i).re))/2+
      (realWeight (fun i=>(v i).im)+realUnsigned (fun i=>(v i).im))/2:=by
  have he : naturalEnergy (1/2) v=(3/4:ℝ)*naturalEnergy 1 v+(1/4:ℝ)*naturalEnergy (-1) v:=by
    convert naturalEnergy_affine 1 (-1) (3/4) v using 1 <;> norm_num
  rw [he,naturalUnsigned_parts,naturalEnergy_parts]
  have hr (x:Fin n→ℝ):realEnergy x+realUnsigned x=2*realWeight x:=by
    unfold realEnergy realUnsigned realWeight
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  linarith [hr (fun i=>(v i).re),hr (fun i=>(v i).im)]

theorem realHalf_lower {n:ℕ}(hn:4≤n)(x:Fin n→ℝ):
    (1-1/(n:ℝ))*realNorm x≤(realWeight x+realUnsigned x)/2:=by
  let a:Fin n:=⟨0,by omega⟩
  let b:Fin n:=⟨n-1,by omega⟩
  let lam:ℝ:=1-1/(n:ℝ)
  have hant:a≠b:=by
    intro h
    have hh:=congrArg Fin.val h
    dsimp [a,b] at hh
    omega
  have hs: (x a-x b)^2≤realUnsigned x:=(single_le_sum (fun (i:Fin n) _=>sq_nonneg (x i-x b)) (mem_univ a)).trans (unsigned_star_energy (by omega) x)
  have hmid:0≤∑i∈(univ.erase a).erase b,((i.val+1:ℝ)/2-lam)*(x i)^2:=by
    apply sum_nonneg
    intro i hi
    have hne:i≠a:=(mem_erase.mp (mem_erase.mp hi).2).1
    have hi0:1 ≤ i.val:=by
      by_contra h
      exact hne (Fin.ext (by dsimp [a]; omega))
    have hir:(1:ℝ) ≤ i.val:=by exact_mod_cast hi0
    have hpos:0<(n:ℝ):=by positivity
    apply mul_nonneg _ (sq_nonneg _)
    dsimp [lam]
    linarith [show 0≤1/(n:ℝ) by positivity]
  have hW: realWeight x/2-lam*realNorm x=
    ∑i:Fin n,((i.val+1:ℝ)/2-lam)*(x i)^2:=by
    unfold realWeight realNorm
    rw [sum_div,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have hE:=sum_erase_add (univ:Finset (Fin n)) (fun i=>((i.val+1:ℝ)/2-lam)*(x i)^2) (mem_univ a)
  have hE2:=sum_erase_add (univ.erase a) (fun i=>((i.val+1:ℝ)/2-lam)*(x i)^2) (mem_erase.mpr ⟨Ne.symm hant,mem_univ b⟩)
  have ha:(a.val:ℝ)=0:=by simp [a]
  have hb:(b.val:ℝ)+1=n:=by
    dsimp [b]
    rw [Nat.cast_sub (by omega :1≤n),Nat.cast_one]
    ring
  rw [ha] at hE
  rw [hb] at hE2
  have hpos:0<(n:ℝ):=by positivity
  have hnR:(4:ℝ)≤n:=by exact_mod_cast hn
  have hcoeff:0≤(n:ℝ)/4-1/2+1/(n:ℝ):=by linarith [show 0≤1/(n:ℝ) by positivity]
  have hpair:0≤(1-lam)*(x a)^2+(((n:ℝ)+1)/2-lam)*(x b)^2-x a*x b:=by
    have hsq:0≤(x a-(n:ℝ)/2*x b)^2/(n:ℝ):=by positivity
    have he:(1-lam)*(x a)^2+(((n:ℝ)+1)/2-lam)*(x b)^2-x a*x b =
      (x a-(n:ℝ)/2*x b)^2/(n:ℝ)+((n:ℝ)/4-1/2+1/(n:ℝ))*(x b)^2:=by
      unfold lam
      field_simp
      ring
    rw [he]
    exact add_nonneg hsq (mul_nonneg hcoeff (sq_nonneg _))
  change lam*realNorm x≤_
  linarith only [hs,hmid,hW,hE,hE2,hpair]

theorem naturalBeta_half_lower {n:ℕ}(hn:4≤n):
    1-1/(n:ℝ)≤naturalBeta n (1/2):=by
  apply naturalBeta_bound_of_form _ _ (by omega)
  intro v
  rw [naturalEnergy_half_parts,naturalNorm_parts]
  have h1:=realHalf_lower hn (fun i=>(v i).re)
  have h2:=realHalf_lower hn (fun i=>(v i).im)
  linarith

theorem beta2_le_positive_half {n:ℕ}(hn:4≤n):beta2 n≤naturalBeta n (1/2):=
  (beta2_lt_one_sub_inv (by omega)).le.trans (naturalBeta_half_lower hn)

#print axioms beta2_le_positive_half
end
end Pancake
