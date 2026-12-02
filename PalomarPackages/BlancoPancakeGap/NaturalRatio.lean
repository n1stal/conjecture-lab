module

public import NaturalSchur

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Pancake
open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix Complex
noncomputable section
set_option maxHeartbeats 1500000

theorem harmonic_succ (l:ℕ):harmonic (l+ 1)=harmonic l+ 1/(l+ 1:ℝ):=by
  unfold harmonic
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc,Fin.val_last]

theorem harmonic_bound {l:ℕ}(hl:3≤ l):
    2*harmonic l≤(l:ℝ)/2+ 13/6:=by
  induction l,hl using Nat.le_induction with
  | base =>
    norm_num [harmonic,Fin.sum_univ_succ]
  | succ l hl ih =>
    rw [harmonic_succ]
    have hL:(4:ℝ)≤ l+ 1:=by exact_mod_cast (show 4≤ l+ 1 by omega)
    have hpos:0<(l+ 1:ℝ):=by positivity
    have hfrac:2/(l+ 1:ℝ)≤(1/2:ℝ):=by
      apply (div_le_div_iff₀ hpos (by norm_num : 0<(2:ℝ))).mpr
      linarith
    push_cast
    have hh:2*(1/(l+1:ℝ))≤(1/2:ℝ):=by convert hfrac using 1;ring
    linarith

theorem dualS_den_bound (l:ℕ):
    (l+ 3:ℝ)^2/(2*(l:ℝ)+ 5)≤(l+ 2:ℝ)-dualS l:=by
  rcases lt_or_ge l 3 with hl|hl
  · interval_cases l <;> norm_num [dualS,harmonic,Fin.sum_univ_succ]
  · have hH:=harmonic_bound hl
    have hlr:(3:ℝ)≤ l:=by exact_mod_cast hl
    have hpos:0<(l+ 1:ℝ):=by positivity
    have hfrac:(9/4:ℝ)≤ 3*(l:ℝ)/(l+ 1:ℝ):=by
      apply (le_div_iff₀ hpos).mpr
      linarith
    have hden:(l:ℝ)/2+ 2≤(l+ 2:ℝ)-dualS l:=by
      unfold dualS
      linarith
    have hp:(0:ℝ)< 2*(l:ℝ)+ 5:=by positivity
    apply le_trans _ hden
    apply (div_le_iff₀ hp).mpr
    nlinarith

theorem beta2_ratio {n:ℕ}(hn:3≤ n):
    (n:ℝ)/(n-1:ℕ)*beta2 (n-1)≥1-1/(n:ℝ):=by
  let l:=n-3
  have hl:l+ 3=n:=by unfold l;omega
  have hN:l+ 2=n-1:=by omega
  let D:ℝ:=(l+ 2:ℝ)-dualS l
  have hD0:(l+ 3:ℝ)^2/(2*(l:ℝ)+ 5)≤ D:=dualS_den_bound l
  have hD:0< D:=lt_of_lt_of_le (by positivity) hD0
  have hb:=beta2_lower_schur hD
  change 1-1/D≤ beta2 (l+ 2) at hb
  rw [hN] at hb
  have hnR:(n:ℝ)>0:=by positivity
  have hNm:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast (show 0< n-1 by omega)
  have hNsub:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hlR:(l:ℝ)+ 3=(n:ℝ):=by exact_mod_cast hl
  have hD':(n:ℝ)^2/(2*(n:ℝ)-1)≤ D:=by
    convert hD0 using 1; rw [←hlR]; ring
  have h2n:0< 2*(n:ℝ)-1:=by
    have h3:(3:ℝ)≤ n:=by exact_mod_cast hn
    linarith
  have hne2:(0:ℝ)<(n:ℝ)^2:=sq_pos_of_pos hnR
  have hDmul:= (div_le_iff₀ h2n).mp hD'
  have hinv:1/D≤(2*(n:ℝ)-1)/(n:ℝ)^2:=by
    apply (div_le_div_iff₀ hD hne2).mpr
    nlinarith only [hDmul]
  have hbeta:(((n-1:ℕ):ℝ)^2)/(n:ℝ)^2≤ beta2 (n-1):=by
    calc
      _=1-(2*(n:ℝ)-1)/(n:ℝ)^2:=by rw [hNsub];field_simp;ring
      _≤ 1-1/D:=by linarith
      _≤_:=hb
  calc
    1-1/(n:ℝ)=((n:ℝ)/((n-1:ℕ):ℝ))*(((n-1:ℕ):ℝ)^2/(n:ℝ)^2):=by
      rw [hNsub]
      field_simp
    _≤_:=mul_le_mul_of_nonneg_left hbeta (div_nonneg hnR.le hNm.le)

def tripleVec {l:ℕ}(a b:ℝ)(y:Fin l→ℝ):Fin (l+ 2)→ℝ:=
  Fin.cases a (Fin.lastCases b y)

theorem tripleVec_left {l:ℕ}(a b:ℝ)(y:Fin l→ℝ):leftVal (tripleVec a b y)=a:=by
  simp [leftVal,tripleVec]

theorem tripleVec_right {l:ℕ}(a b:ℝ)(y:Fin l→ℝ):rightVal (tripleVec a b y)=b:=by
  unfold rightVal tripleVec
  rw [←Fin.succ_last,Fin.cases_succ,Fin.lastCases_last]

theorem tripleVec_mid {l:ℕ}(a b:ℝ)(y:Fin l→ℝ):midSlice (tripleVec a b y)=y:=by
  funext i
  simp [midSlice,tripleVec,midIdx]

def spike {l:ℕ}(k:Fin l)(q:ℝ):Fin l→ℝ:=fun i=>if i=k then q else 0

theorem spike_sum {l:ℕ}(k:Fin l)(q:ℝ):∑i,spike k q i=q:=by simp [spike]
theorem spike_norm {l:ℕ}(k:Fin l)(q:ℝ):realNorm (spike k q)=q^2:=by
  unfold realNorm
  rw [sum_eq_single k]
  · simp [spike]
  · intro i _ hi;simp [spike,hi]
  · simp
theorem spike_energy {l:ℕ}(k:Fin l)(q:ℝ)(hk:l-1≤ k.val+ k.val):
    realEnergy (spike k q)=(k.val+ 2:ℝ)*q^2:=by
  unfold realEnergy
  rw [sum_eq_single k]
  · have ht:thresholdSum (spike k q) k=q:=by
      unfold thresholdSum
      rw [sum_eq_single k]
      · simp [spike,hk]
      · intro i _ hi;simp [spike,hi]
      · simp
    rw [ht]
    simp [spike]
    ring
  · intro i _ hi;simp [spike,hi]
  · simp

theorem beta2_lt_one_sub_inv {n:ℕ}(hn:3≤ n):beta2 n< 1-1/(n:ℝ):=by
  let l:=n-2
  have hl:0< l:=by unfold l;omega
  have hN:l+ 2=n:=by unfold l;omega
  let N:ℝ:=l+ 2
  have hNr:N=(n:ℝ):=by unfold N;exact_mod_cast hN
  have hp:0< N:=by unfold N;positivity
  let k:Fin l:=⟨l-1,by omega⟩
  let y:Fin l→ℝ:=spike k (1/N^2)
  let x:Fin (l+ 2)→ℝ:=tripleVec 1 (-1/N) y
  have he:realEnergy x-(1-1/N)*realNorm x< 0:=by
    rw [energy_split,norm_split]
    simp only [x,tripleVec_left,tripleVec_right,tripleVec_mid]
    rw [show realNorm y= (1/N^2)^2 from spike_norm _ _,
      show ∑i,y i=1/N^2 from spike_sum _ _,
      show realEnergy y=(k.val+ 2:ℝ)*(1/N^2)^2 from spike_energy _ _ (by dsimp [k];omega)]
    have hk:(k.val:ℝ)+ 2=N-1:=by
      dsimp [k,N]
      have h:((l-1:ℕ):ℝ)=(l:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤l),Nat.cast_one]
      rw [h]
      ring
    rw [hk]
    have h1:1< N:=by
      unfold N
      have h0:0≤(l:ℝ):=by positivity
      linarith
    have hneg: -(N-1)/N^5< 0:=div_neg_of_neg_of_pos (by linarith) (by positivity)
    convert hneg using 1
    dsimp [N]
    field_simp
    ring
  have h:=beta2_lower (fun i=>(x i:ℂ))
  rw [energy_real,naturalNorm_real] at h
  have hbEq:beta2 (l+2)=beta2 n:=congrArg beta2 hN
  rw [hbEq] at h
  by_contra! hbad
  rw [hNr] at he
  have hxnon:0≤ realNorm x:=by unfold realNorm;positivity
  have hmul:=mul_le_mul_of_nonneg_right hbad hxnon
  linarith

theorem beta2_lt_one {n:ℕ}(hn:2≤ n):beta2 n< 1:=by
  by_cases h:n=2
  · subst n
    let x:Fin 2→ℝ:=tripleVec 1 (-1/2) (fun i:Fin 0=>Fin.elim0 i)
    have h:=beta2_lower (fun i=>(x i:ℂ))
    rw [energy_real,naturalNorm_real,energy_split,norm_split] at h
    simp [x,tripleVec_left,tripleVec_right,tripleVec_mid,realEnergy,realNorm] at h
    norm_num at h
    linarith
  · have hh:=beta2_lt_one_sub_inv (by omega : 3≤ n)
    have hn':0< 1/(n:ℝ):=by positivity
    linarith

theorem beta2_ratio_compare {n:ℕ}(hn:3≤ n):beta2 n≤(n:ℝ)/(n-1:ℕ)*beta2 (n-1):=
  (beta2_lt_one_sub_inv hn).le.trans (beta2_ratio hn)

#print axioms beta2_ratio
#print axioms beta2_lt_one
#print axioms beta2_lt_one_sub_inv
end
end Pancake
