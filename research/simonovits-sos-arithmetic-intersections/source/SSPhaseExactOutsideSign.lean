module
public import SSPhaseExactFinal

@[expose] public section
namespace SimonovitsSos

/-- The exact correction is strictly positive uniformly below the
fixed rational band. The quadratic factorization is entirely integral. -/
lemma phaseExact_R_low {X s:ℕ} (hX:1000≤X) (hlo:100*s≤17*X) :
    0<phaseExactR X s := by
  have hX':1000≤(X:ℤ) := by omega
  have hs0:0≤(s:ℤ) := by positivity
  have hlo':100*(s:ℤ)≤17*(X:ℤ) := by exact_mod_cast hlo
  have hP:phaseExactP X s≤2 := by unfold phaseExactP;omega
  have hP':0≤8-2*(phaseExactP X s:ℤ) := by omega
  have hsp:0≤(X:ℤ)-3*(s:ℤ) := by omega
  have hprod:=mul_nonneg (show 0≤17*(X:ℤ)-100*(s:ℤ) by omega)
    (show 0≤583*(X:ℤ)-100*(s:ℤ) by omega)
  have hsq : 89*(X:ℤ)^2≤10000*((X:ℤ)^2-6*(X:ℤ)*(s:ℤ)+(s:ℤ)^2) := by
    nlinarith only [hprod]
  have hpos:=mul_nonneg hP' hsp
  have hXsq:=mul_nonneg (show 0≤(X:ℤ) by omega) (show 0≤(X:ℤ)-1000 by omega)
  have hc: -8≤phaseExactC X s := (phaseExactC_bounds X s).1
  rw [phaseExactR_expand]
  nlinarith only [hsq,hpos,hXsq,hc,hlo',hX']

lemma phaseExact_R_high {X s:ℕ} (hX:1000≤X) (hhi:18*X≤100*s) (hs:s≤X) :
    phaseExactR X s<0 := by
  have hX':1000≤(X:ℤ) := by omega
  have hs0:0≤(s:ℤ) := by positivity
  have hhi':18*(X:ℤ)≤100*(s:ℤ) := by exact_mod_cast hhi
  have hs':(s:ℤ)≤(X:ℤ) := by omega
  have hP:phaseExactP X s≤2 := by unfold phaseExactP;omega
  have hP0:0≤8-2*(phaseExactP X s:ℤ) := by omega
  have hP8:8-2*(phaseExactP X s:ℤ)≤8 := by omega
  have hprod:=mul_nonpos_of_nonpos_of_nonneg
    (show 18*(X:ℤ)-100*(s:ℤ)≤0 by omega)
    (show 0≤582*(X:ℤ)-100*(s:ℤ) by omega)
  have hsq : 10000*((X:ℤ)^2-6*(X:ℤ)*(s:ℤ)+(s:ℤ)^2)≤ -476*(X:ℤ)^2 := by
    nlinarith only [hprod]
  have hcoeff : (8-2*(phaseExactP X s:ℤ))*((X:ℤ)-3*(s:ℤ))≤8*(X:ℤ) :=
    (mul_le_mul_of_nonneg_left (by omega) hP0).trans
      (mul_le_mul_of_nonneg_right hP8 (by positivity))
  have hXsq:=mul_nonneg (show 0≤(X:ℤ) by omega) (show 0≤(X:ℤ)-1000 by omega)
  have hc:phaseExactC X s≤16 := (phaseExactC_bounds X s).2
  rw [phaseExactR_expand]
  nlinarith only [hsq,hcoeff,hXsq,hc,hs0,hX']

/-- Pell recurrence rather than a floating approximation to sqrt(2). -/
def phasePellPair : ℕ→ℕ×ℕ
  | 0 => (1,0)
  | r+1 => (3*(phasePellPair r).1+4*(phasePellPair r).2,
      2*(phasePellPair r).1+3*(phasePellPair r).2)

lemma phasePell_invariants (r:ℕ) :
    (phasePellPair r).1^2=2*(phasePellPair r).2^2+1 ∧
    (phasePellPair r).1%2=1 ∧ (phasePellPair r).2%2=0 ∧
    r+1≤(phasePellPair r).1 ∧ 2*r≤(phasePellPair r).2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩:=ih
    simp only [phasePellPair]
    refine ⟨?_,by omega,by omega,by omega,by omega⟩
    nlinarith only [h1]

lemma phasePell_k_ge {r:ℕ} (hr:0<r) : 3≤(phasePellPair r).1 := by
  cases r with
  | zero => omega
  | succ r =>
    have h: r+1≤(phasePellPair r).1 := (phasePell_invariants r).2.2.2.1
    simp only [phasePellPair]
    omega

/-- Arbitrarily large integral exact zeros of the parity-adjusted
quadratic, with nontrivial minimum intersection size. -/
theorem phaseExact_Pell_unbounded :
    ∀ N:ℕ,∃ n k:ℕ,N≤n ∧ 2≤k ∧ k<n ∧ phaseExactR (n-1) (k-1)=0 := by
  intro N
  let r:=N+1
  let k:=(phasePellPair r).1
  let z:=(phasePellPair r).2
  let n:=3*k-6+4*z
  obtain ⟨hP,hkodd,hzeven,hkr,hzr⟩:=phasePell_invariants r
  have hk3:3≤k := phasePell_k_ge (by dsimp [r];omega)
  change r+1≤k at hkr
  change 2*r≤z at hzr
  have hr : r=N+1 := rfl
  have hz2:2≤z := by omega
  have hn:N≤n := by dsimp [n];omega
  have hkn:k<n := by dsimp [n];omega
  refine ⟨n,k,hn,by omega,hkn,?_⟩
  let X:=n-1
  let s:=k-1
  have hX:X%2=0 := by dsimp [X,n,k] at *;omega
  have hs:s%2=0 := by dsimp [s,k] at *;omega
  have h4:X%4=s%4 := by dsimp [X,s,n,k,z] at *;omega
  have hp:phaseExactHighParity X s=0 := by unfold phaseExactHighParity;omega
  have hC:phaseExactC X s=16 := by rw [phaseExactC_alt,hX,hs,hp];norm_num
  have hP0:phaseExactP X s=0 := by simp [phaseExactP,hX,hs]
  have hY:(X:ℤ)-3*(s:ℤ)+4=4*(z:ℤ) := by dsimp [X,s,n];omega
  have hP':(k:ℤ)^2=2*(z:ℤ)^2+1 := by exact_mod_cast hP
  have hsK:(s:ℤ)+1=(k:ℤ) := by dsimp [s];omega
  change phaseExactR X s=0
  unfold phaseExactR phaseExactD
  rw [hC,hP0]
  norm_num
  rw [hsK,hY]
  nlinarith only [hP']

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_R_low
#print axioms SimonovitsSos.phaseExact_R_high
#print axioms SimonovitsSos.phaseExact_Pell_unbounded
