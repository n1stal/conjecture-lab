module
public import ESSPrescribedPointBase

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped BigOperators Classical
set_option maxHeartbeats 600000

/-- Adjacent exact count probabilities near the center each dominate
the other up to the same explicit small multiplicative loss. -/
theorem ess_local_step {T k:ℕ} {P:Finset ℕ}
    (hT:100≤T) (hP:∀p∈P,p.Prime∧T<p) (hh:1024≤harmMass P)
    (hkl:harmMass P-4*Real.sqrt (harmMass P)≤(k:ℝ))
    (hku:((k+1:ℕ):ℝ)≤harmMass P+4*Real.sqrt (harmMass P)) :
    (1-8/Real.sqrt (harmMass P))*pointMass P k≤pointMass P (k+1) ∧
      (1-8/Real.sqrt (harmMass P))*pointMass P (k+1)≤pointMass P k := by
  let h:=harmMass P
  let u:=Real.sqrt h
  let a:=1-8/u
  have hu0:0≤u:=Real.sqrt_nonneg _
  have hh':1024≤h:=hh
  have hu2:u^2=h:=Real.sq_sqrt (by linarith)
  have hu:32≤u:=by
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0<u+32 by positivity)]
  have hup:0<u:=by linarith
  have ha:0≤a:=by
    dsimp [a]
    have hx:(8:ℝ)/u≤1:=(div_le_one hup).mpr (by linarith)
    linarith
  have hau:a≤1:=by
    dsimp [a]
    linarith [show 0≤(8:ℝ)/u by positivity]
  have hK : (k:ℝ)≤2*h := by
    have hk:((k+1:ℕ):ℝ)≤h+4*u:=hku
    push_cast at hk
    nlinarith [mul_nonneg (show 0≤u-4 by linarith) hu0]
  have hForward := elemWeight_succ_refined hT hh hK (fun p hp=>(hP p hp).2)
  have hBackward := elemWeight_succ_upper P k
  have hTilt : a*h=h-8*u := by
    dsimp [a]
    field_simp [hup.ne']
    nlinarith
  have hTilt' : a*(h+4*u)=h-4*u-32 := by
    dsimp [a]
    field_simp [hup.ne']
    nlinarith
  have hTi:(3:ℝ)/(T:ℝ)≤3/100 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hT)
  have haF : a*((k+1:ℕ):ℝ)≤h-3/(T:ℝ) := by
    calc
      _≤a*(h+4*u):=mul_le_mul_of_nonneg_left hku ha
      _=h-4*u-32:=hTilt'
      _≤_:=by linarith
  have haB : a*h≤((k+1:ℕ):ℝ) := by
    rw [hTilt]
    have hk:h-4*u≤(k:ℝ):=hkl
    push_cast
    linarith
  have heF : a*elemWeight P k≤elemWeight P (k+1) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<((k+1:ℕ):ℝ) by positivity)
    calc
      _ = (a*((k+1:ℕ):ℝ))*elemWeight P k:=by ring
      _≤(h-3/(T:ℝ))*elemWeight P k:=mul_le_mul_of_nonneg_right haF (elemWeight_nonneg _ _)
      _≤_:=hForward
  have heB : a*elemWeight P (k+1)≤elemWeight P k := by
    apply le_of_mul_le_mul_left _ (show 0<h by linarith)
    calc
      _=(a*h)*elemWeight P (k+1):=by ring
      _≤((k+1:ℕ):ℝ)*elemWeight P (k+1):=mul_le_mul_of_nonneg_right haB (elemWeight_nonneg _ _)
      _≤_:=hBackward
  have hPrime:∀p∈P,p.Prime:=fun p hp=>(hP p hp).1
  let Z:=primeEulerProduct P
  have hZ:0<Z:=by
    dsimp [Z,primeEulerProduct]
    exact Finset.prod_pos (fun _ _=>by positivity)
  have hEq (j:ℕ): Z*pointMass P j=elemWeight P j:=ess_weighted_count hPrime j
  change a*pointMass P k≤pointMass P (k+1) ∧ a*pointMass P (k+1)≤pointMass P k
  constructor
  · apply le_of_mul_le_mul_left _ hZ
    calc
      _=a*(Z*pointMass P k):=by ring
      _=a*elemWeight P k:=by rw [hEq]
      _≤elemWeight P (k+1):=heF
      _=_:=(hEq _).symm
  · apply le_of_mul_le_mul_left _ hZ
    calc
      _=a*(Z*pointMass P (k+1)):=by ring
      _=a*elemWeight P (k+1):=by rw [hEq]
      _≤elemWeight P k:=heB
      _=_:=(hEq _).symm

/-- Propagation of a one-step positive loss along a finite integer interval. -/
theorem interval_probability_forward (p:ℕ→ℝ) (a l u:ℝ) (ha:0≤a)
    (hadj:∀i:ℕ,l≤(i:ℝ)→((i+1:ℕ):ℝ)≤u→a*p i≤p (i+1))
    (r d:ℕ) (hr:l≤(r:ℝ)) (hd:((r+d:ℕ):ℝ)≤u) :
    a^d*p r≤p (r+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsmall : ((r+d:ℕ):ℝ)≤u := by
      have hh : ((r+d:ℕ):ℝ)≤((r+(d+1):ℕ):ℝ) := by exact_mod_cast (show r+d≤r+(d+1) by omega)
      exact hh.trans hd
    have hbase := ih hsmall
    have h1 : l≤((r+d:ℕ):ℝ):=hr.trans (by exact_mod_cast (show r≤r+d by omega))
    have h2 : (((r+d)+1:ℕ):ℝ)≤u:=by simpa only [Nat.add_assoc] using hd
    have hs:=hadj (r+d) h1 h2
    calc
      _=a*(a^d*p r):=by rw [pow_succ];ring
      _≤a*p (r+d):=mul_le_mul_of_nonneg_left hbase ha
      _≤p (r+d+1):=hs
      _=_:=by rw [Nat.add_assoc]

theorem interval_probability_backward (p:ℕ→ℝ) (a l u:ℝ) (ha:0≤a)
    (hadj:∀i:ℕ,l≤(i:ℝ)→((i+1:ℕ):ℝ)≤u→a*p (i+1)≤p i)
    (r d:ℕ) (hr:l≤(r:ℝ)) (hd:((r+d:ℕ):ℝ)≤u) :
    a^d*p (r+d)≤p r := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsmall : ((r+d:ℕ):ℝ)≤u := by
      have hh : ((r+d:ℕ):ℝ)≤((r+(d+1):ℕ):ℝ) := by exact_mod_cast (show r+d≤r+(d+1) by omega)
      exact hh.trans hd
    have hbase := ih hsmall
    have h1:l≤((r+d:ℕ):ℝ):=hr.trans (by exact_mod_cast (show r≤r+d by omega))
    have h2:(((r+d)+1:ℕ):ℝ)≤u:=by simpa only [Nat.add_assoc] using hd
    have hs:=hadj (r+d) h1 h2
    calc
      _=a^d*(a*p (r+d+1)):=by rw [pow_succ,←Nat.add_assoc];ring
      _≤a^d*p (r+d):=mul_le_mul_of_nonneg_left hs (pow_nonneg ha _)
      _≤_:=hbase

#print axioms ess_local_step
#print axioms interval_probability_forward
#print axioms interval_probability_backward

end ESS1967
