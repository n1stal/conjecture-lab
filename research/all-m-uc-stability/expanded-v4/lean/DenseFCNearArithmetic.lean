import DenseFCNearGeometry

/-! Exact arithmetic for the structural, existential density improvement.
All geometry is on literal finite sets; reals here merely simplify the
rational slack ledger. No numerical optimizer or analytic approximation. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree.Elem (W W_top W_pow)
open scoped BigOperators
noncomputable section

/-- Exact colex upper bound on and above the third boundary. -/
theorem W_above_third (n c:ℕ)(hc:2^n≤3*c)(hM:c≤2^n) :
    2*W c+2^n≤(n+1)*c := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn:n<2
    · have he:n=0∨n=1:=by omega
      rcases he with rfl|rfl
      · norm_num at hc hM
        have h:c=1:=by omega
        subst c; decide
      · norm_num at hc hM
        have h:c=1∨c=2:=by omega
        rcases h with rfl|rfl <;> decide
    let M:=2^n
    have hM' : M≤3*c:=hc
    have hcM : c≤M:=hM
    by_cases hhalf:M≤2*c
    · let b:=M-c
      have hb:c+b=M:=by dsimp [b];omega
      have hbcap:b≤2^(n-1):=by
        have hP:M=2*2^(n-1):=by
          change 2^n=2*2^(n-1)
          calc
            _=2^(n-1+1):=congrArg (fun x:ℕ=>2^x) (by omega)
            _=_:=by rw [pow_succ,Nat.mul_comm]
        omega
      have href:=W_reflect n b (by dsimp [b,M];omega)
      change W (M-b)+n*b=W M+W b at href
      rw [show M-b=c by omega] at href
      have hw:=W_half_bound (n-1) b hbcap
      have hpow:2*W M=n*M:=W_pow n
      have hmul:n*c+n*b=n*M:=by rw [←Nat.mul_add,hb]
      have hnb:(n-1)*b+b=n*b:=by
        calc
          _=(n-1)*b+1*b:=by simp
          _=(n-1+1)*b:=(Nat.add_mul _ _ _).symm
          _=_:=by rw [show n-1+1=n by omega]
      change 2*W c+M≤(n+1)*c
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · let k:=n-2
      let q:=2^k
      let t:=c-q
      have he:n=k+2:=by dsimp [k];omega
      have hq:M=4*q:=by change 2^n=4*2^k;rw [he,pow_add];simp [Nat.mul_comm]
      have hct:c=q+t:=by dsimp [t];omega
      have hT:t≤q:=by omega
      have hT3:q≤3*t:=by omega
      have hrec:=ih k (by dsimp [k];omega) t hT3 hT
      change 2*W t+q≤(k+1)*t at hrec
      have hw:=W_top k t hT
      change W (q+t)=W q+W t+t at hw
      have hpow:2*W q=k*q:=W_pow k
      have hcw:2*W c=k*q+2*W t+2*t:=by rw [hct,hw,Nat.mul_add,Nat.mul_add,hpow]
      have hprod:(n+1)*c=k*q+3*q+(k+1)*t+2*t:=by rw [he,hct];ring
      change 2*W c+M≤(n+1)*c
      omega

theorem near_half_colex (n h:ℕ)(hn:2≤n)(hh:0<h){ε:ℝ}
    (he:0≤ε)(heh:ε≤1/24)
    (hw:((n-1:ℕ):ℝ)*h-2*(W h:ℝ)≤6*ε*h) :
    (((2^(n-1)-h:ℕ):ℝ))≤3*ε*(2^n:ℕ) := by
  let P:=2^(n-1)
  let Q:=2^(n-2)
  have hPQ:P=2*Q:=by
    change 2^(n-1)=2*2^(n-2)
    calc
      _=2^(n-2+1):=congrArg (fun x:ℕ=>2^x) (by omega)
      _=_:=by rw [pow_succ,Nat.mul_comm]
  have hMP:2^n=2*P:=by
    change 2^n=2*2^(n-1)
    calc
      _=2^(n-1+1):=congrArg (fun x:ℕ=>2^x) (by omega)
      _=_:=by rw [pow_succ,Nat.mul_comm]
  have hNr:((n-2:ℕ):ℝ)+1=((n-1:ℕ):ℝ):=by exact_mod_cast (show n-2+1=n-1 by omega)
  have hhR:(0:ℝ)<h:=Nat.cast_pos.mpr hh
  change ((P-h:ℕ):ℝ)≤3*ε*(2^n:ℕ)
  by_cases hhigh:P≤h
  · rw [Nat.sub_eq_zero_of_le hhigh,Nat.cast_zero]
    positivity
  by_cases hlo:h≤Q
  · have hw0:(2:ℝ)*W h≤((n-2:ℕ):ℝ)*h:=by exact_mod_cast W_half_bound (n-2) h hlo
    have hprod:=congrArg (fun z:ℝ=>z*(h:ℝ)) hNr
    have hu:6*ε*(h:ℝ)≤(1/4:ℝ)*h:=by
      exact mul_le_mul_of_nonneg_right (by linarith only [heh]) hhR.le
    nlinarith only [hw,hw0,hprod,hu,hhR]
  let b:=P-h
  have hb:h+b=P:=by dsimp [b];omega
  have hbcap:b≤Q:=by omega
  have href:=W_reflect (n-1) b (by change b≤P;omega)
  change W (P-b)+(n-1)*b=W P+W b at href
  rw [show P-b=h by omega] at href
  have hr:(W h:ℝ)+((n-1:ℕ):ℝ)*b=(W P:ℝ)+W b:=by exact_mod_cast href
  have hp:(2:ℝ)*W P=((n-1:ℕ):ℝ)*P:=by exact_mod_cast W_pow (n-1)
  have hbW:(2:ℝ)*W b≤((n-2:ℕ):ℝ)*b:=by exact_mod_cast W_half_bound (n-2) b hbcap
  have hbR:(h:ℝ)+b=P:=by exact_mod_cast hb
  have hbmul:=congrArg (fun z:ℝ=>((n-1:ℕ):ℝ)*z) hbR
  have hNmul:=congrArg (fun z:ℝ=>z*(b:ℝ)) hNr
  have hgap:(b:ℝ)≤6*ε*h:=by nlinarith only [hw,hr,hp,hbW,hbmul,hNmul]
  have hhP:(h:ℝ)≤P:=by exact_mod_cast (show h≤P by omega)
  have hmR:((2^n:ℕ):ℝ)=2*(P:ℝ):=by exact_mod_cast hMP
  have hlast:=mul_le_mul_of_nonneg_left hhP he
  change (b:ℝ)≤3*ε*((2^n:ℕ):ℝ)
  nlinarith only [hgap,hlast,hmR,congrArg (fun v:ℝ=>ε*v) hmR]

/-- Scalar consequence of actual relative interval volume, exact width sum,
and the downset deficit. -/
theorem relative_near_numbers {ε M a h box gap d s:ℝ}
    (he:0≤ε)(heh:ε≤1/24)(hM:0≤M)(ha:0<a)(hh:0≤h)
    (hden:(2/3-ε)*M≤a)(hvol:a*box≤M*h)
    (hwidth:gap+h≤box)(hshift:2*gap+h≤box+s)
    (hd:0≤d)(hbad:h+2*d<2*gap) :
    gap≤(1/2+3*ε)*h ∧ d≤3*ε*h ∧ (1/2-3*ε)*h≤s := by
  have hpos:0≤(3/2:ℝ)+3*ε:=by linarith only [he]
  have hcoef:(1:ℝ)≤(3/2+3*ε)*(2/3-ε):=by
    have hh:=mul_nonneg he (show (0:ℝ)≤1/2-3*ε by linarith only [heh])
    nlinarith only [hh]
  have hMa:M≤(3/2+3*ε)*a:=by
    calc
      M=1*M:=by ring
      _≤((3/2+3*ε)*(2/3-ε))*M:=mul_le_mul_of_nonneg_right hcoef hM
      _=(3/2+3*ε)*((2/3-ε)*M):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hden hpos
  have hbox:box≤(3/2+3*ε)*h:=by
    apply le_of_mul_le_mul_left _ ha
    calc
      a*box≤M*h:=hvol
      _≤((3/2+3*ε)*a)*h:=mul_le_mul_of_nonneg_right hMa hh
      _=_:=by ring
  have hg:gap≤(1/2+3*ε)*h:=by nlinarith only [hwidth,hbox]
  refine ⟨hg,?_,?_⟩
  · nlinarith only [hbad,hg]
  · nlinarith only [hbad,hd,hshift,hbox]

def fcLambda : ℝ :=18+12*(Hered.scale:ℝ)
def fcEps : ℝ := 1/(288*((rootRate:ℝ)+1)*(fcLambda+1))

theorem fc_guard : 0<fcEps ∧ fcEps≤1/24 ∧
    12*fcLambda*fcEps≤1 ∧ 96*(fcLambda+1)*fcEps≤1 ∧
    72*(rootRate:ℝ)*fcLambda*fcEps≤1 := by
  let R:ℝ:=rootRate
  let K:=fcLambda
  let D:=288*(R+1)*(K+1)
  have hR:1≤R:=by
    have hn:1≤rootRate:=by unfold rootRate;omega
    change ((1:ℕ):ℝ)≤(rootRate:ℝ)
    exact (Nat.cast_le (α:=ℝ)).mpr hn
  have hK:18≤K:=by unfold K fcLambda; linarith only [Nat.cast_nonneg (α:=ℝ) Hered.scale]
  have hRn:0≤R:=by linarith only [hR]
  have hKn:0≤K:=by linarith only [hK]
  have hprod:0≤R*K:=mul_nonneg hRn hKn
  have hD:0<D:=by dsimp [D];positivity
  have he:0<fcEps:=by change 0<1/D;exact one_div_pos.mpr hD
  have hE:fcEps*D=1:=by change (1/D)*D=1;exact div_mul_cancel₀ _ hD.ne'
  have h24:(24:ℝ)≤D:=by dsimp [D];nlinarith only [hR,hK,hprod]
  have h12:12*K≤D:=by dsimp [D];nlinarith only [hR,hK,hprod]
  have h96:96*(K+1)≤D:=by dsimp [D];nlinarith only [hR,hK,hprod]
  have h72:72*R*K≤D:=by dsimp [D];nlinarith only [hR,hK,hprod]
  refine ⟨he,?_,?_,?_,?_⟩
  · have h:=mul_le_mul_of_nonneg_right h24 he.le
    nlinarith only [h,hE]
  · have h:=mul_le_mul_of_nonneg_right h12 he.le
    nlinarith only [h,hE]
  · have h:=mul_le_mul_of_nonneg_right h96 he.le
    nlinarith only [h,hE]
  · have h:=mul_le_mul_of_nonneg_right h72 he.le
    change 72*R*K*fcEps≤1
    nlinarith only [h,hE]

theorem surviving_fibre_size {M c c0 h gapShift L:ℝ}
    (_hM:0≤M)(hH:h≤(2/3)*M)
    (hc:(2/3-fcEps)*M≤c)(hc0:c0<M/3)
    (hs:(1/2-3*fcEps)*h≤gapShift)
    (hL:L≤3*(1+(Hered.scale:ℝ))*fcEps*M)
    (hledger:c+gapShift≤c0+h+2*L) :
    (2/3-fcLambda*fcEps)*M<h := by
  have he:=fc_guard.1
  have hh:=mul_le_mul_of_nonneg_left hH he.le
  unfold fcLambda
  nlinarith only [hc,hc0,hs,hL,hledger,hh]

theorem density_final_payment {M d e holes:ℝ}
    (hM:0≤M)
    (hd:d≤(fcLambda+1)*fcEps*M)
    (he:e≤(3/2)*fcLambda*fcEps*M)
    (hh:holes≤d+(rootRate:ℝ)*e) : holes≤M/6 := by
  have hR:(0:ℝ)≤rootRate:=Nat.cast_nonneg _
  have hg:=fc_guard
  have h1:=mul_le_mul_of_nonneg_right hg.2.2.2.1 hM
  have h2:=mul_le_mul_of_nonneg_right hg.2.2.2.2 hM
  have h3:=mul_le_mul_of_nonneg_left he hR
  nlinarith only [hd,hh,h1,h2,h3,hM]

#print axioms W_above_third
#print axioms near_half_colex
#print axioms relative_near_numbers
#print axioms fc_guard
#print axioms surviving_fibre_size
#print axioms density_final_payment
end
end UCSizeStability.DenseFC
