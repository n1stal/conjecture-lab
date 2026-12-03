import FranklMaxBoxExpr
namespace FranklMaxCert.High
open BoxExpr
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def A:ℚ:=46467/50000
def B:ℚ:= -(183/2000)
def oneM (z:BoxExpr):BoxExpr:=.plus (.lit 1) (.neg z)
def binE (z:BoxExpr):BoxExpr:=.neg (.plus (.times z (.log z)) (.times (oneM z) (.log (oneM z))))
def slopeE (z:BoxExpr):BoxExpr:=.plus (.log (oneM z)) (.neg (.log z))
def coeffE (z:BoxExpr):BoxExpr:=.plus (.times (.lit A) z) (.lit B)
def fE:BoxExpr:=.plus (.times (.lit (1/2)) (binE (.square (.var 0)))) (.neg (.times (coeffE (.var 0)) (binE (.var 0))))
def fpE:BoxExpr:=.plus (.times (.var 0) (slopeE (.square (.var 0)))) (.neg (.plus (.times (.lit A) (binE (.var 0))) (.times (coeffE (.var 0)) (slopeE (.var 0)))))

noncomputable def F (x:ℝ):ℝ:=Real.binEntropy (x^2)/2-((A:ℝ)*x+B)*Real.binEntropy x
noncomputable def Fp (x:ℝ):ℝ:=x*(Real.log (1-x^2)-Real.log (x^2))-(A:ℝ)*Real.binEntropy x-((A:ℝ)*x+B)*(Real.log (1-x)-Real.log x)

theorem binE_val (z:BoxExpr) (x:ℕ→ℝ):(binE z).val x=Real.binEntropy (z.val x):=by
  simp [binE,oneM,val,Real.binEntropy,Real.log_inv];ring

theorem fE_val (x:ℝ):fE.val (fun _=>x)=F x:=by
  simp [fE,val,binE_val,coeffE,F];ring

theorem fpE_val (x:ℝ):fpE.val (fun _=>x)=Fp x:=by
  simp [fpE,val,binE_val,coeffE,slopeE,oneM,Fp];ring

theorem F_hasDerivAt {x:ℝ} (hx:0<x) (hx1:x<1):HasDerivAt F (Fp x) x:=by
  have hs:0<x^2:=sq_pos_of_pos hx
  have ht:x^2<1:=by nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0<1+x by linarith)]
  have hu:HasDerivAt (fun t:ℝ=>t^2) (2*x) x:=by
    convert (hasDerivAt_id x).pow 2 using 1 <;> first | rfl | norm_num
  have hb:=Real.hasDerivAt_binEntropy hx.ne' hx1.ne
  have h1:HasDerivAt (fun t:ℝ=>Real.binEntropy (t^2))
      ((Real.log (1-x^2)-Real.log (x^2))*(2*x)) x:=by
    simpa only [Function.comp_def] using (Real.hasDerivAt_binEntropy (p:=x^2) hs.ne' ht.ne).comp x hu
  have ha:HasDerivAt (fun t:ℝ=>(A:ℝ)*t+B) (A:ℝ) x:=by
    convert (((hasDerivAt_id x).const_mul (A:ℝ)).add_const (B:ℝ)) using 1 <;> simp
  convert (h1.div_const 2).sub (ha.mul hb) using 1 <;> try rfl
  unfold Fp;ring

/-- Strictly interior rational cell, rounded midpoint bound minus width times a verified
derivative norm. Both endpoint guards and all rational inequalities are kernel-replayable. -/
def cell (D n:ℕ) (l u:ℚ):Bool:=
  match fE.run D n (fun _=>QBox.exactQ ((l+u)/2)), fpE.run D n (fun _=>⟨l,u⟩) with
  | some v, some w => decide (0<l ∧ l≤u ∧ u<1 ∧ max (-w.lo) w.hi*((u-l)/2)≤v.lo)
  | _,_=>false

theorem cell_sound {D n:ℕ} (hD:0<D) {l u:ℚ} (hc:cell D n l u=true) {x:ℝ}
    (hx:x∈Set.Icc (l:ℝ) (u:ℝ)): 0≤F x:=by
  cases hv:fE.run D n (fun _=>QBox.exactQ ((l+u)/2)) with
  | none=>simp [cell,hv] at hc
  | some v=>
    cases hw:fpE.run D n (fun _=>⟨l,u⟩) with
    | none=>simp [cell,hv,hw] at hc
    | some w=>
      simp only [cell,hv,hw,decide_eq_true_eq] at hc
      let c:ℝ:=(((l+u)/2:ℚ):ℝ)
      have ceq:c=((l:ℝ)+u)/2:=by dsimp [c];push_cast;rfl
      have cv:=run_sound hD n (fun _=>QBox.mem_exactQ ((l+u)/2)) fE v hv
      change v.Mem (fE.val (fun _=>c)) at cv;rw [fE_val] at cv
      let M:ℝ:=↑(max (-w.lo) w.hi)
      have hM:M=max (-(w.lo:ℝ)) (w.hi:ℝ):=by dsimp [M];push_cast;rfl
      have hb:∀y∈Set.Icc (l:ℝ) (u:ℝ), |Fp y|≤M:=by
        intro y hy
        have ws:=run_sound hD n (X:=fun _=>⟨l,u⟩) (x:=fun _=>y) (fun _=>hy) fpE w hw
        rw [fpE_val] at ws
        rw [hM];exact abs_le.mpr ⟨by linarith [ws.1,le_max_left (-(w.lo:ℝ)) (w.hi:ℝ)],ws.2.trans (le_max_right _ _)⟩
      have hl0:(0:ℝ)<l:=by exact_mod_cast hc.1
      have hlu:(l:ℝ)≤u:=by exact_mod_cast hc.2.1
      have hu1:(u:ℝ)<1:=by exact_mod_cast hc.2.2.1
      have hfc:∀ y∈Set.Icc (l:ℝ) (u:ℝ),HasDerivAt F (Fp y) y:=fun y hy=>F_hasDerivAt (hl0.trans_le hy.1) (hy.2.trans_lt hu1)
      have hcIn:c∈Set.Icc (l:ℝ) (u:ℝ):=by rw [ceq];constructor <;> linarith
      have lips:=Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y (hy:y∈Set.Icc (l:ℝ) (u:ℝ))=>(hfc y hy).differentiableAt)
        (fun y hy=>by rw [(hfc y hy).deriv,Real.norm_eq_abs];exact hb y hy) (convex_Icc (l:ℝ) (u:ℝ)) hcIn hx
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at lips
      have hrad:|x-c|≤((u:ℝ)-l)/2:=by rw [ceq];exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hMn:0≤M:=(abs_nonneg _).trans (hb c hcIn)
      have hlow:M*(((u:ℝ)-l)/2)≤(v.lo:ℝ):=by dsimp [M];exact_mod_cast hc.2.2.2
      linarith [(abs_le.mp (lips.trans (mul_le_mul_of_nonneg_left hrad hMn))).1,cv.1]

#print axioms cell_sound
end FranklMaxCert.High
