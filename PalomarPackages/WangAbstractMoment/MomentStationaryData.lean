module
public import MomentStationarity

@[expose] public section
namespace WangMomentSharp
open Set Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {k:ℕ} {τ:I} {x:I→ℝ}

def minimumCount (x:I→ℝ):ℕ:=(univ.filter (fun i=>x i=-1)).card

def Rval (c:ℝ)(h:ℝ[X])(r:ℝ):ℝ:=2*c*(r-h.eval (r^2))

structure MomentStationaryData (k:ℕ)(τ:I)(x:I→ℝ)(h:ℝ[X]):Prop where
  top:1<x τ
  uniqueTop:∀i≠τ,x i<x τ
  degree:h.natDegree≤k
  zero:h.eval 0=0
  topR:Rval (momentObjective τ x) h (x τ)=2*x τ-1
  innerR:∀i≠τ,-1<x i→Rval (momentObjective τ x) h (x i)=0
  minR:Rval (momentObjective τ x) h (-1)=x τ/(minimumCount x:ℝ)
  distinctSquares:∀i j,x i≠0→x j≠0→x i^2=x j^2→x i=x j

lemma minimumCount_pos {k:ℕ}{τ:I}{x:I→ℝ}(hx:MomentFeasible k τ x):0<minimumCount x:=by
  obtain ⟨i,hi⟩:=hx.2.1
  exact Finset.card_pos.mpr ⟨i,by simp [hi]⟩

lemma Rval_opposite (c:ℝ)(h:ℝ[X])(z:ℝ):
    Rval c h z-Rval c h (-z)=4*c*z:=by
  unfold Rval
  rw [show (-z)^2=z^2 by ring]
  ring

lemma sum_Rval_moment (hx:MomentFeasible k τ x)
    (lam:Fin k→ℝ)(c:ℝ)(hc:c≠0):
    ∑i,x i*Rval c (multiplierPoly lam c) (x i)=2*c*momentSquareSum x:=by
  unfold Rval
  simp_rw [multiplierPoly_R lam c _ hc,mul_add]
  rw [Finset.sum_add_distrib]
  have h1:(∑i,x i*(2*c*x i))=2*c*momentSquareSum x:=by
    unfold momentSquareSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2:(∑i,x i*∑j:Fin k,lam j*((2*j.val+3:ℕ):ℝ)*x i^(2*j.val+2))=0:=by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have h:∑i,x i*(lam j*((2*j.val+3:ℕ):ℝ)*x i^(2*j.val+2))=
        lam j*((2*j.val+3:ℕ):ℝ)*∑i,x i^(2*j.val+3):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show 2*j.val+3=(2*j.val+2)+1 by omega,pow_succ]
      ring
    rw [h,hx.2.2.2 j,mul_zero]
  rw [h1,h2,add_zero]

theorem multiplier_stationaryData (hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x)
    (lam:Fin k→ℝ)(hlam:∀v:I→ℝ,freeTangent x v→
      firstForm τ (momentObjective τ x) x v=∑j,lam j*fullJac k x v j):
    MomentStationaryData k τ x (multiplierPoly lam (momentObjective τ x)):=by
  classical
  let c:=momentObjective τ x
  let h:=multiplierPoly lam c
  have ha:=objective_positive_top hx.1 hc
  have ht:=optimizer_top_unique hx hc
  have hR(i:I)(hi:-1<x i):
      Rval c h (x i)=if i=τ then 2*x τ-1 else 0:=by
    unfold Rval h
    rw [multiplierPoly_R lam c _ (ne_of_gt hc)]
    have H:=multipliers_coordinate hx hc lam hlam i hi
    change (if i=τ then 2*x τ-1 else 0)-2*c*x i=_
      at H
    linarith
  have htop:Rval c h (x τ)=2*x τ-1:=by simpa using hR τ (by linarith)
  have hinner(i:I)(hi:i≠τ)(hh:-1<x i):Rval c h (x i)=0:=by simpa [hi] using hR i hh
  have hsum:=sum_Rval_moment hx.1 lam c (ne_of_gt hc)
  change ∑i,x i*Rval c h (x i)=2*c*momentSquareSum x at hsum
  have hpt(i:I):x i*Rval c h (x i)=
      (if i=τ then x τ*(2*x τ-1) else 0)+(if x i=-1 then -Rval c h (-1) else 0):=by
    by_cases hi:i=τ
    · subst i
      have hne:x τ≠ -1:=by linarith
      simp [htop,hne]
    · by_cases hm:x i=-1
      · simp [hm,hi]
      · simp [hi,hm,hinner i hi (lt_of_le_of_ne (hx.1.1 i) (Ne.symm hm))]
  simp_rw [hpt] at hsum
  rw [Finset.sum_add_distrib] at hsum
  have h1:∑i,(if i=τ then x τ*(2*x τ-1) else 0)=x τ*(2*x τ-1):=by simp
  have h2:∑i,(if x i=-1 then -Rval c h (-1) else 0)=
      -(minimumCount x:ℝ)*Rval c h (-1):=by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    unfold minimumCount
    ring
  rw [h1,h2] at hsum
  have hQ:c*momentSquareSum x=x τ*(x τ-1):=by
    change (x τ*(x τ-1)/momentSquareSum x)*momentSquareSum x=_
    field_simp [ne_of_gt (feasible_square_pos hx.1)]
  have hcount:(0:ℝ)<minimumCount x:=by exact_mod_cast minimumCount_pos hx.1
  have hmin:Rval c h (-1)=x τ/(minimumCount x:ℝ):=by
    apply (eq_div_iff (ne_of_gt hcount)).mpr
    linarith
  refine ⟨ha,ht,multiplierPoly_degree lam c,multiplierPoly_zero lam c,htop,hinner,hmin,?_⟩
  intro i j hi hj hs
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs with he|he
  · exact he
  · by_contra hne
    have hiT:i≠τ:=by
      intro hh
      subst i
      linarith [hx.1.1 j]
    have hjT:j≠τ:=by
      intro hh
      subst j
      linarith [hx.1.1 i]
    have hRpos:Rval c h 1>0:=by
      have hop:=Rval_opposite c h 1
      norm_num at hop
      rw [hmin] at hop
      have hh:0<x τ/(minimumCount x:ℝ):=div_pos (by linarith) hcount
      linarith
    have hmi:x i≠ -1:=by
      intro hh
      rw [hh] at he
      have hj1:x j=1:=by linarith
      have H:=hinner j hjT (by linarith)
      rw [hj1] at H
      linarith
    have hmj:x j≠ -1:=by
      intro hh
      rw [hh] at he
      have hi1:x i=1:=by linarith
      have H:=hinner i hiT (by linarith)
      rw [hi1] at H
      linarith
    have Hr1:=hinner i hiT (lt_of_le_of_ne (hx.1.1 i) (Ne.symm hmi))
    have Hr2:=hinner j hjT (lt_of_le_of_ne (hx.1.1 j) (Ne.symm hmj))
    have HH:=Rval_opposite c h (x j)
    rw [←he,Hr1,Hr2,sub_self] at HH
    have hneq:4*c*x j≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hc)) hj
    exact hneq HH.symm

#print axioms multiplier_stationaryData
end
end WangMomentSharp
