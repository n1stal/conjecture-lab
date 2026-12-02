module
public import Difference
public import Growth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
open Polynomial Set
namespace FMPOrderRoots

theorem star_eval_real (n:ℕ) (x:ℝ) :
    (starPoly n).eval x=x^(2*n)-(Nat.factorial (2*n):ℝ)*(F n).eval x := by simp [starPoly]

theorem star_at_zero (n:ℕ) (hn:0<n) : (starPoly n).eval 0=0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [star_eval_real, show 2*(k+1)≠0 by omega]

theorem star_pos_half (n:ℕ) : 0<(starPoly n).eval (1/2) := by
  rw [star_eval_real,F_eval_half,mul_zero,sub_zero]
  positivity

theorem star_pos_after_half (n:ℕ) {x:ℝ} (hx:x∈Icc (1/2:ℝ) 1) :
    0<(starPoly n).eval x := by
  rw [star_eval_real]
  have hF := F_nonpos_after_half n hx
  have hxpos : 0<x := by linarith [hx.1]
  have hmul : (Nat.factorial (2*n):ℝ)*(F n).eval x≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hF
  linarith [pow_pos hxpos (2*n)]

theorem star_deriv2_pos (n:ℕ) (hn:0<n) {x:ℝ} (hx:x∈Ioo (0:ℝ) (1/2)) :
    0<(starPoly n).derivative.derivative.eval x := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold starPoly
  rw [derivative_sub,derivative_sub,derivative_C_mul,derivative_C_mul,F_succ_derivative2,
    derivative_X_pow,derivative_C_mul_X_pow]
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_neg]
  have hF := F_positive k hx
  have hfac : 0<(Nat.factorial (2*(k+1)):ℝ) := by exact_mod_cast Nat.factorial_pos _
  have ha : 0≤(↑(2*(k+1)):ℝ)*↑(2*(k+1)-1)*x^(2*(k+1)-1-1) :=
    mul_nonneg (by positivity) (pow_nonneg hx.1.le _)
  linarith [mul_neg_of_pos_of_neg hfac (neg_neg_of_pos hF)]

theorem star_strictConvex (n:ℕ) (hn:0<n) :
    StrictConvexOn ℝ (Icc (0:ℝ) (1/2)) (fun x=>(starPoly n).eval x) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) (starPoly n).differentiable.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [eval_deriv2]
  exact star_deriv2_pos n hn hx

theorem star_root_unique (n:ℕ) (hn:0<n) {r s:ℝ}
    (hr:r∈Ioo (0:ℝ) 1) (hs:s∈Ioo (0:ℝ) 1)
    (hpr:(starPoly n).eval r=0) (hps:(starPoly n).eval s=0) : r=s := by
  wlog hlt:r<s generalizing r s
  · by_cases h:s<r
    · exact (this hs hr hps hpr h).symm
    · linarith
  have hsh:s<1/2 := by
    by_contra! h
    have hp:=star_pos_after_half n (show s∈Icc (1/2:ℝ) 1 from ⟨h,hs.2.le⟩)
    linarith
  obtain ⟨_,hc⟩:=star_strictConvex n hn
  have hb : 0<r/s:=div_pos hr.1 hs.1
  have ha : 0<1-r/s:=sub_pos.mpr ((div_lt_one hs.1).mpr hlt)
  have h:=hc (show (0:ℝ)∈Icc 0 (1/2) by norm_num)
    (show s∈Icc (0:ℝ) (1/2) from ⟨hs.1.le,hsh.le⟩) (show (0:ℝ)≠s by linarith [hs.1])
    (a:=(1-r/s:ℝ)) (b:=(r/s:ℝ)) ha hb (by ring)
  simp only [smul_eq_mul,star_at_zero n hn,hps,mul_zero,zero_add,add_zero] at h
  have hnz : s≠0 := hs.1.ne'
  rw [div_mul_cancel₀ _ hnz,hpr] at h
  linarith

theorem star_simple_of_neg (n:ℕ) (hn:0<n) {t r:ℝ}
    (ht:0<t) (htr:t<r) (hr:r<1/2)
    (hneg:(starPoly n).eval t<0) (hroot:(starPoly n).eval r=0) :
    0<(starPoly n).derivative.eval r := by
  let p:=starPoly n
  have hmono : StrictMonoOn (fun x=>p.derivative.eval x) (Ioo (0:ℝ) (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) p.derivative.differentiable.continuous.continuousOn
    intro x hx
    rw [p.derivative.deriv]
    exact star_deriv2_pos n hn (interior_subset hx)
  obtain ⟨c,hc,hd⟩:=exists_deriv_eq_slope (fun x=>p.eval x) htr
    p.differentiable.continuous.continuousOn p.differentiable.differentiableOn
  rw [p.deriv,hroot] at hd
  have hpos : 0<p.derivative.eval c := by rw [hd]; exact div_pos (by linarith) (sub_pos.mpr htr)
  exact hpos.trans (hmono (show c∈Ioo (0:ℝ) (1/2) from ⟨ht.trans hc.1,hc.2.trans hr⟩)
    (show r∈Ioo (0:ℝ) (1/2) from ⟨ht.trans htr,hr⟩) hc.2)

theorem factorial_large (n:ℕ) (hn:95≤n) :
    (96:ℝ)^n≤(Nat.factorial (2*n):ℝ) := by
  have h1:=@Nat.factorial_mul_pow_le_factorial n n
  have h2 : (n+1)^n≤Nat.factorial n*(n+1)^n := by
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have h3:(96:ℕ)^n≤(n+1)^n := Nat.pow_le_pow_left (by omega) _
  exact_mod_cast h3.trans (h2.trans (by simpa [two_mul] using h1))

theorem exists_negative_star (t:ℝ) (ht:t∈Ioo (0:ℝ) (1/2)) :
    ∃ n:ℕ, 0<n ∧ Even n ∧ (starPoly n).eval t<0 := by
  have hq:0<Q.eval t := by rw [Q_eval]; exact mul_pos ht.1 (sub_pos.mpr ht.2)
  obtain ⟨k,hk⟩:=exists_nat_gt (1/Q.eval t)
  let n:=2*(k+100)
  have hn:95≤n:=by dsimp [n];omega
  have hnk:k≤n:=by dsimp [n];omega
  have hnp:0<n:=by omega
  have he:Even n:=by refine ⟨k+100,?_⟩; dsimp [n];omega
  have hpow:(k:ℝ)<(2:ℝ)^n := by
    exact_mod_cast (lt_of_le_of_lt hnk n.lt_two_pow_self)
  have hineq : 1 < (2:ℝ)^n*Q.eval t := by
    rw [div_lt_iff₀ hq] at hk
    exact hk.trans (mul_lt_mul_of_pos_right hpow hq)
  have hF:=F_lower n t ⟨ht.1.le,ht.2.le⟩
  have hfac:0≤(Nat.factorial (2*n):ℝ):=by positivity
  have hmul:=mul_le_mul_of_nonneg_left hF hfac
  have hlarge:=mul_le_mul_of_nonneg_right (factorial_large n hn)
    (show 0≤(2/(48:ℝ)^n)*Q.eval t from mul_nonneg (by positivity) hq.le)
  have heq:(96:ℝ)^n*((2/(48:ℝ)^n)*Q.eval t)=2*((2:ℝ)^n*Q.eval t) := by
    rw [show (96:ℝ)=2*48 by norm_num,mul_pow]
    have hz:(48:ℝ)^n≠0:=by positivity
    field_simp
  rw [heq] at hlarge
  have hp:t^(2*n)≤1 := pow_le_one₀ ht.1.le (by linarith [ht.2])
  refine ⟨n,hnp,he,?_⟩
  rw [star_eval_real]
  linarith

theorem exists_star_root_after (t:ℝ) (ht:t∈Ioo (0:ℝ) (1/2)) :
    ∃ (n:ℕ) (r:ℝ), 0<n ∧ Even n ∧ t<r ∧ r<1/2 ∧
      (starPoly n).eval r=0 ∧ 0<(starPoly n).derivative.eval r ∧
      ∀ x∈Ioo (0:ℝ) 1, (starPoly n).eval x=0↔x=r := by
  obtain ⟨n,hn,he,hneg⟩:=exists_negative_star t ht
  have hpos:=star_pos_half n
  have hi := intermediate_value_Icc ht.2.le (starPoly n).differentiable.continuous.continuousOn
    (show (0:ℝ)∈Icc ((starPoly n).eval t) ((starPoly n).eval (1/2)) from ⟨hneg.le,hpos.le⟩)
  obtain ⟨r,hr,hroot⟩:=hi
  have htr:t<r := by by_contra! h; have e:t=r:=le_antisymm hr.1 h; rw [←e] at hroot; linarith
  have hrhalf:r<1/2 := by by_contra! h; have e:r=1/2:=le_antisymm hr.2 h; rw [e] at hroot; linarith
  refine ⟨n,r,hn,he,htr,hrhalf,hroot,star_simple_of_neg n hn ht.1 htr hrhalf hneg hroot,?_⟩
  intro x hx
  constructor
  · intro hy
    exact star_root_unique n hn hx ⟨ht.1.trans htr,by linarith⟩ hy hroot
  · rintro rfl
    exact hroot

end FMPOrderRoots
