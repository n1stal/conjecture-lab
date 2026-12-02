module
public import MomentLowerRoots
public import MomentJumpTuple

@[expose] public section
open Polynomial Real Set Finset MeasureTheory intervalIntegral Filter
namespace WangMomentSharp

theorem sign_product_abs {x y:ℝ}(h:0<x*y) : tailSign x*y=|y| := by
  rcases lt_or_gt_of_ne (show x≠0 by intro he;simp[he] at h) with hn|hn
  · have hy:y<0 :=by nlinarith [mul_nonneg (show 0≤-x by linarith) (show 0≤max y 0 by positivity), mul_pos_iff.mp h]
    rw [tailSign,ite_eq_right (not_le.mpr hn),abs_of_neg hy]
    ring
  · have hy:0<y :=pos_of_mul_pos_right h hn.le
    simp [tailSign,hn.le,abs_of_pos hy]

theorem interval_sign_integral_eq (p q:ℝ[X])(hp:p≠0)
    (hsgn:∀x∈Ioo (0:ℝ) 1,p.eval x≠0→0<p.eval x*q.eval x)
    (a b:ℝ)(ha:0≤a)(hab:a≤b)(hb:b≤1) :
    (∫t in a..b,tailSign (p.eval (t^2))*q.eval (t^2))=∫t in a..b,|q.eval (t^2)| := by
  apply intervalIntegral.integral_congr_ae
  have h1:∀ᵐ t:ℝ ∂volume, t≠1 := by
    rw [ae_iff]
    simp
  filter_upwards [square_eval_ae hp,h1] with t ht hn hmem
  have hh:t∈Ioc a b :=by simpa only [uIoc_of_le hab] using hmem
  have ht0:0<t:=ha.trans_lt hh.1
  have ht1:t<1:=lt_of_le_of_ne (hh.2.trans hb) hn
  exact sign_product_abs (hsgn (t^2) ⟨by positivity,by nlinarith [mul_pos ht0 (sub_pos.mpr ht1)]⟩ ht)

theorem lower_minimizer_simple (n:ℕ)(a b H lam:ℝ)
    (hb:0<b)(hb1:b≤1)(hH:0≤H)(hlam:lam<1)
    (hdual:∀p:ℝ[X],p.natDegree≤n→|lowerLinear a p|≤lam*lowerNorm b H p)
    (p:ℝ[X])(hp:p.Monic)(hd:p.natDegree=n)
    (hmin:∀q:ℝ[X],q.Monic→q.natDegree=n→lowerJ a b H p≤lowerJ a b H q) :
    ∃S:Finset ℝ,S.card=n∧(∀r∈S,r∈Ioo (0:ℝ) 1)∧p=realNodal S := by
  obtain ⟨S,s,hs,hS,hD,hcard,hsgn⟩:=sign_nodal_reduction p hp.ne_zero
  have hcard1:S.card≤n:=hd ▸ hcard
  by_cases he:S.card=n
  · refine ⟨S,he,hS,?_⟩
    exact eq_of_monic_of_dvd_of_natDegree_le (realNodal_monic S) hp hD (by rw [realNodal_degree,he,hd])
  · let q:=C s*realNodal S
    have hs0:s≠0:=by rcases hs with rfl|rfl <;> norm_num
    have hq0:q≠0:=mul_ne_zero (C_ne_zero.mpr hs0) (realNodal_monic S).ne_zero
    have hqd:q.natDegree=S.card:=by rw[natDegree_C_mul hs0,realNodal_degree]
    have hqdeg:q.degree<n:=by rw [degree_eq_natDegree hq0,hqd];exact_mod_cast (lt_of_le_of_ne hcard1 he)
    have horth := lower_first_variation p n hp hd a b H hmin q hqdeg
    have hsign:∀x∈Ioo (0:ℝ) 1,p.eval x≠0→0<p.eval x*q.eval x:=by
      intro x hx hpx
      simpa [q] using hsgn x hx hpx
    rw [interval_sign_integral_eq p q hp.ne_zero hsign 0 b le_rfl hb.le hb1,
      interval_sign_integral_eq p q hp.ne_zero hsign b 1 hb.le hb1 le_rfl] at horth
    have hN:0<lowerNorm b H q:=lowerNorm_pos hb hb1 hH hq0
    have hh:=hdual q (hqd ▸ hcard1)
    have hlin: -(lam*lowerNorm b H q)≤lowerLinear a q:=(abs_le.mp hh).1
    have h0:lowerNorm b H q+lowerLinear a q=0:=by exact horth
    nlinarith [mul_pos (sub_pos.mpr hlam) hN]

theorem weighted_sign_integral (p q:ℝ[X])(hp:p≠0)(b H:ℝ)(hb:0≤b)(hb1:b≤1) :
    (∫t in 0..1,(if b≤t then H else 1)*tailSign (p.eval (t^2))*q.eval (t^2)) =
      (∫t in 0..b,tailSign (p.eval (t^2))*q.eval (t^2))+
      H*(∫t in b..1,tailSign (p.eval (t^2))*q.eval (t^2)) := by
  let f:=fun t:ℝ=>tailSign (p.eval (t^2))*q.eval (t^2)
  let g:=fun t:ℝ=>(if b≤t then H else 1)*tailSign (p.eval (t^2))*q.eval (t^2)
  have h1:EqOn f g (uIoo 0 b) := by
    intro t ht
    rw [uIoo_of_le hb] at ht
    simp[f,g,not_le.mpr ht.2]
  have h2:EqOn (fun t=>H*f t) g (uIoo b 1) := by
    intro t ht
    rw [uIoo_of_le hb1] at ht
    simp[g,f,ht.1.le,mul_assoc]
  have hi1:IntervalIntegrable f volume 0 b:=(lower_abs_derivative p q hp 0 b).1
  have hi2:IntervalIntegrable f volume b 1:=(lower_abs_derivative p q hp b 1).1
  have hg1:=hi1.congr_uIoo h1
  have hg2:IntervalIntegrable g volume b 1 := (hi2.const_mul H).congr_uIoo h2
  change (∫t in 0..1,g t)=_
  rw [←integral_add_adjacent_intervals hg1 hg2,intervalIntegral.integral_congr_uIoo h1.symm,intervalIntegral.integral_congr_uIoo h2.symm,
    intervalIntegral.integral_const_mul]

theorem lower_minimizer_orthogonal (n:ℕ)(a b H lam:ℝ)
    (hb:0<b)(hb1:b≤1)(hH:0≤H)(hlam:lam<1)
    (hdual:∀p:ℝ[X],p.natDegree≤n→|lowerLinear a p|≤lam*lowerNorm b H p) :
    ∃ S:Finset ℝ,S.card=n∧(∀u∈S,0<u∧u<1)∧
      (jumpRootPoly S).Monic ∧ (jumpRootPoly S).natDegree=n ∧
      (∀q:ℝ[X],q.Monic→q.natDegree=n→lowerJ a b H (jumpRootPoly S)≤lowerJ a b H q) ∧
      (∀q:ℝ[X],q.degree<n→
        (∫t in 0..1,(if b≤t then H else 1)*tailSign ((jumpRootPoly S).eval (t^2))*q.eval (t^2))+
           lowerLinear a q=0) := by
  classical
  obtain ⟨p,hp,hd,hmin⟩:=lower_minimizer n a b H lam hb hb1 hH hlam hdual
  obtain ⟨R,hR,hR01,heq⟩:=lower_minimizer_simple n a b H lam hb hb1 hH hlam hdual p hp hd hmin
  let S:=R.image Real.sqrt
  have hinj: Set.InjOn Real.sqrt (↑R:Set ℝ) :=by
    intro x hx y hy hxy
    have hx0:0≤x:=(hR01 x hx).1.le
    have hy0:0≤y:=(hR01 y hy).1.le
    rw [←Real.sq_sqrt hx0,←Real.sq_sqrt hy0,hxy]
  have hS:S.card=n:=(Finset.card_image_of_injOn hinj).trans hR
  have hS01:∀u∈S,0<u∧u<1 :=by
    intro u hu
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
    have hh:=hR01 x hx
    exact ⟨Real.sqrt_pos.mpr hh.1,by rw[Real.sqrt_lt hh.1.le (by norm_num)];simpa using hh.2⟩
  have hP:jumpRootPoly S=p :=by
    rw [heq,jumpRootPoly,realNodal,Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro x hx
      rw [Real.sq_sqrt (hR01 x hx).1.le]
    · exact hinj
  refine ⟨S,hS,hS01,by rwa[hP],by rwa[hP],?_,?_⟩
  · rw [hP];exact hmin
  · intro q hq
    rw [hP,weighted_sign_integral p q hp.ne_zero b H hb.le hb1]
    exact lower_first_variation p n hp hd a b H hmin q hq

#print axioms lower_minimizer_orthogonal
end WangMomentSharp
