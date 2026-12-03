module
public import ClarisseII2GeneralOptimize

@[expose] public section
open Finset Matrix Complex
open scoped BigOperators
namespace ClarisseII2All
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
variable {J:Type*}[Fintype J][DecidableEq J]

def perturb(a:J→ℝ)(i:J)(t:ℝ):J→ℝ:=fun j=>a j+(if j=i then t else 0)

theorem sum_perturb(a:J→ℝ)(i:J)(t:ℝ):
    (∑j,perturb a i t j)=(∑j,a j)+t:=by
  simp [perturb,Finset.sum_add_distrib]
theorem sum_perturb_sq(a:J→ℝ)(i:J)(t:ℝ):
    (∑j,(perturb a i t j)^2)=(∑j,(a j)^2)+2*t*a i+t^2:=by
  have e(j:J):(perturb a i t j)^2=(a j)^2+(if j=i then 2*t*a i+t^2 else 0):=by
    by_cases h:j=i
    · subst j;simp [perturb];ring
    · simp [perturb,h]
  simp_rw [e,Finset.sum_add_distrib]
  simp
  ring
theorem sum_perturb_weight(a b:J→ℝ)(i:J)(t:ℝ):
    (∑j,perturb a i t j*b j)=(∑j,a j*b j)+t*b i:=by
  have e(j:J):perturb a i t j*b j=a j*b j+(if j=i then t*b i else 0):=by
    by_cases h:j=i
    · subst j;simp [perturb,add_mul]
    · simp [perturb,h]
  simp_rw [e,Finset.sum_add_distrib]
  simp

theorem sum_perturb_sq_weight(a b:J→ℝ)(i:J)(t:ℝ):
    (∑j,(perturb a i t j)^2*(b j)^2)=
       (∑j,(a j)^2*(b j)^2)+2*t*a i*(b i)^2+t^2*(b i)^2:=by
  have e(j:J):(perturb a i t j)^2*(b j)^2=(a j)^2*(b j)^2+
      (if j=i then 2*t*a i*(b i)^2+t^2*(b i)^2 else 0):=by
    by_cases h:j=i
    · subst j;simp [perturb];ring
    · simp [perturb,h]
  simp_rw [e,Finset.sum_add_distrib]
  simp
  ring

/-- Elementary interior minimum test, no differentiation or smooth
choice of maximizing filters. -/
theorem quadratic_linear_zero(A B e:ℝ)(ha:0<A)(he:0<e)
    (h:∀t:ℝ,-e≤t→0≤2*t*B+t^2*A):B=0:=by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hb|hb
  · let t:= -B/A
    have tp:0<t:=div_pos (neg_pos.mpr hb) ha
    have te:t*A= -B:=by dsimp [t];field_simp [ha.ne']
    have ht:=h t (by linarith)
    have eq:t^2*A= -t*B:=by
      rw [pow_two,mul_assoc,te]
      ring
    nlinarith only [ht,eq,mul_neg_of_pos_of_neg tp hb]
  · let s:=min (B/A) e
    have sp:0<s:=lt_min (div_pos hb ha) he
    have st:s≤e:=min_le_right _ _
    have sa:A*s≤B:=by
      rw [mul_comm]
      exact (le_div_iff₀ ha).1 (min_le_left _ _)
    have ht:=h (-s) (by linarith)
    have hh:=mul_nonneg sp.le (sub_nonneg.mpr sa)
    nlinarith only [ht,hh,mul_pos sp hb]

theorem stationarity(k:ℕ)(hk:2≤k)(b a:J→ℝ)(lam:ℝ)
    (hl:0<lam)(ha:∀i,0<a i)
    (hopt:numerator k b a=lam*denominator k a)
    (hglobal:∀z:J→ℝ,(∀i,0≤z i)→numerator k b z≤lam*denominator k z)
    (i:J):
    b i*(∑j,a j*b j)-(k:ℝ)*a i*(b i)^2=
      lam*((k:ℝ)*(∑j,a j)-a i):=by
  have hkR:2≤(k:ℝ):=by exact_mod_cast hk
  let A:ℝ:=((k:ℝ)-1)*(lam+(b i)^2)
  let B:ℝ:=lam*((k:ℝ)*(∑j,a j)-a i)-
     (b i*(∑j,a j*b j)-(k:ℝ)*a i*(b i)^2)
  have Ap:0<A:=mul_pos (by linarith) (add_pos_of_pos_of_nonneg hl (sq_nonneg _))
  have eq(t:ℝ):lam*denominator k (perturb a i t)-numerator k b (perturb a i t)=
      2*t*B+t^2*A:=by
    unfold denominator numerator at hopt ⊢
    rw [sum_perturb,sum_perturb_sq,sum_perturb_weight,sum_perturb_sq_weight]
    dsimp [A,B]
    linear_combination -hopt
  have hn(t:ℝ)(ht:-a i≤t):∀j,0≤perturb a i t j:=by
    intro j
    by_cases e:j=i
    · subst j;simp [perturb];linarith
    · simp [perturb,e,(ha j).le]
  have poly(t:ℝ)(ht:-a i≤t):0≤2*t*B+t^2*A:=by
    rw [←eq t]
    exact sub_nonneg.mpr (hglobal _ (hn t ht))
  have bz:=quadratic_linear_zero A B (a i) Ap (ha i) poly
  dsimp [B] at bz
  linarith

theorem optimum_bound(k:ℕ)(hk:2≤k)(hd:Fintype.card J=k+1)
    (a b:J→ℝ)(lam M:ℝ)(ha:∀i,0≤a i)(han:a≠0)(hl:0<lam)
    (hb:∀i,(b i)^2≤M)(hopt:numerator k b a=lam*denominator k a):
    lam≤M/((k:ℝ)-1):=by
  have hkR:2≤(k:ℝ):=by exact_mod_cast hk
  have hp:0<∑i,(a i)^2:=square_sum_pos a han
  have hden:=denominator_lower k a ha
  have h1:lam*(((k:ℝ)-1)*∑i,(a i)^2)≤lam*denominator k a:=
    mul_le_mul_of_nonneg_left hden hl.le
  have h2:∑i,(a i)^2*(b i)^2≤M*∑i,(a i)^2:=by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)
  have h3:=h1.trans (hopt ▸ (numerator_upper k hd b a))
  have h4:=h3.trans h2
  rw [←mul_assoc] at h4
  have h5:lam*((k:ℝ)-1)≤M:=le_of_mul_le_mul_right h4 hp
  exact (le_div_iff₀ (by linarith :0<(k:ℝ)-1)).2 h5

theorem equal_amplitude_optimizer(k:ℕ)(a b:J→ℝ)(lam:ℝ)
    (hstat:∀i,b i*(∑j,a j*b j)-(k:ℝ)*a i*(b i)^2=
      lam*((k:ℝ)*(∑j,a j)-a i))
    (i j:J)(he:b i=b j)(hpos:lam<(k:ℝ)*(b i)^2):
    a i=a j:=by
  have e1:=hstat i
  have e2:=hstat j
  rw [←he] at e2
  have hz:((k:ℝ)*(b i)^2-lam)*(a i-a j)=0:=by linear_combination -e1+e2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hpos).ne')

#print axioms stationarity
#print axioms optimum_bound
#print axioms equal_amplitude_optimizer
end
end ClarisseII2All
