module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset
open scoped BigOperators
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option maxHeartbeats 350000
variable {K:Type*}[Fintype K][DecidableEq K]

def spectralCondition (l:K→ℝ):Prop:=
  (∑ i,l i)=1 ∧
  ∀ f:K→ℝ,(∑ i,(f i-1)^2)≤1→
    0≤∑ i,l i*f i ∧ (∑ i,(l i*f i)^2)≤(∑ i,l i*f i)^2

theorem split_sum (p:K)(g:K→ℝ):
    (∑ i,g i)=g p+∑ i∈(univ.erase p),g i:=by
  rw [←Finset.sum_erase_add univ g (mem_univ p)]
  rw [add_comm]

theorem norm_sq_le_one (l:K→ℝ)(h:spectralCondition l):
    (∑i,l i^2)≤1:=by
  simpa only [Pi.one_apply,sub_self,zero_pow (by decide:2≠0),sum_const_zero,mul_one,h.1,one_pow]
    using (h.2 (fun _=>1) (by simp)).2

theorem first_comparison (l:K→ℝ)(h:spectralCondition l)(p:K)(hp:∀i,l i≤l p)
    (s:ℝ)(hs:0<s)(hs2:s^2=∑i,l i^2):
    2*s-1≤l p:=by
  let a:=l p
  have sq:a^2≤s^2:=hs2.symm ▸ single_le_sum (fun i _=>sq_nonneg (l i)) (mem_univ p)
  have as:a≤s:=by nlinarith only [sq,hs,sq_nonneg (a-s)]
  let f (i:K):ℝ:=1-l i/s
  have dev:(∑i,(f i-1)^2)=1:=by
    have eq:∀i,(f i-1)^2=l i^2/s^2:=by intro i;unfold f;field_simp [hs.ne'];ring
    simp_rw [eq,div_eq_mul_inv,←Finset.sum_mul,←hs2]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hs.ne')
  have score:(∑i,l i*f i)=1-s:=by
    have eq:∀i,l i*f i=l i-l i^2/s:=by intro i;unfold f;ring
    simp_rw [eq,sum_sub_distrib,div_eq_mul_inv,←Finset.sum_mul,←hs2,h.1]
    field_simp [hs.ne']
  obtain ⟨pos,bound⟩:=h.2 f dev.le
  rw [score] at pos bound
  have amin:0≤1-a/s:=by rw [sub_nonneg];exact (div_le_one hs).mpr as
  have low:( (s-a)^2)≤∑i,(l i*f i)^2:=by
    calc (s-a)^2=(∑i,l i^2)*(1-a/s)^2:=by rw [←hs2];field_simp [hs.ne'] <;> ring
      _=∑i,l i^2*(1-a/s)^2:=by rw [Finset.sum_mul]
      _≤_:=by
        apply sum_le_sum;intro i _
        have ge:1-a/s≤f i:=sub_le_sub_left (div_le_div_of_nonneg_right (hp i) hs.le) 1
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ amin ge 2) (sq_nonneg _)
  have ee:0≤s-a:=sub_nonneg.mpr as
  have ge:s-a≤1-s:=(sq_le_sq₀ ee pos).mp (low.trans bound)
  linarith

theorem second_comparison (l:K→ℝ)(h:spectralCondition l)(p:K):
    0≤1-l p ∧ (∑i∈univ.erase p,l i^2)≤(1-l p)^2:=by
  let f (i:K):ℝ:=if i=p then 0 else 1
  have dev:(∑i,(f i-1)^2)=1:=by
    rw [split_sum p (fun i=>(f i-1)^2)]
    have he:(∑i∈univ.erase p,(f i-1)^2)=0:=by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [f, ite_eq_right (mem_erase.mp hi).1, sub_self, zero_pow (by decide:2≠0)]
    rw [he,add_zero]
    norm_num [f]
  obtain ⟨pos,bound⟩:=h.2 f dev.le
  have es:(∑i,l i*f i)=1-l p:=by
    rw [split_sum p (fun i=>l i*f i)]
    have hsum:(∑i∈univ.erase p,l i*f i)=∑i∈univ.erase p,l i:=by
      apply sum_congr rfl;intro i hi;simp [f,(mem_erase.mp hi).1]
    rw [hsum]
    have e:=split_sum p l
    rw [h.1] at e
    simp only [f, ite_eq_left rfl, mul_zero, zero_add]
    linarith only [e]
  have en:(∑i,(l i*f i)^2)=∑i∈univ.erase p,l i^2:=by
    rw [split_sum p (fun i=>(l i*f i)^2)]
    simp only [f,ite_true,mul_zero,zero_pow (by decide:2≠0),zero_add]
    apply sum_congr rfl;intro i hi;simp [(mem_erase.mp hi).1]
  rw [es] at pos bound
  rw [en] at bound
  exact ⟨pos,bound⟩

/-- The third scalar comparison is the exact radius-one perturbation of the
two orthogonal spectral directions (top and residual). -/
theorem third_comparison (l:K→ℝ)(h:spectralCondition l)(p:K)(hp:∀i,l i≤l p)
    (r x t:ℝ)(hr:0<r)(hr2:r^2=∑i∈univ.erase p,l i^2)
    (ht:0≤t)(hn:x^2+t^2=1)(hat:l p*t≤r):
    (l p)^2*(1-x)^2+(r-l p*t)^2≤(1-l p*x-r*t)^2:=by
  let a:=l p
  let f (i:K):ℝ:=if i=p then 1-x else 1-t*l i/r
  have dev:(∑i,(f i-1)^2)=1:=by
    rw [split_sum p (fun i=>(f i-1)^2)]
    have e:(∑i∈univ.erase p,(f i-1)^2)=t^2/r^2*(∑i∈univ.erase p,l i^2):=by
      rw [Finset.mul_sum]
      apply sum_congr rfl;intro i hi;simp [f,(mem_erase.mp hi).1]
      field_simp [hr.ne'] <;> ring
    rw [e,←hr2]
    simp only [f,ite_true]
    have er : t^2/r^2*r^2=t^2:=div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')
    rw [er]
    nlinarith only [hn]
  obtain ⟨pos,bound⟩:=h.2 f dev.le
  have score:(∑i,l i*f i)=1-a*x-r*t:=by
    rw [split_sum p (fun i=>l i*f i)]
    have e:(∑i∈univ.erase p,l i*f i)=∑i∈univ.erase p,(l i-(t/r)*l i^2):=by
      apply sum_congr rfl;intro i hi;simp [f,(mem_erase.mp hi).1];ring
    rw [e,sum_sub_distrib,←Finset.mul_sum,←hr2]
    have e:=split_sum p l
    rw [h.1] at e
    simp only [f,ite_true]
    have er : t/r*r^2=t*r:=by field_simp [hr.ne'] <;> ring
    rw [er]
    unfold a
    linarith only [e]
  rw [score] at bound
  have low:(r-a*t)^2≤∑i∈univ.erase p,(l i*f i)^2:=by
    have h0:0≤1-t*a/r:=by rw [sub_nonneg];apply (div_le_one hr).mpr;simpa [a,mul_comm] using hat
    calc
      (r-a*t)^2=(1-t*a/r)^2*(∑i∈univ.erase p,l i^2):=by
        rw [←hr2]
        field_simp [hr.ne'] <;> ring
      _=∑i∈univ.erase p,(1-t*a/r)^2*l i^2:=by rw [Finset.mul_sum]
      _≤_:=by
        apply sum_le_sum;intro i hi
        have ge:1-t*a/r≤f i:=by
          simp only [f,ite_eq_right (mem_erase.mp hi).1]
          exact sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp i) ht) hr.le) 1
        rw [mul_pow,mul_comm ((l i)^2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 ge 2) (sq_nonneg _)
  rw [split_sum p (fun i=>(l i*f i)^2)] at bound
  have e:(l p*f p)^2=(l p)^2*(1-x)^2:=by simp only [f,ite_true,mul_pow]
  rw [e] at bound
  exact (add_le_add (le_refl _) low).trans bound

/-- Scalar spectral concentration from all radius-one separable perturbations. -/
theorem top_exceeds_half (l:K→ℝ)(h:spectralCondition l)(p:K)(hp:∀i,l i≤l p)
    (hL:1/2<∑i,l i^2):1/2<l p:=by
  let s:=Real.sqrt (∑i,l i^2)
  have h0:0≤∑i,l i^2:=sum_nonneg fun _ _=>sq_nonneg _
  have sp:0<s:=Real.sqrt_pos_of_pos (lt_trans (by norm_num) hL)
  have sq:s^2=∑i,l i^2:=Real.sq_sqrt h0
  have s07:7/10<s:=by
    by_contra! ne
    have e:=pow_le_pow_left₀ sp.le ne 2
    norm_num at e
    linarith
  have first:=first_comparison l h p hp s sp sq
  let a:=l p
  have a04:2/5<a:=by dsimp [a];linarith
  by_contra! ah
  obtain ⟨ha,sec⟩:=second_comparison l h p
  let r:=Real.sqrt (∑i∈univ.erase p,l i^2)
  have rs:r^2=∑i∈univ.erase p,l i^2:=Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
  have norm:s^2=a^2+r^2:=by rw [sq,rs,split_sum p (fun i=>l i^2)]
  have rle:r^2≤(1-a)^2:=rs.symm ▸ sec
  have ahalf:a<1/2:=by
    by_contra! q
    have eq:a=1/2:=le_antisymm ah q
    rw [eq] at norm rle
    linarith
  let d:ℝ:=1-2*a
  have dp:0<d:=by unfold d;linarith
  have dl:d<1/5:=by unfold d;linarith
  let r0:=Real.sqrt (1/2-a^2)
  have a2:a^2≤1/4:=by nlinarith only [a04,ah,sq_nonneg (a-1/2)]
  have r0s:r0^2=1/2-a^2:=Real.sq_sqrt (by linarith)
  have r0h:1/2≤r0:=by nlinarith only [Real.sqrt_nonneg (1/2-a^2),r0s,a2,sq_nonneg (r0-1/2)]
  have rg:r0<r:=by
    have e:r0^2<r^2:=by linarith
    by_contra! ne
    exact (not_lt_of_ge (pow_le_pow_left₀ (Real.sqrt_nonneg _) ne 2)) e
  have rp:0<r:=lt_trans (by linarith) rg
  let x:=Real.sqrt (1-d^2)
  have d2:d^2<1/25:=by nlinarith only [dp,dl,sq_nonneg (d-1/5)]
  have xs:x^2+d^2=1:=by unfold x;rw [Real.sq_sqrt (by linarith)];ring
  have xg:4/5≤x:=by nlinarith only [xs,d2,Real.sqrt_nonneg (1-d^2),sq_nonneg (x-4/5)]
  have xle:x≤1:=by nlinarith only [xs,sq_nonneg d,Real.sqrt_nonneg (1-d^2),sq_nonneg (x-1)]
  have ad:a*d≤r:=by
    have e:a*d≤(1/2)*(1/5):=mul_le_mul ah dl.le dp.le (by linarith)
    linarith
  have th:=third_comparison l h p hp r x d rp rs dp.le xs ad
  change a^2*(1-x)^2+(r-a*d)^2≤(1-a*x-r*d)^2 at th
  let c:ℝ:=(1-a)-a*x
  have cg:d≤c:=by unfold c d;nlinarith only [mul_nonneg (show 0≤a by linarith) (sub_nonneg.mpr xle)]
  let F (u:ℝ):ℝ:=1-a^2-u^2-2*a*(1-a)*x-2*u*c*d+(u^2-a^2)*d^2
  have eq:F r=(1-a*x-r*d)^2-a^2*(1-x)^2-(r-a*d)^2:=by unfold F c;ring
  have fpos:0≤F r:=by rw [eq];linarith
  have diff:F r-F r0=-(1-d^2)*(r^2-r0^2)-2*c*d*(r-r0):=by unfold F;ring
  have fmono:F r≤F r0:=by
    have e1:0≤r^2-r0^2:=sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) rg.le 2)
    have e2:0≤1-d^2:=by linarith
    have e3:0≤2*c*d*(r-r0):=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (dp.le.trans cg)) dp.le) (sub_nonneg.mpr rg.le)
    have e4:0≤(1-d^2)*(r^2-r0^2):=mul_nonneg e2 e1
    linarith
  have xdef:(1-x)*(1+x)=d^2:=by nlinarith only [xs]
  have xineq:1-x≤5*d^2/9:=by
    have e:=mul_le_mul_of_nonneg_left (show 9/5≤1+x by linarith) (sub_nonneg.mpr xle)
    rw [xdef] at e
    linarith
  have coeff:2*a*(1-a)≤1/2:=by nlinarith only [sq_nonneg (a-1/2)]
  have term1:(2*a*(1-a))*(1-x)≤(5/18)*d^2:=by
    calc _≤(1/2)*(1-x):=mul_le_mul_of_nonneg_right coeff (sub_nonneg.mpr xle)
         _≤_:=by linarith
  have term2:d^2≤2*r0*c*d:=by
    have c0:0≤c:=dp.le.trans cg
    have e:1*c≤2*r0*c:=mul_le_mul_of_nonneg_right (by linarith) c0
    have e':d≤2*r0*c:=cg.trans (by simpa using e)
    nlinarith only [mul_le_mul_of_nonneg_right e' dp.le]
  have r0diff:r0^2-a^2=d-d^2/2:=by rw [r0s];unfold d;ring
  have term3:(r0^2-a^2)*d^2≤(1/5)*d^2:=by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [r0diff];nlinarith only [dl,sq_nonneg d]
  have expression:F r0=d^2/2+2*a*(1-a)*(1-x)-2*r0*c*d+(r0^2-a^2)*d^2:=by
    unfold F
    have e:1-a^2-r0^2=1/2:=by linarith
    rw [e]
    unfold d
    ring
  rw [expression] at fmono
  have neg:0<d^2:=sq_pos_of_pos dp
  linarith only [fpos,fmono,term1,term2,term3,neg]

/-- The all-dimensional scalar lemma at exactly squared radius two. -/
theorem spectral_radius_two (l y:K→ℝ)(h:spectralCondition l)(hy:∀i,0≤y i)
    (hn:(∑i,(y i-1)^2)≤2):
    0≤∑i,l i*y i:=by
  classical
  by_cases empty:IsEmpty K
  · letI:=empty; simp
  letI : Nonempty K := not_isEmpty_iff.mp empty
  by_contra! neg
  let z (i:K):ℝ:=1-y i
  have eq:(∑i,l i*z i)=1-∑i,l i*y i:=by
    unfold z;simp_rw [mul_sub,mul_one,sum_sub_distrib,h.1]
  have gt:1<∑i,l i*z i:=by linarith
  have zz:(∑i,z i^2)≤2:=by
    have eqz:∀i,z i^2=(y i-1)^2:=by intro i;unfold z;ring
    simpa only [eqz] using hn
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq univ l z
  have c1:(∑i,l i*z i)^2≤(∑i,l i^2)*2:=
    cs.trans (mul_le_mul_of_nonneg_left zz (sum_nonneg fun _ _=>sq_nonneg _))
  have L:1/2<∑i,l i^2:=by nlinarith only [c1,gt,sq_nonneg ((∑i,l i*z i)-1)]
  obtain ⟨p,_,hp⟩:=exists_max_image (univ:Finset K) l univ_nonempty
  let a:=l p
  have ah:1/2<a:=top_exceeds_half l h p (fun i=>hp i (mem_univ i)) L
  obtain ⟨ha,hr⟩:=second_comparison l h p
  let t:=z p
  have tl:t≤1:=by unfold t z;linarith [hy p]
  have zr:(∑i∈univ.erase p,z i^2)≤(2-t)^2:=by
    have e:=split_sum p (fun i=>z i^2)
    change (∑i,z i^2)=t^2+∑i∈univ.erase p,z i^2 at e
    rw [e] at zz
    nlinarith only [zz,sq_nonneg (t-1)]
  have c:=Finset.sum_mul_sq_le_sq_mul_sq (univ.erase p) l z
  have bd:(∑i∈univ.erase p,l i*z i)^2≤((1-a)*(2-t))^2:=by
    rw [mul_pow]
    exact c.trans (mul_le_mul hr zr (sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))
  have rbd:∑i∈univ.erase p,l i*z i≤(1-a)*(2-t):=by
    have non:0≤(1-a)*(2-t):=mul_nonneg ha (by linarith)
    by_cases hh:0≤∑i∈univ.erase p,l i*z i
    · exact (sq_le_sq₀ hh non).mp bd
    · exact (le_of_not_ge hh).trans non
  rw [split_sum p (fun i=>l i*z i)] at gt
  change 1<a*t+∑i∈univ.erase p,l i*z i at gt
  have e:a*t+(1-a)*(2-t)≤1:=by
    nlinarith only [mul_nonneg (show 0≤2*a-1 by linarith) (sub_nonneg.mpr tl)]
  linarith
#print axioms spectral_radius_two
end
end SchmidtTwo
