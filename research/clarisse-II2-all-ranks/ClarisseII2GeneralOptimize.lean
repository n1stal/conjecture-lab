module
public import ClarisseII2GeneralPhysical

@[expose] public section
open Finset Matrix Complex Set Filter
open scoped BigOperators Topology
namespace ClarisseII2All
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {J:Type*}[Fintype J][DecidableEq J]

theorem denominator_lower(k:ℕ)(a:J→ℝ)(ha:∀i,0≤a i):
    ((k:ℝ)-1)*(∑i,a i^2)≤denominator k a:=by
  have h:=Finset.sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=a) (fun i _=>ha i)
  unfold denominator
  calc
    _=(k:ℝ)*∑i,a i^2-∑i,a i^2:=by ring
    _≤_:=(sub_le_sub_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _)

theorem square_sum_pos(a:J→ℝ)(hn:a≠0):0<∑i,a i^2:=by
  by_contra! h
  have h0:(∑i,a i^2)=0:=le_antisymm h (sum_nonneg fun i _=>sq_nonneg _)
  apply hn
  ext i
  have z: (a i)^2=0:=(sum_eq_zero_iff_of_nonneg (fun i _=>sq_nonneg (a i))).mp h0 i (mem_univ i)
  have e:a i=0:=by nlinarith
  exact e

theorem denominator_pos(k:ℕ)(hk:2≤k)(a:J→ℝ)(ha:∀i,0≤a i)(hn:a≠0):
    0<denominator k a:=by
  have hkR:2≤(k:ℝ):=by exact_mod_cast hk
  exact (mul_pos (by linarith :0<(k:ℝ)-1) (square_sum_pos a hn)).trans_le (denominator_lower k a ha)

theorem numerator_scale(k:ℕ)(b a:J→ℝ)(c:ℝ):
    numerator k b (fun i=>c*a i)=c^2*numerator k b a:=by
  unfold numerator
  have e1:(∑i:J,(c*a i)*b i)=c*∑i:J,a i*b i:=by
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  have e2:(∑i:J,(c*a i)^2*(b i)^2)=c^2*∑i:J,(a i)^2*(b i)^2:=by
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [e1,e2]
  ring

theorem denominator_scale(k:ℕ)(a:J→ℝ)(c:ℝ):
    denominator k (fun i=>c*a i)=c^2*denominator k a:=by
  unfold denominator
  rw [←Finset.mul_sum]
  simp_rw [mul_pow,←Finset.mul_sum]
  ring

theorem numerator_upper(k:ℕ)(hd:Fintype.card J=k+1)(b a:J→ℝ):
    numerator k b a≤∑i,(a i)^2*(b i)^2:=by
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset J) (fun _=>1: J→ℝ) (fun i=>a i*b i)
  have e:(∑i,a i*b i)^2≤((k:ℝ)+1)*∑i,(a i)^2*(b i)^2:=by
    simpa [mul_pow,hd,Nat.cast_add] using hc
  unfold numerator
  linarith

/-- If one Schmidt coefficient is missing from the filter support in
dimension k+1, the numerator cannot be positive. -/
theorem numerator_missing(k:ℕ)(hd:Fintype.card J=k+1)(b a:J→ℝ)(i:J)(hz:a i=0):
    numerator k b a≤0:=by
  let s:Finset J:=univ.erase i
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq s (fun _=>1:J→ℝ) (fun j=>a j*b j)
  have hs:s.card=k:=by simp [s,hd]
  have h1:(∑j∈s,a j*b j)=∑j:J,a j*b j:=by
    have h:=Finset.sum_erase_add (univ:Finset J) (fun j=>a j*b j) (mem_univ i)
    simp [s,hz]
  have h2:(∑j∈s,(a j)^2*(b j)^2)=∑j:J,(a j)^2*(b j)^2:=by
    have h:=Finset.sum_erase_add (univ:Finset J) (fun j=>(a j)^2*(b j)^2) (mem_univ i)
    simp [s,hz]
  have h:(∑j:J,a j*b j)^2≤(k:ℝ)*∑j:J,(a j)^2*(b j)^2:=by
    simp only [mul_pow,one_pow,one_mul,sum_const,smul_eq_mul,mul_one,hs,h1,h2,nsmul_eq_mul,Nat.cast_ofNat] at hc
    exact hc
  unfold numerator
  linarith

def simplexSet(J:Type*)[Fintype J]:Set (J→ℝ):={a|(∀i,0≤a i)∧∑i,a i=1}

theorem simplex_compact:IsCompact (simplexSet J):=by
  have he:simplexSet J=Set.pi univ (fun _:J=>Set.Icc (0:ℝ) 1) ∩
      (fun a:J→ℝ=>∑i,a i) ⁻¹' {1}:=by
    ext a
    constructor
    · rintro ⟨ha,hs⟩
      refine ⟨?_,hs⟩
      intro i _
      exact ⟨ha i,by rw [←hs];exact single_le_sum (fun j _=>ha j) (mem_univ i)⟩
    · rintro ⟨h,h2⟩
      exact ⟨fun i=>(h i (Set.mem_univ i)).1,h2⟩
  rw [he]
  exact (isCompact_univ_pi (fun _:J=>isCompact_Icc)).inter_right
    (isClosed_singleton.preimage (by fun_prop))

theorem simplex_ne_zero(a:J→ℝ)(ha:a∈simplexSet J):a≠0:=by
  intro hh
  have h:=ha.2
  rw [hh] at h
  simp at h

theorem numerator_cont(k:ℕ)(b:J→ℝ):Continuous (numerator k b):=by
  unfold numerator
  fun_prop
theorem denominator_cont(k:ℕ):Continuous (denominator (J:=J) k):=by
  unfold denominator
  fun_prop

/-- Normalize every nonzero nonnegative filter onto the compact simplex. -/
theorem normalize_filter(a:J→ℝ)(ha:∀i,0≤a i)(hn:a≠0):
    ∃c:ℝ,0<c∧(fun i=>c*a i)∈simplexSet J:=by
  have h:0<∑i,a i:=by
    by_contra! hf
    have hz:(∑i,a i)=0:=le_antisymm hf (sum_nonneg fun i _=>ha i)
    apply hn
    ext i
    exact (sum_eq_zero_iff_of_nonneg (fun i _=>ha i)).mp hz i (mem_univ i)
  refine ⟨(∑i,a i)⁻¹,inv_pos.mpr h,?_,?_⟩
  · intro i;exact mul_nonneg (inv_nonneg.mpr h.le) (ha i)
  · rw [←Finset.mul_sum]
    exact inv_mul_cancel₀ h.ne'

/-- The actual supremum over all nonnegative diagonal filters is a
strictly positive maximum, and every selected maximizing filter has
full support in dimension k+1. -/
theorem choose_optimizer(k:ℕ)(hk:2≤k)(hd:Fintype.card J=k+1)
    (b:J→ℝ)(hb:∀i,0<b i):
    ∃lam:ℝ,∃a:J→ℝ,0<lam∧(∀i,0<a i)∧(∑i,a i)=1∧
      numerator k b a=lam*denominator k a∧
      (∀z:J→ℝ,(∀i,0≤z i)→numerator k b z≤lam*denominator k z):=by
  have hcard:0<Fintype.card J:=by omega
  letI:Nonempty J:=Fintype.card_pos_iff.mp hcard
  let w:J→ℝ:=fun i=>1/b i
  have wp(i:J):0<w i:=one_div_pos.mpr (hb i)
  have wn:w≠0:=by
    intro h
    let j:J:=Classical.choice inferInstance
    have z:=congrFun h j
    have h0:=wp j
    change w j=0 at z
    linarith
  obtain ⟨c,cp,hs⟩:=normalize_filter w (fun i=>(wp i).le) wn
  let a0:J→ℝ:=fun i=>c*w i
  have a0mem:a0∈simplexSet J:=hs
  have wprod(i:J):w i*b i=1:=by unfold w;field_simp [(hb i).ne']
  have wprod2(i:J):(w i)^2*(b i)^2=1:=by rw [←mul_pow,wprod];norm_num
  have Nw:numerator k b w>0:=by
    unfold numerator
    simp_rw [wprod,wprod2]
    simp [hd,Nat.cast_add]
    have hkR:0≤(k:ℝ):=Nat.cast_nonneg _
    nlinarith
  have N0:0<numerator k b a0:=by
    dsimp [a0]
    rw [numerator_scale]
    positivity
  let f:(J→ℝ)→ℝ:=fun a=>numerator k b a/denominator k a
  have fc:ContinuousOn f (simplexSet J):=by
    unfold f
    exact (numerator_cont k b).continuousOn.div (denominator_cont k).continuousOn
      (fun a ha=>(denominator_pos k hk a ha.1 (simplex_ne_zero a ha)).ne')
  obtain ⟨a,ha,hm⟩:=simplex_compact.exists_isMaxOn ⟨a0,a0mem⟩ fc
  let lam:=f a
  have lp:0<lam:=by
    have p:0<f a0:=div_pos N0 (denominator_pos k hk a0 a0mem.1 (simplex_ne_zero _ a0mem))
    exact p.trans_le (isMaxOn_iff.mp hm a0 a0mem)
  have eq:numerator k b a=lam*denominator k a:=by
    dsimp [lam,f]
    field_simp [(denominator_pos k hk a ha.1 (simplex_ne_zero a ha)).ne']
  have Na:0<numerator k b a:=by
    rw [eq]
    exact mul_pos lp (denominator_pos k hk a ha.1 (simplex_ne_zero a ha))
  have ap(i:J):0<a i:=by
    by_contra! h
    have z:a i=0:=le_antisymm h (ha.1 i)
    linarith [numerator_missing k hd b a i z]
  refine ⟨lam,a,lp,ap,ha.2,eq,?_⟩
  intro z hz
  by_cases zn:z=0
  · simp [zn,numerator,denominator]
  obtain ⟨d,dp,hmz⟩:=normalize_filter z hz zn
  let y:J→ℝ:=fun i=>d*z i
  have ym:y∈simplexSet J:=hmz
  have rat:f y≤lam:=isMaxOn_iff.mp hm y ym
  have h:(numerator k b y)≤lam*denominator k y:=
    (div_le_iff₀ (denominator_pos k hk y ym.1 (simplex_ne_zero y ym))).1 rat
  dsimp [y] at h
  rw [numerator_scale,denominator_scale] at h
  have hh:d^2*numerator k b z≤d^2*(lam*denominator k z):=by simpa [mul_assoc,mul_left_comm,mul_comm] using h
  exact le_of_mul_le_mul_left hh (sq_pos_of_ne_zero dp.ne')

#print axioms choose_optimizer
end
end ClarisseII2All
