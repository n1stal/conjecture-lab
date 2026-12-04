module
public import BaxterTruncResidual
public import NLFTProjectionBound

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

lemma circle_sum_hom {ι:Type*}(S:Finset ι)(f:ι→Laurent)(C:ι→ℝ)
    (h:∀ i∈S,CircleBound (f i) (C i)):
    CircleBound (∑ i∈S,f i) (∑ i∈S,C i) := by
  intro z hz
  rw [eval_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi=>h i hi z hz))

lemma signL_circle_mul (s:Mode){p:Laurent}{B:ℝ}(hp:CircleBound p B):
    CircleBound (signL s*p) B := by
  have h:=circle_scalar (signR s:ℂ) hp
  have he:‖(signR s:ℂ)‖=1:=by cases s <;> simp
  rw [he,one_mul] at h
  exact h

def homRatio (k:ℕ)(C u:ℝ):ℝ:=(k:ℝ)*C^2*u

/-- Abstract exact sup-norm projection bound on the one fixed
frequency band. The concrete directed Fourier grid supplies this. -/
def HalfCircleBound (D:ℕ)(C:ℝ):Prop :=
  ∀ p:Laurent,Band D p→∀ u:ℝ,CircleBound p u→CircleBound (halfNeg p) (C*u)

lemma concreteHalfCircleBound (N E:ℕ)(hN:3≤N):
    HalfCircleBound (N^E) (((E:ℝ)+4)*(N:ℝ)) := by
  intro p hp u hu
  exact halfNeg_circle_bound p N E hN hp u hu

lemma signedHom_circle_geometric (s:Mode){X:Laurent}{D k:ℕ}
    (hX:Band D X){C u:ℝ}(hC:0≤C)(hu:0≤u)(hL:HalfCircleBound D C)
    (hCirc:CircleBound X u)(n:ℕ)(hn:n<k):
    CircleBound (signedHom s X (n+1)) (C*u*(homRatio k C u)^n) := by
  let q:=homRatio k C u
  have hq:0≤q:=by unfold q homRatio;positivity
  change CircleBound (signedHom s X (n+1)) (C*u*q^n)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [signedHom_one,pow_zero,mul_one]
      exact signL_circle_mul s (hL X hX u hCirc)
    | succ n =>
      rw [signedHom_next]
      apply circle_neg
      let P:=∑ i:Fin (n+1),signedHom s X (i.val+1)*reflect (signedHom s X (n-i.val+1))
      have hP:Band D P:=by
        unfold P
        apply support_sum_hom
        intro i hi
        exact antiBand_reflect_mul (signedHom_band_fixed s hX _) (signedHom_band_fixed s hX _)
      have ht(i:Fin (n+1)):CircleBound
          (signedHom s X (i.val+1)*reflect (signedHom s X (n-i.val+1))) ((C*u)^2*q^n) := by
        have ha:=ih i.val (by omega) (by omega)
        have hb:=ih (n-i.val) (by omega) (by omega)
        have h:=circle_mul ha (circle_reflect hb)
        have he:(C*u*q^i.val)*(C*u*q^(n-i.val))=(C*u)^2*q^n := by
          calc
            _ = (C*u)^2*(q^i.val*q^(n-i.val)):=by ring
            _ = _:=by rw [←pow_add,show i.val+(n-i.val)=n by omega]
        rw [he] at h
        exact h
      have hCircP:CircleBound P (((n:ℝ)+1)*(C*u)^2*q^n) := by
        unfold P
        apply circle_weaken (circle_sum_hom Finset.univ _ _ (fun i hi=>ht i))
        simp [nsmul_eq_mul,mul_assoc]
      have hfin:=hL P hP _ hCircP
      apply circle_weaken hfin
      have hnk:(n+1:ℝ)≤k:=by exact_mod_cast (show n+1≤k by omega)
      rw [pow_succ]
      calc
        _ = (n+1:ℝ)*(C^3*u^2*q^n):=by push_cast;ring
        _ ≤ (k:ℝ)*(C^3*u^2*q^n):=mul_le_mul_of_nonneg_right hnk (by positivity)
        _ = _:=by unfold q homRatio;ring

lemma sum_geom_le_two (q:ℝ)(hq0:0≤q)(hq: q≤1/2)(N:ℕ):
    (∑ i∈Finset.range N,q^i)≤2 := by
  have he:(∑ i∈Finset.range N,q^i)*(1-q)=1-q^N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,add_mul,ih,pow_succ];ring
  have hpos:0<1-q:=by linarith
  apply le_of_mul_le_mul_right _ hpos
  rw [he]
  nlinarith [pow_nonneg hq0 N]

lemma homTrunc_circle_bound (s:Mode){X:Laurent}{D k:ℕ}
    (hX:Band D X){C u:ℝ}(hC:0≤C)(hu:0≤u)(hL:HalfCircleBound D C)
    (hCirc:CircleBound X u)(hq:homRatio k C u≤1/2):
    CircleBound (homTrunc s X k) (2*C*u) := by
  unfold homTrunc
  let q:=homRatio k C u
  have hq0:0≤q:=by unfold q homRatio;positivity
  have h:=circle_sum_hom (Finset.range k) (fun i=>signedHom s X (i+1))
    (fun i=>C*u*q^i) (fun i hi=>signedHom_circle_geometric s hX hC hu hL hCirc i
      (Finset.mem_range.mp hi))
  apply circle_weaken h
  rw [←Finset.mul_sum]
  calc
    _ ≤ (C*u)*2 :=mul_le_mul_of_nonneg_left (sum_geom_le_two q hq0 hq k) (mul_nonneg hC hu)
    _ = _:=by ring

lemma truncHigh_band (s:Mode){X:Laurent}{D:ℕ}(hX:Band D X)(k:ℕ):
    Band D (truncHigh s X k) := by
  unfold truncHigh
  apply support_sum_hom
  intro i hi
  apply support_sum_hom
  intro j hj
  split_ifs
  · exact antiBand_reflect_mul (signedHom_band_fixed s hX _) (signedHom_band_fixed s hX _)
  · exact support_zero _

lemma power_antitone_unit {q:ℝ}(hq0:0≤q)(hq1:q≤1){a b:ℕ}(hab:a≤b):q^b≤q^a := by
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hab
  rw [hd,pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1)

lemma truncHigh_circle_bound (s:Mode){X:Laurent}{D k:ℕ}
    (hX:Band D X){C u:ℝ}(hC:0≤C)(hu:0≤u)(hL:HalfCircleBound D C)
    (hCirc:CircleBound X u)(hq:homRatio k C u≤1/2):
    CircleBound (truncHigh s X k) ((k:ℝ)^2*(C*u)^2*(homRatio k C u)^(k-1)) := by
  let q:=homRatio k C u
  have hq0:0≤q:=by unfold q homRatio;positivity
  have hq1:q≤1:=by
    change q≤1/2 at hq
    linarith
  let M:ℝ:=(C*u)^2*q^(k-1)
  have hM:0≤M:=by unfold M;positivity
  unfold truncHigh
  have ht(i j:ℕ)(hi:i<k)(hj:j<k):
      CircleBound (if k ≤ i + j + 1 then signedHom s X (i+1)*reflect (signedHom s X (j+1)) else 0) M := by
    split_ifs with h
    · have ha:=signedHom_circle_geometric s hX hC hu hL hCirc i hi
      have hb:=signedHom_circle_geometric s hX hC hu hL hCirc j hj
      apply circle_weaken (circle_mul ha (circle_reflect hb))
      change (C*u*q^i)*(C*u*q^j)≤M
      calc
        _ = (C*u)^2*q^(i+j):=by rw [pow_add];ring
        _ ≤ M:=mul_le_mul_of_nonneg_left (power_antitone_unit hq0 hq1 (by omega)) (sq_nonneg _)
    · exact circle_weaken circle_zero hM
  have hinner(i:ℕ)(hi:i∈Finset.range k):
      CircleBound (∑ j∈Finset.range k,if k ≤ i + j + 1 then
        signedHom s X (i+1)*reflect (signedHom s X (j+1)) else 0) ((k:ℝ)*M) := by
    have h:=circle_sum_hom (Finset.range k) _ (fun _=>M)
      (fun j hj=>ht i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
    simpa [nsmul_eq_mul] using h
  have h:=circle_sum_hom (Finset.range k) _ (fun _=>(k:ℝ)*M) hinner
  apply circle_weaken h
  simp [M,nsmul_eq_mul,q]
  <;> ring_nf
  <;> linarith

theorem homTrunc_residual_circle (s:Mode){X:Laurent}{D k:ℕ}(hk:0<k)
    (hX:Band D X){C u:ℝ}(hC:0≤C)(hu:0≤u)(hL:HalfCircleBound D C)
    (hCirc:CircleBound X u)(hq:homRatio k C u≤1/2):
    CircleBound
      (halfNeg (signL s*X-homTrunc s X k*reflect (homTrunc s X k))-homTrunc s X k)
      (C*(k:ℝ)^2*(C*u)^2*(homRatio k C u)^(k-1)) := by
  rw [homTrunc_residual s X k hk]
  have h:=circle_neg (hL (truncHigh s X k) (truncHigh_band s hX k) _
    (truncHigh_circle_bound s hX hC hu hL hCirc hq))
  simpa [mul_assoc] using h

#print axioms concreteHalfCircleBound
#print axioms signedHom_circle_geometric
#print axioms homTrunc_circle_bound
#print axioms homTrunc_residual_circle
end BaxterNLFT
end
