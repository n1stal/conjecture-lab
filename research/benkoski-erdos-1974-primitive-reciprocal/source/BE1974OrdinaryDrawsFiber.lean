module
public import BE1974OrdinaryDrawsRepeat
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 700000

lemma drawWeight_le_cutoff {P:Finset ℕ} (hP:0<harmMass P) {z p:ℕ}
    (hz:0<z) (hp:z<p) : drawWeight P p≤1/(harmMass P*(z:ℝ)) := by
  have hzR : 0<(z:ℝ) := by exact_mod_cast hz
  have hpR : (z:ℝ)≤p := by exact_mod_cast hp.le
  calc
    _ ≤ (z:ℝ)⁻¹/harmMass P := div_le_div_of_nonneg_right (inv_anti₀ hzR hpR) hP.le
    _ = _ := by field_simp [hP.ne',hzR.ne']

/-- Sum over one replacement prime with all remaining draw coordinates fixed. -/
lemma drawWeight_event_fiber_le {P:Finset ℕ} (hP:0<harmMass P) (z C:ℕ)
    (hz0:0<z) (hz:∀p∈P,z<p) (E:ℕ→Prop) (hcap:(P.filter E).card≤C) :
    (∑p∈P,drawWeight P p*eventIndicator (E p))≤(C:ℝ)/(harmMass P*(z:ℝ)) := by
  classical
  have he : (∑p∈P,drawWeight P p*eventIndicator (E p))=
      ∑p∈P.filter E,drawWeight P p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h:E p <;> simp [h]
  rw [he]
  calc
    _ ≤ ∑p∈P.filter E,1/(harmMass P*(z:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact drawWeight_le_cutoff hP hz0 (hz p (Finset.mem_filter.mp hp).1)
    _ = ((P.filter E).card:ℝ)*(1/(harmMass P*(z:ℝ))) := by simp [nsmul_eq_mul]
    _ ≤ (C:ℝ)*(1/(harmMass P*(z:ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (by positivity)
    _ = _ := by ring

lemma drawMass_update_factor {P:Finset ℕ} {k:ℕ} (g:Fin k→ℕ) (i:Fin k) (p:ℕ) :
    drawMass P (Function.update g i p)=
      (∏j∈(Finset.univ:Finset (Fin k)).erase i,drawWeight P (g j))*drawWeight P p := by
  classical
  unfold drawMass
  calc
    _ = (∏j∈(Finset.univ:Finset (Fin k)).erase i,
      drawWeight P ((Function.update g i p) j))*drawWeight P ((Function.update g i p) i) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    _ = _ := by
      rw [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma draw_update_supported {P:Finset ℕ} {k:ℕ} {g:Fin k→ℕ}
    (hg:g∈drawSupport P k) (i:Fin k) {p:ℕ} (hp:p∈P) :
    Function.update g i p∈drawSupport P k := by
  classical
  apply mem_drawSupport.mpr
  intro j
  by_cases hj:j=i
  · subst j; simpa using hp
  · rw [Function.update_of_ne hj]
    exact mem_drawSupport.mp hg j

/-- Every fiber of replacing a single coordinate is a genuine copy of the prime pool. -/
lemma drawProb_replace_fiber_le (P:Finset ℕ) (k:ℕ) (hP:0<harmMass P)
    (i:Fin k) (z C:ℕ) (hz0:0<z) (hz:∀p∈P,z<p) (E:(Fin k→ℕ)→Prop)
    (hcap:∀g∈drawSupport P k,((P.filter (fun p=>E (Function.update g i p))).card≤C)) :
    drawProb P k E≤(C:ℝ)/(harmMass P*(z:ℝ)) := by
  classical
  let proj : (Fin k→ℕ)→(Fin k→ℕ) := fun g=>Function.update g i 0
  let U := (drawSupport P k).image proj
  let R : (Fin k→ℕ)→Finset (Fin k→ℕ) := fun u=>(drawSupport P k).filter (fun g=>proj g=u)
  let K : ℝ := (C:ℝ)/(harmMass P*(z:ℝ))
  have hmap : ∀g∈drawSupport P k,proj g∈U := fun g hg=>Finset.mem_image_of_mem _ hg
  have hfiber : ∀u∈U, (∑f∈R u,drawMass P f*eventIndicator (E f))≤
      K*(∑f∈R u,drawMass P f) := by
    intro u hu
    obtain ⟨g,hg,hgu⟩ := Finset.mem_image.mp hu
    have hR : R u=P.image (fun p=>Function.update g i p) := by
      ext f
      constructor
      · intro hf
        obtain ⟨hfs,hfu⟩ := Finset.mem_filter.mp hf
        refine Finset.mem_image.mpr ⟨f i,mem_drawSupport.mp hfs i,?_⟩
        funext j
        by_cases hj:j=i
        · subst j; simp
        · rw [Function.update_of_ne hj]
          have he : proj g=proj f := hgu.trans hfu.symm
          have hv := congrFun he j
          simpa [proj,Function.update_of_ne hj] using hv
      · intro hf
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hf
        apply Finset.mem_filter.mpr
        refine ⟨draw_update_supported hg i hp,?_⟩
        have he : proj (Function.update g i p)=proj g := by
          funext j
          by_cases hj:j=i
          · subst j; simp [proj]
          · simp [proj,Function.update_of_ne hj]
        exact he.trans hgu
    have hinj : Function.Injective (fun p:ℕ=>Function.update g i p) := by
      intro p q he
      have hh := congrFun he i
      simpa using hh
    let w := ∏j∈(Finset.univ:Finset (Fin k)).erase i,drawWeight P (g j)
    have hwn : 0≤w := Finset.prod_nonneg (fun j _=>drawWeight_nonneg hP (g j))
    have hw : ∀p,drawMass P (Function.update g i p)=w*drawWeight P p :=
      fun p=>drawMass_update_factor g i p
    have hm : (∑f∈R u,drawMass P f)=w := by
      rw [hR,Finset.sum_image hinj.injOn]
      simp_rw [hw]
      rw [←Finset.mul_sum,drawWeight_sum_one hP,mul_one]
    have hsum : (∑f∈R u,drawMass P f*eventIndicator (E f))=
        w*(∑p∈P,drawWeight P p*eventIndicator (E (Function.update g i p))) := by
      rw [hR,Finset.sum_image hinj.injOn,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hw]
      ring
    rw [hsum,hm]
    have hh := drawWeight_event_fiber_le hP z C hz0 hz (fun p=>E (Function.update g i p)) (hcap g hg)
    exact (mul_le_mul_of_nonneg_left hh hwn).trans_eq (mul_comm _ _)
  unfold drawProb drawAvg
  calc
    _ = ∑u∈U,∑f∈R u,drawMass P f*eventIndicator (E f) :=
      (Finset.sum_fiberwise_of_maps_to hmap (fun f=>drawMass P f*eventIndicator (E f))).symm
    _ ≤ ∑u∈U,K*(∑f∈R u,drawMass P f) := Finset.sum_le_sum hfiber
    _ = K := by
      rw [←Finset.mul_sum]
      have hx : (∑u∈U,∑f∈R u,drawMass P f)=∑f∈drawSupport P k,drawMass P f :=
        Finset.sum_fiberwise_of_maps_to hmap (drawMass P)
      rw [hx,drawMass_sum_one k hP,mul_one]
    _ = _ := rfl

/-- Conditional cardinality cap for a distinguished late draw, with all other
labeled draws fixed. Applies to the original unconditional product sample. -/
lemma pairProb_late_fiber_le {P Q:Finset ℕ} {k l:ℕ} (hP:0<harmMass P) (hQ:0<harmMass Q)
    (i:Fin l) (z C:ℕ) (hz:∀p∈Q,z<p) (hz0:0<z)
    {E:(Fin k→ℕ)→(Fin l→ℕ)→Prop}
    (hcap:∀f∈drawSupport P k,∀g∈drawSupport Q l,
      ((Q.filter (fun p=>E f (Function.update g i p))).card≤C)) :
    pairProb P Q k l E≤(C:ℝ)/(harmMass Q*(z:ℝ)) := by
  unfold pairProb
  calc
    _ ≤ drawAvg P k (fun _=>(C:ℝ)/(harmMass Q*(z:ℝ))) := by
      apply drawAvg_mono hP
      intro f hf
      exact drawProb_replace_fiber_le Q l hQ i z C hz0 hz (E f) (hcap f hf)
    _ = _ := drawAvg_const k hP _

end BenkoskiErdos1974
