module
public import VolumeIntegrals

@[expose] public section


namespace DouaiBarycentric
open DouaiSharp MeasureTheory Set ENNReal Finset
open scoped Pointwise

def PosSimplex (n:ℕ) (a:ℝ) : Set (Fin n→ℝ) :=
  {x|(∀ i,0≤x i) ∧ ∑ i,x i≤a}

theorem posSimplex_closed (n:ℕ) (a:ℝ) : IsClosed (PosSimplex n a) := by
  have he:PosSimplex n a=(⋂ i:Fin n,{x:Fin n→ℝ|0≤x i})∩{x|∑ i,x i≤a} := by
    ext x;simp [PosSimplex]
  rw [he]
  exact (isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_le (continuous_finsetSum _ (fun i _=>continuous_apply i)) continuous_const)

theorem posSimplex_scale (n:ℕ) (a:ℝ) (ha:0≤a) :
    PosSimplex n a=a • PosSimplex n 1 := by
  ext x
  constructor
  · intro hx
    by_cases h:a=0
    · have hx0:x=0 := by
        ext i
        have hs:∑ j,x j≤0 := by rw [←h];exact hx.2
        have hl:x i≤∑ j,x j := single_le_sum (fun j _=>hx.1 j) (mem_univ i)
        have hz:0≤x i:=hx.1 i
        change x i=0
        linarith
      subst a x
      exact ⟨0,⟨fun _=>le_rfl,by simp⟩,by simp⟩
    · have hp:0<a:=lt_of_le_of_ne ha (Ne.symm h)
      let y:Fin n→ℝ:=fun i=>x i/a
      refine ⟨y,⟨fun i=>div_nonneg (hx.1 i) ha,?_⟩,?_⟩
      · change ∑ i,x i/a≤1
        rw [←sum_div (s:=univ) (f:=fun i:Fin n=>x i) (a:=a)]
        exact (div_le_iff₀ hp).mpr (by simpa using hx.2)
      · ext i
        simp [y,div_eq_mul_inv,←mul_assoc]
        field_simp
  · rintro ⟨y,hy,rfl⟩
    refine ⟨fun i=>mul_nonneg ha (hy.1 i),?_⟩
    change ∑ i,a*y i≤a
    rw [←mul_sum]
    simpa using mul_le_mul_of_nonneg_left hy.2 ha

theorem posSimplex_outside (n:ℕ) (a:ℝ) (ha:a<0) : PosSimplex n a=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hp:0≤∑ i,x i:=sum_nonneg (fun i _=>hx.1 i)
  linarith [hx.2]

/-- Exact Lebesgue measure of the standard nonnegative simplex in
arbitrary dimension. Induction uses the genuine product measure split. -/
theorem posSimplex_volume (n:ℕ) : volume (PosSimplex n 1)=ENNReal.ofReal ((1:ℝ)/n.factorial) := by
  induction n with
  | zero =>
    have h:PosSimplex 0 1=Set.univ:=by ext x;simp [PosSimplex]
    rw [h,MeasureTheory.volume_pi,Measure.pi_univ]
    simp
  | succ n ih =>
    let T:Set (ℝ×(Fin n→ℝ)):= {p|0≤p.1 ∧ p.2∈PosSimplex n (1-p.1)}
    have hT:MeasurableSet T := by
      have he:T={p:ℝ×(Fin n→ℝ)|0≤p.1}∩
          ((⋂ i:Fin n,{p:ℝ×(Fin n→ℝ)|0≤p.2 i})∩{p|∑ i,p.2 i≤1-p.1}) := by
        ext p
        simp [T,PosSimplex]
      rw [he]
      apply IsClosed.measurableSet
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_iInter (fun i=>isClosed_le continuous_const ((continuous_apply i).comp continuous_snd))).inter
          (isClosed_le (continuous_finsetSum _ (fun i _=>(continuous_apply i).comp continuous_snd))
            (continuous_const.sub continuous_fst)))
    have he:(headEquiv ℝ n)⁻¹' T=PosSimplex (n+1) 1 := by
      ext x
      constructor
      · rintro ⟨hx0,hx⟩
        constructor
        · intro i
          refine Fin.cases hx0 (fun j=>hx.1 j) i
        · rw [Fin.sum_univ_succ]
          have hs:=hx.2
          change (∑ i:Fin n,x i.succ)≤1-x 0 at hs
          linarith
      · intro hx
        refine ⟨hx.1 0,fun i=>hx.1 i.succ,?_⟩
        have hsum:=hx.2
        rw [Fin.sum_univ_succ] at hsum
        change (∑ i:Fin n,x i.succ)≤1-x 0
        linarith
    rw [←he,(headPreserving n).measure_preimage hT.nullMeasurableSet,Measure.volume_eq_prod ℝ (Fin n→ℝ),Measure.prod_apply hT]
    have hslice:∀ s:ℝ,volume (Prod.mk s ⁻¹' T)=
        (Set.Icc (0:ℝ) 1).indicator (fun t=>ENNReal.ofReal ((1-t)^n)*volume (PosSimplex n 1)) s := by
      intro s
      by_cases hs:s∈Set.Icc (0:ℝ) 1
      · rw [Set.indicator_of_mem hs]
        have hh:Prod.mk s ⁻¹' T=PosSimplex n (1-s) := by ext z;simp [T,hs.1]
        rw [hh,posSimplex_scale n _ (sub_nonneg.mpr hs.2),Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr hs.2),Module.finrank_pi,Fintype.card_fin]
      · rw [Set.indicator_of_notMem hs]
        have hh:Prod.mk s ⁻¹' T=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          change 0≤s∧z∈PosSimplex n (1-s) at hz
          have hnon:0≤∑ i,z i:=sum_nonneg (fun i _=>hz.2.1 i)
          have hsum:=hz.2.2
          exact hs ⟨hz.1,by linarith⟩
        rw [hh,measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc,lintegral_mul_const' _ _ (by rw [ih];exact ENNReal.ofReal_ne_top),lintegral_unit_one_sub_pow,ih]
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hfac:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
    field_simp

#print axioms posSimplex_volume
end DouaiBarycentric


