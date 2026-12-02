module
public import SplitRounded
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster Filter Topology
open scoped Pointwise
namespace BraunQuestion
variable {I:Type*} {J:Type} [Fintype I] [Fintype J] {r k d:ℕ}
theorem scaled_interval_error (e:J≃Fin k⊕Unit)(f:Fin (r+k)⊕Unit≃Fin d)
    (b:I→Fin r→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (q m A B:ℕ)(hq:0<q)(hb:∀i j, -(A:ℤ)≤b i j ∧ b i j≤A)
    (hc:∀i,∀x∈C i,∀j,(-(B:ℝ))≤x j ∧ x j≤B):
    let V:=splitRounded e b C cp q
    |(mixedSum (fun a:↥(layerKeys V)=>a.val) (layerC V) m -
        (integerCount (roundedPoly b C q) m:ℝ))*((q:ℝ)⁻¹)^(k+1)|
       ≤ ((2*m*A+1:ℕ):ℝ)^r*((2*m*B+1:ℕ):ℝ)^k/(q:ℝ) := by
  dsimp only
  let V:=splitRounded e b C cp q
  have hd:=one_fibre_count_error (fun a:↥(layerKeys V)=>a.val) (layerC V)
    (layerC_compact V) (layerC_convex V) (layerC_nonempty V) m
  rw [split_grouped e b C cp q hq,split_counts e f] at hd
  have E: |mixedSum (fun a:↥(layerKeys V)=>a.val) (layerC V) m -
        (integerCount (roundedPoly b C q) m:ℝ)|≤
       ((2*m*A+1:ℕ):ℝ)^r*((2*m*q*B+1:ℕ):ℝ)^k := by
    rw [abs_sub_comm]
    exact hd.trans (by exact_mod_cast split_base_bound e b C cp q m A B hb hc)
  have hp:(0:ℝ)<q:=by exact_mod_cast hq
  have H:((2*m*q*B+1:ℕ):ℝ)≤((2*m*B+1:ℕ):ℝ)*q:=by
    push_cast
    nlinarith only [show (1:ℝ)≤q by exact_mod_cast hq]
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤ (q:ℝ)⁻¹^(k+1))]
  apply le_trans (mul_le_mul_of_nonneg_right E (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H k) (by positivity)) (by positivity))
  rw [mul_pow,pow_succ,inv_pow]
  field_simp; rfl
theorem split_mixed_count_limit (e:J≃Fin k⊕Unit)(f:Fin (r+k)⊕Unit≃Fin d)
    (b:I→Fin r→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))(cv:∀i,Convex ℝ (C i))(ne:∀i,(C i).Nonempty)
    (m A B:ℕ)(hb:∀i j, -(A:ℤ)≤b i j ∧ b i j≤A)
    (hc:∀i,∀x∈C i,∀j,(-(B:ℝ))≤x j ∧ x j≤B):
    Tendsto (fun n:ℕ=>let V:=splitRounded e b C cp (n+1)
      mixedSum (fun a:↥(layerKeys V)=>a.val) (layerC V) m * ((n+1:ℕ):ℝ)⁻¹^(k+1))
      atTop (𝓝 (mixedSum b C m)) :=by
  let Q:=fun n:ℕ=>(integerCount (roundedPoly b C (n+1)) m:ℝ) * ((n+1:ℕ):ℝ)⁻¹^(k+1)
  let T:=fun n:ℕ=>let V:=splitRounded e b C cp (n+1)
    mixedSum (fun a:↥(layerKeys V)=>a.val) (layerC V) m * ((n+1:ℕ):ℝ)⁻¹^(k+1)
  have hcard:Fintype.card J=k+1:=by simpa using Fintype.card_congr e
  have hQ:Tendsto Q atTop (𝓝 (mixedSum b C m)):=by
    have h:=semidiscrete_realization_count b C cp cv ne m (Nat.cast_nonneg m)
    simpa only [Q,roundedPoly_count _ _ _ _ (Nat.zero_lt_succ _),hcard,Nat.cast_add,Nat.cast_one,one_div] using h
  have hT:Tendsto (fun n=>T n-Q n) atTop (𝓝 0) := by
    have hbound:Tendsto (fun n:ℕ=>((2*m*A+1:ℕ):ℝ)^r*((2*m*B+1:ℕ):ℝ)^k/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,Nat.cast_add,Nat.cast_one,mul_zero,one_div,one_mul] using
        (tendsto_const_nhds (x:=((2*m*A+1:ℕ):ℝ)^r*((2*m*B+1:ℕ):ℝ)^k)).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero_norm ?_ hbound
    intro n
    simpa only [T,Q,Real.norm_eq_abs,←sub_mul] using scaled_interval_error e f b C cp (n+1) m A B (Nat.zero_lt_succ _) hb hc
  have hh:=hT.add hQ
  simpa only [sub_add_cancel,zero_add] using hh
#print axioms split_mixed_count_limit
end BraunQuestion
