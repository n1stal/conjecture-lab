module
public import ScaledInterval
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster Filter Topology
open scoped Pointwise
namespace BraunQuestion
variable {I:Type*} {J:Type} [Fintype I] [Fintype J] {r k d:ℕ}
theorem split_scaled_volume_limit (e:J≃Fin k⊕Unit)(f:Fin (r+k)⊕Unit≃Fin d)
    (b:I→Fin r→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))(cv:∀i,Convex ℝ (C i))(ne:∀i,(C i).Nonempty):
    Tendsto (fun n:ℕ=>let V:=splitRounded e b C cp (n+1)
      volume.real (mixedHull (fun a:↥(layerKeys V)=>zcast a.val) (layerC V)) * ((n+1:ℕ):ℝ)⁻¹^(k+1))
      atTop (𝓝 (volume.real (mixedHull (fun i=>zcast (b i)) C))) :=by
  have hcard:Fintype.card J=k+1:=by simpa using Fintype.card_congr e
  apply (rounded_volume_limit b C cp cv ne).congr'
  filter_upwards with n
  dsimp only
  rw [split_grouped e b C cp (n+1) (Nat.zero_lt_succ _),split_volume e f,roundedPoly_volume,hcard]
  have h:( ((n+1:ℕ):ℝ))≠0:=by positivity
  rw [inv_pow]
  let v:=volume.real (mixedHull (fun i=>zcast (b i)) (fun i=>gridHull (n+1) (C i)))
  let w:=((n+1:ℕ):ℝ)^(k+1)
  change v=w*v*w⁻¹
  calc
    v=v*(w*w⁻¹):=by rw [mul_inv_cancel₀ (pow_ne_zero _ h),mul_one]
    _=w*v*w⁻¹:=by ring
theorem split_law_limit (e:J≃Fin k⊕Unit)(f:Fin (r+k)⊕Unit≃Fin d)
    (b:I→Fin r→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))(cv:∀i,Convex ℝ (C i))(ne:∀i,(C i).Nonempty)
    (pos:0<volume.real (mixedHull (fun i=>zcast (b i)) C))
    (A B:ℕ)(hb:∀i j, -(A:ℤ)≤b i j ∧ b i j≤A)
    (hc:∀i,∀x∈C i,∀j,(-(B:ℝ))≤x j ∧ x j≤B)(j:ℕ):
    Tendsto (fun n:ℕ=>let V:=splitRounded e b C cp (n+1)
      explicitMixedLaw (fun a:↥(layerKeys V)=>a.val) (layerC V) j)
      atTop (𝓝 (explicitMixedLaw b C j)) :=by
  have hcard:Fintype.card J=k+1:=by simpa using Fintype.card_congr e
  let T:=fun n:ℕ=>let V:=splitRounded e b C cp (n+1)
    fun t:ℕ=>mixedSum (fun a:↥(layerKeys V)=>a.val) (layerC V) t * ((n+1:ℕ):ℝ)⁻¹^(k+1)
  have ht:=ehrhartDifference_limit (r+k+1) j T (fun t=>mixedSum b C t)
    (fun t=>split_mixed_count_limit e f b C cp cv ne t A B hb hc)
  have hv:=split_scaled_volume_limit e f b C cp cv ne
  have H:=ht.div (tendsto_const_nhds.mul hv)
    (mul_ne_zero (show ((r+k+1).factorial:ℝ)≠0 by positivity) pos.ne')
  have dim: r+(k+1)=r+k+1:=by omega
  simp only [explicitMixedLaw,Fintype.card_fin,hcard,dim]
  apply H.congr'
  filter_upwards with n
  simp only [Pi.div_apply,T,Fintype.card_unit]
  rw [ehrhartDifference_mul]
  have h:( ((n+1:ℕ):ℝ))≠0:=by positivity
  rw [←mul_assoc,mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero h))]
#print axioms split_law_limit
end BraunQuestion
