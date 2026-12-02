module
public import SplitCoordinates
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster
open scoped Pointwise
namespace BraunQuestion
variable {I:Type*} {J:Type} [Fintype I] [Fintype J] {r k:ℕ}
noncomputable def splitRounded (e:J≃Fin k⊕Unit)(b:I→Fin r→ℤ)(C:I→Set (J→ℝ))
    (cp:∀i,IsCompact (C i))(q:ℕ):Finset ((Fin (r+k)→ℤ)×(Unit→ℤ)):=by
  classical
  exact (rawRoundedVertices b C cp q).image (splitPair e)
theorem split_grouped (e:J≃Fin k⊕Unit)(b:I→Fin r→ℤ)(C:I→Set (J→ℝ))
    (cp:∀i,IsCompact (C i))(q:ℕ)(hq:0<q):
    let V:=splitRounded e b C cp q
    mixedHull (fun a:↥(layerKeys V)=>zcast a.val) (layerC V) = splitPair e '' roundedPoly b C q:=by
  dsimp only
  rw [grouped_body,rawRounded_poly b C cp q hq,split_lattice]
  rfl
noncomputable def splitBound {r k:ℕ}(A B:ℤ)(q m:ℕ):Fin (r+k)→ℤ :=
  fun i=> Sum.elim (fun _:Fin r=>(m:ℤ)*A) (fun _:Fin k=>(m:ℤ)*(q:ℤ)*B) (finSumFinEquiv.symm i)
theorem split_key_box (e:J≃Fin k⊕Unit)(b:I→Fin r→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (q m:ℕ)(A B:ℤ)(hb:∀i j, -A≤b i j ∧ b i j≤A)
    (hc:∀i,∀x∈C i,∀j,(-B:ℝ)≤x j ∧ x j≤(B:ℝ))
    (a:↥(layerKeys (splitRounded e b C cp q)))(j:Fin (r+k)):
    -(splitBound A B q m j)≤(m:ℤ)*a.val j ∧ (m:ℤ)*a.val j≤splitBound A B q m j := by
  classical
  obtain ⟨v,hv,he⟩:=Finset.mem_image.mp a.property
  obtain ⟨w,hw,hwe⟩:=Finset.mem_image.mp hv
  have H:=rawRounded_bounds b C cp q A B hb hc ⟨w,hw⟩
  change v.1=a.val at he
  rw [←he,←hwe]
  obtain ⟨u,rfl⟩:=finSumFinEquiv.surjective j
  cases u with
  | inl i =>
    simp only [splitPair_left,splitBound,Equiv.symm_apply_apply,Sum.elim_inl]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (H.1 i).1 (Nat.cast_nonneg m : (0:ℤ)≤m),mul_le_mul_of_nonneg_left (H.1 i).2 (Nat.cast_nonneg m : (0:ℤ)≤m)]
  | inr i =>
    simp only [splitPair_right,splitBound,Equiv.symm_apply_apply,Sum.elim_inr]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (H.2 (e.symm (.inl i))).1 (Nat.cast_nonneg m : (0:ℤ)≤m),mul_le_mul_of_nonneg_left (H.2 (e.symm (.inl i))).2 (Nat.cast_nonneg m : (0:ℤ)≤m)]
theorem split_box_card (A B:ℕ)(q m:ℕ):
    ∏j:Fin (r+k),(Finset.Icc (-(splitBound A B q m j)) (splitBound A B q m j)).card =
       (2*m*A+1)^r*(2*m*q*B+1)^k := by
  rw [←Fintype.prod_equiv (finSumFinEquiv (m:=r) (n:=k)) _ _ (fun _=>rfl),Fintype.prod_sum_type]
  simp [splitBound,Int.card_Icc]
  have h1:((m:ℤ)*A+1+(m:ℤ)*A).toNat=2*m*A+1:=by
    rw [show (m:ℤ)*A+1+(m:ℤ)*A=((2*m*A+1:ℕ):ℤ) by push_cast;ring,Int.toNat_natCast]
  have h2:((m:ℤ)*q*B+1+(m:ℤ)*q*B).toNat=2*m*q*B+1:=by
    rw [show (m:ℤ)*q*B+1+(m:ℤ)*q*B=((2*m*q*B+1:ℕ):ℤ) by push_cast;ring,Int.toNat_natCast]
  rw [h1,h2]
theorem split_base_bound (e:J≃Fin k⊕Unit)(b:I→Fin r→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (q m A B:ℕ)(hb:∀i j, -(A:ℤ)≤b i j ∧ b i j≤A)
    (hc:∀i,∀x∈C i,∀j,(-(B:ℝ))≤x j ∧ x j≤B):
    let V:=splitRounded e b C cp q
    (baseIndices (fun a:↥(layerKeys V)=>a.val) m).card ≤ (2*m*A+1)^r*(2*m*q*B+1)^k := by
  dsimp only
  apply le_trans (base_box_card _ m (fun j=>-(splitBound A B q m j)) (splitBound A B q m)
    (fun i j=>split_key_box e b C cp q m A B hb hc i j))
  exact (split_box_card A B q m).le
end BraunQuestion
