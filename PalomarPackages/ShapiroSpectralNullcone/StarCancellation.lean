module

public import RootWeights

@[expose] public section

namespace ThieryHSOP
open scoped BigOperators

noncomputable def edgeWeight (ζ : ℂ) (e : Edge (Vert k)) : ℂ :=
  slotWeight ζ ((slotEquiv k).symm e)

@[simp] theorem edgeWeight_slot (ζ : ℂ) (s : Slot k) :
    edgeWeight ζ (slotEdge s) = slotWeight ζ s := by
  unfold edgeWeight
  rw [← slotEquiv_apply, Equiv.symm_apply_apply]

theorem source_contrib_zero {ζ : ℂ} (hk : 0<k)
    (hζ : IsPrimitiveRoot ζ (edgeCount k)) (v : Vert k) :
    ∑ s : Slot k, (if v=source s then slotWeight ζ s else 0) = 0 := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : v=t+(3*r.val : ℕ)
  · simp only [source,h,ite_true,slotWeight,baseIndex]
    rw [← Finset.mul_sum,col_sum_zero hk hζ,mul_zero]
  · simp only [source,h,ite_false,Finset.sum_const_zero]

theorem target_contrib_zero {ζ : ℂ} (hk : 0<k)
    (hζ : IsPrimitiveRoot ζ (edgeCount k)) (v : Vert k) :
    ∑ s : Slot k, (if v=target s then slotWeight ζ s else 0) = 0 := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  by_cases h : v=t+(6*b.val+4+c.val : ℕ)
  · simp only [target,h,ite_true,slotWeight,baseIndex]
    simp_rw [mul_right_comm _ (((eta k ζ)^3)^_) _]
    rw [← Finset.mul_sum,row_sum_zero hk hζ,mul_zero]
  · simp only [target,h,ite_false,Finset.sum_const_zero]

theorem star_zero {ζ : ℂ} (hk : 0<k) (hζ : IsPrimitiveRoot ζ (edgeCount k))
    (v : Vert k) :
    star (edgeWeight ζ) v = 0 := by
  unfold star
  have heq :
      ∑ e : Edge (Vert k), (if v∈e.val then edgeWeight ζ e else 0) =
        ∑ s : Slot k, (if v=source s ∨ v=target s then slotWeight ζ s else 0) := by
    symm
    apply Fintype.sum_equiv (slotEquiv k)
    intro s
    rw [slotEquiv_apply,edgeWeight_slot]
    simp only [slotEdge,Sym2.mem_iff]
  rw [heq]
  have hs (s : Slot k) :
      (if v=source s ∨ v=target s then slotWeight ζ s else 0) =
        (if v=source s then slotWeight ζ s else 0)+(if v=target s then slotWeight ζ s else 0) := by
    by_cases h : v=source s
    · simp [h, (target_ne_source s).symm]
    · by_cases h' : v=target s
      · simp [h',target_ne_source s]
      · simp only [h,h',false_or,ite_false,add_zero]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,source_contrib_zero hk hζ,target_contrib_zero hk hζ,add_zero]

theorem edgePower_zero {ζ : ℂ} (hk : 0<k) (hζ : IsPrimitiveRoot ζ (edgeCount k))
    (j : ℕ) (hj : 0<j) (hjlt : j<edgeCount k) :
    edgePower (@edgeWeight k ζ) j = 0 := by
  unfold edgePower
  rw [← Fintype.sum_equiv (slotEquiv k) (fun s=>slotWeight ζ s^j) _ (by intro s; simp)]
  exact all_power_sum_zero hk hζ j hj hjlt

theorem edgeWeight_nonzero {ζ : ℂ} (hk : 0<k) (hζ : IsPrimitiveRoot ζ (edgeCount k))
    (e : Edge (Vert k)) : edgeWeight ζ e ≠ 0 :=
  slotWeight_ne_zero hk hζ _

theorem edgeWeight_pow_edgeCount {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (edgeCount k))
    (e : Edge (Vert k)) : edgeWeight ζ e ^ edgeCount k = 1 := by
  unfold edgeWeight
  rw [slotWeight_eq_pow hζ,← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]

theorem edge_card (k : ℕ) : Fintype.card (Edge (Vert k)) = edgeCount k := by
  rw [← Fintype.card_congr (slotEquiv k)]
  simp [Slot,Vert,edgeCount,orbitCount]
  ring

end ThieryHSOP
