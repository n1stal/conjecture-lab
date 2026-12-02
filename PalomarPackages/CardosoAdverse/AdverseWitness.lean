module
public import AdverseLines
@[expose] public section
namespace Cardoso
noncomputable section
open Finset
variable {q : ℕ} [NeZero q]
set_option linter.unusedSectionVars false

def frac (v u : Cell q) : ℝ :=
  ((q:ℝ)-2)⁻¹ * (1-lineIndicator 0 v u-lineIndicator 1 v u-lineIndicator 2 v u+(q:ℝ)*delta v u)

theorem frac_lines (hq : 6≤q) (v : Cell q) (a : Fin 3) (s : ZMod q) :
    lineSum (frac v) a s=1 := by
  have hqR : (2:ℝ)<q := by exact_mod_cast (show 2<q by omega)
  unfold frac
  rw [line_mul,line_add,line_mul,line_sub,line_sub,line_sub,line_const,line_delta]
  have hd : (q:ℝ)-2≠0 := by linarith
  have ha : a=0 ∨ a=1 ∨ a=2 := by fin_cases a <;> simp
  rcases ha with rfl|rfl|rfl
  · rw [line_indicator_same,line_indicator_diff 0 1 (by decide),line_indicator_diff 0 2 (by decide)]
    split_ifs <;> convert inv_mul_cancel₀ hd using 1 <;> ring
  · rw [line_indicator_diff 1 0 (by decide),line_indicator_same,line_indicator_diff 1 2 (by decide)]
    split_ifs <;> convert inv_mul_cancel₀ hd using 1 <;> ring
  · rw [line_indicator_diff 2 0 (by decide),line_indicator_diff 2 1 (by decide),line_indicator_same]
    split_ifs <;> convert inv_mul_cancel₀ hd using 1 <;> ring

theorem sum_three (f : Fin 3→ℝ) : (∑ a, f a)=f 0+f 1+f 2 := by
  rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
  simp
  ring

theorem frac_eq (hq : 6≤q) (v u : Cell q) :
    frac v u = if u=v then 1 else if (latin q).Adj v u then 0 else ((q:ℝ)-2)⁻¹ := by
  have hqR : (2:ℝ)<q := by exact_mod_cast (show 2<q by omega)
  have h := sum_line_hits (fun _ : Cell q => (1:ℝ)) v u
  rw [sum_three] at h
  change lineIndicator 0 v u+lineIndicator 1 v u+lineIndicator 2 v u =
    (if v=u then 3*(1:ℝ) else if (latin q).Adj v u then 1 else 0) at h
  unfold frac delta
  by_cases he:u=v
  · subst u
    simp [lineIndicator]
    convert inv_mul_cancel₀ (show (q:ℝ)-2≠0 by linarith) using 1; ring
  · by_cases ha:(latin q).Adj v u
    · simp only [he,Ne.symm he,ite_false,ha,ite_true,mul_zero,add_zero] at h ⊢
      rw [show (1:ℝ)-lineIndicator 0 v u-lineIndicator 1 v u-lineIndicator 2 v u=0 by linarith,
        mul_zero]
    · simp only [he,Ne.symm he,ha,ite_false,mul_zero,add_zero] at h ⊢
      rw [show (1:ℝ)-lineIndicator 0 v u-lineIndicator 1 v u-lineIndicator 2 v u=1 by linarith,
        mul_one]

theorem frac_nonneg (hq : 6≤q) (v : Cell q) (u : Cell q) : 0≤frac v u := by
  rw [frac_eq hq]
  have hqR : (2:ℝ)<q := by exact_mod_cast (show 2<q by omega)
  split
  · norm_num
  · split
    · norm_num
    · exact inv_nonneg.mpr (by linarith)

theorem frac_supported (hq : 6≤q) (v : Cell q) :
    supported (nonNeighbors (latin q) v) (frac v) := by
  intro u hu
  have ha : (latin q).Adj v u := by simpa [nonNeighbors] using hu
  have hne : u≠v := Ne.symm ha.1
  simp [frac_eq hq,hne,ha]

def offset (v : Cell q) (a b : ℕ) : Cell q :=
  (v.1+(a:ZMod q),v.2+(b:ZMod q))

theorem small_cast_ne {a b : ℕ} (ha:a<q) (hb:b<q) (h:a≠b) :
    (a:ZMod q) ≠ (b:ZMod q) := by
  intro e
  apply h
  simpa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val e

theorem offset_nonNeighbor (v : Cell q) (a b : ℕ) (ha : 0<a) (hb:0<b) (h:q>a+b) :
    offset v a b ∈ nonNeighbors (latin q) v := by
  have hn₁ : (a:ZMod q)≠0 := by simpa only [Nat.cast_zero] using small_cast_ne (q:=q) (a:=a) (b:=0) (by omega) (by omega) (by omega)
  have hn₂ : (b:ZMod q)≠0 := by simpa only [Nat.cast_zero] using small_cast_ne (q:=q) (a:=b) (b:=0) (by omega) (by omega) (by omega)
  have hn₃ : ((a+b:ℕ):ZMod q)≠0 := by simpa only [Nat.cast_zero] using small_cast_ne (q:=q) (a:=a+b) (b:=0) h (by omega) (by omega)
  simp only [nonNeighbors,mem_filter,mem_univ,true_and]
  intro hAdj
  rcases hAdj.2 with h1|h2|h3
  · exact hn₁ (left_eq_add.mp h1)
  · exact hn₂ (left_eq_add.mp h2)
  · apply hn₃
    rw [Nat.cast_add]
    have hh : v.1+v.2=(v.1+v.2)+((a:ZMod q)+(b:ZMod q)) := by
      simpa only [offset,add_assoc,add_left_comm,add_comm] using h3
    exact left_eq_add.mp hh

def trade (v u : Cell q) : ℝ :=
  delta (offset v 1 2) u+delta (offset v 2 3) u+delta (offset v 3 1) u-
  delta (offset v 1 3) u-delta (offset v 2 1) u-delta (offset v 3 2) u

theorem trade_lines (v : Cell q) (a : Fin 3) (s : ZMod q) :
    lineSum (trade v) a s = 0 := by
  unfold trade
  simp_rw [line_sub,line_add,line_delta]
  fin_cases a <;> simp [offset,line_zero,line_one,line_two,add_assoc,add_left_comm,add_comm] <;> ring

theorem trade_supported (hq : 6≤q) (v : Cell q) :
    supported (nonNeighbors (latin q) v) (trade v) := by
  intro u hu
  have hne := fun a b (ha : 0<a) (hb : 0<b) (hc : a+b<q) =>
    show u≠offset v a b from fun he => hu (he ▸ offset_nonNeighbor v a b ha hb hc)
  unfold trade delta
  rw [ite_eq_right (hne 1 2 (by omega) (by omega) (by omega)),
    ite_eq_right (hne 2 3 (by omega) (by omega) (by omega)),
    ite_eq_right (hne 3 1 (by omega) (by omega) (by omega)),
    ite_eq_right (hne 1 3 (by omega) (by omega) (by omega)),
    ite_eq_right (hne 2 1 (by omega) (by omega) (by omega)),
    ite_eq_right (hne 3 2 (by omega) (by omega) (by omega))]
  norm_num

theorem offset_ne (v : Cell q) {a b c d : ℕ} (ha:a<q) (hb:b<q) (hc:c<q) (hd:d<q)
    (h : a≠c ∨ b≠d) : offset v a b ≠ offset v c d := by
  intro he
  rcases h with h|h
  · exact small_cast_ne ha hc h (add_left_cancel (congrArg Prod.fst he))
  · exact small_cast_ne hb hd h (add_left_cancel (congrArg Prod.snd he))

theorem trade_nonzero (hq : 6≤q) (v : Cell q) : trade v ≠ 0 := by
  intro h
  have h' := congrFun h (offset v 1 2)
  unfold trade delta at h'
  simp only [ite_true,Pi.zero_apply] at h'
  have hn : ∀ a b : ℕ, a<q → b<q → (1≠a ∨ 2≠b) → offset v 1 2≠offset v a b := fun a b ha hb hd =>
    offset_ne v (by omega) (by omega) ha hb hd
  rw [ite_eq_right (hn 2 3 (by omega) (by omega) (by omega)),
    ite_eq_right (hn 3 1 (by omega) (by omega) (by omega)),
    ite_eq_right (hn 1 3 (by omega) (by omega) (by omega)),
    ite_eq_right (hn 2 1 (by omega) (by omega) (by omega)),
    ite_eq_right (hn 3 2 (by omega) (by omega) (by omega))] at h'
  norm_num at h'

theorem least_of_trade (hq : 6≤q) (v : Cell q) :
    leastOn (latin q) (nonNeighbors (latin q) v) (-3) := by
  refine ⟨⟨trade v,trade_supported hq v,trade_nonzero hq v,?_⟩,?_⟩
  · intro u _
    have h := incidence_action (trade v) u
    simp only [trade_lines,Finset.sum_const_zero] at h
    linarith
  · intro x _
    exact quadratic_lower x

theorem no_isolated (hq : 6≤q) : noIsolated (latin q) := by
  intro v
  refine ⟨offset v 0 1,?_,Or.inl (by simp [offset])⟩
  exact offset_ne v (a:=0) (b:=0) (c:=0) (d:=1) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by decide)) ∘ (by intro h; simpa [offset] using h)

theorem adverse_latin (hq : 6≤q) : adverseAt (latin q) 3 q := by
  refine ⟨by decide,no_isolated hq,?_,?_,?_⟩
  · rcases least_of_trade hq (0,0) with ⟨⟨x,hs,hx,he⟩,hl⟩
    refine ⟨⟨trade (0,0),by simp [supported],trade_nonzero hq (0,0),?_⟩,?_⟩
    · intro u _
      change adjAction (latin q) (trade (0,0)) u = (-3:ℝ)*trade (0,0) u
      have h := incidence_action (trade (0,0)) u
      simp only [trade_lines,Finset.sum_const_zero] at h
      linarith
    · intro x _
      exact quadratic_lower x
  · exact value_of_line_sums (frac (0,0)) (by simp [supported]) (frac_nonneg hq _) (frac_lines hq _)
  · intro u
    exact ⟨least_of_trade hq u,value_of_line_sums (frac u) (frac_supported hq u) (frac_nonneg hq u) (frac_lines hq u)⟩

end
end Cardoso
