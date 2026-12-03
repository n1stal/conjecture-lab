import JoinImageMarkedWF
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
open FranklWeighted
variable {α V : Type} [Fintype α] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem sample_approx (w : α→ℝ) (hw : ∀ a,0≤w a) (hn : ∑ a,w a=1)
    (f : V→α→ℝ) (hf : ∀ x a, 0≤f x a ∧ f x a≤1)
    (m : ℕ) (hm : 0<m) (δ : ℝ) (hd : 0<δ) (hsize : (Fintype.card V:ℝ) ≤ m*δ^2) :
    ∃ a : Fin m→α, ∀ x, ∑ j, f x (a j) ≤ (m:ℝ)*((∑ b,w b*f x b)+δ) := by
  classical
  let p (x : V) := ∑ b,w b*f x b
  have hp (x : V) : 0≤p x ∧ p x≤1 := by
    constructor
    · exact Finset.sum_nonneg (fun a _=>mul_nonneg (hw a) (hf x a).1)
    · unfold p
      rw [←hn]
      exact Finset.sum_le_sum (fun a _=>by nlinarith [mul_le_mul_of_nonneg_left (hf x a).2 (hw a)])
  let dev (x : V) (a : α) := f x a-p x
  let cost (a : Fin m→α) := ∑ x, (total (dev x) a)^2
  have hv (x : V) : ∑ b,w b*(dev x b)^2 ≤ 1 := by
    rw [←hn]
    apply Finset.sum_le_sum
    intro b _
    have h : (dev x b)^2≤1 := by
      dsimp [dev]
      have ha : -1 ≤ f x b-p x := by linarith [(hf x b).1,(hp x).2]
      have hb : f x b-p x≤1 := by linarith [(hf x b).2,(hp x).1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0≤f x b-p x+1)]
    exact (mul_le_mul_of_nonneg_left h (hw b)).trans_eq (mul_one _)
  have hz (x : V) : ∑ b,w b*dev x b=0 := by
    simp [dev,p,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hn]
  have hEV : EV w cost ≤ (m:ℝ)*Fintype.card V := by
    unfold EV cost
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x:V, (m:ℝ)*∑ b,w b*(dev x b)^2 := by
        apply Finset.sum_congr rfl
        intro x _
        exact (centred_moments w (dev x) hn (hz x) m).2
      _ ≤ ∑ _x:V,(m:ℝ) := Finset.sum_le_sum (fun x _=>by nlinarith [mul_le_mul_of_nonneg_left (hv x) (show 0≤(m:ℝ) by positivity)])
      _ = _ := by simp [mul_comm]
  have hα : Nonempty α := by
    by_contra h
    let _ : IsEmpty α := ⟨fun x=>h ⟨x⟩⟩
    simp at hn
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image cost (Finset.univ_nonempty : (Finset.univ : Finset (Fin m→α)).Nonempty)
  have hca : cost a≤EV w cost := by
    calc
      cost a = EV w (fun _ : Fin m→α => cost a) := by
        unfold EV
        rw [← Finset.sum_mul]
        have hm' : ∑ b : Fin m→α, mass w b = 1 := by
          simpa [EV] using expect_const_one w hn m
        rw [hm',one_mul]
      _ ≤ EV w cost := by
        unfold EV
        exact Finset.sum_le_sum (fun b hb=>mul_le_mul_of_nonneg_left (ha b hb) (Finset.prod_nonneg (fun j _=>hw (b j))))
  refine ⟨a,?_⟩
  intro x
  have hd2 : (total (dev x) a)^2≤(m:ℝ)*Fintype.card V := by
    have hsum : (total (dev x) a)^2≤cost a := by
      unfold cost
      exact Finset.single_le_sum (f:=fun i:V => (total (dev i) a)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ x)
    exact hsum.trans (hca.trans hEV)
  have hmc : (0:ℝ)<m := by exact_mod_cast hm
  have hbound : (total (dev x) a)^2≤((m:ℝ)*δ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsize hmc.le]
  have hle : total (dev x) a ≤ (m:ℝ)*δ := by
    by_contra! hn'
    have hp' : 0<(m:ℝ)*δ := mul_pos hmc hd
    nlinarith [mul_pos (sub_pos.mpr hn') (show 0<total (dev x) a+(m:ℝ)*δ by linarith)]
  simp only [total,dev,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
  change ∑ j, f x (a j) ≤ (m:ℝ)*(p x+δ)
  linarith

omit [Fintype V] in
theorem rate_bounds (W : Finset (Finset V)) (hne : W.Nonempty) (x : V) :
    0≤rate W x ∧ rate W x≤1 := by
  have hpos : 0<(W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  unfold rate
  constructor
  · positivity
  · rw [div_le_iff₀ hpos,one_mul]
    exact_mod_cast Finset.card_filter_le W (fun A => x∈A)

#print axioms sample_approx
end FranklJoinImage
