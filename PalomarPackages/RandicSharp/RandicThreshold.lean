module
public import RandicPartitionMatching
@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

def degreeLow (t:ℝ) : Finset V := univ.filter fun v=>(G.degree v:ℝ)≤t
def high (t:ℝ) : Finset V := univ.filter fun v=>t≤(G.degree v:ℝ)
def above (t:ℝ) : Finset V := univ.filter fun v=>t<(G.degree v:ℝ)
def gap (l b:ℝ) : Finset V := univ.filter fun v=>l<(G.degree v:ℝ) ∧ (G.degree v:ℝ)≤b

theorem mem_low {t:ℝ} {v:V}:v∈degreeLow G t ↔ (G.degree v:ℝ)≤t := by simp [degreeLow]
theorem mem_high {t:ℝ} {v:V}:v∈high G t ↔ t≤(G.degree v:ℝ) := by simp [high]
theorem mem_above {t:ℝ} {v:V}:v∈above G t ↔ t<(G.degree v:ℝ) := by simp [above]
theorem mem_gap {l b:ℝ} {v:V}:v∈gap G l b ↔ l<(G.degree v:ℝ) ∧ (G.degree v:ℝ)≤b := by simp [gap]

theorem low_compl (t:ℝ) : univ\degreeLow G t=above G t := by ext v; simp [mem_sdiff,mem_low,mem_above]
theorem low_high_disjoint {l h:ℝ} (hlt:l<h) : Disjoint (degreeLow G l) (high G h) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  exact (not_le_of_gt hlt) (((mem_high G).mp hw).trans ((mem_low G).mp hv))

theorem count_high (t:ℝ) :
    ((high G t).card:ℝ)*t≤2*((edges G).card:ℝ) :=
  (mass_threshold G (high G t) t (fun _ hv=>(mem_high G).mp hv)).trans (mass_le_total G _)

theorem count_above (t:ℝ) :
    ((above G t).card:ℝ)*t≤2*((edges G).card:ℝ) :=
  (mass_threshold G (above G t) t (fun _ hv=>((mem_above G).mp hv).le)).trans (mass_le_total G _)

theorem mass_low_bound (l h:ℝ) (hl:0<l) (hh:0<h) :
    mass G (degreeLow G l)≤((between G (degreeLow G l) (high G h)).card:ℝ)+2*randic G*Real.sqrt (l*h) := by
  let B := between G (degreeLow G l) (univ\high G h)
  have hp : 0<Real.sqrt (l*h) := Real.sqrt_pos.2 (mul_pos hl hh)
  have hpoint : ∀e∈B,1/Real.sqrt (l*h)≤weight G e := by
    intro e he
    obtain ⟨heL,heH,ha⟩:=(mem_between G).mp he
    have hL: (G.degree e.1:ℝ)≤l := (mem_low G).mp heL
    have hH: (G.degree e.2:ℝ)≤h := le_of_lt (lt_of_not_ge (fun hdeg=>(mem_sdiff.mp heH).2 ((mem_high G).mpr hdeg)))
    have hprod : productWeight G e≤l*h := by
      unfold productWeight
      exact mul_le_mul hL hH (by positivity) hl.le
    have hSQ:=Real.sqrt_le_sqrt hprod
    have hmul:=mul_le_mul_of_nonneg_left hSQ (weight_nonneg G e)
    rw [weight_pos_mul G ha] at hmul
    exact (div_le_iff₀ hp).2 (by linarith)
  have hs : (∑ e∈B,(1:ℝ)/Real.sqrt (l*h)) ≤ ∑ e∈B,weight G e := sum_le_sum hpoint
  simp only [sum_const,nsmul_eq_mul] at hs
  have hsum:=hs.trans (between_weight_le_total G (degreeLow G l) (univ\high G h))
  have hbound : (B.card:ℝ)≤2*randic G*Real.sqrt (l*h) := by
    apply (div_le_iff₀ hp).mp
    simpa [div_eq_mul_inv] using hsum
  rw [mass_split G (degreeLow G l) (high G h)]
  linarith

theorem above_split (l b:ℝ) (hlb:l≤b) : above G l=gap G l b∪above G b := by
  ext v
  simp only [mem_above,mem_union,mem_gap]
  constructor
  · intro hl
    by_cases hb:(G.degree v:ℝ)≤b
    · exact Or.inl ⟨hl,hb⟩
    · exact Or.inr (lt_of_not_ge hb)
  · rintro (h|h)
    · exact h.1
    · exact hlb.trans_lt h

theorem gap_above_disj (l b:ℝ) : Disjoint (gap G l b) (above G b) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  exact ((mem_gap G).mp hv).2.not_gt ((mem_above G).mp hw)

theorem mass_high_bound (l b h:ℝ) (hlb:l≤b) :
    mass G (high G h) ≤ ((between G (degreeLow G l) (high G h)).card:ℝ) + mass G (gap G l b) +
      ((high G h).card:ℝ)*(above G b).card := by
  rw [mass_split G (high G h) (degreeLow G l),between_card_symm G (high G h) (degreeLow G l),
    low_compl,above_split G l b hlb,between_union_right,
    card_union_of_disjoint (between_disjoint_right G _ _ _ (gap_above_disj G l b)),Nat.cast_add]
  have hgap : ((between G (high G h) (gap G l b)).card:ℝ)≤mass G (gap G l b) := by
    rw [between_card_symm G (high G h) (gap G l b),mass_card]
    exact_mod_cast card_le_card (between_subset_right G (subset_univ (high G h)))
  have hcard : ((between G (high G h) (above G b)).card:ℝ)≤
      ((high G h).card:ℝ)*(above G b).card := by exact_mod_cast between_card_le G (high G h) (above G b)
  linarith

theorem edge_count_bound :
    ((edges G).card:ℝ)≤2*(randic G)^2 := by
  by_cases h:(edges G).card=0
  · rw [h,Nat.cast_zero]
    positivity
  have hm : 0<(edges G).card:=Nat.pos_of_ne_zero h
  have hmp : 0<((edges G).card:ℝ) := by exact_mod_cast hm
  have ha:=sum_weight_subset G (T:=edges G) (Subset.refl _) hm
  have hs : Real.sqrt ((edges G).card:ℝ)≤Real.sqrt 2*randic G := by
    have hsq:=Real.sq_sqrt hmp.le
    have h2:=Real.sqrt_pos.2 (by norm_num:0<(2:ℝ))
    have hh: (Real.sqrt ((edges G).card:ℝ))^3≤randic G*(Real.sqrt 2*(edges G).card) :=
      (div_le_iff₀ (mul_pos h2 hmp)).mp ha
    have heq : (Real.sqrt ((edges G).card:ℝ))^3 = Real.sqrt ((edges G).card:ℝ)*((edges G).card:ℝ) := by
      rw [pow_succ,hsq,mul_comm]
    rw [heq] at hh
    apply le_of_mul_le_mul_right (a:=((edges G).card:ℝ)) ?_ hmp
    convert hh using 1; ring
  have h2sq: (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (randic_nonneg G))).mpr hs
  rw [mul_pow,h2sq,Real.sq_sqrt hmp.le] at hsq
  exact hsq

end
end AkbariRandic
