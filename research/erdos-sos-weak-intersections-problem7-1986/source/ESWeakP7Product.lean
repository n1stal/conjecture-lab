module
public import ESWeakP7Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped BigOperators Classical

variable {α β : Type*} [DecidableEq α]

/-- Probability mass of selecting precisely G from a fixed finite set D, with
independent rational Bernoulli parameters. Used only when G⊆D. -/
def bernMass (D G : Finset α) (p : α → ℚ) : ℚ :=
  (∏ x ∈ G, p x) * ∏ x ∈ D \ G, (1-p x)

/-- A finite event, measured exactly, no measure-theoretic black box. -/
def bernProb (D : Finset α) (p : α → ℚ) (E : Finset α → Prop) : ℚ :=
  ∑ G ∈ D.powerset, if E G then bernMass D G p else 0

theorem bernMass_nonneg (D G : Finset α) (p : α → ℚ) (hG:G⊆D)
    (hp:∀ e∈D, 0≤p e ∧ p e≤1) : 0 ≤ bernMass D G p :=
  mul_nonneg (prod_nonneg fun e he => (hp e (hG he)).1)
    (prod_nonneg fun e he => sub_nonneg.mpr (hp e (mem_sdiff.mp he).1).2)

theorem bernMass_sum (D : Finset α) (p:α→ℚ) :
    (∑ G ∈ D.powerset, bernMass D G p) = 1 := by
  unfold bernMass
  rw [← Finset.prod_add]
  apply Finset.prod_eq_one
  intros;ring

/-- Two-sided multiplicative generating function. -/
theorem bern_product (D:Finset α) (p a b : α→ℚ) :
    (∑ G∈D.powerset, bernMass D G p *
        ((∏ x∈G, a x) * ∏ x∈D \ G, b x)) =
     ∏ x∈D, (p x*a x+(1-p x)*b x) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro G hG
  simp only [bernMass, Finset.prod_mul_distrib]
  ring

theorem bern_mgf (D T : Finset α) (p:α→ℚ) (hT:T⊆D) (z:ℚ) :
    (∑ G∈D.powerset, bernMass D G p * z^(G ∩ T).card) =
      ∏ e∈T,(1-p e + p e*z) := by
  let a (e:α) := if e∈T then z else 1
  have ha (G:Finset α) : (∏ e∈G,a e) = z^(G∩T).card := by
    dsimp only [a]
    rw [Finset.prod_ite_mem]
    simp
  have hb (x:α) : p x*a x+(1-p x)*1 =
      if x∈T then 1-p x+p x*z else 1 := by
    by_cases h:x∈T <;> simp [a,h] <;> ring
  have hh:=bern_product D p a (fun _=>1)
  simp_rw [hb] at hh
  simpa only [ha, Finset.prod_const_one, mul_one, Finset.prod_ite_mem,
    Finset.inter_eq_right.mpr hT] using hh

private theorem prob_none_point {D T G:Finset α} (p:α→ℚ) :
    bernMass D G p * ((0:ℚ)^(G∩T).card) =
      if Disjoint G T then bernMass D G p else 0 := by
  by_cases h : Disjoint G T
  · simp [h,Finset.disjoint_iff_inter_eq_empty.mp h]
  · have hn : (G∩T).card≠0 := by
      intro hz
      exact h (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz))
    simp [h,hn]

theorem bernProb_none (D T:Finset α) (p:α→ℚ) (hT:T⊆D) :
    bernProb D p (fun G=>Disjoint G T) = ∏ e∈T, (1-p e) := by
  have hh:=bern_mgf D T p hT 0
  simp only [prob_none_point,mul_zero,add_zero] at hh
  rw [← hh]
  unfold bernProb
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hd:Disjoint x T <;> simp [hd]

private theorem complementary_marker (D G T:Finset α) (hT:T⊆D) :
    (∏ x∈D \ G, (if x∈T then (0:ℚ) else 1)) = if T⊆G then 1 else 0 := by
  by_cases h:T⊆G
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro x hx
    exact if_neg (fun ht => (mem_sdiff.mp hx).2 (h ht))
  · rw [if_neg h]
    obtain ⟨x,hx,hxG⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero (mem_sdiff.mpr ⟨hT hx,hxG⟩) (if_pos hx)

theorem bernProb_all (D T:Finset α) (p:α→ℚ) (hT:T⊆D) :
    bernProb D p (fun G=>T⊆G) = ∏ e∈T, p e := by
  let b (e:α) := if e∈T then (0:ℚ) else 1
  have hb (e:α) : p e*1+(1-p e)*b e = if e∈T then p e else 1 := by
    by_cases h:e∈T <;> simp [b,h] <;> ring
  calc
    _ = ∑ G∈D.powerset, bernMass D G p *
        ((∏ _x∈G, (1:ℚ)) * ∏ x∈D \ G, b x) := by
      unfold bernProb
      apply Finset.sum_congr rfl
      intro G hG
      simp only [b, complementary_marker D G T hT, Finset.prod_const_one, one_mul]
      split_ifs <;> simp
    _ = ∏ e∈D, (p e*1+(1-p e)*b e) := bern_product D p (fun _=>1) b
    _ = _ := by simp_rw [hb]; rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]

theorem bernProb_mono (D:Finset α) (p:α→ℚ) (hp:∀ e∈D,0≤p e ∧ p e≤1)
    {E F:Finset α→Prop} (h:∀ G⊆D, E G → F G) :
    bernProb D p E ≤ bernProb D p F := by
  apply Finset.sum_le_sum
  intro G hG
  have hs := Finset.mem_powerset.mp hG
  by_cases he:E G
  · simp [he,h G hs he]
  · by_cases hf:F G <;> simp [he,hf,bernMass_nonneg D G p hs hp]

theorem bernProb_union (D:Finset α) (p:α→ℚ) (hp:∀ e∈D,0≤p e ∧ p e≤1)
    (S:Finset β) (E:β→Finset α→Prop) :
    bernProb D p (fun G=>∃ i∈S,E i G) ≤ ∑ i∈S,bernProb D p (E i) := by
  unfold bernProb
  rw [Finset.sum_comm (s:=S) (t:=D.powerset)]
  apply Finset.sum_le_sum
  intro G hG
  have hm := bernMass_nonneg D G p (mem_powerset.mp hG) hp
  have hn (i:β) : 0≤ (if E i G then bernMass D G p else 0) := by split <;> positivity
  by_cases hx:∃i∈S,E i G
  · rw [if_pos hx]
    obtain ⟨i,hi,he⟩ := hx
    simpa only [if_pos he] using (Finset.single_le_sum (f:=fun i=>if E i G then bernMass D G p else 0) (fun j _=>hn j) hi)
  · rw [if_neg hx]
    exact Finset.sum_nonneg fun i _=>hn i

/-- Exact rational Chernoff/Markov step; z can depend on the slab and size. -/
theorem bernProb_mgf_le (D T:Finset α) (p:α→ℚ) (hT:T⊆D)
    (hp:∀e∈D,0≤p e ∧ p e≤1) (z:ℚ) (hz:1≤z) (t:ℕ) :
    bernProb D p (fun G=>t≤(G∩T).card) * z^t ≤
      ∏ e∈T,(1-p e+p e*z) := by
  rw [← bern_mgf D T p hT z]
  unfold bernProb
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro G hG
  have hn := bernMass_nonneg D G p (mem_powerset.mp hG) hp
  by_cases h:t≤(G∩T).card
  · rw [if_pos h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz h) hn
  · rw [if_neg h,zero_mul]
    exact mul_nonneg hn (pow_nonneg (by linarith) _)

theorem bernProb_count_ge (D T:Finset α) (p:α→ℚ) (hT:T⊆D)
    (hp:∀ e∈D,0≤p e ∧ p e≤1) (u:ℚ) (hu:∀ e∈T,p e≤u) (t:ℕ) :
    bernProb D p (fun G=>t≤(G∩T).card) ≤ (T.card.choose t:ℚ)*u^t := by
  calc
    _ ≤ bernProb D p (fun G=>∃ U∈T.powersetCard t,U⊆G) := by
      apply bernProb_mono D p hp
      intro G _ ht
      obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq ht
      exact ⟨U,mem_powersetCard.mpr ⟨fun x hx=>(mem_inter.mp (hU hx)).2,hc⟩,
          fun x hx=>(mem_inter.mp (hU hx)).1⟩
    _ ≤ ∑ U∈T.powersetCard t,bernProb D p (fun G=>U⊆G) :=
      bernProb_union D p hp (T.powersetCard t) (fun U G=>U⊆G)
    _ ≤ ∑ _U∈T.powersetCard t,u^t := by
      apply Finset.sum_le_sum
      intro U hU
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hU
      rw [bernProb_all D U p (hs.trans hT)]
      simpa only [Finset.prod_const,hc] using
        (Finset.prod_le_prod₀ (s:=U) (f:=p) (g:=fun _ => u)
           (fun e he=>(hp e (hT (hs he))).1) (fun e he=>hu e (hs he)))
    _ = _ := by simp [nsmul_eq_mul]

theorem bernProb_exists_good (D:Finset α) (p:α→ℚ) (hp:∀ e∈D,0≤p e ∧ p e≤1)
    (E:Finset α→Prop) (hlt:bernProb D p E<1) :
    ∃ G⊆D, 0<bernMass D G p ∧ ¬E G := by
  by_contra! h
  have heq : bernProb D p E = 1 := by
    rw [← bernMass_sum D p]
    apply Finset.sum_congr rfl
    intro G hG
    have hs := mem_powerset.mp hG
    have hn := bernMass_nonneg D G p hs hp
    by_cases he:E G
    · simp [he]
    · have hnot : ¬0<bernMass D G p := fun hpos=>he (h G hs hpos)
      simp [he,le_antisymm (le_of_not_gt hnot) hn]
  linarith

end ErdosSos1986.P7
