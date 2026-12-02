module

public import AwanCounting

@[expose] public section

open Finset
open scoped Topology
namespace Awan
def expand (A : Finset ℕ) (w : Weight A) : Multiset ℕ :=
  ∑ a : ↥A, Multiset.replicate (w a) (a : ℕ)

theorem expand_count (A : Finset ℕ) (w : Weight A) (x : ℕ) :
    (expand A w).count x = if hx:x∈A then (w ⟨x,hx⟩ : ℕ) else 0 := by
  classical
  unfold expand
  rw [Multiset.count_sum']
  by_cases hx:x∈A
  · simp only [dite_eq_left hx]
    rw [sum_eq_single ⟨x,hx⟩]
    · simp
    · intro b _ hne
      have h : (b:ℕ)≠x := fun he => hne (Subtype.ext he)
      simp [Multiset.count_replicate,h]
    · simp
  · simp only [dite_eq_right hx]
    apply sum_eq_zero
    intro a _
    have h : (a:ℕ)≠x := fun he => hx (he ▸ a.property)
    simp [Multiset.count_replicate,h]

theorem expand_support (A : Finset ℕ) (w : Weight A) : (expand A w).toFinset⊆A := by
  intro x hx
  by_contra hn
  have hc := expand_count A w x
  rw [dite_eq_right hn] at hc
  have hh := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  omega

theorem expand_card (A:Finset ℕ) (w:Weight A) : (expand A w).card=∑ a, (w a:ℕ) := by
  simp [expand,Multiset.card_sum]

theorem expand_sum (A:Finset ℕ) (w:Weight A) : (expand A w).sum=∑ a, (w a:ℕ)*(a:ℕ) := by
  change Multiset.sumAddMonoidHom (expand A w)=_
  rw [expand,map_sum]
  simp [Multiset.sum_replicate]

def sourceMap (v : Σ A:Finset ℕ, Weight A) : Config := (v.1,expand v.1 v.2)

theorem sourceMap_inj : Function.Injective sourceMap := by
  rintro ⟨A,w⟩ ⟨B,v⟩ h
  have hh : A=B := congrArg Prod.fst h
  subst B
  have hM : expand A w = expand A v := congrArg Prod.snd h
  have hw : w=v := by
    funext a
    apply Fin.ext
    have hc := congrArg (Multiset.count (a:ℕ)) hM
    simpa [expand_count,a.property] using hc
  subst v
  rfl

theorem source_image (q:ℕ) : (source q).image sourceMap = configs q := by
  ext p
  constructor
  · intro hp
    obtain ⟨⟨A,w⟩,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨hA,hw⟩ := mem_sigma.mp hv
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hA
    have hh := mem_filter.mp hw
    have hh' := mem_filter.mp hh.1
    exact mem_configs.mpr ⟨hSub,hCard, (expand_card A w).trans hh'.2,
      expand_support A w,(expand_sum A w).trans hh.2⟩
  · rintro hp
    rcases p with ⟨A,M⟩
    obtain ⟨hSub,hAc,hMc,hMs,hSum⟩ := mem_configs.mp hp
    change M.card=3 at hMc
    change M.toFinset⊆A at hMs
    let w : Weight A := fun a => ⟨M.count (a:ℕ),by
      have hh:=Multiset.count_le_card (a:ℕ) M
      omega⟩
    have hM : expand A w = M := by
      apply Multiset.ext.mpr
      intro x
      rw [expand_count]
      by_cases hx:x∈A
      · simp [hx,w]
      · rw [dite_eq_right hx]
        by_contra hn
        have hh : 0<M.count x := by omega
        exact hx (hMs (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hh)))
    refine mem_image.mpr ⟨⟨A,w⟩,?_,?_⟩
    · apply mem_sigma.mpr
      refine ⟨mem_powersetCard.mpr ⟨hSub,hAc⟩,mem_filter.mpr ⟨?_,?_⟩⟩
      · apply mem_filter.mpr
        exact ⟨mem_univ _,(expand_card A w).symm.trans (congrArg Multiset.card hM |>.trans hMc)⟩
      · exact (expand_sum A w).symm.trans (congrArg Multiset.sum hM |>.trans hSum)
    · exact Prod.ext rfl hM

theorem source_count (q:ℕ) : (source q).card = nu q := by
  rw [nu,←source_image,card_image_of_injective _ sourceMap_inj]

theorem question4_source_false :
    ¬ ∃ L:ℝ, ∀ ε:ℝ, 0<ε → ∃ N:ℕ, ∀ q≥N,
      |((source q).card:ℝ)/(q:ℝ)^2-L|<ε := by
  simpa only [source_count,scaled] using question4_false

#print axioms question4_source_false

theorem question4_no_limit :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun q : ℕ => ((source q).card : ℝ) / (q : ℝ)^2)
      Filter.atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  exact question4_source_false ⟨L,by simpa only [Real.dist_eq] using (Metric.tendsto_atTop.mp hL)⟩

#print axioms question4_no_limit
end Awan
