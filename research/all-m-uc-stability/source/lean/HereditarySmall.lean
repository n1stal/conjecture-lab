import HereditaryLarge

/-! Source-only density-doubling and exact restriction alternatives. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.Hered
open Finset EcclesDimensionFree EcclesDimensionFree.Elem
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A family of positive density at most 1/2+2η and small relative deficit
has a rare coordinate. Below 1/4+η, actual multi-element exchanges remove
one coordinate without decreasing any remaining coordinate's degree. -/
theorem rare_one (J : Finset α) (D : Family α) (hD : IsLower D)
    (hJ : support D J) (hpos : 0<D.card)
    (hdensity : 4096*D.card≤2050*2^J.card)
    (he : scale*deficit D≤D.card) :
    ∃ i∈J, 16*degree D i≤D.card := by
  classical
  have aux : ∀ n : ℕ, ∀ J : Finset α, J.card=n → ∀ D : Family α,
      IsLower D → support D J → 0<D.card →
      4096*D.card≤2050*2^n → scale*deficit D≤D.card →
      ∃ i∈J,16*degree D i≤D.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hn D hD hJ hpos htop he
      have hnpos : 0<n := by
        by_contra h
        have hzero : n=0 := by omega
        rw [hzero,pow_zero] at htop
        omega
      let M : ℕ := 2^n
      change 4096*D.card≤2050*M at htop
      have hm : D.card≤M := by omega
      have hE : 32768*deficit D≤D.card :=
        (Nat.mul_le_mul_right _ scale_ge).trans he
      have hMhalf : M=2*2^(n-1) := pow_half n hnpos
      by_cases hlo : 1025*M≤4096*D.card
      · by_cases hhalf : 2*D.card≤M
        · obtain ⟨i,hi,_,hd⟩ := large_localize J D hD hJ
            (by simpa [hn,M] using hlo) (by simpa [hn,M] using hhalf)
            (by rw [hn]; exact he.trans hm)
          exact ⟨i,hi,by omega⟩
        · let Z := dual J D
          have hZcard : Z.card+D.card=M := by
            simpa [Z,hn,M] using dual_card hJ
          have hZlo : 1025*M≤4096*Z.card := by omega
          have hZhi : 2*Z.card≤M := by omega
          have hZe : deficit Z=deficit D := dual_deficit hJ
          obtain ⟨i,hi,_,hd⟩ := large_localize J Z (dual_lower hD) (dual_support J D)
            (by simpa [hn,M] using hZlo) (by simpa [hn,M] using hZhi)
            (by rw [hn,hZe]; exact he.trans hm)
          have hd0 := dual_degree hJ hi
          have hic : (J.erase i).card=n-1 := by rw [Finset.card_erase_of_mem hi,hn]
          rw [hic] at hd0
          change degree D i+2^(n-1)=D.card+degree Z i at hd0
          exact ⟨i,hi,by omega⟩
      · have hhalf : D.card≤2^(n-1) := by omega
        obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image J (degree D)
          (Finset.card_pos.mp (by omega : 0<J.card))
        obtain ⟨G,hGl,hGJ,hGc,hGw,hGd⟩ := eliminate_coord J i hi D hD hJ
          (by simpa [hn] using hhalf)
        have hGe := deficit_noninc hGc hGw
        have hGe2 : scale*deficit G≤G.card := by
          rw [hGc]
          exact (Nat.mul_le_mul_left scale hGe).trans he
        have hc : (J.erase i).card=n-1 := by rw [Finset.card_erase_of_mem hi,hn]
        have hGtop : 4096*G.card≤2050*2^(n-1) := by omega
        obtain ⟨j,hj,hjd⟩ := ih (n-1) (by omega) (J.erase i) hc G hGl hGJ
          (by omega) hGtop hGe2
        have hne : j≠i := (Finset.mem_erase.mp hj).1
        have hdeg := hGd j hne
        exact ⟨j,(Finset.mem_erase.mp hj).2,by omega⟩
  exact aux _ J rfl D hD hJ hpos hdensity he

/-- Below the density cut a first eliminated minimum-degree coordinate
and the survivor supplied by rare_one are distinct rare coordinates in
the ORIGINAL downset, not merely in a shifted replacement. -/
theorem small_localize (J : Finset α) (D : Family α) (hD : IsLower D)
    (hJ : support D J) (hpos : 0<D.card)
    (hlo : 4096*D.card<1025*2^J.card)
    (he : scale*deficit D≤D.card) :
    ∃ i∈J, ∃ j∈J, j≠i ∧ degree D i≤degree D j ∧ 16*degree D j≤D.card := by
  classical
  have hnpos : 0<J.card := by
    by_contra h
    have hz : J.card=0 := by omega
    rw [hz,pow_zero] at hlo
    omega
  have hMhalf := pow_half J.card hnpos
  have hhalf : D.card≤2^(J.card-1) := by omega
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image J (degree D) (Finset.card_pos.mp hnpos)
  obtain ⟨G,hGl,hGJ,hGc,hGw,hGd⟩ := eliminate_coord J i hi D hD hJ hhalf
  have hGe := deficit_noninc hGc hGw
  have hGe2 : scale*deficit G≤G.card := by
    rw [hGc]
    exact (Nat.mul_le_mul_left scale hGe).trans he
  have hc : (J.erase i).card=J.card-1 := Finset.card_erase_of_mem hi
  have hGtop : 4096*G.card≤2050*2^(J.erase i).card := by rw [hc]; omega
  obtain ⟨j,hj,hjd⟩ := rare_one (J.erase i) G hGl hGJ (by omega) hGtop hGe2
  have hne := (Finset.mem_erase.mp hj).1
  have hjJ := (Finset.mem_erase.mp hj).2
  have hdeg := hGd j hne
  exact ⟨i,hi,j,hjJ,hne,hmin j hjJ,by omega⟩

def restricted (D : Family α) (J : Finset α) : Family α :=
  D.filter (fun A => A⊆J)

theorem restricted_lower {D : Family α} (hD : IsLower D) (J : Finset α) :
    IsLower (restricted D J) := by
  intro A ha X hx
  obtain ⟨hm,hsub⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hD A hm X hx,hx.trans hsub⟩

theorem restricted_support (D : Family α) (J : Finset α) :
    support (restricted D J) J := fun _ h => (Finset.mem_filter.mp h).2

theorem restricted_sub (D : Family α) (J : Finset α) :
    restricted D J⊆D := fun _ h => (Finset.mem_filter.mp h).1

theorem zero_restricted {D : Family α} {J : Finset α} (hJ : support D J) (i : α) :
    D.nonMemberSubfamily i=restricted D (J.erase i) := by
  ext A
  constructor
  · intro h
    obtain ⟨hm,ha⟩ := Finset.mem_nonMemberSubfamily.mp h
    exact Finset.mem_filter.mpr ⟨hm,(support_zero hJ i) _ h⟩
  · intro h
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp h
    exact Finset.mem_nonMemberSubfamily.mpr ⟨hm,fun hh=>(Finset.mem_erase.mp (hs hh)).1 rfl⟩

theorem restricted_iter {D : Family α} {J K : Finset α} (h : K⊆J) :
    restricted (restricted D J) K=restricted D K := by
  ext A
  constructor
  · intro hh
    obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,hk⟩
  · intro hh
    obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hk.trans h⟩,hk⟩

/-- Exact, dimension-reducing certificate: a restriction to a proper
origin subcube reduces the deficit by at least one quarter of the
number of omitted rows. -/
theorem paid_restriction (J : Finset α) (D : Family α) (hD : IsLower D)
    (hJ : support D J) (hpos : 0<D.card) (hhalf : 2*D.card≤2^J.card)
    (he : scale*deficit D≤D.card) :
    ∃ K⊂J, 4*deficit (restricted D K)+(D.card-(restricted D K).card)≤4*deficit D := by
  classical
  have hn : 0<J.card := by
    by_contra h
    have hz : J.card=0 := by omega
    rw [hz,pow_zero] at hhalf
    omega
  have hm : D.card≤2^J.card := by omega
  by_cases hlo : 1025*2^J.card≤4096*D.card
  · obtain ⟨i,hi,hd,_⟩ := large_localize J D hD hJ hlo hhalf (he.trans hm)
    by_cases hc0 : degree D i=0
    · have hzero : D.nonMemberSubfamily i=D := by
        apply Finset.eq_of_subset_of_card_le
        · exact fun _ h => (Finset.mem_nonMemberSubfamily.mp h).1
        · have hs := slices_card D i
          rw [degree_eq_upper] at hc0
          omega
      exact ⟨J.erase i,Finset.erase_ssubset hi,by rw [←zero_restricted hJ i,hzero]; omega⟩
    have hn2 : 2≤J.card := by
      by_contra h
      have h1 : J.card=1 := by omega
      rw [h1,pow_one] at hhalf
      have := degree_half hD i
      omega
    let c := D.card-2^(J.card-2)
    have hM := pow_quarter J.card hn2
    have hmc : D.card=2^(J.card-2)+c := by dsimp [c]; omega
    have hc : c≤2^(J.card-2) := by omega
    have hd' : 2*degree D i≤c := hd
    have hb := one_restriction hD i (J.card-2) c hmc hc hd'
    have hs := slices_card D i
    have hdeg := degree_eq_upper D i
    refine ⟨J.erase i,Finset.erase_ssubset hi,?_⟩
    rw [←zero_restricted hJ i]
    omega
  · obtain ⟨i,hi,j,hj,hne,hord,hrare⟩ :=
      small_localize J D hD hJ hpos (by omega) he
    let k := D.card.log2
    let c := D.card-2^k
    have hlow : 2^k≤D.card := Nat.log2_self_le (by omega)
    have hupper : D.card<2^(k+1) := Nat.lt_log2_self
    rw [pow_succ] at hupper
    have hmc : D.card=2^k+c := by dsimp [c]; omega
    have hc : c≤2^k := by omega
    by_cases hd : 2*degree D i≤c
    · have hb := one_restriction hD i k c hmc hc hd
      have hs := slices_card D i
      have hdeg := degree_eq_upper D i
      refine ⟨J.erase i,Finset.erase_ssubset hi,?_⟩
      rw [←zero_restricted hJ i]
      omega
    · have hb := two_restriction hD hne k c hmc hc hord hrare (by omega)
      have hsub : (J.erase i).erase j⊂J := by
        apply Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _)
          (Finset.erase_ssubset hi)
      refine ⟨(J.erase i).erase j,hsub,?_⟩
      rw [←restricted_iter (D:=D) (Finset.erase_subset j (J.erase i)),←zero_restricted hJ i,
        ←zero_restricted (support_zero hJ i) j]
      exact hb

#print axioms paid_restriction
end
end UCSizeStability.Hered

