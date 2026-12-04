import HereditaryBalance
import HereditaryDual
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Source-only large-density localization. All bounds are integer scaled;
the huge cutoff is never evaluated by a numerical tactic. -/
set_option exponentiation.threshold 65536
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.Hered
open Finset EcclesDimensionFree EcclesDimensionFree.Elem
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

def scale : ℕ := 2^32769

theorem scale_ge : 32768 ≤ scale := by
  change 2^15 ≤ 2^32769
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem scale_pos : 0 < scale := by
  have := scale_ge
  omega

theorem support_card_le {D : Family α} {J : Finset α} (h : support D J) :
    D.card ≤ 2^J.card := by
  have hs : D ⊆ J.powerset := fun A ha => Finset.mem_powerset.mpr (h A ha)
  simpa only [Finset.card_powerset] using Finset.card_le_card hs

theorem support_zero {D : Family α} {J : Finset α} (h : support D J) (i : α) :
    support (D.nonMemberSubfamily i) (J.erase i) := by
  intro A ha x hx
  obtain ⟨hm,hn⟩ := Finset.mem_nonMemberSubfamily.mp ha
  exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hx), h A hm hx⟩

theorem support_one {D : Family α} {J : Finset α} (h : support D J) (i : α) :
    support (D.memberSubfamily i) (J.erase i) := by
  intro A ha x hx
  obtain ⟨hm,hn⟩ := Finset.mem_memberSubfamily.mp ha
  exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hx), h _ hm (Finset.mem_insert_of_mem hx)⟩

theorem degree_mono {D G : Family α} (h : D ⊆ G) (i : α) : degree D i ≤ degree G i := by
  unfold degree
  apply Finset.card_le_card
  intro A ha
  exact Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩

theorem sum_degree {D : Family α} {J : Finset α} (h : support D J) :
    ∑ i ∈ J, degree D i = weight D := by
  classical
  unfold degree weight
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A ha
  rw [←Finset.card_filter]
  have he : J.filter (fun i => i ∈ A) = A := by
    ext i
    exact ⟨fun hi => (Finset.mem_filter.mp hi).2,
      fun hi => Finset.mem_filter.mpr ⟨h A ha hi,hi⟩⟩
  rw [he]

theorem sum_pivots {D : Family α} {J : Finset α}
    (hD : IsLower D) (hJ : support D J) :
    (∑ i ∈ J, (pivots D i).card) + 2 * weight D = J.card * D.card := by
  have h := Finset.sum_congr (rfl : J=J) (fun i (_ : i∈J) => pivots_card hD i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sum_degree hJ] at h
  simpa [Nat.mul_comm] using h

theorem deficit_noninc {D G : Family α} (hc : G.card = D.card)
    (hw : weight D ≤ weight G) : deficit G ≤ deficit D := by
  unfold deficit
  rw [hc]
  omega

theorem pow_quarter (n : ℕ) (hn : 2 ≤ n) : 2^n = 4*2^(n-2) := by
  calc
    2^n = 2^(n-2+2) := by rw [show n-2+2=n by omega]
    _ = 4*2^(n-2) := by rw [pow_add]; simp [Nat.mul_comm]

theorem pow_half (n : ℕ) (hn : 0 < n) : 2^n = 2*2^(n-1) := by
  calc
    2^n = 2^(n-1+1) := by rw [show n-1+1=n by omega]
    _ = 2*2^(n-1) := by rw [pow_add]; simp [Nat.mul_comm]

/-- Exact edge-optimal downsets in a half cube have an unused coordinate.
This is needed only for the bounded-dimension base of the stability proof. -/
theorem exact_missing (J : Finset α) (D : Family α) (hD : IsLower D)
    (hJ : support D J) (hpos : 0 < D.card) (hhalf : 2*D.card ≤ 2^J.card)
    (hE : deficit D = 0) : ∃ i ∈ J, degree D i = 0 := by
  classical
  have aux : ∀ n : ℕ, ∀ J : Finset α, J.card=n → ∀ D : Family α,
      IsLower D → support D J → 0 < D.card → 2*D.card ≤ 2^n →
      deficit D = 0 → ∃ i ∈ J, degree D i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hn D hD hJ hp hh hE
      have hnpos : 0 < n := by
        by_contra hz
        have hn0 : n=0 := by omega
        rw [hn0,pow_zero] at hh
        omega
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<J.card)
      by_cases hb0 : degree D i = 0
      · exact ⟨i,hi,hb0⟩
      have h2 : 2 ≤ n := by
        by_contra hnot
        have h1 : n=1 := by omega
        rw [h1,pow_one] at hh
        have := degree_half hD i
        omega
      let L := D.nonMemberSubfamily i
      let U := D.memberSubfamily i
      have hnested : U ⊆ L := nested_upper hD i
      have hle := Finset.card_le_card hnested
      have hs : L.card+U.card=D.card := slices_card D i
      have hd : degree D i=U.card := degree_eq_upper D i
      have hsplit := deficit_slices hD i
      change deficit D=deficit L+deficit U+(W D.card-(W L.card+W U.card+degree D i)) at hsplit
      have hq := pow_quarter n h2
      have ha : L.card ≤ 2^(n-2) := by
        by_contra hnot
        have hgap := above_power_split (n-2) L.card U.card (by omega) (by omega)
        rw [hs] at hgap
        have hmin : 0 < min (L.card-2^(n-2)) U.card := by
          rw [Nat.min_def]
          split <;> omega
        omega
      have hJc : (J.erase i).card=n-1 := by rw [Finset.card_erase_of_mem hi,hn]
      have hpow : 2^(n-1)=2*2^(n-2) := by
        have h := pow_half (n-1) (by omega)
        rw [show n-1-1=n-2 by omega] at h
        exact h
      have hLpos : 0<L.card := by omega
      obtain ⟨j,hj,hjzero⟩ := ih (n-1) (by omega) (J.erase i) hJc L
        (lower_zero hD i) (support_zero hJ i) hLpos (by omega) (by omega)
      have hjne : j≠i := (Finset.mem_erase.mp hj).1
      have hdeg := degree_slices D hjne
      change degree D j=degree L j+degree U j at hdeg
      have hdu := degree_mono hnested j
      exact ⟨j,(Finset.mem_erase.mp hj).2,by omega⟩
  exact aux _ J rfl D hD hJ hpos hhalf hE

/-- Large density: one coordinate has degree paid by lost deficit, with
the relevant binary remainder determined in the original ground. -/
theorem large_localize (J : Finset α) (D : Family α) (hD : IsLower D)
    (hJ : support D J) (hlo : 1025*2^J.card ≤ 4096*D.card)
    (hhi : 2*D.card ≤ 2^J.card) (hsmall : scale*deficit D ≤ 2^J.card) :
    ∃ i ∈ J, 2*degree D i ≤ D.card - 2^(J.card-2) ∧ degree D i ≤ deficit D := by
  classical
  have aux : ∀ n : ℕ, ∀ J : Finset α, J.card=n → ∀ D : Family α,
      IsLower D → support D J → 1025*2^n ≤ 4096*D.card →
      2*D.card ≤ 2^n → scale*deficit D ≤ 2^n →
      ∃ i ∈ J, 2*degree D i ≤ D.card-2^(n-2) ∧ degree D i ≤ deficit D := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hn D hD hJ hlo hhi he
      let M : ℕ := 2^n
      have hMpos : 0<M := Nat.two_pow_pos n
      change 1025*M≤4096*D.card at hlo
      change 2*D.card≤M at hhi
      change scale*deficit D≤M at he
      have hmpos : 0<D.card := by omega
      by_cases hnsmall : n≤32768
      · have hMlt : M < scale := by
          unfold M scale
          exact Nat.pow_lt_pow_right (by decide) (by omega)
        have hE0 : deficit D=0 := by
          by_contra hz
          have hm := Nat.mul_le_mul_left scale (show 1≤deficit D by omega)
          rw [Nat.mul_one] at hm
          omega
        obtain ⟨i,hi,hiz⟩ := exact_missing J D hD hJ hmpos (by simpa [hn,M] using hhi) hE0
        exact ⟨i,hi,by omega,by omega⟩
      have hnlarge : 32768<n := by omega
      have hMquarter : M=4*2^(n-2) := pow_quarter n (by omega)
      let c := D.card-2^(n-2)
      have hc0 : 2^(n-2) ≤ D.card := by omega
      have hcm : D.card=2^(n-2)+c := by dsimp [c]; omega
      have hc : c≤2^(n-2) := by omega
      have hcb : M≤4096*c := by omega
      have hEbound : 32768*deficit D≤M :=
        (Nat.mul_le_mul_right _ scale_ge).trans he
      have hMlarge : 32768≤M := by
        change 2^15 ≤ 2^n
        exact Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image J
        (fun i => (pivots D i).card) (Finset.card_pos.mp (by omega : 0<J.card))
      have hsum := sum_pivots hD hJ
      have hsummin : J.card*(pivots D j).card≤∑ i∈J,(pivots D i).card := by
        calc
          J.card*(pivots D j).card = ∑ _i∈J,(pivots D j).card := by simp [Nat.mul_comm]
          _≤_ := Finset.sum_le_sum hmin
      have hbd := colex_boundary n D.card (by omega)
      change n*D.card≤2*W D.card+M at hbd
      have hwt := weight_add_deficit hD
      have hpbound : 32768*(pivots D j).card≤2*M := by
        have hh := Nat.mul_le_mul_right (pivots D j).card (show 32768≤n by omega)
        rw [hn] at hsum hsummin
        omega
      obtain ⟨F,hFl,hFJ,hFc,hFw,hFd,hFs⟩ := stabilize_towards J j hj D hD hJ
      have hhalfF := degree_half hFl j
      have hp0 := pivots_card hD j
      have hmoves : 32768*(D\F).card≤M := by
        have hp := Nat.mul_le_mul_left 32768
          (show 2*(D\F).card≤(pivots D j).card by omega)
        omega
      obtain ⟨G,hGl,hGJ,hGc,hGw,hGp⟩ := balance_pivots J j hj F hFl hFJ hFs
      have hGm : G.card=D.card := hGc.trans hFc
      have hFGmiss : (F\G).card≤deficit D := by
        have hGwt := weight_add_deficit hGl
        rw [hGm] at hGwt
        omega
      have hDGmiss : (D\G).card≤(D\F).card+deficit D :=
        (missing_triangle D F G).trans (by omega)
      have hGE : deficit G≤deficit D := deficit_noninc hGm (by omega)
      let L := G.nonMemberSubfamily j
      let U := G.memberSubfamily j
      have hnest : U⊆L := nested_upper hGl j
      have hle := Finset.card_le_card hnest
      have hLU : L.card+U.card=D.card := (slices_card G j).trans hGm
      have hpc : (pivots G j).card+2*degree G j=G.card := pivots_card hGl j
      rw [degree_eq_upper] at hpc
      change (pivots G j).card+2*U.card=G.card at hpc
      have hadj : L.card≤U.card+1 := by omega
      have hsplit : deficit G=deficit L+deficit U := adjacent_deficit hGl j hadj
      have hjc : (J.erase j).card=n-1 := by rw [Finset.card_erase_of_mem hj,hn]
      have hMhalf : M=2*2^(n-1) := pow_half n (by omega)
      have hMden : 2^(n-1)=4096*2^(n-13) := by
        calc
          2^(n-1)=2^(n-13+12) := by rw [show n-13+12=n-1 by omega]
          _=4096*2^(n-13) := by rw [pow_add]; simp [Nat.mul_comm]
      have hLlo : 1025*2^(n-1)≤4096*L.card := by omega
      have hUlo : 1025*2^(n-1)≤4096*U.card := by omega
      have hLhi : 2*L.card≤2^(n-1) := by omega
      have hUhi : 2*U.card≤2^(n-1) := by omega
      have hx : ∃ i∈J.erase j, degree G i≤deficit D+1 := by
        rcases le_total (deficit L) (deficit U) with h | h
        · have hm := Nat.mul_le_mul_left scale
            (show 2*deficit L≤deficit D by omega)
          have hmul : scale*(2*deficit L)=2*(scale*deficit L) := by
            rw [Nat.mul_left_comm]
          rw [hmul] at hm
          obtain ⟨i,hi,_,hdi⟩ := ih (n-1) (by omega) (J.erase j) hjc L
            (lower_zero hGl j) (support_zero hGJ j) hLlo hLhi (by omega)
          have hne := (Finset.mem_erase.mp hi).1
          have hdeg := degree_slices G hne
          change degree G i=degree L i+degree U i at hdeg
          have hdu := degree_mono hnest i
          exact ⟨i,hi,by omega⟩
        · have hm := Nat.mul_le_mul_left scale
            (show 2*deficit U≤deficit D by omega)
          have hmul : scale*(2*deficit U)=2*(scale*deficit U) := by
            rw [Nat.mul_left_comm]
          rw [hmul] at hm
          obtain ⟨i,hi,_,hdi⟩ := ih (n-1) (by omega) (J.erase j) hjc U
            (lower_one hGl j) (support_one hGJ j) hUlo hUhi (by omega)
          have hne := (Finset.mem_erase.mp hi).1
          have hdeg := degree_slices G hne
          change degree G i=degree L i+degree U i at hdeg
          have hdl := degree_le_add_missing L U i
          have hdiff : (L\U).card≤1 := by
            change (G.nonMemberSubfamily j\G.memberSubfamily j).card≤1
            rw [←pivots_eq]
            exact hGp
          exact ⟨i,hi,by omega⟩
      obtain ⟨i,hi,hdi⟩ := hx
      have hdi0 := degree_le_add_missing D G i
      have hgood : 2*degree D i≤c := by omega
      have hboot := one_restriction hD i (n-2) c hcm hc hgood
      exact ⟨i,(Finset.mem_erase.mp hi).2,hgood,by omega⟩
  simpa using aux _ J rfl D hD hJ hlo hhi hsmall

#print axioms large_localize
end
end UCSizeStability.Hered

