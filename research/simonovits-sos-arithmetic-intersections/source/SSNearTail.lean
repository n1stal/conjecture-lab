module
public import SSNearBand
@[expose] public section

namespace SimonovitsSos
open Finset
open scoped Classical
namespace NearModel

/-- Exact geometric summation of high-size bands by induction on n+1-h. -/
lemma near_large_tail_aux (n : ℕ) : ∀ t h : ℕ, n+1-h=t → 64≤h → 8∣h →
    ∀ G : Finset (Finset ℕ), ∀ M : NearModel G, Admissible n G →
    (∀ S∈G,h≤S.card) → h*G.card≤400*n*n := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h ht hh hmod G M hG hlo
    by_cases hn : n<h
    · have he : G=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hS
        have hcard:=row_card hG hS
        have hlow:=hlo S hS
        omega
      simp [he]
    · let G1:=G.filter (fun S=>S.card<2*h)
      let G2:=G.filter (fun S=>2*h≤S.card)
      have hG1sub : G1⊆G := Finset.filter_subset _ _
      have hG2sub : G2⊆G := Finset.filter_subset _ _
      let M1:=M.restrict hG1sub
      let M2:=M.restrict hG2sub
      have hG1 : Admissible n G1 := subfamily hG hG1sub
      have hG2 : Admissible n G2 := subfamily hG hG2sub
      have hband : InBand G1 h := by
        intro S hS
        exact ⟨hlo S (hG1sub hS),(Finset.mem_filter.mp hS).2⟩
      have h1 := M1.near_band_large hG1 hh hmod hband
      have hnew : n+1-2*h<t := by omega
      have hnewmod : 8∣2*h := by
        obtain ⟨k,hk⟩:=hmod
        refine ⟨2*k,by rw [hk];ring⟩
      have h2 := ih (n+1-2*h) hnew (2*h) rfl (by omega) hnewmod G2 M2 hG2
        (fun S hS=>(Finset.mem_filter.mp hS).2)
      have hsum : G1.card+G2.card=G.card := by
        simpa [G1,G2,Nat.not_lt] using Finset.card_filter_add_card_filter_not
          (s:=G) (fun S=>S.card<2*h)
      rw [←hsum,Nat.mul_add]
      have h2' : 2*(h*G2.card)≤400*(n*n) := by simpa [Nat.mul_assoc] using h2
      have h1' : h*G1.card≤200*(n*n) := by simpa [Nat.mul_assoc] using h1
      change h*G1.card+h*G2.card≤400*n*n
      rw [Nat.mul_assoc]
      omega

lemma near_large_tail {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hlo : ∀ S∈G,h≤S.card) :
    h*G.card≤400*n*n := near_large_tail_aux n (n+1-h) h rfl hh hmod G M hG hlo

/-- Exact geometric summation of low-size bands all hitting a common reference. -/
lemma near_small_prefix (n : ℕ) (R : Finset ℕ) : ∀ j : ℕ,
    ∀ G : Finset (Finset ℕ), ∀ M : NearModel G, Admissible n G →
    (∀ S∈G,(M.P S∩R).Nonempty) → (∀ S∈G,R.card≤S.card) → 128≤R.card →
    (∀ S∈G,S.card<128*2^j) → G.card≤900*n*(128*2^j) := by
  intro j
  induction j with
  | zero =>
    intro G M hG hhit hmin hr hhi
    have he : G=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      have h1:=hmin S hS
      have h2:=hhi S hS
      simp at h2
      omega
    simp [he]
  | succ j ih =>
    intro G M hG hhit hmin hr hhi
    let h:=128*2^j
    have hh : 64≤h := by have hp:=Nat.two_pow_pos j;dsimp [h];omega
    have hmod : 8∣h := ⟨16*2^j,by dsimp [h];ring⟩
    have hpow : 128*2^(j+1)=2*h := by dsimp [h];rw [Nat.pow_succ];ring
    let G1:=G.filter (fun S=>S.card<h)
    let G2:=G.filter (fun S=>h≤S.card)
    have hG1sub : G1⊆G := Finset.filter_subset _ _
    have hG2sub : G2⊆G := Finset.filter_subset _ _
    let M1:=M.restrict hG1sub
    let M2:=M.restrict hG2sub
    have hG1 : Admissible n G1 := subfamily hG hG1sub
    have hG2 : Admissible n G2 := subfamily hG hG2sub
    have h1 : G1.card≤900*n*h := ih G1 M1 hG1 (fun S hS=>hhit S (hG1sub hS))
      (fun S hS=>hmin S (hG1sub hS)) hr (fun S hS=>(Finset.mem_filter.mp hS).2)
    have hband : InBand G2 h := by
      intro S hS
      refine ⟨(Finset.mem_filter.mp hS).2,?_⟩
      have hhi' := hhi S (hG2sub hS)
      rwa [hpow] at hhi'
    have h2 := M2.near_band_small hG2 hh hmod hband R (fun S hS=>hhit S (hG2sub hS))
      (fun S hS=>hmin S (hG2sub hS))
    have hsum : G1.card+G2.card=G.card := by
      simpa [G1,G2,Nat.not_lt] using Finset.card_filter_add_card_filter_not
        (s:=G) (fun S=>S.card<h)
    rw [←hsum,hpow]
    calc
      G1.card+G2.card≤900*n*h+900*n*h := Nat.add_le_add h1 h2
      _=900*n*(2*h) := by ring

lemma power_prefix_ceiling (X : ℕ) : ∃ j : ℕ, X<128*2^j ∧ 128*2^j≤256*(X+1) := by
  have he : ∃ j : ℕ, X<128*2^j := by
    refine ⟨X,?_⟩
    have h:=X.lt_two_pow_self
    omega
  let j:=Nat.find he
  have hj : X<128*2^j := Nat.find_spec he
  refine ⟨j,hj,?_⟩
  cases hj0 : j with
  | zero => simp;omega
  | succ k =>
    have hklt : k<j := by omega
    change k<Nat.find he at hklt
    have hk : ¬ X<128*2^k := Nat.find_min he hklt
    rw [Nat.pow_succ]
    have hk' : 128*2^k≤X := Nat.le_of_not_gt hk
    omega

lemma near_small_total {n : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (R : Finset ℕ)
    (hhits : ∀ S∈G,(M.P S∩R).Nonempty) (hmin : ∀ S∈G,R.card≤S.card)
    (hr : 128≤R.card) (hsmall : ∀ S∈G,S.card<n.sqrt) :
    G.card≤230400*n*(n.sqrt+1) := by
  obtain ⟨j,hj,hj'⟩:=power_prefix_ceiling n.sqrt
  have h:=near_small_prefix n R j G M hG hhits hmin hr
    (fun S hS=>(hsmall S hS).trans hj)
  calc
    G.card≤900*n*(128*2^j) := h
    _≤900*n*(256*(n.sqrt+1)) := Nat.mul_le_mul_left _ hj'
    _=230400*n*(n.sqrt+1) := by ring

lemma near_large_total {n : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hlarge : ∀ S∈G,n.sqrt≤S.card)
    (hmin : ∀ S∈G,128≤S.card) : G.card≤800*n*(n.sqrt+1) := by
  let h:=if 64≤n.sqrt then 8*(n.sqrt/8) else 64
  have hh : 64≤h := by unfold h;split <;> omega
  have hd : 8∣h := by unfold h;split <;> simp
  have hlo : ∀ S∈G,h≤S.card := by
    intro S hS
    have h1:=hlarge S hS
    have h2:=hmin S hS
    unfold h
    split <;> omega
  have hs : n.sqrt+1≤2*h := by unfold h;split <;> omega
  have hn : n≤2*h*(n.sqrt+1) := (Nat.lt_succ_sqrt n).le.trans (by
    simpa [Nat.succ_eq_add_one,Nat.mul_comm] using Nat.mul_le_mul_right (n.sqrt+1) hs)
  have ht:=M.near_large_tail hG hh hd hlo
  have hm:=Nat.mul_le_mul_left (400*n) hn
  have hmul : h*G.card≤h*(800*n*(n.sqrt+1)) := by
    calc
      h*G.card≤400*n*n := ht
      _≤400*n*(2*h*(n.sqrt+1)) := hm
      _=h*(800*n*(n.sqrt+1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end NearModel
end SimonovitsSos
