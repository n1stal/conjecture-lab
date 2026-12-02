module
public import Solution
public import Mathlib.Combinatorics.Matroid.Dual
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [CharZero K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

/-- Complementary bases have complementary weights. -/
theorem dual_baseSums (M : Matroid E) (hE : M.E=univ) (w : E→G) :
    matroidBaseSums M✶ w = (matroidBaseSums M w).image (fun s => (∑ e:E,w e)-s) := by
  classical
  ext s
  rw [mem_matroidBaseSums, Finset.mem_image]
  constructor
  · rintro ⟨B,hB,hs⟩
    have hdual := hB.compl_isBase_of_dual
    rw [hE] at hdual
    refine ⟨∑ e∈Bᶜ,w e, (mem_matroidBaseSums M w _).mpr ⟨Bᶜ,by simpa [Set.compl_eq_univ_sdiff] using hdual,rfl⟩,?_⟩
    rw [←hs]
    have hsum := Finset.sum_add_sum_compl B w
    rw [←hsum]
    abel
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨B,hB,hr⟩ := (mem_matroidBaseSums M w _).mp ht
    have hdual := hB.compl_isBase_dual
    rw [hE] at hdual
    refine ⟨Bᶜ,by simpa [Set.compl_eq_univ_sdiff] using hdual,?_⟩
    rw [←hr,←Finset.sum_add_sum_compl B w]
    abel

/-- Translation followed by negation preserves the stabilizer. -/
theorem stab_reflect (S : Finset G) (a:G) : weightStab (S.image (fun s=>a-s)) = weightStab S := by
  classical
  ext h
  constructor
  · intro hh
    apply inclusion_mem_weightStab
    intro s hs
    have hneg : -h∈weightStab (S.image (fun s=>a-s)) := (weightStab _).neg_mem hh
    have hx := ((mem_weightStab _ _).mp hneg (a-s)).mp (Finset.mem_image_of_mem _ hs)
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hx
    have ht' : t=h+s := by
      calc
        t = a-(a-t) := by abel
        _ = a-(-h+(a-s)) := by rw [he]
        _ = h+s := by abel
    rwa [←ht']
  · intro hh
    apply inclusion_mem_weightStab
    intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    have hneg : -h∈weightStab S := (weightStab _).neg_mem hh
    have hx := ((mem_weightStab _ _).mp hneg t).mp ht
    exact Finset.mem_image.mpr ⟨-h+t,hx,by abel⟩

/-- Missing zero remains missing in the stabilizer quotient. -/
theorem quotient_zero_absent (S:Finset G) (h0:0∉S) :
    0∉S.image (QuotientAddGroup.mk' (weightStab S)) := by
  intro hq
  obtain ⟨s,hs,h⟩ := Finset.mem_image.mp hq
  have hmem := (QuotientAddGroup.eq_zero_iff _).mp h
  apply h0
  apply ((mem_weightStab S s).mp hmem 0).mpr
  simpa using hs

theorem deficit_lt (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤)
    (hproper:(matroidBaseSums M w).card < Fintype.card G) :
    cosetRankSum M w (weightStab (matroidBaseSums M w)) < M.eRank.toNat+Fintype.card G := by
  classical
  let S := matroidBaseSums M w
  let H := weightStab S
  have hb := schrijver_seymour_representable M v w h hV (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0))
  change S.card < _ at hproper
  change Nat.card H*(1+cosetRankSum M w H-M.eRank.toNat) ≤ S.card at hb
  have hp : 0 < Nat.card H := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  change cosetRankSum M w H < M.eRank.toNat+Fintype.card G
  by_contra hbad
  push Not at hbad
  have hd : Fintype.card G ≤ 1+cosetRankSum M w H-M.eRank.toNat := by omega
  have hm := Nat.mul_le_mul (show 1≤Nat.card H by omega) hd
  simp only [one_mul] at hm
  omega

end DeterminantalKneser
