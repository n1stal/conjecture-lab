module
public import SSCycleCodeBase
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical
private abbrev CWord (L : ℕ) := Fin L → Fin 4096

private noncomputable def agree {L} (w z : CWord L) : Finset (Fin L) :=
  univ.filter (fun x=>w x = z x)

private lemma agree_comm {L} (w z : CWord L) : agree w z = agree z w := by
  ext i
  simp [agree,eq_comm]

private noncomputable def ball {L} (k : ℕ) (w : CWord L) : Finset (CWord L) :=
  univ.filter (fun z => k≤(agree w z).card)

private noncomputable def cylinder {L} (w : CWord L) (T : Finset (Fin L)) :
    Finset (CWord L) := univ.filter (fun z=>∀x∈T,z x=w x)

private lemma cylinder_card {L} (w : CWord L) (T : Finset (Fin L)) :
    (cylinder w T).card ≤ 4096^(L-T.card) := by
  classical
  let S := cylinder w T
  let f : S→({x : Fin L // x∉T}→Fin 4096) := fun z x=>z.val x.val
  have h : Function.Injective f := by
    intro z u he
    apply Subtype.ext
    funext x
    by_cases hx : x∈T
    · have hz := (mem_filter.mp z.property).2 x hx
      have hu := (mem_filter.mp u.property).2 x hx
      exact hz.trans hu.symm
    · exact congrFun he ⟨x,hx⟩
  have hk := Fintype.card_le_of_injective f h
  simpa [S,Fintype.card_fun,Fintype.card_subtype_compl] using hk

private lemma ball_bound {L} (k : ℕ) (w : CWord L) :
    (ball k w).card ≤ 2^L * 4096^(L-k) := by
  classical
  let Ts := (univ : Finset (Fin L)).powersetCard k
  have hsub : ball k w ⊆ Ts.biUnion (cylinder w) := by
    intro z hz
    obtain ⟨T,ht,hk⟩ := Finset.exists_subset_card_eq (mem_filter.mp hz).2
    apply mem_biUnion.mpr
    refine ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hk⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro x hx
    exact ((mem_filter.mp (ht hx)).2).symm
  have hc : Ts.card≤2^L := by
    have hs : Ts ⊆ (univ : Finset (Fin L)).powerset := by
      intro t ht
      exact mem_powerset.mpr (mem_powersetCard.mp ht).1
    simpa using Finset.card_le_card hs
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ Ts.card * 4096^(L-k) := card_biUnion_le_card_mul _ _ _ (by
      intro T hT
      simpa [(mem_powersetCard.mp hT).2] using cylinder_card w T)
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private def CSeparated {L} (k : ℕ) (C : Finset (CWord L)) : Prop :=
  ∀x∈C,∀y∈C,x≠y→(agree x y).card<k

private lemma word_pack (k : ℕ) (hk : 0<k) :
    ∃ C : Finset (CWord (4*k)),CSeparated k C ∧ 2^(2*(4*k))≤C.card := by
  classical
  let L := 4*k
  let X := (univ : Finset (CWord L)).powerset.filter (CSeparated k)
  have hx : X.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [CSeparated]⟩⟩
  obtain ⟨C,hC,hmax⟩ := X.exists_max_image Finset.card hx
  have hsep := (mem_filter.mp hC).2
  have hcover : (univ : Finset (CWord L)) ⊆ C.biUnion (ball k) := by
    intro z _
    by_contra hn
    have haway (y) (hy:y∈C) : (agree y z).card<k := by
      by_contra hx'
      exact hn (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    have hz : z∉C := by
      intro hz
      have h := haway z hz
      simp [agree,L] at h
      omega
    have hnew : CSeparated k (insert z C) := by
      rintro x hx y hy hne
      rcases mem_insert.mp hx with ex|hxC
      · rcases mem_insert.mp hy with ey|hyC
        · exact (hne (ex.trans ey.symm)).elim
        · rw [ex,agree_comm]
          exact haway y hyC
      · rcases mem_insert.mp hy with ey|hyC
        · rw [ey]
          exact haway x hxC
        · exact hsep x hxC y hyC hne
    have hinc := hmax (insert z C) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hnew⟩)
    simp [hz] at hinc
  let b := 2^L * 4096^(L-k)
  have hw : (4096:ℕ)^L ≤ C.card*b := by
    have h1 := Finset.card_le_card hcover
    have h2 := card_biUnion_le_card_mul C (ball k) b (fun x _=>ball_bound k x)
    simpa [CWord,Fintype.card_fun] using h1.trans h2
  have he : 2^(2*L)*b = (4096:ℕ)^L := by
    have hQ : (4096:ℕ)=2^12 := by decide
    dsimp [b]
    rw [hQ,←pow_mul,←pow_mul,←pow_add,←pow_add]
    congr 1
    dsimp [L]
    omega
  rw [←he] at hw
  exact ⟨C,hsep,Nat.le_of_mul_le_mul_right hw (by dsimp [b]; positivity)⟩

/-- A direct finite greedy code, of exponential size in its coordinate count.
No outside code, randomness, or asymptotic library is assumed. -/
theorem cycle_code (q : ℕ) :
    ∃ A : Fin (cycleN q) → Finset (Fin (cycleSlots q)),FourSeparated A := by
  classical
  let k := 2^q
  let L := 4*k
  have hk : 0<k := by dsimp [k]; positivity
  obtain ⟨C,hsep,hcard⟩ := word_pack k hk
  obtain ⟨w,hw⟩ := Function.Embedding.exists_of_card_le_finset
    (α:=Fin (cycleN q)) (s:=C) (by rw [Fintype.card_fin];exact hcard)
  have hwC (i:Fin (cycleN q)) : w i ∈ C := hw ⟨i,rfl⟩
  let e : Fin L × Fin 4096 ≃ Fin (cycleSlots q) := Fintype.equivFinOfCardEq (by
    simp [cycleSlots,cycleL,L,k,Nat.mul_comm])
  let A (i:Fin (cycleN q)) : Finset (Fin (cycleSlots q)) :=
    univ.filter (fun t=> (e.symm t).2 ≠ w i (e.symm t).1)
  refine ⟨A,?_⟩
  intro i J hJ hi
  let bad := J.biUnion (fun j=>agree (w j) (w i))
  have hc : bad.card ≤ J.card*(k-1) := card_biUnion_le_card_mul _ _ _ (by
    intro j hj
    have hne : j≠i := by rintro rfl; exact hi hj
    have h := hsep (w j) (hwC j) (w i) (hwC i) (w.injective.ne hne)
    omega)
  have hb : bad.card < (univ : Finset (Fin L)).card := by
    have h := hc.trans (Nat.mul_le_mul_right _ hJ)
    simp only [card_univ,Fintype.card_fin]
    dsimp [L]
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨e (x,w i x),?_,?_⟩
  · simp [A]
  · intro j hj
    have hdiff : w i x ≠ w j x := by
      intro he
      exact hx (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩)
    simpa [A] using hdiff

#print axioms cycle_code
end SSGraphIntersections.UnionCounterexample
