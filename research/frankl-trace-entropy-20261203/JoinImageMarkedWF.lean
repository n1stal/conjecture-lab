import UpperCrossWF
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
open FranklBranch
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

def rate (W : Finset (Finset V)) (x : V) : ℝ :=
  ((W.filter (fun A => x∈A)).card : ℝ) / W.card

def shiftedCross (W : I→Finset (Finset V)) (shift : I→Equiv.Perm I)
    (S : Finset I) (t : I) : Finset (Finset V) :=
  cross (fun i => W (shift i t)) S

/-- Constructive core of the simultaneous projected-upper-ideal formulation:
any marked multisample whose empirical frequencies are below c and whose
marker is unique yields an actual finite uniform counterexample at c,
including for the convention excluding the empty row. -/
theorem marked_reduce (c ε : ℝ) (hc : 0<c) (hε : 0<ε)
    (H : Finset (Finset V)) (hH : FranklWeighted.UnionClosed H)
    (B : I→Finset V) (W : I→Finset (Finset V)) (hne : ∀ i,(W i).Nonempty)
    (hup : ∀ i, UpperIn (maskImage H (B i)) (W i))
    (shift : I→Equiv.Perm I) (sep : ∀ t, Function.Injective (fun i => shift i t))
    (marker : I) (hother : ∃ i:I, i≠marker) (hmark : W marker = {Finset.univ})
    (hnonmark : ∀ i≠marker, 1<(W i).card)
    (hsel : 1+ε≤c*Fintype.card I)
    (hfreq : ∀ x, (∑ i: I, rate (W i) x)+ε ≤ c*Fintype.card I) :
    ∃ k, FranklWeighted.UnionClosed (actual (shiftedCross W shift) k) ∧
      FranklWeighted.NontrivialSupport (actual (shiftedCross W shift) k) ∧
      ∅ ∉ actual (shiftedCross W shift) k ∧
      ∀ z : Ground I V k, ((actual (shiftedCross W shift) k).filter (fun A => z∈A)).card
        < c*(actual (shiftedCross W shift) k).card := by
  classical
  let G := shiftedCross W shift
  let M := ∏ t:I, (W t).card
  obtain ⟨i0,hi0⟩ := hother
  have hMp : 1<M := by
    unfold M
    have hpos : ∀ i:I, 0<(W i).card := fun i => Finset.card_pos.mpr (hne i)
    have hh : ∏ i:I, (1:ℕ) < ∏ i:I, (W i).card := Finset.prod_lt_prod₀
      (fun _ _ => Nat.zero_lt_one) (fun i _ => hpos i) ⟨i0,Finset.mem_univ _,hnonmark i0 hi0⟩
    simpa using hh
  have hloc : ∀ i t, G {i} t = W (shift i t) := by
    intro i t; exact cross_single _ (fun j=>hne (shift j t)) i
  have hs : ∀ i, fibreRank G (single i)=M := by
    intro i
    change ∏ t:I,(G {i} t).card = M
    simp only [hloc]
    exact Equiv.prod_comp (shift i) (fun j => (W j).card)
  have hb : ∀ S : Selector I, 1<S.val.card → fibreRank G S<M := by
    intro S hS
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hS
    let t := (shift j).symm marker
    have ht : shift j t=marker := (shift j).apply_symm_apply marker
    have hnm : shift i t≠marker := fun he => hij (sep t (he.trans ht.symm))
    have hsmall : G S.val t={Finset.univ} := by
      apply cross_marker _ (fun a=>hne (shift a t)) _ hj
      rw [ht,hmark]
    have hp : ∀ a:I, 0<(G S.val a).card := fun a=>Finset.card_pos.mpr (cross_nonempty _ (fun j=>hne (shift j a)) _)
    have hle : ∀ a:I, (G S.val a).card ≤ (W (shift i a)).card := by
      intro a
      exact cross_rank_le H hH (fun j => B (shift j a)) (fun j => W (shift j a))
        (fun j => hup (shift j a)) S.val hi
    have hl : ∏ a:I,(G S.val a).card < ∏ a:I,(W (shift i a)).card :=
      Finset.prod_lt_prod₀ (fun a _=>hp a) (fun a _=>hle a)
        ⟨t,Finset.mem_univ _, by rw [hsmall,Finset.card_singleton]; exact hnonmark _ hnm⟩
    change fibreRank G S < M
    unfold fibreRank M
    rw [← Equiv.prod_comp (shift i) (fun j=>(W j).card)]
    exact hl
  have hpr : ∀ t x, (∑ i:I, localrate G (single i) t x)+ε ≤ c*Fintype.card I := by
    intro t x
    let e : I ≃ I := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (sep t))
    have hh : ∑ i:I, localrate G (single i) t x = ∑ i:I, rate (W i) x := by
      change ∑ i:I, rate (G {i} t) x = _
      simp only [hloc]
      exact Equiv.sum_comp e (fun i=>rate (W i) x)
    rw [hh]
    exact hfreq x
  exact amplify c ε hc hε G M hMp
    (fun S T t A hA C hC=>cross_union _ (fun j=>upper_mask_uc H hH _ _ (hup (shift j t))) _ _ hA hC)
    (fun S t=>cross_nonempty _ (fun j=>hne (shift j t)) _) hs hb hsel hpr

#print axioms marked_reduce
end FranklJoinImage
