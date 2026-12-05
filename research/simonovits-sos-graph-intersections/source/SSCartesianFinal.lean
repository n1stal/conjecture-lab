module
public import SSCartesianTransfer
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- Two polynomial classes of genuine (nonisolated) finite graphs. -/
noncomputable def cartFactor (b:Bool) : Set GraphRepresentative :=
  insert singleEdgeRep (evenCycleClass chosenCycleA chosenCycleCol b)

lemma cartFactor_poly (b:Bool) : PolynomialClass (cartFactor b) :=
  polynomial_adjoin_singleEdge _ (chosen_cycle_poly b)

noncomputable def doubleEmb {m n:ℕ} (hm:2*m≤n) : (Vtx m×Fin 2)↪Vtx n :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Vtx m×Fin 2)=2*m by
    simp [Vtx,Nat.mul_comm])).toEmbedding.trans
    ⟨fun v=>⟨v.val,v.isLt.trans_le hm⟩,fun a b he=>Fin.ext (congrArg (fun z:Fin n=>z.val) he)⟩

noncomputable def cartWitness {q n:ℕ} (hn:2*cycleHost q≤n) : Finset (Graph n) :=
  (cycleWitnessFamily q).image (prism (doubleEmb hn))

lemma cartWitness_card {q n:ℕ} (hn:2*cycleHost q≤n) : (cartWitness hn).card=cycleN q := by
  classical
  unfold cartWitness
  rw [card_image_of_injOn,cycleWitnessFamily_card]
  intro G hG H hH he
  exact prism_inj _ ((cycleWitnessFamily_ok q).1 _ hG) ((cycleWitnessFamily_ok q).1 _ hH) he

lemma cartWitness_ok {q n:ℕ} (hn:2*cycleHost q≤n) :
    FamilyOK (CartesianAllowed (cartFactor false) (cartFactor true)) (cartWitness hn) := by
  classical
  constructor
  · intro G hG
    obtain ⟨X,hX,rfl⟩:=mem_image.mp hG
    exact prism_valid _ _
  · intro G hG H hH hne
    obtain ⟨X,hX,rfl⟩:=mem_image.mp hG
    obtain ⟨Y,hY,rfl⟩:=mem_image.mp hH
    have hxy:X≠Y:=fun he=>hne (congrArg _ he)
    have hFam:=cycleWitnessFamily_ok q
    have hmem:=hFam.2 X hX Y hY hxy
    have hvalid:Valid (X∩Y):=valid_inter (hFam.1 X hX)
    have hs:osupp (X∩Y)=osupp X∩osupp Y := by
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hX
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hY
      exact cycleRow_supp_inter _ _
    rw [prism_inter _ _ _ hs]
    exact cartesian_prism_allowed hvalid _ hmem

/-- The family consisting of all Cartesian products of a member of L
and a member of M, with the explicit complete-product interpretation.
The upper-bound predicate on F is over arbitrary simple graphs. -/
def PolynomialCartesian (L M:Set GraphRepresentative) : Prop :=
  ∃ C k:ℕ,∀ n (F:Finset (Graph n)),FamilyOK (CartesianAllowed L M) F→F.card≤C*(n+1)^k

theorem cartesian_not_closed :
    ∃ L M:Set GraphRepresentative, PolynomialClass L ∧ PolynomialClass M ∧
      ¬ PolynomialCartesian L M ∧
      ∀ n, 2*cycleHost 0≤n → ∃ F:Finset (Graph n),
        FamilyOK (CartesianAllowed L M) F ∧ 2^((n/2).sqrt/16384)≤F.card := by
  refine ⟨cartFactor false,cartFactor true,cartFactor_poly false,cartFactor_poly true,?_,?_⟩
  · rintro ⟨C,k,h⟩
    obtain ⟨q,hq⟩:=cycle_witness_grows (C*2^k) k
    let m:=cycleHost q
    have hcap:=h (2*m) (cartWitness (q:=q) (show 2*cycleHost q≤2*m from le_rfl))
      (cartWitness_ok (q:=q) (show 2*cycleHost q≤2*m from le_rfl))
    rw [cartWitness_card] at hcap
    have he:C*(2*m+1)^k≤(C*2^k)*(m+1)^k := by
      calc
        _≤C*(2*(m+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _=_ := by rw [mul_pow];ring
    exact (not_lt_of_ge (hcap.trans he)) hq
  · intro n hn
    obtain ⟨q,hq,hcard⟩:=cycle_witness_forall_large (n/2) (by omega)
    have hh:2*cycleHost q≤n := by omega
    exact ⟨cartWitness hh,cartWitness_ok hh,(cartWitness_card hh).symm ▸ hcard⟩

end SSGraphIntersections.UnionCounterexample
#print axioms SSGraphIntersections.UnionCounterexample.cartesian_not_closed
