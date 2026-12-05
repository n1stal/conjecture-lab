/- Actual missing-pair pools,
   interval avoider charge, and quantitative overlap arithmetic. -/
module
public import CoreWitness
public import ShiftedPairs

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

noncomputable def missingPairs (n c : ℕ) (J : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (linkPairs n c).filter (fun Q=>∃ T∈J,Disjoint Q T)

noncomputable def crossMissingPairs (n c a b : ℕ) (J : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (missingPairs n c J).filter (fun Q=>∃ u v : ℕ,
    c<u ∧ u<a ∧ b<v ∧ v≤n ∧ Q={u,v})

lemma missingPairs_outside_core {n c a b : ℕ} {J : Finset (Finset ℕ)}
    (hcore : ∀ T∈J,Icc a b⊆T) {Q : Finset ℕ} (hQ : Q∈missingPairs n c J) :
    Disjoint Q (Icc a b) := by
  obtain ⟨_,T,hT,hdis⟩ := Finset.mem_filter.mp hQ
  rw [Finset.disjoint_left]
  exact fun x hx hxc=>Finset.disjoint_left.mp hdis hx (hcore T hT hxc)

lemma missingPairs_forbid {n c : ℕ} {F J : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hJF : J⊆F) (hc : ∀ T∈J,c∉T)
    {Q : Finset ℕ} (hQ : Q∈missingPairs n c J) : insert c Q∉F := by
  intro hT
  obtain ⟨_,B,hB,hdis⟩ := Finset.mem_filter.mp hQ
  have hne : insert c Q≠B := by
    intro heq
    exact hc B hB (heq ▸ by simp)
  have hi := arithInter_nonempty hF hT (hJF hB) hne
  obtain ⟨x,hx⟩ := hi
  obtain ⟨hxT,hxB⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_insert.mp hxT with rfl|hxQ
  · exact hc B hB hxB
  · exact Finset.disjoint_left.mp hdis hxQ hxB

/-- All interval avoiders charged to distinct missing cross pairs except the
    two endpoint boundary lists. -/
theorem interval_avoider_charge {n c a b : ℕ} {J : Finset (Finset ℕ)}
    (hab : a≤b)
    (hinterval : ∀ T∈J,∃ u v : ℕ,c<u ∧ u≤a ∧ b≤v ∧ v≤n ∧ T=Icc u v) :
    J.card ≤ (crossMissingPairs n c a b J).card+(a-c-1)+(n-b)+1 := by
  classical
  let X := {T : Finset ℕ // T∈J}
  have hex : ∀ T : X,∃ u v, c<u ∧ u≤a ∧ b≤v ∧ v≤n ∧ T.val=Icc u v :=
    fun T=>hinterval T.val T.property
  choose u v hcu hua hbv hvn hrep using hex
  let JL : Finset X := Finset.univ.filter (fun T=>u T=c+1)
  let JR : Finset X := Finset.univ.filter (fun T=>u T≠c+1 ∧ v T=n)
  let JI : Finset X := Finset.univ.filter (fun T=>u T≠c+1 ∧ v T≠n)
  have hcover : (Finset.univ:Finset X)⊆JL∪JR∪JI := by
    intro T hT
    simp only [JL,JR,JI,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have hcard : J.card≤JL.card+JR.card+JI.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (JL∪JR) JI
    have h3 := Finset.card_union_le JL JR
    have hXcard : Fintype.card X=J.card := by dsimp [X];simp
    rw [Finset.card_univ,hXcard] at h1
    omega
  have hL : JL.card≤n-b+1 := by
    have hi : JL.card≤(Icc b n).card := by
      apply Finset.card_le_card_of_injOn v
      · intro T hT
        exact Finset.mem_Icc.mpr ⟨hbv T,hvn T⟩
      · intro S hS T hT heq
        have huS := (Finset.mem_filter.mp hS).2
        have huT := (Finset.mem_filter.mp hT).2
        apply Subtype.ext
        rw [hrep S,hrep T,huS,huT,heq]
    rw [Nat.card_Icc] at hi
    omega
  have hR : JR.card≤a-c-1 := by
    have hi : JR.card≤(Icc (c+2) a).card := by
      apply Finset.card_le_card_of_injOn u
      · intro T hT
        have hh := (Finset.mem_filter.mp hT).2.1
        exact Finset.mem_Icc.mpr ⟨by have := hcu T;omega,hua T⟩
      · intro S hS T hT heq
        have hvS := (Finset.mem_filter.mp hS).2.2
        have hvT := (Finset.mem_filter.mp hT).2.2
        apply Subtype.ext
        rw [hrep S,hrep T,hvS,hvT,heq]
    rw [Nat.card_Icc] at hi
    omega
  let f : X→Finset ℕ := fun T=>{u T-1,v T+1}
  have hI : JI.card≤(crossMissingPairs n c a b J).card := by
    apply Finset.card_le_card_of_injOn f
    · intro T hT
      have hneq := (Finset.mem_filter.mp hT).2
      have hu := hcu T
      have hua' := hua T
      have hvb := hbv T
      have hvn' := hvn T
      have h1 : c<u T-1 := by omega
      have h2 : u T-1<a := by omega
      have h3 : b<v T+1 := by omega
      have h4 : v T+1≤n := by omega
      apply Finset.mem_filter.mpr
      refine ⟨?_,⟨u T-1,v T+1,h1,h2,h3,h4,rfl⟩⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_,T.val,T.property,?_⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨?_,?_⟩
        · intro x hx
          simp only [f,Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl|rfl
          · exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
          · exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,h4⟩⟩
        · change ({u T-1,v T+1}:Finset ℕ).card=2
          simp [show u T-1≠v T+1 by omega]
      · rw [Finset.disjoint_left,hrep T]
        intro x hx hxT
        simp only [f,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> have := Finset.mem_Icc.mp hxT <;> omega
    · intro S hS T hT heq
      have hsort := sorted_pair_finset_injective
        (by have := hua S;have := hbv S;omega : u S-1<v S+1)
        (by have := hua T;have := hbv T;omega : u T-1<v T+1) heq
      have huEq := congrArg Prod.fst hsort
      have hvEq := congrArg Prod.snd hsort
      have huST : u S=u T := by have:=hcu S;have:=hcu T;omega
      have hvST : v S=v T := by omega
      apply Subtype.ext
      rw [hrep S,hrep T,huST,hvST]
  omega

/-- Sorted link pair's gcd class, avoiding arbitrary min/max defaults. -/
def PairStep (c d : ℕ) (Q : Finset ℕ) : Prop :=
  ∃ u v : ℕ,u<v ∧ Q={u,v} ∧ Int.gcd ((u:ℤ)-c) ((v:ℤ)-c)=d

lemma PairStep_unique {c d e : ℕ} {Q : Finset ℕ}
    (hd : PairStep c d Q) (he : PairStep c e Q) : d=e := by
  obtain ⟨u,v,huv,hQ,hd'⟩ := hd
  obtain ⟨x,y,hxy,heQ,he'⟩ := he
  have hsort := sorted_pair_finset_injective huv hxy (hQ.symm.trans heQ)
  have hu := congrArg Prod.fst hsort
  have hv := congrArg Prod.snd hsort
  change u=x at hu
  change v=y at hv
  rw [hu,hv] at hd'
  exact hd'.symm.trans he'

noncomputable def pairLayer (c d : ℕ) (Q : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact Q.filter (PairStep c d)

lemma layers_disjoint {c d e : ℕ} (hne : d≠e) (Q R : Finset (Finset ℕ)) :
    Disjoint (pairLayer c d Q) (pairLayer c e R) := by
  classical
  rw [Finset.disjoint_left]
  intro T hd he
  exact hne (PairStep_unique (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp he).2)

/-- Numeric overlap protection with ample constants: once the high tail is
    reached, the positive prefix alone pays for the entire AP direction
    without using any cross missing pair. -/
theorem wide_line_budget_arithmetic {X L T D P C : ℝ}
    (hX : 100≤X) (hL0 : 0≤L) (hL : L≤X/100) (hT0 : 0≤T) (hT : T≤X/100+2)
    (hD : D≤(L+1)*(X+1)) (hP : 37/144*X^2-2≤P) (hC : C≤T^2/2) :
    P-C-D≥X^2/5 := by
  have hX0 : 0≤X := by linarith
  have hLX : L+1≤X/50 := by linarith
  have hXX : X+1≤2*X := by linarith
  have hD' : D≤X^2/25 := by
    have hm := mul_le_mul hLX hXX (by linarith : 0≤X+1) (by positivity : 0≤X/50)
    nlinarith only [hD,hm]
  have hTX : T≤3*X/100 := by linarith
  have hC' : C≤9*X^2/20000 := by
    have hs := (sq_le_sq₀ hT0 (by positivity : 0≤3*X/100)).mpr hTX
    nlinarith only [hC,hs]
  have hsmall : 2≤X^2/5000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) hX0]
  nlinarith only [hD',hC',hP,hsmall]

/-- d=1 local arithmetic residual after assembling disjoint geometric pools.
    The actual pool embeddings are provided in the final assembly plan. -/
theorem core_line_numeric_reserve {L X B P H D M T : ℕ}
    (hpool : H+(axisPairs L).card+(axisPairs X).card+M+T≤P)
    (hdemand : D≤M+(noncoprimeRect L X).card+X+1) :
    (P:ℝ)-H-D ≥ ((L:ℝ)^2+(X:ℝ)^2)/72+(T:ℝ)-(X:ℝ)-6 := by
  have hres := rect_quadratic_reserve L X
  have hL := axisPairs_card_add_two_ge L
  have hX := axisPairs_card_add_two_ge X
  have hLR : (summatoryTotient L:ℝ)≤(axisPairs L).card+2 := by exact_mod_cast hL
  have hXR : (summatoryTotient X:ℝ)≤(axisPairs X).card+2 := by exact_mod_cast hX
  have hpR : (H:ℝ)+(axisPairs L).card+(axisPairs X).card+M+T≤P := by exact_mod_cast hpool
  have hdR : (D:ℝ)≤M+(noncoprimeRect L X).card+X+1 := by exact_mod_cast hdemand
  linarith only [hres,hLR,hXR,hpR,hdR]

end Erdos272Eventual
