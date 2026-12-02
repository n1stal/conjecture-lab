module

public import CoverFinite
public import FiniteNumbers
public import SmallUniversal

@[expose] public section

namespace CazenaveRank
open PolyCert Finset Matrix SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem finiteCoverOrder (hpos : ∀ v : V,0<G.degree v)
    (hn3 : 3≤Fintype.card V) (hn54 : Fintype.card V≤54)
    (r : ℕ) (hr2 : 2≤r) (hnr : r≤Fintype.card V)
    (S : Finset V) (hS : S.card=r) (σ : Equiv.Perm S)
    (hσ : ∀ v : S,G.Adj v.val (σ v).val) :
    3*Real.sqrt (r:ℝ)+2-3*Real.sqrt 2≤2*randic G := by
  classical
  let n := Fintype.card V
  let P : V→Prop := fun v=>v∈S
  have hσ' : ∀ v : Subtype P,G.Adj v.val (σ v).val := hσ
  have hc : Fintype.card (Subtype P)=r := by change Fintype.card S=r; simpa using hS
  have hcc : Fintype.card {v // ¬P v}=n-r := by rw [Fintype.card_subtype_compl,hc]
  have hdeg : ∀ v,G.degree v≤n-1 := fun v=>Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hsafe := safeOK r n hr2 hnr hn3 hn54
  simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hsafe
  have hth := threshold_lb r hr2 (by omega)
  by_cases hub : ∃ v,G.degree v=n-1
  · obtain ⟨u,hu⟩ := hub
    rcases hsafe.2 with hb | hsmall
    · let D := n-1
      have hD1 : 1≤D := by dsimp [D]; omega
      have hD54 : D≤54 := by dsimp [D]; omega
      have hconv : (threshold r:ℝ)/(K:ℝ) ≤ (base r n D:ℝ)/(K:ℝ)+(gain r n D:ℝ)/(K:ℝ) := by
        have hR : (threshold r:ℝ)≤(base r n D:ℝ)+(gain r n D:ℝ) := by exact_mod_cast hb
        rw [←add_div]
        exact div_le_div_of_nonneg_right hR (by positivity)
      rw [base_cast,gain_cast r n D hD1 hD54] at hconv
      apply hth.trans (hconv.trans ?_)
      by_cases hPu : P u
      · have H := cover_hub_in G hpos D hD1 hD54 hdeg P σ hσ' ⟨u,hPu⟩ hu
        have H' : (r:ℝ)*c D+((n-r:ℕ):ℝ)*h D + 2*(b D-c D) ≤ 2*randic G := by
          rw [←hcc,←hc]
          convert H using 1 ; congr! 4 ; congr 1 ; exact Subsingleton.elim _ _
        clear H
        split_ifs
        · exact H'
        · exact (add_le_add_right (min_le_left _ _) _).trans H'
      · have H := cover_hub_out G hpos D hD1 hD54 hdeg P σ hσ' ⟨u,hPu⟩ hu
        have H' : (r:ℝ)*c D+((n-r:ℕ):ℝ)*h D + (1-h D) ≤ 2*randic G := by
          rw [←hcc,←hc]
          convert H using 1 ; congr! 4 ; congr 1 ; exact Subsingleton.elim _ _
        clear H
        have hnne : n≠r := by
          intro eq
          let _ : Nonempty {v // ¬P v} := ⟨⟨u,hPu⟩⟩
          have hp : 0<Fintype.card {v // ¬P v}:=Fintype.card_pos
          rw [hcc,eq,Nat.sub_self] at hp
          omega
        rw [ite_eq_right hnne]
        exact (add_le_add_right (min_le_right _ _) _).trans H'
    · obtain ⟨hrn,hr9⟩ := hsmall
      have hPall : ∀ v,P v := by
        intro v
        by_contra hn
        let _ : Nonempty {v // ¬P v} := ⟨⟨v,hn⟩⟩
        have hp : 0<Fintype.card {v // ¬P v}:=Fintype.card_pos
        rw [hcc,←hrn,Nat.sub_self] at hp
        omega
      let f : V→V := fun v=>(σ ⟨v,hPall v⟩).val
      have hf : Function.Injective f := by
        intro v w h
        have e : σ ⟨v,hPall v⟩=σ ⟨w,hPall w⟩:=Subtype.ext h
        exact congrArg Subtype.val (σ.injective e)
      have hAdj : ∀ v,G.Adj v (f v) := fun v=>hσ' ⟨v,hPall v⟩
      have huN : G.neighborFinset u=univ.erase u := (G.neighborFinset_eq_erase_univ u).2 ((G.degree_eq_card_sub_one u).1 hu)
      have H := small_universal G hpos u (n-1) hu (by omega) (by omega) (by omega) hdeg huN f hf hAdj
      have e : n-1+1=r := by omega
      rwa [e] at H
  · have hdeg' : ∀ v,G.degree v≤n-2 := by
      intro v
      have h := hdeg v
      by_contra hm
      exact hub ⟨v,by omega⟩
    let D := n-2
    have hD1 : 1≤D := by dsimp [D]; omega
    have hD54 : D≤54 := by dsimp [D]; omega
    have H := cover_uniform_finite G hpos D hD1 hD54 hdeg' P σ hσ'
    have H' : (r:ℝ)*c D+((n-r:ℕ):ℝ)*h D ≤ 2*randic G := by
      rw [←hcc,←hc]
      convert H using 1; congr! 4
    clear H
    have hb : (threshold r:ℝ)≤(base r n D:ℝ) := by exact_mod_cast hsafe.1
    have hconv := div_le_div_of_nonneg_right hb (show 0≤(K:ℝ) by positivity)
    rw [base_cast] at hconv
    exact hth.trans (hconv.trans H')

end CazenaveRank
