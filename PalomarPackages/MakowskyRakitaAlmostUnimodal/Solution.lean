module
public import Moments
public import Tail
public import ScaleArithmetic
@[expose] public section
namespace RandomIndependent
open Finset Filter
open scoped BigOperators Topology
noncomputable section

def BadPrefix {V:Type*} [Fintype V] [DecidableEq V] (a:Sample V) (K:ℕ) : Prop :=
  ∃ k:Fin (K+1), |X k.val a-μ (Fintype.card V) k.val| > μ (Fintype.card V) k.val/10

theorem bad_prefix_prob {V:Type*} [Fintype V] [DecidableEq V] (K:ℕ)
    (hN:0<Fintype.card V) (hK:K ≤ Fintype.card V) (q:ℝ) (hq:0 ≤ q) (hhalf:q ≤ 1/2)
    (hpow:∀k ≤ K,∀j:ℕ,2 ≤ j→j ≤ k→(2:ℝ)^(j.choose 2)*((k:ℝ)^2/Fintype.card V)^j ≤ q^j) :
    prob (Sample V) (fun a=>BadPrefix a K) ≤ 200*(K+1:ℕ)*q^2 := by
  unfold BadPrefix
  apply (prob_union (fun (k:Fin (K+1)) (a:Sample V)=>|X k.val a-μ (Fintype.card V) k.val| >
    μ (Fintype.card V) k.val/10)).trans
  calc
    _  ≤  ∑ _k:Fin (K+1),200*q^2 := by
      apply sum_le_sum
      intro k _
      have hk:k.val ≤ K:=by exact Nat.le_of_lt_succ k.isLt
      exact concentration k.val hN (hk.trans hK) q hq hhalf (hpow k.val hk)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem fail_prefix_or_tail {V:Type*} [Fintype V] [DecidableEq V] (a:Sample V) (K:ℕ)
    (hK:K ≤ Fintype.card V) :
    ¬Unimodal (graphOf a)→BadPrefix a K∨BadTail (graphOf a) K := by
  intro h
  by_cases hP:BadPrefix a K
  · exact Or.inl hP
  · by_cases hT:BadTail (graphOf a) K
    · exact Or.inr hT
    · exfalso
      apply h
      apply prefix_tail_unimodal _ K hK
      · intro k hk
        have hn : |X k a-μ (Fintype.card V) k| ≤ μ (Fintype.card V) k/10 := by
          by_contra! hc
          exact hP ⟨⟨k,Nat.lt_succ_of_le hk⟩,hc⟩
        exact hn
      · intro k hk _
        exact tail_decreasing _ K hT k hk

theorem explicit_bad_probability (n r:ℕ) (hr:50 ≤ r)
    (hn:2^(5*r) ≤ n) (hn':n<2^(5*r+5)) (hhalf:qBound r ≤ 1/2) :
    prob (SimpleGraph (Fin n)) (fun G=>¬Unimodal G) ≤ badBound r := by
  have hN:0<n:=(Nat.pow_pos (by decide : 0<2)).trans_le hn
  have hK:7*r ≤ n:=threshold_K_le n r hr hn
  have hprob : prob (Sample (Fin n)) (fun a=>¬Unimodal (graphOf a))=
      prob (SimpleGraph (Fin n)) (fun G=>¬Unimodal G) :=
    prob_equiv (graphEquiv (V:=Fin n)) (fun G=>¬Unimodal G)
  rw [←hprob]
  have hp := bad_prefix_prob (V:=Fin n) (7*r) (by simpa using hN) (by simpa using hK)
    (qBound r) (qBound_nonneg r) hhalf
    (fun k hk j h2 hj=>by simpa using threshold_term n r k j hr hn hk hj h2)
  have ht := (bad_tail_prob (V:=Fin n) (7*r)).trans (by
    simpa only [Fintype.card_fin] using tail_scalar n r hr hn')
  calc
    _  ≤  prob (Sample (Fin n)) (fun a=>BadPrefix a (7*r)∨BadTail (graphOf a) (7*r)) :=
      prob_mono _ _ (fun a=>fail_prefix_or_tail a _ (by simpa using hK))
    _  ≤  _ := prob_union_two _ _
    _  ≤  _ := by
      unfold badBound
      push_cast at hp
      linarith only [hp,ht]

theorem makowsky_rakita_almost_unimodal :
    Tendsto (fun n:ℕ=>prob (SimpleGraph (Fin n)) (fun G=>Unimodal G)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hsmall : ∀ᶠr:ℕ in atTop,badBound r<1-a :=
      badBound_tendsto.eventually_lt_const (by linarith)
    obtain ⟨R,hR⟩ := eventually_atTop.mp (hsmall.and qBound_eventually_half)
    apply eventually_atTop.mpr
    refine ⟨2^(5*(max R 50)),?_⟩
    intro n hn
    obtain ⟨r,hr,hlo,hhi⟩ := scale_exists (max R 50) n hn
    have hrs : R ≤ r := (le_max_left _ _).trans hr
    have hr50 : 50 ≤ r := (le_max_right _ _).trans hr
    have hb := explicit_bad_probability n r hr50 hlo hhi (hR r hrs).2
    let _ : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
    have hc := prob_compl (Ω:=SimpleGraph (Fin n)) (fun G=>Unimodal G)
    linarith only [hb,hc,(hR r hrs).1]
  · intro b hb
    apply Filter.Eventually.of_forall
    intro n
    let _ : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
    have h := prob_compl (Ω:=SimpleGraph (Fin n)) (fun G=>Unimodal G)
    have hp := prob_nonneg (Ω:=SimpleGraph (Fin n)) (fun G=>¬Unimodal G)
    linarith

#print axioms explicit_bad_probability
#print axioms makowsky_rakita_almost_unimodal
end
end RandomIndependent
