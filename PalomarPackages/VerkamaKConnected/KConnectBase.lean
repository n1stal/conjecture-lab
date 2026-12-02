module

public import MengerCertificates
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
namespace VerkamaOptimal
open SimpleGraph
open D5.S3.Combinatorics.Graph.Walks.MengerCertificates
noncomputable section
open scoped BigOperators

def valueGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := (a<b ∧ π.symm b<π.symm a) ∨ (b<a ∧ π.symm a<π.symm b)
  symm := ⟨by intro a b; tauto⟩
  loopless := ⟨by intro a; simp⟩

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : DecidableRel (valueGraph π).Adj :=
  fun a b => inferInstanceAs (Decidable ((a<b ∧ π.symm b<π.symm a) ∨ (b<a ∧ π.symm a<π.symm b)))

def invCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ a : Fin n, ∑ b : Fin n, if a<b ∧ π.symm b<π.symm a then 1 else 0

def KConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k<n ∧ ∀ S : Finset (Fin n), S.card<k → (G.induce ((S : Set (Fin n))ᶜ)).Connected

def nbr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) := S.filter (G.Adj v)

theorem mem_nbr {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v w : Fin n} :
    w ∈ nbr G S v ↔ w∈S ∧ G.Adj v w := Finset.mem_filter

theorem nbr_card_mono {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S T : Finset (Fin n)} (h : S⊆T) (v : Fin n) :
    (nbr G S v).card ≤ (nbr G T v).card := Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem min_degree {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : KConnected G k) (v : Fin n) :
    k ≤ (nbr G Finset.univ v).card := by
  by_contra! hbad
  let S := nbr G Finset.univ v
  have hv : v∉S := by simp [S,nbr]
  have hcard : (insert v S).card < (Finset.univ : Finset (Fin n)).card := by
    have hn := hk.1
    rw [Finset.card_insert_of_notMem hv,Finset.card_univ,Fintype.card_fin]
    dsimp [S]
    omega
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert,not_or] at hw
  let v' : {u : Fin n // u ∈ ((S : Set (Fin n))ᶜ)} := ⟨v,by simpa using hv⟩
  let w' : {u : Fin n // u ∈ ((S : Set (Fin n))ᶜ)} := ⟨w,by simpa using hw.2⟩
  letI : Nontrivial {u : Fin n // u ∈ ((S : Set (Fin n))ᶜ)} := ⟨⟨v',w',by
    intro he; exact hw.1 (congrArg Subtype.val he).symm⟩⟩
  obtain ⟨u,hu⟩ := (hk.2 S hbad).preconnected.exists_adj_of_nontrivial v'
  have hmem : u.val∈S := by
    change u.val ∈ nbr G Finset.univ v
    exact mem_nbr.mpr ⟨Finset.mem_univ _,hu⟩
  exact u.property hmem

theorem separator_card {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : KConnected G k)
    (A B X : Finset (Fin n)) (hA : A.card=k) (hB : B.card=k)
    (hX : Separates G A B X) : k ≤ X.card := by
  by_contra! hbad
  obtain ⟨a,ha,hax⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : X.card<A.card)
  obtain ⟨b,hb,hbx⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : X.card<B.card)
  let a' : {u : Fin n // u∈((X : Set (Fin n))ᶜ)} := ⟨a,by simpa using hax⟩
  let b' : {u : Fin n // u∈((X : Set (Fin n))ᶜ)} := ⟨b,by simpa using hbx⟩
  obtain ⟨p⟩ := (hk.2 X hbad).preconnected a' b'
  let hom : G.induce ((X : Set (Fin n))ᶜ) →g G :=
    {toFun:=Subtype.val,map_rel':=fun {_ _} h=>h}
  obtain ⟨x,hx,hp⟩ := hX a ha b hb (p.map hom)
  rw [Walk.support_map] at hp
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
  exact u.property hx

theorem degree_sum_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∑ v : Fin n, (nbr (valueGraph π) Finset.univ v).card) = 2*invCount π := by
  unfold invCount
  simp only [nbr, Finset.card_filter]
  have split (a b : Fin n) :
      (if (valueGraph π).Adj a b then 1 else 0 : ℕ) =
      (if a<b ∧ π.symm b<π.symm a then 1 else 0) +
      (if b<a ∧ π.symm a<π.symm b then 1 else 0) := by
    change (if (a<b ∧ π.symm b<π.symm a) ∨ (b<a ∧ π.symm a<π.symm b) then 1 else 0) = _
    split_ifs <;> omega
  simp only [split,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun a b : Fin n => if b<a ∧ π.symm a<π.symm b then 1 else 0)]
  omega

end
end VerkamaOptimal
