module
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.MvPolynomial.Basic
@[expose] public section
namespace BoninTutte
open Matroid
abbrev E := Fin 10

/-- A north step at each index in the finite set. Height after the first k steps. -/
def height {n:ℕ} (P:Finset (Fin n)) (k:ℕ) : ℕ :=
  (P.filter fun e=>e.val<k).card

def pathBase {n:ℕ} (P Q B:Finset (Fin n)) : Prop :=
  B.card=P.card ∧ ∀ k:Fin (n+1),height P k.val≤height B k.val ∧ height B k.val≤height Q k.val

/-- EN corner of upper path, NE corner of lower path from paper, Corollary 4.2. -/
def cornerEN {n:ℕ} (Q:Finset (Fin n)) (i:Fin n) : Prop :=
  i.val+1<n ∧ i∉Q ∧ ∃ j:Fin n,j.val=i.val+1 ∧ j∈Q

def cornerNE {n:ℕ} (P:Finset (Fin n)) (j:Fin n) : Prop :=
  j.val+1<n ∧ j∈P ∧ ∃ i:Fin n,i.val=j.val+1 ∧ i∉P

def noMixed {n:ℕ} (P Q:Finset (Fin n)) : Prop :=
  ∀ i j:Fin n,cornerEN Q i→cornerNE P j→
    ¬((i.val+1-height Q (i.val+1)<j.val+1-height P (j.val+1)) ∧
      height P (j.val+1)<height Q (i.val+1))

def connectedPaths {n:ℕ} (P Q:Finset (Fin n)) : Prop :=
  P.card=Q.card ∧ ∀ k:Fin (n+1),0<k.val→k.val<n→height P k.val<height Q k.val

def isPathMatroid {n:ℕ} (P Q:Finset (Fin n)) (M:Matroid (Fin n)) : Prop :=
  M.E=Set.univ ∧ ∀ B:Finset (Fin n),M.IsBase (B:Set (Fin n)) ↔ pathBase P Q B

noncomputable def rankCount {n:ℕ} (M:Matroid (Fin n)) (a r:ℕ) : ℕ :=
  (Finset.univ.filter fun B:Finset (Fin n)=> B.card=a ∧ (M.eRk (B:Set (Fin n))).toNat=r).card

def isoRanks {n:ℕ} (M N:Matroid (Fin n)) : Prop :=
  ∃ e:Fin n≃Fin n,∀ A:Set (Fin n),M.Indep A ↔ N.Indep (e '' A)


noncomputable section

def tuttePolynomial {n:ℕ} (M:Matroid (Fin n)) : MvPolynomial (Fin 2) ℤ :=
  ∑ B:Finset (Fin n),
    (MvPolynomial.X 0-1)^(M.eRank.toNat-(M.eRk (B:Set (Fin n))).toNat) *
      (MvPolynomial.X 1-1)^(B.card-(M.eRk (B:Set (Fin n))).toNat)

end

/-- Counterexample to the open Tutte uniqueness question in the
Bonin--de Mier 2025/2026 cyclic-flats presentation. Both witnesses are
connected lattice path matroids, and the first has no mixed pair. -/
theorem bonin_de_mier_tutte_uniqueness_false :
    ∃ (P Q P' Q':Finset (Fin 10)) (M N:Matroid (Fin 10)),
      connectedPaths P Q ∧ connectedPaths P' Q' ∧ noMixed P Q ∧
      isPathMatroid P Q M ∧ isPathMatroid P' Q' N ∧
      tuttePolynomial M=tuttePolynomial N ∧ ¬isoRanks M N := by
  sorry
end BoninTutte
