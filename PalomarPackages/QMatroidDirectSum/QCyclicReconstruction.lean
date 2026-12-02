module
public import RankFlag
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
namespace FulcherCoord
open Module Submodule QMatroidConnectivity Classical
noncomputable section
variable {F V:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V]

def QFlat (r:Submodule F V→ℕ) (A:Submodule F V) : Prop :=
  ∀ L:Submodule F V, dim L=1 → ¬ L≤A → r A<r (A⊔L)

def QCyclic (r:Submodule F V→ℕ) (A:Submodule F V) : Prop :=
  ∀ B<A, dim B+1=dim A → r B=r A

def QCyclicFlat (r:Submodule F V→ℕ) (A:Submodule F V) : Prop :=
  QFlat r A ∧ QCyclic r A

theorem rank_dim_increment {r:Submodule F V→ℕ} (hr:QRank r) {A B:Submodule F V} (hAB:A≤B) :
    r B + dim A ≤ r A + dim B := by
  obtain ⟨D,hD⟩:=A.exists_isCompl
  have hs : A⊔(D⊓B)=B := by rw [←sup_inf_assoc_of_le D hAB,hD.sup_eq_top,top_inf_eq]
  have hi : A⊓(D⊓B)=⊥ := by
    rw [←inf_assoc,hD.inf_eq_bot,bot_inf_eq]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A (D⊓B)
  rw [hs,hi,finrank_bot,add_zero] at hd
  have h := hr.submodular A (D⊓B)
  rw [hs,hi] at h
  have hb := hr.bounded (D⊓B)
  unfold dim at *
  omega

theorem rank_le_flat_gap {r:Submodule F V→ℕ} (hr:QRank r) (A B:Submodule F V) :
    r A ≤ r B + (dim A-dim (A⊓B)) := by
  have h:=rank_dim_increment hr (A:=A⊓B) (B:=A) inf_le_left
  have h2:=hr.monotone (show A⊓B≤B from inf_le_right)
  have hd:=Submodule.finrank_mono (show A⊓B≤A from inf_le_left)
  unfold dim at *
  omega

theorem exists_cyclic_equal_nullity {r:Submodule F V→ℕ} (hr:QRank r) (A:Submodule F V) :
    ∃ C≤A,QCyclic r C ∧ dim C-r C=dim A-r A := by
  let P : ℕ→Prop := fun n=>∃ C≤A,dim C-r C=dim A-r A ∧ dim C=n
  have hP : ∃ n,P n := ⟨dim A,A,le_rfl,rfl,rfl⟩
  obtain ⟨C,hCA,hnull,hdC⟩:=Nat.find_spec hP
  refine ⟨C,hCA,?_,hnull⟩
  intro B hBC hdim
  have hbr:=hr.monotone hBC.le
  by_contra hne
  have hbd:=hr.bounded B
  have hcd:=hr.bounded C
  have hinc:=rank_dim_increment hr hBC.le
  have hnullB : dim B-r B=dim A-r A := by omega
  have hm : Nat.find hP≤dim B:=Nat.find_min' hP ⟨B,hBC.le.trans hCA,hnullB,rfl⟩
  omega

theorem closure_exists {r:Submodule F V→ℕ} (hr:QRank r) (C:Submodule F V) :
    ∃ A, C≤A ∧ r A=r C ∧ QFlat r A := by
  let P : ℕ→Prop := fun n=>∃ A,C≤A ∧ r A=r C ∧ Module.finrank F V-dim A=n
  have hP : ∃ n,P n := ⟨Module.finrank F V-dim C,C,le_rfl,rfl,rfl⟩
  obtain ⟨A,hCA,hRank,hDim⟩:=Nat.find_spec hP
  refine ⟨A,hCA,hRank,?_⟩
  intro L hL hLA
  have hm:=hr.monotone (show A≤A⊔L from le_sup_left)
  by_contra h
  have heq : r (A⊔L)=r C := by omega
  have hlt : A<A⊔L := lt_of_le_of_ne le_sup_left (fun he=>hLA (he ▸ le_sup_right))
  have hdlt:=Submodule.finrank_lt_finrank_of_lt hlt
  have hdb:=Submodule.finrank_le (A⊔L)
  have hmin : Nat.find hP ≤ Module.finrank F V-dim (A⊔L) :=
    Nat.find_min' hP ⟨A⊔L,hCA.trans le_sup_left,heq,rfl⟩
  unfold dim at *
  omega

theorem cyclic_rank_flat_extension {r:Submodule F V→ℕ} (hr:QRank r)
    {C A:Submodule F V} (hCA:C≤A) (hR:r A=r C) (hc:QCyclic r C) :
    QCyclic r A := by
  intro B hBA hdim
  have hm:=hr.monotone hBA.le
  by_cases hCB:C≤B
  · have h:=hr.monotone hCB
    omega
  · have hsup : B⊔C=A := by
      have hle : B⊔C≤A := sup_le hBA.le hCA
      have hlt : B<B⊔C := lt_of_le_of_ne le_sup_left (fun he=>hCB (he ▸ le_sup_right))
      have h1:=Submodule.finrank_lt_finrank_of_lt hlt
      have h2:=Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by unfold dim at *;omega)
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq B C
    rw [hsup] at hh
    have hi : B⊓C<C := lt_of_le_of_ne inf_le_right (fun he=>hCB (he ▸ inf_le_left))
    have hdim' : dim (B⊓C)+1=dim C := by unfold dim at *; omega
    have h:=hc (B⊓C) hi hdim'
    have ht:=hr.monotone (show B⊓C≤B from inf_le_left)
    omega

/-- The q-matroid rank is recovered exactly as a minimum of cyclic-flat bounds. -/
theorem qrank_cyclic_reconstruction {r:Submodule F V→ℕ} (hr:QRank r) (A:Submodule F V) :
    (∃ Z,QCyclicFlat r Z ∧ r A=r Z+(dim A-dim (A⊓Z))) ∧
      ∀ Z,r A≤r Z+(dim A-dim (A⊓Z)) := by
  refine ⟨?_,rank_le_flat_gap hr A⟩
  obtain ⟨C,hCA,hC,hnull⟩:=exists_cyclic_equal_nullity hr A
  obtain ⟨Z,hCZ,hR,hFlat⟩:=closure_exists hr C
  refine ⟨Z,⟨hFlat,cyclic_rank_flat_extension hr hCZ hR hC⟩,?_⟩
  have hdim := Submodule.finrank_mono (show C≤A⊓Z from le_inf hCA hCZ)
  have h1 := rank_le_flat_gap hr A Z
  have h2 := hr.bounded C
  have h3 := hr.bounded A
  have h4 := Submodule.finrank_mono hCA
  have h5 := Submodule.finrank_mono (show A⊓Z≤A from inf_le_left)
  unfold dim at *
  omega

#print axioms qrank_cyclic_reconstruction
end
end FulcherCoord
