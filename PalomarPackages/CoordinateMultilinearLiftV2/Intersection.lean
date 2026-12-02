module
public import UnionAssignments
public import VectorMatroid
public import DualRepresentation
public import RecskiBaseChange
public import Mathlib.Tactic.TautoSet
@[expose] public section
namespace FulcherCoordinate
noncomputable section
open Set Matroid Module Submodule
set_option linter.unusedSectionVars false
variable {E K : Type*} [hE:Fintype E] [hDE:DecidableEq E] [hK:Field K]
def nrank (M:Matroid E)(X:Set E):ℕ := (M.eRk X).toNat

theorem nrank_mono (M:Matroid E) : Monotone (nrank M) := by
  intro A B hab
  exact ENat.toNat_le_toNat (M.eRk_mono hab) (M.isRkFinite_set B).eRk_lt_top.ne

theorem nrank_indep {M:Matroid E}{I:Set E}(hI:M.Indep I):nrank M I=I.ncard := by
  rw [nrank,hI.eRk_eq_encard,Set.ncard_def]

theorem nrank_indep_le {M:Matroid E}{I X:Set E}(hI:M.Indep I)(hIX:I⊆X):I.ncard≤nrank M X :=
  (nrank_indep hI).symm.le.trans (nrank_mono M hIX)

theorem nrank_ground (M:Matroid E)(h:M.E=univ):nrank M univ=M.eRank.toNat := by
  rw [←h,nrank,M.eRk_ground]

theorem nrank_empty (M:Matroid E):nrank M ∅=0:=by simp [nrank]

theorem nrank_dual (N:Matroid E)(hN:N.E=univ)(S:Set E):
    nrank N✶ S + N.eRank.toNat = nrank N Sᶜ + S.ncard := by
  have h:=N.eRk_dual_add_eRank S (by rw [hN];exact subset_univ _)
  rw [hN,←compl_eq_univ_sdiff] at h
  have h0:=congrArg ENat.toNat h
  rw [ENat.toNat_add (N✶.isRkFinite_set S).eRk_lt_top.ne (N.eRank_ne_top_iff.mpr inferInstance),
    ENat.toNat_add (N.isRkFinite_set Sᶜ).eRk_lt_top.ne (Set.encard_ne_top_iff.mpr (Set.toFinite S))] at h0
  exact h0

theorem nrank_sum_dual (N:Matroid E)(hN:N.E=univ):
    N.eRank.toNat + N✶.eRank.toNat=Fintype.card E := by
  have h:=congrArg ENat.toNat (N.eRank_add_eRank_dual)
  rw [ENat.toNat_add (N.eRank_ne_top_iff.mpr inferInstance) (N✶.eRank_ne_top_iff.mpr inferInstance),hN] at h
  simpa [←Set.ncard_def] using h

theorem common_upper (M N:Matroid E)(I S:Set E)(hM:M.Indep I)(hN:N.Indep I):
    I.ncard≤nrank M S+nrank N Sᶜ := by
  have h1:=nrank_indep_le (hM.subset inter_subset_left) (inter_subset_right:I∩S⊆S)
  have h2:=nrank_indep_le (hN.subset inter_subset_left) (inter_subset_right:I∩Sᶜ⊆Sᶜ)
  have hd:Disjoint (I∩S) (I∩Sᶜ):=by rw [Set.disjoint_left]; tauto_set
  have hu:(I∩S)∪(I∩Sᶜ)=I:=by tauto_set
  have hc:=Set.ncard_union_eq hd
  rw [hu] at hc
  omega

theorem common_indep_large {r s:ℕ} (M N:Matroid E)(a:E→Fin r→K)(b:E→Fin s→K)
    (hM:DeterminantalKneser.MatrixRepresents M a)(hN:DeterminantalKneser.MatrixRepresents N b)
    (k:ℕ)(hk:∀S:Set E,k≤nrank M S+nrank N Sᶜ):
    ∃I:Set E,k≤I.ncard ∧ M.Indep I ∧ N.Indep I := by
  classical
  let b':=Recski.reducedVector (K:=K) b
  have hb':DeterminantalKneser.MatrixRepresents N b':=Recski.reducedVector_rep hN
  obtain ⟨t,c,hc,_⟩:=DeterminantalKneser.dual_representation N b' hb' (Recski.reducedVector_span b)
  let R:=k+N✶.eRank.toNat
  have hs:=nrank_sum_dual N hN.1
  have h0:=hk ∅
  rw [nrank_empty,compl_empty,zero_add,nrank_ground N hN.1] at h0
  have hR:R≤Fintype.card E:=by dsimp [R];omega
  have hHall:∀S:Finset E,R≤Fintype.card E-S.card+
      RecskiRank.vrank (K:=K) a (S:Set E)+RecskiRank.vrank (K:=K) c (S:Set E) := by
    intro S
    have hkS:=hk (S:Set E)
    have hd:=nrank_dual N hN.1 (S:Set E)
    rw [Set.ncard_coe_finset] at hd
    have hm:RecskiRank.vrank (K:=K) a (S:Set E)=nrank M (S:Set E):=(DeterminantalKneser.rank_eq_span M a hM _).symm
    have hn:RecskiRank.vrank (K:=K) c (S:Set E)=nrank N✶ (S:Set E):=(DeterminantalKneser.rank_eq_span N✶ c hc _).symm
    rw [hm,hn]
    have hcard:=Finset.card_le_univ S
    dsimp [R]
    omega
  obtain ⟨X,hX,hU⟩:=RecskiRank.union_independent_large (K:=K) a c R hR hHall
  obtain ⟨A,B,hAB,hAXB,hA,hB⟩:=(Recski.assigned_union_iff (K:=K) a c (X:Set E)).mp hU
  have hAi:M.Indep A:=(hM.2 A).mpr hA
  have hBi:N✶.Indep B:=(hc.2 B).mpr hB
  obtain ⟨D,hD,hBD⟩:=hBi.exists_isBase_superset
  have hcomp:N.IsBase Dᶜ:=by
    simpa [hN.1,←compl_eq_univ_sdiff] using hD.compl_isBase_of_dual
  let I:=A\D
  have hIM:M.Indep I:=hAi.subset sdiff_subset
  have hIN:N.Indep I:=hcomp.indep.subset (by unfold I;tauto_set)
  have hDcard:D.ncard=N✶.eRank.toNat:=by
    rw [Set.ncard_def,hD.encard_eq_eRank]
  have hCardUnion:=Set.ncard_union_eq hAB
  rw [hAXB,Set.ncard_coe_finset] at hCardUnion
  have hCardA:=Set.ncard_union_add_ncard_inter A D
  have hi:=Set.ncard_union_add_ncard_inter I D
  have hID:Disjoint I D:=by exact Set.disjoint_sdiff_left
  have hIunion:I∪D=A∪D:=by unfold I;tauto_set
  have hIinter:I∩D=∅:=Set.disjoint_iff_inter_eq_empty.mp hID
  rw [hIunion,hIinter,Set.ncard_empty,add_zero] at hi
  have hSub:A∪B⊆A∪D:=union_subset_union_right _ hBD
  have hle:=Set.ncard_le_ncard hSub
  rw [hAXB,Set.ncard_coe_finset,hi,hDcard] at hle
  refine ⟨I,?_,hIM,hIN⟩
  dsimp [R] at hX
  omega

#print axioms common_indep_large
end
end FulcherCoordinate
