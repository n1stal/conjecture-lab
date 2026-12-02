module
public import MWModel
public import VectorMatroid
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
@[expose] public section
namespace BinaryMW
open Matroid Recski Module Submodule Set
noncomputable section
variable {E:Type*} [hE:Fintype E] [hD:DecidableEq E] {r:ℕ}

theorem actual_rank (v:E→Fin r→F) (X:Set E) :
    ((vecMatroid (K:=F) v).eRk X).toNat=finrank F (span F (v '' X)) := by
  classical
  let M:=vecMatroid (K:=F) v
  have h:=vecMatroid_rep (K:=F) v
  obtain ⟨B,hB⟩:=M.exists_isBasis' X
  have hi := (h.2 B).mp hB.indep
  have hspan : span F (v '' B) = span F (v '' X) := by
    apply le_antisymm (span_mono (image_mono hB.subset))
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    by_contra hdep
    have hne : e∉B := fun hmem => hdep (subset_span ⟨e,hmem,rfl⟩)
    have hins := hi.insert hdep
    exact hB.insert_not_indep ⟨he,hne⟩ ((h.2 (insert e B)).mpr hins)
  let : Fintype B := Fintype.ofFinite B
  have hli : LinearIndependent F (fun e:B=>v e) := hi.linearIndependent_restrict
  have hdim := linearIndependent_iff_card_eq_finrank_span.mp hli
  have hb : Set.range (fun e:B => v e) = v '' B := by aesop
  rw [Set.finrank,hb,hspan] at hdim
  have hr := hB.encard_eq_eRk
  rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card] at hr
  have hh := congrArg ENat.toNat hr
  simp only [ENat.toNat_natCast] at hh
  exact hh.symm.trans hdim

def support (S:Finset (E×Bool)) : Finset E := S.image Prod.fst

def doubled (v:E→Fin r→F) : Matroid (E×Bool) := vecMatroid (K:=F) (v∘Prod.fst)

theorem doubled_rep (v:E→Fin r→F) : binaryRep (doubled v) :=
  ⟨rfl,r,v∘Prod.fst,(vecMatroid_rep (K:=F) (v∘Prod.fst)).2⟩

theorem doubled_rank (v:E→Fin r→F) (S:Finset (E×Bool)) :
    ((doubled v).eRk (S:Set (E×Bool))).toNat=finrank F (span F (v '' (support S:Set E))) := by
  rw [doubled,actual_rank,support,Finset.coe_image,Set.image_image]
  rfl

theorem doubled_full_rank (v:E→Fin r→F) (hv:span F (range v)=⊤) :
    (doubled v).eRank.toNat=r := by
  have h := doubled_rank v (Finset.univ:Finset (E×Bool))
  have hs:support (Finset.univ:Finset (E×Bool))=Finset.univ:=by ext e; simp [support]
  rw [hs] at h
  simp only [Finset.coe_univ] at h
  rw [Finset.coe_univ,←show (doubled v).E=Set.univ from rfl,Matroid.eRk_ground] at h
  rw [Set.image_univ,hv,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  exact h

theorem doubled_admissible (v:E→Fin r→F) (hv:∀e,v e≠0) : admissible (doubled v) := by
  classical
  let M:=doubled v
  have hM:VectorRepresents (K:=F) M (v∘Prod.fst):=vecMatroid_rep (K:=F) _
  refine ⟨?_,?_⟩
  · intro e he
    have hI : M.Indep {e}:=(hM.2 _).mpr ((linearIndepOn_singleton_iff F).mpr (hv e.1))
    exact he.not_indep_of_mem (by simp) hI
  · intro e he
    let e':E×Bool := (e.1,!e.2)
    have hne:e'≠e:=by
      intro hh
      have hbool:=congrArg Prod.snd hh
      cases e.2 <;> simp [e'] at hbool
    have hp : M.IsCircuit {e,e'} := by
      rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨?_,?_⟩
      · apply (Matroid.not_indep_iff (by rw [hM.1];exact Set.subset_univ _)).mp
        intro hi
        have hLI:LinearIndependent F (fun x:↥({e,e'}:Set (E×Bool))=>(v∘Prod.fst) x.val):=(hM.2 _).mp hi
        have hinj:=hLI.injective (a₁:=⟨e', by simp⟩) (a₂:=⟨e,by simp⟩) (by rfl)
        exact hne (congrArg Subtype.val hinj)
      · intro x hx
        rcases (Set.mem_insert_iff.mp hx) with hxe|hx
        · rw [hxe]
          have hdiff : ({e,e'}:Set (E×Bool)) \ {e} = {e'}:=by
            ext y; simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff];aesop
          rw [hdiff]
          exact (hM.2 _).mpr ((linearIndepOn_singleton_iff F).mpr (hv e'.1))
        · have heq:x=e':=by simpa using hx
          subst x
          have hdiff : ({e,e'}:Set (E×Bool)) \ {e'} = {e}:=by
            ext y; simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff];aesop
          rw [hdiff]
          exact (hM.2 _).mpr ((linearIndepOn_singleton_iff F).mpr (hv e.1))
    exact he.notMem_isCircuit hp (by simp)
#print axioms doubled_admissible
end
end BinaryMW
