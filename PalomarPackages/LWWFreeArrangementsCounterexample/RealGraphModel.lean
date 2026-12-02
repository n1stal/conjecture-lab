module
public import JacobianResolution
public import RealArrangement
public import Mathlib.Combinatorics.Matroid.IndepAxioms
@[expose] public section
namespace LWWFree
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
abbrev VG := Fin 4→ℝ

def realCoord (i:Fin 5):VG→ₗ[ℝ]ℝ := Fin.cases 0 (fun j=>LinearMap.proj j) i

@[simp] theorem realCoord_zero (x:VG):realCoord 0 x=0:=rfl
@[simp] theorem realCoord_succ (i:Fin 4)(x:VG):realCoord i.succ x=x i:=rfl
@[simp] theorem realCoord_one (x:VG):realCoord 1 x=x 0:=rfl
@[simp] theorem realCoord_two (x:VG):realCoord 2 x=x 1:=rfl
@[simp] theorem realCoord_three (x:VG):realCoord 3 x=x 2:=rfl
@[simp] theorem realCoord_four (x:VG):realCoord 4 x=x 3:=rfl

def formsReal (chain:Bool)(e:Fin 7):VG→ₗ[ℝ]ℝ :=
  realCoord (edges chain e).1-realCoord (edges chain e).2

theorem formsReal_apply (chain:Bool)(e:Fin 7)(x:VG):
    formsReal chain e x=realCoord (edges chain e).1 x-realCoord (edges chain e).2 x:=rfl

/-- The actual linear forms are evaluations of the defining generalized graphic polynomials. -/
theorem factor_evaluation (chain:Bool)(e:Fin 7)(x:VG):
    MvPolynomial.aeval x (factor (K:=ℝ) chain e)=formsReal chain e x := by
  have hc (i:Fin 5):MvPolynomial.aeval x (Xv (K:=ℝ) i)=realCoord i x := by
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp
  rw [factor,delta,map_sub,hc,hc,formsReal_apply]

theorem li_aug (v:Fin 7→Module.Dual ℝ VG){A B:Set (Fin 7)}
    (hA:LinearIndepOn ℝ v A)(hB:LinearIndepOn ℝ v B)(hc:A.ncard < B.ncard):
    ∃e∈B,e∉A∧LinearIndepOn ℝ v (insert e A) := by
  by_contra h
  have hsub:span ℝ (v '' B)≤span ℝ (v '' A):=by
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    by_contra hc
    have hn:e∉A:=fun hm=>hc (subset_span ⟨e,hm,rfl⟩)
    exact h ⟨e,he,hn,hA.insert hc⟩
  have hh:=Submodule.finrank_mono hsub
  rw [LWWReal.indep_span_card v A hA,LWWReal.indep_span_card v B hB] at hh
  omega

def graphM (chain:Bool):Matroid (Fin 7):=
  (IndepMatroid.ofFinite Set.finite_univ (LinearIndepOn ℝ (formsReal chain))
    (linearIndepOn_empty _ _) (fun {_ _} h hs=>h.mono hs)
    (fun {_ _} hI hJ hlt=>li_aug _ hI hJ hlt) (fun {_} _=>Set.subset_univ _)).matroid

theorem graphM_rep (chain:Bool):LWWReal.Represents (F:=ℝ) (graphM chain) (formsReal chain) := by
  refine ⟨rfl,?_⟩
  intro A
  exact IndepMatroid.matroid_indep_iff

theorem zeroSpace_coannihilator (chain:Bool)(A:Finset (Fin 7)):
    LWWReal.zeroSpace (formsReal chain) ⊤ A =
      (span ℝ (formsReal chain '' (A:Set (Fin 7)))).dualCoannihilator := by
  ext x
  rw [LWWReal.mem_zeroSpace,Submodule.mem_dualCoannihilator]
  simp only [mem_top,true_and]
  constructor
  · intro h
    let ev : Module.Dual ℝ VG→ₗ[ℝ]ℝ := {toFun:=fun φ=>φ x,map_add':=by intros; rfl,map_smul':=by intros; rfl}
    have hle : span ℝ (formsReal chain '' (A:Set (Fin 7)))≤LinearMap.ker ev := by
      apply span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      exact h e he
    intro φ hφ
    exact hle hφ
  · intro h e he
    exact h _ (subset_span ⟨e,he,rfl⟩)

theorem zeroSpace_full_bot (chain:Bool):LWWReal.zeroSpace (formsReal chain) ⊤ (univ:Finset (Fin 7))=⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have h := (LWWReal.mem_zeroSpace _ _ _ _).1 hx
  have h0 := h.2 0 (mem_univ _)
  have h1 := h.2 1 (mem_univ _)
  have h3 := h.2 3 (mem_univ _)
  have h5 := h.2 5 (mem_univ _)
  cases chain <;> simp [formsReal_apply,edges] at h0 h1 h3 h5
  all_goals
    rw [mem_bot]
    funext i
    fin_cases i <;> simp_all

theorem graphM_rank_add (chain:Bool)(A:Finset (Fin 7)):
    ((graphM chain).eRk (A:Set (Fin 7))).toNat+
      finrank ℝ (LWWReal.zeroSpace (formsReal chain) ⊤ A)=4 := by
  have h:=Subspace.finrank_add_finrank_dualCoannihilator_eq
    (span ℝ (formsReal chain '' (A:Set (Fin 7))))
  rw [←LWWReal.rank_from_rep (graphM chain) (formsReal chain) (graphM_rep chain),
    ←zeroSpace_coannihilator chain A,Module.finrank_pi,Fintype.card_fin] at h
  exact h

theorem graphM_rank (chain:Bool):((graphM chain).eRk Set.univ).toNat=4 := by
  have h:=graphM_rank_add chain (univ:Finset (Fin 7))
  rw [zeroSpace_full_bot,finrank_bot,add_zero,Finset.coe_univ] at h
  exact h

theorem graphM_weight (chain:Bool)(A:Finset (Fin 7)):
    LWWReal.weight (formsReal chain) ⊤ A =
    (-1:ℤ)^(((graphM chain).eRk Set.univ).toNat-((graphM chain).eRk (A:Set (Fin 7))).toNat) := by
  unfold LWWReal.weight
  have h:=graphM_rank_add chain A
  rw [graphM_rank]
  congr 1
  omega

theorem chi2_face_count (chain:Bool):
    LWWReal.realChainEvaluation (graphM chain) 2 =
    ((LWWReal.faces (formsReal chain) ⊤ (univ:Finset (Fin 7))).card:ℤ) := by
  have h : LWWReal.realChainEvaluation (graphM chain) 2 =
      LWWReal.chainEval (LWWReal.weight (formsReal chain) ⊤) (univ:Finset (Fin 7)) 2 := by
    rw [←LWWReal.literalChain_eq]
    unfold LWWReal.realChainEvaluation LWWReal.literalChain
    simp_rw [graphM_weight chain]
  rw [h,show (2:ℕ)=0+2 by decide,LWWReal.chainEval_pair]
  simp [LWWReal.chainEval]

#print axioms chi2_face_count
end
end LWWFree
