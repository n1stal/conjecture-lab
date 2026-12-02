module
public import GeneralProfile
public import ProfileBridge
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

def complTupleEquiv (k:ℕ) : Tuple E k ≃ Tuple E k where
  toFun A i := (A i)ᶜ
  invFun A i := (A i)ᶜ
  left_inv A := by funext i; simp
  right_inv A := by funext i; simp

def flipTest {k:ℕ} : Test k→Test k
  | .inl i => .inl i
  | .inr (p,b) => .inr (p,!b)

theorem testSet_compl {k:ℕ}(A:Tuple E k)(t:Test k) :
    testSet (complTupleEquiv k A) t=(testSet A (flipTest t))ᶜ := by
  rcases t with i|⟨p,b⟩
  · rfl
  · cases b <;> simp [testSet,flipTest,complTupleEquiv]

theorem rankN_dual_add (M:Matroid E)(hM:M.E=Set.univ)(S:Finset E) :
    rankN M✶ S + M.eRank.toNat = rankN M Sᶜ + S.card := by
  have h:=M.eRk_dual_add_eRank (S:Set E) (by rw [hM]; exact Set.subset_univ _)
  have hc : M.E \ (S:Set E) = (↑Sᶜ : Set E) := by
    ext e; simp [hM]
  rw [hc,Set.encard_coe_eq_coe_finsetCard] at h
  have h' := congrArg ENat.toNat h
  have hMfin : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).2 inferInstance
  have hDfin : M✶.eRank ≠ ⊤ := (M✶.eRank_ne_top_iff).2 inferInstance
  have hr : M.eRk (↑Sᶜ : Set E) ≠ ⊤ := ne_top_of_le_ne_top hMfin (M.eRk_le_eRank _)
  have hd : M✶.eRk (S:Set E) ≠ ⊤ := ne_top_of_le_ne_top hDfin (M✶.eRk_le_eRank _)
  rw [ENat.toNat_add hd hMfin,ENat.toNat_add hr (by simp)] at h'
  simpa [rankN] using h'

theorem dual_rank_sum (M:Matroid E)(hM:M.E=Set.univ) :
    M.eRank.toNat+M✶.eRank.toNat=Fintype.card E := by
  have h:=M.eRank_add_eRank_dual
  rw [hM,Set.encard_univ] at h
  have h':=congrArg ENat.toNat h
  rw [ENat.toNat_add ((M.eRank_ne_top_iff).2 inferInstance) ((M✶.eRank_ne_top_iff).2 inferInstance)] at h'
  simpa using h'

def dualProfileMap {k:ℕ}(n r:ℕ)(p:Test k→ℕ×ℕ):Test k→ℕ×ℕ :=
  fun t=>let x:=p (flipTest t); (n-x.1,x.2+(n-x.1)-r)

theorem dual_profile (M:Matroid E)(hM:M.E=Set.univ){k:ℕ}(A:Tuple E k) :
    genusProfile M✶ (complTupleEquiv k A)=dualProfileMap (Fintype.card E) M.eRank.toNat (genusProfile M A) := by
  funext t
  have h:=rankN_dual_add M hM ((testSet A (flipTest t))ᶜ)
  rw [compl_compl,card_compl] at h
  simp only [genusProfile,dualProfileMap,testSet_compl,card_compl]
  exact Prod.ext rfl (by omega)

def dualEventEquiv (M:Matroid E)(hM:M.E=Set.univ){k:ℕ}(p:Test k→ℕ×ℕ) :
    {A:Tuple E k // dualProfileMap (Fintype.card E) M.eRank.toNat (genusProfile M A)=p} ≃
     {A:Tuple E k // genusProfile M✶ A=p} where
  toFun A := ⟨complTupleEquiv k A.val,by rw [dual_profile M hM]; exact A.property⟩
  invFun A := ⟨(complTupleEquiv k).symm A.val,by
    rw [←dual_profile M hM,(complTupleEquiv k).apply_symm_apply]
    exact A.property⟩
  left_inv A := Subtype.ext ((complTupleEquiv k).symm_apply_apply A.val)
  right_inv A := Subtype.ext ((complTupleEquiv k).apply_symm_apply A.val)

theorem genus_dual_eq (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    {k:ℕ}(hk:0<k)(he:genusTutte M k=genusTutte M' k):
    genusTutte M✶ k=genusTutte M'✶ k := by
  have hcard:=card_eq_of_genus M M' hM hM' hk he
  have hrank:=rank_eq_of_genus M M' hk he
  have h₁:=dual_rank_sum M hM
  have h₂:=dual_rank_sum M' hM'
  apply genus_eq_of_profileCount M✶ M'✶ M✶.eRank.toNat rfl (by omega)
  intro p
  unfold profileCount
  rw [←Nat.card_congr (dualEventEquiv M hM p),←Nat.card_congr (dualEventEquiv M' hM' p),←hcard,←hrank]
  exact general_event_eq M M' hk he (fun q=>dualProfileMap (Fintype.card E) M.eRank.toNat q=p)

#print axioms genus_dual_eq
end
end GenusTutteStep
