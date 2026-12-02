module
public import ZeroCounts
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {E : Type*} [Fintype E] [DecidableEq E]
set_option linter.unusedSectionVars false

/-- Source §3 rank definition of p-connected matroid. -/
def MatroidPConnected (M:Matroid E) (p:ℕ) : Prop :=
  ∀ A:Finset E, (M.eRk (A:Set E)).toNat < M.eRank.toNat →
    (M.eRk (↑(Aᶜ):Set E)).toNat < M.eRank.toNat →
    M.eRank.toNat+p-1 ≤ (M.eRk (A:Set E)).toNat+(M.eRk (↑(Aᶜ):Set E)).toNat

/-- Every attainable interval of counts in a fixed subset is filled by bases. -/
theorem base_count_interval (M:Matroid E) (hE:M.E=univ) (A:Finset E) (n:ℕ)
    (hlo:M.eRank.toNat-(M.eRk (↑(Aᶜ):Set E)).toNat ≤ n)
    (hhi:n≤(M.eRk (A:Set E)).toNat) :
    ∃ B:Finset E,M.IsBase (B:Set E) ∧ (B∩A).card=n := by
  classical
  obtain ⟨I,hI⟩ := M.exists_isBasis (↑(Aᶜ):Set E) (by rw [hE]; exact subset_univ _)
  obtain ⟨B,hB,hBI⟩ := hI.exists_isBasis_inter_eq_of_superset (Y:=M.E) (by rw [hE]; exact subset_univ _)
  have hBbase := Matroid.isBasis_ground_iff.mp hB
  let B1 := B.toFinset
  have hB1 : M.IsBase (B1:Set E) := by simpa [B1] using hBbase
  have hBc : (B1∩Aᶜ).card = (M.eRk (↑(Aᶜ):Set E)).toNat := by
    have he : ((↑(B1∩Aᶜ):Set E))=I := by simpa [B1] using hBI
    have hr := hI.encard_eq_eRk
    rw [←he, Set.encard_coe_eq_coe_finsetCard] at hr
    exact congrArg ENat.toNat hr
  have hBsum : (B1∩A).card+(B1∩Aᶜ).card=B1.card := by
    rw [←Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_compl]; tauto
    · exact Finset.disjoint_left.mpr (fun e he hf=> (Finset.mem_compl.mp (Finset.mem_inter.mp hf).2) (Finset.mem_inter.mp he).2)
  have hBmin : (B1∩A).card≤n := by
    have hb := base_card_rank M B1 hB1
    omega
  obtain ⟨J,hJ,hsub⟩ := (hB1.indep.subset (show ((↑(B1∩A):Finset E):Set E) ⊆ (B1:Set E) by intro e he; exact (Finset.mem_inter.mp he).1)).subset_isBasis_of_subset (X:=(A:Set E)) (by intro e he; exact (Finset.mem_inter.mp he).2) (by rw [hE]; exact subset_univ _)
  let Jf := J.toFinset
  have hJcard : Jf.card=(M.eRk (A:Set E)).toNat := by
    have he := hJ.encard_eq_eRk
    rw [←show (↑Jf:Set E)=J by simp [Jf], Set.encard_coe_eq_coe_finsetCard] at he
    exact congrArg ENat.toNat he
  have hsubf : B1∩A ⊆ Jf := by simpa [Jf] using hsub
  obtain ⟨X,hBX,hXJ,hXcard⟩ := Finset.exists_subsuperset_card_eq hsubf hBmin (hhi.trans_eq hJcard.symm)
  have hX : M.Indep (X:Set E) := hJ.indep.subset (by simpa [Jf] using hXJ)
  obtain ⟨D,hD,hXD,hDB⟩ := hX.exists_isBase_subset_union_isBase hB1
  let Df := D.toFinset
  refine ⟨Df,by simpa [Df] using hD,?_⟩
  have he : Df∩A=X := by
    ext e
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨heD,heA⟩
      have h' := hDB (show e∈D by simpa [Df] using heD)
      rcases h' with heX|heB
      · exact heX
      · exact hBX (Finset.mem_inter.mpr ⟨heB,heA⟩)
    · intro he
      refine ⟨by simpa [Df] using hXD (show e∈(X:Set E) from he),?_⟩
      have hx := hXJ he
      exact hJ.subset (by simpa [Jf] using hx)
  rw [he,hXcard]

/-- Source Lemma 3.5 valid for every positive p, not just primes. -/
theorem pconnected_count (M:Matroid E) (hE:M.E=univ) (p:ℕ) (hp:0<p)
    (hC:MatroidPConnected M p) (hdiv:p∣M.eRank.toNat) :
    ∀ A:Finset E,∃ B:Finset E,M.IsBase (B:Set E) ∧ p∣(B∩A).card := by
  classical
  intro A
  let R := M.eRank.toNat
  let a := (M.eRk (A:Set E)).toNat
  let b := (M.eRk (↑(Aᶜ):Set E)).toNat
  have ha : a≤R := ENat.toNat_le_toNat (M.eRk_le_eRank _) (by rw [←Matroid.eRk_ground]; exact finite_rank_ne_top M _)
  have hb : b≤R := ENat.toNat_le_toNat (M.eRk_le_eRank _) (by rw [←Matroid.eRk_ground]; exact finite_rank_ne_top M _)
  by_cases haeq:a=R
  · obtain ⟨B,hB,hBc⟩ := base_count_interval M hE A R (by omega) (by omega)
    exact ⟨B,hB,by rwa [hBc]⟩
  by_cases hbeq:b=R
  · obtain ⟨B,hB,hBc⟩ := base_count_interval M hE A 0 (by change R-b≤0; omega) (Nat.zero_le _)
    exact ⟨B,hB,by simp [hBc]⟩
  have hh := hC A (show a<R by omega) (show b<R by omega)
  change R+p-1≤a+b at hh
  let n := p*(a/p)
  have hn : n+(a%p)=a := by dsimp [n]; have := Nat.mod_add_div a p; omega
  have hmod := Nat.mod_lt a hp
  have hlo:R-b≤n := by omega
  have hhi:n≤a := by omega
  obtain ⟨B,hB,hBc⟩ := base_count_interval M hE A n hlo hhi
  exact ⟨B,hB,by rw [hBc]; exact ⟨a/p,rfl⟩⟩

end DeterminantalKneser
