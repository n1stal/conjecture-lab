module
public import ZeroDeficits
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {E J : Type*} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
set_option linter.unusedSectionVars false

def fiberCount (B:Finset E) (w:E→J) (j:J) : ℕ := (B.filter (fun e=>w e=j)).card

def fiberRank (M:Matroid E) (w:E→J) (j:J) : ℕ := (M.eRk {e | w e=j}).toNat

def unionRank (M:Matroid E) (w:E→J) (I:Finset J) : ℕ := (M.eRk {e | w e∈I}).toNat

theorem base_card_rank (M:Matroid E) (B:Finset E) (hB:M.IsBase (B:Set E)) : B.card=M.eRank.toNat := by
  have h := hB.encard_eq_eRank
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact (congrArg ENat.toNat h)

theorem finite_rank_ne_top (M:Matroid E) (X:Set E) : M.eRk X≠⊤ :=
  ne_top_of_le_ne_top ((Set.toFinite X).encard_lt_top.ne) (M.eRk_le_encard X)

theorem indep_filter_bound (M:Matroid E) (B:Finset E) (hB:M.Indep (B:Set E)) (P:E→Prop) [DecidablePred P] :
    (B.filter P).card ≤ (M.eRk {e | P e}).toNat := by
  have hi : M.Indep (↑(B.filter P):Set E) := hB.subset (by intro e he; exact (Finset.mem_filter.mp he).1)
  have hh := hi.encard_le_eRk_of_subset (X:={e|P e}) (by simp)
  rw [Set.encard_coe_eq_coe_finsetCard] at hh
  exact ENat.toNat_le_toNat hh (finite_rank_ne_top M _)

theorem sum_fiberCount (B:Finset E) (w:E→J) (I:Finset J) :
    ∑ j∈I,fiberCount B w j = (B.filter (fun e=>w e∈I)).card := by
  exact Finset.sum_card_fiberwise_eq_card_filter B I w

theorem sum_fiberCount_univ (B:Finset E) (w:E→J) : ∑ j,fiberCount B w j=B.card := by
  rw [sum_fiberCount]; simp

theorem fiberCount_compl (B:Finset E) (w:E→J) (j:J) :
    fiberCount B w j + fiberCount Bᶜ w j = fiberCount Finset.univ w j := by
  unfold fiberCount
  rw [←Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_compl,Finset.mem_univ,true_and]
    tauto
  · exact Finset.disjoint_left.mpr (fun e he he' => (Finset.mem_compl.mp (Finset.mem_filter.mp he').1) (Finset.mem_filter.mp he).1)

/-- The exact residue count lemma of Schrijver–Seymour §3, specialized to residue zero.
No representability hypothesis is used for this combinatorial step. -/
theorem residue_counts (M:Matroid E) (hE:M.E=univ) (w:E→J) (p:ℕ) (_hp:0<p)
    (hprimal:∑ j,fiberRank M w j < M.eRank.toNat+p)
    (hdual:∑ j,fiberRank M✶ w j < M✶.eRank.toNat+p)
    (hmod:∀ A:Finset E,∃ B:Finset E,M.IsBase (B:Set E) ∧ p∣(B∩A).card) :
    ∃ a:J→ℕ,(∀ j,p∣a j) ∧ (∑ j,a j)=M.eRank.toNat ∧
      ∀ I:Finset J, ∑ j∈I,a j ≤ unionRank M w I := by
  classical
  choose b hb hbdiv using hmod
  let a : J→ℕ := fun j=> fiberCount (b (Finset.univ.filter (fun e=>w e=j))) w j
  have ha (j:J) : p∣a j := by
    convert hbdiv (Finset.univ.filter (fun e=>w e=j)) using 1
    unfold a fiberCount
    congr 1
    ext e; simp [and_comm]
  have haUpper (j:J) : a j ≤ fiberRank M w j := indep_filter_bound M _ (hb _).indep _
  have haLower (j:J) : fiberCount Finset.univ w j ≤ a j+fiberRank M✶ w j := by
    let B := b (Finset.univ.filter (fun e=>w e=j))
    have hBc : M✶.IsBase (↑(Bᶜ):Set E) := by
      have he := (hb (Finset.univ.filter (fun e=>w e=j))).compl_isBase_dual
      rw [hE] at he
      simpa [Set.compl_eq_univ_sdiff] using he
    have hx := indep_filter_bound M✶ Bᶜ hBc.indep (fun e=>w e=j)
    have he := fiberCount_compl B w j
    change fiberCount Finset.univ w j ≤ fiberCount B w j+fiberRank M✶ w j
    change fiberCount Bᶜ w j ≤ fiberRank M✶ w j at hx
    omega
  have hI (I:Finset J) : ∑ j∈I,a j ≤ unionRank M w I := by
    let A := Finset.univ.filter (fun e=>w e∈I)
    let B := b A
    have hB : M.IsBase (B:Set E) := hb A
    let c : J→ℕ := fiberCount B w
    have hcUpper (j:J) : c j ≤ fiberRank M w j := indep_filter_bound M B hB.indep _
    have htotal : ∑ j,c j=M.eRank.toNat := by rw [sum_fiberCount_univ,base_card_rank M B hB]
    have hd : p∣∑ j∈I,c j := by
      rw [sum_fiberCount]
      convert hbdiv A using 1
      congr 1; ext e; simp [A,B,and_comm]
    have had : p∣∑ j∈I,a j := Finset.dvd_sum (fun j _=>ha j)
    have hsumUpper : ∑ j∈I,a j ≤ ∑ j∈I,fiberRank M w j := Finset.sum_le_sum (fun j _=>haUpper j)
    have hcRest : ∑ j∈Iᶜ,c j ≤ ∑ j∈Iᶜ,fiberRank M w j := Finset.sum_le_sum (fun j _=>hcUpper j)
    have hcSum := Finset.sum_add_sum_compl I c
    have hRankSum := Finset.sum_add_sum_compl I (fiberRank M w)
    have hclose : ∑ j∈I,a j < (∑ j∈I,c j)+p := by omega
    have hle : ∑ j∈I,a j ≤ ∑ j∈I,c j := by
      obtain ⟨x,hx⟩ := had; obtain ⟨y,hy⟩ := hd
      by_contra hn
      push Not at hn
      have hxy : y<x := by
        by_contra hh; push Not at hh
        have ht := Nat.mul_le_mul_left p hh
        omega
      have hgap := Nat.mul_le_mul_left p (show y+1≤x by omega)
      rw [Nat.mul_add,Nat.mul_one] at hgap
      omega
    apply hle.trans
    rw [sum_fiberCount]
    exact indep_filter_bound M B hB.indep _
  refine ⟨a,ha,?_,hI⟩
  have htotalUpper := hI Finset.univ
  simp [unionRank, ←hE, Matroid.eRk_ground] at htotalUpper
  have htotalLower := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>haLower j)
  rw [sum_fiberCount_univ,Finset.card_univ,Finset.sum_add_distrib] at htotalLower
  have hr := M.eRank_add_eRank_dual
  rw [hE,Set.encard_univ] at hr
  have hrf := congrArg ENat.toNat hr
  have hr1 : M.eRank ≠ ⊤ := by rw [←Matroid.eRk_ground]; exact finite_rank_ne_top M _
  have hr2 : M✶.eRank ≠ ⊤ := by rw [←Matroid.eRk_ground]; exact finite_rank_ne_top M✶ _
  rw [ENat.toNat_add hr1 hr2] at hrf
  simp at hrf
  have hclose : M.eRank.toNat < (∑ j,a j)+p := by omega
  have hd : p∣∑ j,a j := Finset.dvd_sum (fun j _=>ha j)
  let B := b Finset.univ
  have hB : M.IsBase (B:Set E) := hb Finset.univ
  have hBd : p∣(B∩Finset.univ).card := hbdiv Finset.univ
  rw [Finset.inter_univ,base_card_rank M B hB] at hBd
  obtain ⟨x,hx⟩ := hd; obtain ⟨y,hy⟩ := hBd
  by_contra hn
  have hlt : ∑ j,a j < M.eRank.toNat := lt_of_le_of_ne htotalUpper hn
  have hxy : x<y := by
    by_contra hh; push Not at hh
    have ht := Nat.mul_le_mul_left p hh
    omega
  have hgap := Nat.mul_le_mul_left p (show x+1≤y by omega)
  rw [Nat.mul_add,Nat.mul_one] at hgap
  omega

end DeterminantalKneser
