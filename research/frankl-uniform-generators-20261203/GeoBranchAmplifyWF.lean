import GeoBranchCountsWF
open scoped BigOperators
noncomputable section
-- The selector and slot types are intentionally independent.
set_option linter.unusedSectionVars false
namespace FranklGeoBranch
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J] [DecidableEq V]

def single (i : I) : Selector I := ⟨{i},Finset.singleton_nonempty i⟩

def singleEmb (I : Type) [Fintype I] [DecidableEq I] : I ↪ Selector I where
  toFun := single
  inj' := by intro i j e; simpa [single] using congrArg Subtype.val e

def good (I : Type) [Fintype I] [DecidableEq I] : Finset (Selector I) :=
  Finset.univ.map (singleEmb I)

theorem in_good_card (S : Selector I) : S ∈ good I ↔ S.val.card = 1 := by
  constructor
  · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    change ({i}:Finset I).card = 1
    simp
  · intro h
    obtain ⟨i,e⟩ := Finset.card_eq_one.mp h
    apply Finset.mem_map.mpr ⟨i,Finset.mem_univ _,?_⟩
    apply Subtype.ext
    exact e.symm

def localrate (G : Finset I → J → Finset (Finset V)) (S : Selector I)
    (t : J) (x : V) : ℝ :=
  ((G S.val t).filter (fun A => x∈A)).card / (G S.val t).card

/-- An exact finite amplification theorem. All its hypotheses concern
finite sets, cardinalities and singleton branch occurrence means. -/
theorem amplify (c ε : ℝ) (hc : 0<c) (hε : 0<ε)
    (G : Finset I → J → Finset (Finset V)) (M : ℕ) (hM : 1<M)
    (hcross : ∀ S T : Selector I, ∀ t : J, ∀ A ∈ G S.val t, ∀ B ∈ G T.val t,
      A∪B ∈ G (S.val∪T.val) t)
    (hne : ∀ S : Selector I, ∀ t : J, (G S.val t).Nonempty)
    (hs : ∀ i : I, fibreRank G (single i)=M)
    (hb : ∀ S : Selector I, 1<S.val.card → fibreRank G S<M)
    (hsel : 1+ε ≤ c*Fintype.card I)
    (hpriv : ∀ (t : J) x, (∑ i: I, localrate G (single i) t x)+ε ≤ c*Fintype.card I) :
    ∃ k, FranklWeighted.UnionClosed (actual G k) ∧
      FranklWeighted.NontrivialSupport (actual G k) ∧ ∅ ∉ actual G k ∧
      ∀ z : Ground I J V k, (((actual G k).filter (fun A => z∈A)).card : ℝ) < c*(actual G k).card := by
  classical
  let r : ℝ := Fintype.card I
  let N : ℝ := Fintype.card (Selector I)
  let d : ℝ := ((M:ℝ)-1)/M
  have hMp : 0<(M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hM)
  have hd0 : 0≤d := by
    dsimp [d]
    have hm1 : (1:ℝ)<M := by exact_mod_cast hM
    exact div_nonneg (by linarith) hMp.le
  have hd1 : d<1 := by dsimp [d]; rw [div_lt_iff₀ hMp]; linarith
  have hNp : 0<N+1 := by dsimp [N]; positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hNp) hd1
  let W : ℝ := (M:ℝ)^k
  have hW : 0<W := pow_pos hMp _
  have hsmall : N*d^k < ε := by
    have h := (lt_div_iff₀ hNp).mp hk
    nlinarith [pow_nonneg hd0 k]
  have hbad : ∀ S : Selector I, S ∉ good I → (fibreRank G S:ℝ)^k ≤ W*d^k := by
    intro S hm
    have h0 : 0<S.val.card := Finset.card_pos.mpr S.prop
    have h1 : S.val.card≠1 := by intro h; exact hm ((in_good_card S).2 h)
    have h2 : 1<S.val.card := by omega
    have h3 : (fibreRank G S:ℝ) ≤ (M:ℝ)-1 := by
      have hn : fibreRank G S + 1 ≤ M := hb S h2
      have hr : (fibreRank G S:ℝ)+1 ≤ M := by exact_mod_cast hn
      linarith
    have hp := pow_le_pow_left₀ (by positivity : 0≤(fibreRank G S:ℝ)) h3 k
    calc
      _ ≤ ((M:ℝ)-1)^k := hp
      _ = W*d^k := by dsimp [W,d]; rw [div_pow]; field_simp
  have hsum (f : Selector I→ℝ) (hf : ∀ S, f S ≤ (fibreRank G S:ℝ)^k) :
      ∑ S, f S < (∑ i:I, f (single i)) + ε*W := by
    have he := Finset.sum_sdiff (f:=f) (show good I ⊆ Finset.univ from Finset.subset_univ _)
    have hgood : ∑ S ∈ good I, f S = ∑ i:I, f (single i) := by
      rw [good, Finset.sum_map]; rfl
    have hh : ∑ S ∈ Finset.univ \ good I, f S ≤ N*(W*d^k) := by
      calc
        _ ≤ ((Finset.univ \ good I).card:ℝ)*(W*d^k) := by
          rw [← nsmul_eq_mul]
          exact (Finset.sum_le_card_nsmul (Finset.univ \ good I) f (W*d^k)
            (fun S hS => (hf S).trans (hbad S (Finset.mem_sdiff.mp hS).2)))
        _ ≤ N*(W*d^k) := by
          apply mul_le_mul_of_nonneg_right
          · dsimp [N]
            exact_mod_cast (Finset.card_le_univ (Finset.univ \ good I))
          · positivity
    rw [hgood] at he
    nlinarith [mul_lt_mul_of_pos_right hsmall hW]
  have hcard : r*W ≤ ((actual G k).card:ℝ) := by
    rw [actual_card,Nat.cast_sum]
    simp only [Nat.cast_pow]
    have hg : ∑ S ∈ good I, (fibreRank G S:ℝ)^k = r*W := by
      rw [good,Finset.sum_map]
      change ∑ i:I, (fibreRank G (single i):ℝ)^k = r*W
      simp [hs,r,W,mul_comm]
    rw [←hg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hnr : Nonempty I := by
    by_contra h
    let _ : IsEmpty I := ⟨fun x => h ⟨x⟩⟩
    have hh : Fintype.card I = 0 := Fintype.card_eq_zero
    rw [hh,Nat.cast_zero,mul_zero] at hsel
    linarith
  let i0 : I := Classical.choice hnr
  have hnt : FranklWeighted.NontrivialSupport (actual G k) := by
    let cfg : Config G k := ⟨single i0,fun _ t =>
      ⟨(hne (single i0) t).choose,(hne (single i0) t).choose_spec⟩⟩
    refine ⟨flatten G k cfg,Finset.mem_map.mpr ⟨cfg,Finset.mem_univ _,rfl⟩,Sum.inl i0,?_⟩
    simp [cfg,single]
  refine ⟨k,actual_uc G k hcross,hnt,actual_noEmpty G k,?_⟩
  intro z
  cases z with
  | inl i =>
    rw [branch_sel_occ,Nat.cast_sum]
    let f (S : Selector I) : ℝ := if i ∈ S.val then (fibreRank G S:ℝ)^k else 0
    have he : ∑ S:Selector I, ((if i∈S.val then fibreRank G S^k else 0 : ℕ):ℝ) = ∑ S, f S := by
      apply Finset.sum_congr rfl
      intro S _
      simp [f]
    rw [he]
    have hf : ∀ S, f S ≤ (fibreRank G S:ℝ)^k := by
      intro S; unfold f; split_ifs
      · exact le_rfl
      · positivity
    have hg : ∑ j:I, f (single j)=W := by
      simp only [f,hs]
      have hh (j : I) : i ∈ (single j).val ↔ i=j := by simp [single]
      simp only [hh]
      simp [W]
    have hh := hsum f hf
    rw [hg] at hh
    calc
      _ < W+ε*W := hh
      _ ≤ c*(r*W) := by dsimp [r]; nlinarith [mul_le_mul_of_nonneg_right hsel hW.le]
      _ ≤ c*((actual G k).card:ℝ) := mul_le_mul_of_nonneg_left hcard hc.le
  | inr j =>
    obtain ⟨a,t,x⟩ := j
    rw [branch_priv_occ,Nat.cast_sum]
    let f (S : Selector I) := (occ (fun u : Local G S k => x ∈ (u a t).val):ℝ)
    have hf : ∀ S, f S ≤ (fibreRank G S:ℝ)^k := by
      intro S
      have hh := occ_mono (fun u : Local G S k => x∈(u a t).val)
      rw [local_card] at hh
      dsimp [f]
      exact_mod_cast hh
    have hg : ∑ i:I, f (single i)= W*(∑ i:I, localrate G (single i) t x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hh := local_priv_mul G k (single i) a t x
      have hh' : f (single i) * ((G (single i).val t).card:ℝ)
          = W * (((G (single i).val t).filter (fun A => x∈A)).card:ℝ) := by
        rw [hs i] at hh
        dsimp [f,W]
        exact_mod_cast hh
      have hpos : 0<((G (single i).val t).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hne (single i) t)
      unfold localrate
      field_simp
      convert hh' using 1
    have hh := hsum f hf
    rw [hg] at hh
    change ∑ S, f S < _
    calc
      _ < W*(∑ i:I, localrate G (single i) t x)+ε*W := hh
      _ ≤ c*(r*W) := by dsimp [r]; nlinarith [mul_le_mul_of_nonneg_right (hpriv t x) hW.le]
      _ ≤ c*((actual G k).card:ℝ) := mul_le_mul_of_nonneg_left hcard hc.le

#print axioms amplify
end FranklGeoBranch
