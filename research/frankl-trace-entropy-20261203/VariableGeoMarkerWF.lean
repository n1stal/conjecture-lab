import GeoFrequencyWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklGeo
open FranklJoinImage FranklGeoBranch
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Exact uniform distribution of an image under all permutations. -/
theorem sum_perm_eval (f:I→ℝ) (i:I) :
    (Fintype.card I:ℝ)*(∑ σ:Equiv.Perm I,f (σ i)) =
      (Fintype.card (Equiv.Perm I):ℝ)*(∑ j:I,f j) := by
  classical
  have hEq (j:I) : (∑ σ:Equiv.Perm I,f (σ j))=(∑ σ:Equiv.Perm I,f (σ i)) := by
    let e : Equiv.Perm I ≃ Equiv.Perm I :=
      { toFun := fun σ=>(Equiv.swap i j).trans σ
        invFun := fun σ=>(Equiv.swap i j).trans σ
        left_inv := by intro σ; ext x; simp
        right_inv := by intro σ; ext x; simp }
    apply Fintype.sum_equiv e
    intro σ
    change f (σ j)=f (σ (Equiv.swap i j i))
    simp
  have hh : (∑ j:I,∑ σ:Equiv.Perm I,f (σ j)) =
      (Fintype.card I:ℝ)*(∑ σ:Equiv.Perm I,f (σ i)) := by
    simp only [hEq,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  rw [←hh,Finset.sum_comm]
  have hs (σ:Equiv.Perm I) : (∑ j:I,f (σ j))=∑ j:I,f j := by
    rw [σ.sum_comp]
    simp
  simp [hs,nsmul_eq_mul]

/-- Geometric marker contraction with *unequal* nonmarker ranks.
Let L be their average log rank and q their fraction. If all joins
without a marker have rank <= M and q log M < L, the actual family
has all coordinate frequencies below c. -/
theorem variable_marker_counterexample (c ε L : ℝ) (hc:0<c) (he:0<ε) (hL:0<L)
    (W:I→Finset (Finset V)) (T:Finset I) (M:ℕ) (hM:1<M) (hT:T.Nonempty)
    (huc:∀ i,FranklWeighted.UnionClosed (W i)) (hne:∀ i,(W i).Nonempty)
    (hmark:∀ i∉T,W i={Finset.univ})
    (hcap:∀ S:Finset I,S.Nonempty→S⊆T→(cross W S).card≤M)
    (havg:(∑ i∈T,Real.log ((W i).card:ℝ))=(T.card:ℝ)*L)
    (hcontract:((T.card:ℝ)/Fintype.card I)*Real.log (M:ℝ)<L)
    (hsel:1+ε≤c*Fintype.card I)
    (hpriv:∀ x:V,(∑ i:I,(((W i).filter (fun A=>x∈A)).card:ℝ)/(W i).card)+ε≤c*Fintype.card I) :
    ∃ k, let G (S:Finset I) (σ:Equiv.Perm I):=cross (fun i=>W (σ i)) S
         FranklWeighted.UnionClosed (actual G k) ∧ FranklWeighted.NontrivialSupport (actual G k) ∧ ∅∉actual G k ∧
         ∀ z:Ground I (Equiv.Perm I) V k, (((actual G k).filter (fun A=>z∈A)).card:ℝ)<c*(actual G k).card := by
  classical
  let G (S:Finset I) (σ:Equiv.Perm I) := cross (fun i=>W (σ i)) S
  let q : ℝ := (T.card:ℝ)/Fintype.card I
  let P : ℝ := Fintype.card (Equiv.Perm I)
  have hI : 0<Fintype.card I := (Finset.card_pos.mpr hT).trans_le (Finset.card_le_univ T)
  have hiR : 0<(Fintype.card I:ℝ) := by exact_mod_cast hI
  have hq : 0<q := div_pos (by exact_mod_cast Finset.card_pos.mpr hT) hiR
  have hq1 : q≤1 := (div_le_one hiR).2 (by exact_mod_cast Finset.card_le_univ T)
  have hPr : 0<P := by dsimp [P]; exact_mod_cast Fintype.card_pos (α:=Equiv.Perm I)
  have hlogM : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hnG (S:Selector I) (σ:Equiv.Perm I) : (G S.val σ).Nonempty :=
    cross_nonempty _ (fun i=>hne (σ i)) _
  have hpos (S:Selector I) : 0<fibreRank G S :=
    Finset.prod_pos (fun σ _=>Finset.card_pos.mpr (hnG S σ))
  have hlog (S:Selector I) : Real.log (fibreRank G S:ℝ) =
      ∑ σ:Equiv.Perm I,Real.log ((G S.val σ).card:ℝ) := by
    unfold fibreRank
    rw [Nat.cast_prod,Real.log_prod]
    intro σ _
    exact ne_of_gt (by exact_mod_cast Finset.card_pos.mpr (hnG S σ))
  have hG1 (i:I) (σ:Equiv.Perm I) : G (single i).val σ=W (σ i) :=
    cross_single _ (fun i=>hne (σ i)) i
  have hzero (S:Selector I) (σ:Equiv.Perm I) (h:¬hit T S.val σ) :
      Real.log ((G S.val σ).card:ℝ)=0 := by
    unfold hit at h
    push Not at h
    obtain ⟨i,hi,ht⟩:=h
    have hh:=cross_marker (fun j=>W (σ j)) (fun i=>hne (σ i)) S.val hi (hmark _ ht)
    simp [G,hh]
  have hfiltered (S:Selector I) : Real.log (fibreRank G S:ℝ) =
      ∑ σ∈slots T S.val,Real.log ((G S.val σ).card:ℝ) := by
    rw [hlog,slots,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs with h
    · rfl
    · exact hzero S σ h
  have hsum : (∑ i:I,Real.log ((W i).card:ℝ))=(T.card:ℝ)*L := by
    rw [←havg]
    symm
    exact Finset.sum_subset (Finset.subset_univ T) (fun i _ hi=>by simp [hmark i hi])
  have hsingle (i:I) : Real.log (fibreRank G (single i):ℝ)=P*q*L := by
    rw [hlog]
    simp only [hG1]
    have h:=sum_perm_eval (fun i=>Real.log ((W i).card:ℝ)) i
    rw [hsum] at h
    dsimp [P,q]
    field_simp
    nlinarith
  have hbad (S:Selector I) (hS:1<S.val.card) :
      Real.log (fibreRank G S:ℝ)<P*q*L := by
    have hbound : ∀ σ∈slots T S.val, Real.log ((G S.val σ).card:ℝ)≤Real.log (M:ℝ) := by
      intro σ hσ
      have hx:S.val.image σ⊆T := by
        intro j hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
        exact (mem_slots.mp hσ) i hi
      dsimp [G]
      rw [cross_perm]
      exact Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr (cross_nonempty W hne _))
        (by exact_mod_cast hcap (S.val.image σ) (S.prop.image _) hx)
    rw [hfiltered]
    have hp : q^S.val.card≤q^2 := by
      have he : S.val.card=2+(S.val.card-2) := by omega
      rw [he,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq1)
    calc
      _ ≤ ((slots T S.val).card:ℝ)*Real.log (M:ℝ) := by
        rw [←nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ P*q^S.val.card*Real.log (M:ℝ) :=
        mul_le_mul_of_nonneg_right (slots_bound T S.val hI) hlogM.le
      _ ≤ P*q^2*Real.log (M:ℝ) := by gcongr
      _ = (P*q)*(q*Real.log (M:ℝ)) := by ring
      _ < P*q*L := mul_lt_mul_of_pos_left hcontract (mul_pos hPr hq)
  let i0:I:=hT.choose
  let K:=fibreRank G (single i0)
  have hK:1<K := by
    have h':0<Real.log (K:ℝ) := by dsimp [K]; rw [hsingle]; positivity
    have hh: (1:ℝ)<(K:ℝ) := (Real.log_pos_iff (by positivity)).mp h'
    exact_mod_cast hh
  have hs (i:I) : fibreRank G (single i)=K := by
    have hx:Real.log (fibreRank G (single i):ℝ)=Real.log (K:ℝ) := by dsimp [K]; rw [hsingle,hsingle]
    have hh: (fibreRank G (single i):ℝ)=(K:ℝ) :=
      Real.log_injOn_pos (show 0<(fibreRank G (single i):ℝ) by exact_mod_cast hpos (single i))
        (show 0<(K:ℝ) by dsimp [K]; exact_mod_cast hpos (single i0)) hx
    exact_mod_cast hh
  have hb (S:Selector I) (h:1<S.val.card) : fibreRank G S<K := by
    have h':Real.log (fibreRank G S:ℝ)<Real.log (K:ℝ) := by dsimp [K]; rw [hsingle]; exact hbad S h
    have hh:=(Real.log_lt_log_iff (by exact_mod_cast hpos S) (by exact_mod_cast hpos (single i0))).mp h'
    exact_mod_cast hh
  apply amplify c ε hc he G K hK _ hnG hs hb hsel
  · intro σ x
    unfold localrate
    simp only [hG1]
    let f (i:I):ℝ := (((W i).filter (fun A=>x∈A)).card:ℝ)/(W i).card
    change (∑ i:I,f (σ i))+ε≤_
    rw [σ.sum_comp]
    · exact hpriv x
    · simp
  · intro S U σ A hA B hB
    exact cross_union _ (fun i=>huc (σ i)) _ _ hA hB

#print axioms variable_marker_counterexample
end FranklGeo
