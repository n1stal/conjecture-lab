import PermutationCountWF
import UpperCrossWF
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklGeo
open FranklJoinImage FranklGeoBranch
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem cross_perm (W : I→Finset (Finset V)) (σ : Equiv.Perm I) (S : Finset I) :
    cross (fun i=>W (σ i)) S = cross W (S.image σ) := by
  classical
  ext X
  simp only [mem_cross]
  constructor
  · rintro ⟨a,rfl⟩
    let b (j : I) : ↥(W j) := ⟨(a (σ.symm j)).val,by simpa using (a (σ.symm j)).prop⟩
    have hb (i : I) : (b (σ i)).val=(a i).val := congrArg (fun j => (a j).val) (Equiv.symm_apply_apply σ i)
    refine ⟨b,?_⟩
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_image]
    constructor
    · rintro ⟨j,⟨i,hi,rfl⟩,hx⟩
      exact ⟨i,hi,by rwa [hb] at hx⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨σ i,⟨i,hi,rfl⟩,by rwa [hb]⟩
  · rintro ⟨a,rfl⟩
    refine ⟨fun i=>a (σ i),?_⟩
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨σ i,⟨i,hi,rfl⟩,hx⟩
    · rintro ⟨j,⟨i,hi,rfl⟩,hx⟩
      exact ⟨i,hi,hx⟩

theorem linear_le_pow (a : ℝ) (ha : 0≤a) (n : ℕ) :
    1+(n:ℝ)*a ≤ (1+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0≤1+a by linarith),
      mul_nonneg (show 0≤(n:ℝ) by positivity) (sq_nonneg a)]

/-- Marker-amplification theorem: if the log expansion of a marker-free join
of ℓ fibres is at most L+(ℓ−1)d; markers absorb all joins; q is the nonmarker
fraction; and q(1+d/L)<1, singleton branches dominate after symmetrization. -/
theorem marker_counterexample (c ε d : ℝ) (hc : 0<c) (he : 0<ε) (hd : 0≤d)
    (W : I→Finset (Finset V)) (T : Finset I) (N : ℕ) (hN : 1<N)
    (hT : T.Nonempty)
    (huc : ∀ i, FranklWeighted.UnionClosed (W i))
    (hne : ∀ i, (W i).Nonempty)
    (hrank : ∀ i∈T,(W i).card=N)
    (hmark : ∀ i∉T,W i={Finset.univ})
    (hexp : ∀ S : Finset I, S.Nonempty → S⊆T →
      Real.log ((cross W S).card:ℝ) ≤ Real.log (N:ℝ)+((S.card:ℝ)-1)*d)
    (hcontract : ((T.card:ℝ)/Fintype.card I)*(1+d/Real.log (N:ℝ))<1)
    (hsel : 1+ε ≤ c*Fintype.card I)
    (hpriv : ∀ x:V, (∑ i:I, (((W i).filter (fun A=>x∈A)).card:ℝ)/(W i).card)+ε ≤ c*Fintype.card I) :
    ∃ k, let G (S : Finset I) (σ : Equiv.Perm I) := cross (fun i=>W (σ i)) S
         FranklWeighted.UnionClosed (actual G k) ∧
         FranklWeighted.NontrivialSupport (actual G k) ∧ ∅∉actual G k ∧
         ∀ z : Ground I (Equiv.Perm I) V k, (((actual G k).filter (fun A=>z∈A)).card:ℝ)<c*(actual G k).card := by
  classical
  let G (S : Finset I) (σ : Equiv.Perm I) := cross (fun i=>W (σ i)) S
  let L := Real.log (N:ℝ)
  let q : ℝ := (T.card:ℝ)/Fintype.card I
  let P : ℝ := Fintype.card (Equiv.Perm I)
  have hI : 0<Fintype.card I := (Finset.card_pos.mpr hT).trans_le (Finset.card_le_univ T)
  have hiR : 0<(Fintype.card I:ℝ) := by exact_mod_cast hI
  have hq : 0<q := div_pos (by exact_mod_cast Finset.card_pos.mpr hT) hiR
  have hPr : 0<P := by dsimp [P]; exact_mod_cast Fintype.card_pos (α:=Equiv.Perm I)
  have hL : 0<L := Real.log_pos (by exact_mod_cast hN)
  have hnG (S : Selector I) (σ : Equiv.Perm I) : (G S.val σ).Nonempty :=
    cross_nonempty _ (fun i=>hne (σ i)) _
  have hpos (S : Selector I) : 0<fibreRank G S :=
    Finset.prod_pos (fun σ _=>Finset.card_pos.mpr (hnG S σ))
  have hlog (S : Selector I) : Real.log (fibreRank G S:ℝ) =
      ∑ σ:Equiv.Perm I,Real.log ((G S.val σ).card:ℝ) := by
    unfold fibreRank
    rw [Nat.cast_prod,Real.log_prod]
    intro σ _
    exact ne_of_gt (by exact_mod_cast Finset.card_pos.mpr (hnG S σ))
  have hG1 (i : I) (σ : Equiv.Perm I) : G (single i).val σ=W (σ i) :=
    cross_single _ (fun i=>hne (σ i)) i
  have hzero (S : Selector I) (σ : Equiv.Perm I) (h : ¬hit T S.val σ) :
      Real.log ((G S.val σ).card:ℝ)=0 := by
    unfold hit at h
    push Not at h
    obtain ⟨i,hi,ht⟩ := h
    have hm := cross_marker (fun j=>W (σ j)) (fun i=>hne (σ i)) S.val hi (hmark _ ht)
    simp [G,hm]
  have hfiltered (S : Selector I) : Real.log (fibreRank G S:ℝ) =
      ∑ σ∈slots T S.val,Real.log ((G S.val σ).card:ℝ) := by
    rw [hlog,slots,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs with h
    · rfl
    · exact hzero S σ h
  have hsingle (i : I) : Real.log (fibreRank G (single i):ℝ)=P*q*L := by
    rw [hfiltered]
    have hv : ∀ σ∈slots T (single i).val, Real.log ((G (single i).val σ).card:ℝ)=L := by
      intro σ hσ
      rw [hG1,hrank]
      exact (mem_slots.mp hσ) i (by simp [single])
    rw [Finset.sum_congr rfl hv,Finset.sum_const,nsmul_eq_mul]
    have hs := slots_single T i
    have hs' : (Fintype.card I:ℝ)*((slots T (single i).val).card:ℝ) = (T.card:ℝ)*P := by
      dsimp [single,P]; exact_mod_cast hs
    have hx : ((slots T (single i).val).card:ℝ)=P*q := by
      dsimp [q]; field_simp
      nlinarith
    rw [hx]
  have hbad (S : Selector I) (hS : 1<S.val.card) :
      Real.log (fibreRank G S:ℝ)<P*q*L := by
    let n := S.val.card-1
    let a := d/L
    have ha : 0≤a := div_nonneg hd hL.le
    have hn : 0<n := by dsimp [n]; omega
    have hn' : n+1=S.val.card := by dsimp [n]; omega
    have hnc : (n:ℝ)+1=S.val.card := by exact_mod_cast hn'
    have hcontr' : q*(1+a)<1 := hcontract
    have hp : q^n*(1+(n:ℝ)*a)<1 := by
      have hh : (q*(1+a))^n<1 := pow_lt_one₀ (by positivity) hcontr' (Nat.ne_of_gt hn)
      rw [mul_pow] at hh
      exact (mul_le_mul_of_nonneg_left (linear_le_pow a ha n) (pow_nonneg hq.le _)).trans_lt hh
    have hstep : q^S.val.card*(L+((S.val.card:ℝ)-1)*d)<q*L := by
      rw [←hn',pow_succ]
      have hd' : L*a=d := by dsimp [a]; field_simp
      rw [Nat.cast_add,Nat.cast_one]
      calc
        _ = (q^n*(1+(n:ℝ)*a))*(q*L) := by rw [←hd']; ring
        _ < _ := by simpa using mul_lt_mul_of_pos_right hp (mul_pos hq hL)
    have hbound : ∀ σ∈slots T S.val, Real.log ((G S.val σ).card:ℝ) ≤ L+((S.val.card:ℝ)-1)*d := by
      intro σ hσ
      have hx : S.val.image σ ⊆ T := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
        exact (mem_slots.mp hσ) i hi
      dsimp [G]
      rw [cross_perm]
      have h := hexp (S.val.image σ) (S.prop.image _) hx
      rwa [Finset.card_image_of_injective _ σ.injective] at h
    rw [hfiltered]
    have hcut : 0≤L+((S.val.card:ℝ)-1)*d := by
      have h' : (1:ℝ)<S.val.card := by exact_mod_cast hS
      positivity
    calc
      _ ≤ ((slots T S.val).card:ℝ)*(L+((S.val.card:ℝ)-1)*d) := by
        rw [←nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ P*q^S.val.card*(L+((S.val.card:ℝ)-1)*d) :=
        mul_le_mul_of_nonneg_right (slots_bound T S.val hI) hcut
      _ = P*(q^S.val.card*(L+((S.val.card:ℝ)-1)*d)) := by ring
      _ < P*(q*L) := mul_lt_mul_of_pos_left hstep hPr
      _ = _ := by ring
  let i0 : I := hT.choose
  let M := fibreRank G (single i0)
  have hM : 1<M := by
    have h := hsingle i0
    have h' : 0<Real.log (M:ℝ) := by dsimp [M]; rw [hsingle]; positivity
    have hh : (1:ℝ)<(M:ℝ) := (Real.log_pos_iff (by positivity)).mp h'
    exact_mod_cast hh
  have hs (i : I) : fibreRank G (single i)=M := by
    have hx : Real.log (fibreRank G (single i):ℝ)=Real.log (M:ℝ) := by dsimp [M]; rw [hsingle,hsingle]
    have hh : (fibreRank G (single i):ℝ)=(M:ℝ) :=
      Real.log_injOn_pos (show 0<(fibreRank G (single i):ℝ) by exact_mod_cast hpos (single i)) (show 0<(M:ℝ) by dsimp [M]; exact_mod_cast hpos (single i0)) hx
    exact_mod_cast hh
  have hb (S : Selector I) (h : 1<S.val.card) : fibreRank G S<M := by
    have h' : Real.log (fibreRank G S:ℝ)<Real.log (M:ℝ) := by dsimp [M]; rw [hsingle]; exact hbad S h
    have hh := (Real.log_lt_log_iff (by exact_mod_cast hpos S) (by exact_mod_cast hpos (single i0))).mp h'
    exact_mod_cast hh
  apply amplify c ε hc he G M hM _ hnG hs hb hsel
  · intro σ x
    unfold localrate
    simp only [hG1]
    let f (i : I) : ℝ := (((W i).filter (fun A=>x∈A)).card:ℝ)/(W i).card
    change (∑ i:I, f (σ i))+ε ≤ _
    rw [σ.sum_comp]
    · exact hpriv x
    · simp
  · intro S U σ A hA B hB
    exact cross_union _ (fun i=>huc (σ i)) _ _ hA hB

#print axioms marker_counterexample
end FranklGeo
