module
public import BaxterDissociation
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

abbrev Signs (m:ℕ) := Fin m→Bool
def sign (b:Bool):ℝ := if b then 1 else -1
lemma sign_neg (b:Bool):sign (!b)=-sign b := by cases b <;> norm_num [sign]
lemma sign_abs (b:Bool):|sign b|=1 := by cases b <;> norm_num [sign]
lemma sign_cases (b:Bool):sign b=1∨sign b= -1 := by cases b <;> simp [sign]

def flipSign {m:ℕ}(i:Fin m)(σ:Signs m):Signs m :=
  Function.update σ i (!σ i)
lemma flipSign_involutive {m:ℕ}(i:Fin m):Function.Involutive (flipSign i) := by
  intro σ
  funext j
  by_cases h:j=i
  · subst j;simp [flipSign]
  · simp [flipSign,Function.update_of_ne h]
def flipSignEquiv {m:ℕ}(i:Fin m):Signs m≃Signs m :=
  ⟨flipSign i,flipSign i,flipSign_involutive i,flipSign_involutive i⟩

abbrev SWord (l m:ℕ) := Fin l→Fin m
def multiplicity {l m:ℕ}(w:SWord l m)(i:Fin m):ℕ :=
  (Finset.univ.filter (fun j => w j=i)).card
def EvenWord {l m:ℕ}(w:SWord l m):Prop := ∀ i,(multiplicity w i)%2=0
instance {l m:ℕ}(w:SWord l m):Decidable (EvenWord w) := by unfold EvenWord;infer_instance
def signProduct {l m:ℕ}(σ:Signs m)(w:SWord l m):ℝ :=
  ∏ j:Fin l,sign (σ (w j))

lemma multiplicity_sum {l m:ℕ}(w:SWord l m):∑ i:Fin m,multiplicity w i=l := by
  have h:=Finset.card_eq_sum_card_fiberwise (f:=w)
      (s:=Finset.univ) (t:=Finset.univ) (by intro i hi;simp)
  simpa [multiplicity] using h.symm

lemma signProduct_flip {l m:ℕ}(σ:Signs m)(w:SWord l m)(i:Fin m):
    signProduct (flipSign i σ) w=(-1:ℝ)^(multiplicity w i)*signProduct σ w := by
  have hh(j:Fin l):sign (flipSign i σ (w j))=
      (if w j=i then (-1:ℝ) else 1)*sign (σ (w j)) := by
    by_cases h:w j=i
    · simp [flipSign,h,sign_neg]
    · simp [flipSign,Function.update_of_ne h,h]
  unfold signProduct
  simp_rw [hh,Finset.prod_mul_distrib]
  congr 1
  rw [←Finset.prod_filter]
  simp [multiplicity]

lemma signProduct_abs {l m:ℕ}(σ:Signs m)(w:SWord l m):|signProduct σ w|=1 := by
  unfold signProduct
  rw [Finset.abs_prod]
  simp [sign_abs]

lemma odd_word_cancels {l m:ℕ}(w:SWord l m)(h:¬EvenWord w):
    ∑ σ:Signs m,signProduct σ w=0 := by
  unfold EvenWord at h
  push Not at h
  obtain ⟨i,hi⟩:=h
  have hpow:(-1:ℝ)^(multiplicity w i)=-1 := by
    have he:multiplicity w i=2*(multiplicity w i/2)+1 := by omega
    conv_lhs => rw [he,pow_add,pow_mul]
    norm_num
  have hsum:(∑ σ:Signs m,signProduct σ w)=
      ∑ σ:Signs m,signProduct (flipSign i σ) w := by
    symm
    apply Fintype.sum_equiv (flipSignEquiv i) _ _
    intro σ;rfl
  simp_rw [signProduct_flip,hpow,←Finset.mul_sum] at hsum
  linarith

def wordImage {l m:ℕ}(w:SWord l m):Finset (Fin m) := Finset.univ.image w

lemma even_word_small_image {m s:ℕ}(w:SWord (2*s) m)(he:EvenWord w):
    (wordImage w).card≤s := by
  have hsum:=multiplicity_sum w
  have hbound:2*(wordImage w).card≤∑ i:Fin m,multiplicity w i := by
    calc
      _ = ∑ i∈wordImage w,(2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i∈wordImage w,multiplicity w i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi':i∈Finset.univ.image w:=hi
        obtain ⟨j,hj,hj'⟩:=Finset.mem_image.mp hi'
        have hpos:0<multiplicity w i:=Finset.card_pos.mpr
          ⟨j,by simp [hj']⟩
        have hd:=he i
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i hi hn => Nat.zero_le _)
  omega

/-- An even word of length 2s factors through at most s distinct
indices. Encoding it by a padded size-s alphabet gives the easy
moment constant s^(2s) m^s, with no asymptotic estimate. -/
lemma even_word_factor {m s:ℕ}(hm:0<m)(w:SWord (2*s) m)(he:EvenWord w):
    ∃ f:Fin s→Fin m,∃ g:Fin (2*s)→Fin s,∀ j,w j=f (g j) := by
  classical
  let R:=wordImage w
  have hcard:R.card≤s:=even_word_small_image w he
  let e:{i:Fin m // i∈R}≃Fin R.card :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype];simp [R])
  let f:Fin s→Fin m:=fun i =>
    if hi:i.val<R.card then (e.symm ⟨i.val,hi⟩).val else ⟨0,hm⟩
  let g:Fin (2*s)→Fin s:=fun j => Fin.castLE hcard
    (e ⟨w j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
  refine ⟨f,g,?_⟩
  intro j
  have hmem:w j∈R:=by unfold R wordImage;exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hgj:(g j).val<R.card:=by
    change (e ⟨w j,hmem⟩).val<R.card
    exact (e _).isLt
  unfold f
  rw [dite_eq_left hgj]
  have hg:(⟨(g j).val,hgj⟩:Fin R.card)=e ⟨w j,hmem⟩:=by
    apply Fin.ext
    rfl
  rw [hg,e.symm_apply_apply]

lemma even_word_count {m s:ℕ}(hm:0<m):
    (Finset.univ.filter (fun w:SWord (2*s) m=>EvenWord w)).card≤m^s*s^(2*s) := by
  classical
  let F:((Fin s→Fin m)×(Fin (2*s)→Fin s))→SWord (2*s) m :=
    fun p j => p.1 (p.2 j)
  have hsub:Finset.univ.filter (fun w:SWord (2*s) m=>EvenWord w)⊆
      Finset.univ.image F := by
    intro w hw
    obtain ⟨f,g,h⟩:=even_word_factor hm w (Finset.mem_filter.mp hw).2
    exact Finset.mem_image.mpr ⟨(f,g),Finset.mem_univ _,funext (fun j => (h j).symm)⟩
  calc
    _ ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ:Finset ((Fin s→Fin m)×(Fin (2*s)→Fin s))).card :=
      Finset.card_image_le
    _ = _ := by simp [Fintype.card_fun,Fintype.card_prod]

def signedSum {m:ℕ}(u:Fin m→ℝ)(σ:Signs m):ℝ := ∑ i,sign (σ i)*u i

lemma sign_moment_expand {l m:ℕ}(u:Fin m→ℝ)(σ:Signs m):
    (signedSum u σ)^l=
      ∑ w:SWord l m,signProduct σ w*(∏ j:Fin l,u (w j)) := by
  unfold signedSum signProduct
  calc
    _ = ∏ j:Fin l,∑ i:Fin m,sign (σ i)*u i := by simp
    _ = ∑ w:SWord l m,∏ j:Fin l,sign (σ (w j))*u (w j) :=
      Fintype.prod_sum (fun _ i => sign (σ i)*u i)
    _ = _ := by simp_rw [Finset.prod_mul_distrib]

/-- Exact finite Rademacher 2s-moment inequality, from sign-flip
cancellation and a count of words of even multiplicity. -/
theorem sign_moment_bound {m s:ℕ}(hm:0<m)(u:Fin m→ℝ)(hu:∀ i,|u i|≤1):
    (∑ σ:Signs m,(signedSum u σ)^(2*s))≤
      (2:ℝ)^m*((m:ℝ)^s*(s:ℝ)^(2*s)) := by
  classical
  simp_rw [sign_moment_expand]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul]
  have hterm(w:SWord (2*s) m):
      (∑ σ:Signs m,signProduct σ w)*(∏ j:Fin (2*s),u (w j))≤
        if EvenWord w then (2:ℝ)^m else 0 := by
    by_cases he:EvenWord w
    · rw [ite_eq_left he]
      have hs:|(∑ σ:Signs m,signProduct σ w)|≤(2:ℝ)^m := by
        calc
          _ ≤ ∑ σ:Signs m,|signProduct σ w| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by simp [signProduct_abs,Fintype.card_fun,Nat.cast_pow]
      have hp:|(∏ j:Fin (2*s),u (w j))|≤1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun j hj => abs_nonneg _) (fun j hj => hu _)
      calc
        _ ≤ |(∑ σ:Signs m,signProduct σ w)*(∏ j:Fin (2*s),u (w j))| := le_abs_self _
        _ = |(∑ σ:Signs m,signProduct σ w)| * |(∏ j:Fin (2*s),u (w j))| := abs_mul _ _
        _ ≤ (2:ℝ)^m*1 := mul_le_mul hs hp (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    · rw [ite_eq_right he,odd_word_cancels w he,zero_mul]
  calc
    _ ≤ ∑ w:SWord (2*s) m,if EvenWord w then (2:ℝ)^m else 0 :=
      Finset.sum_le_sum (fun w hw=>hterm w)
    _ = ((Finset.univ.filter (fun w:SWord (2*s) m=>EvenWord w)).card:ℝ)*(2:ℝ)^m := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^m*((m:ℝ)^s*(s:ℝ)^(2*s)) := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast even_word_count (s:=s) hm

/-- Simultaneous finite test-family flattening. If no sign vector
passes all tests, the sum of the even moments over all tests
exceeds the finite moment upper bound. -/
theorem exists_small_signed_sums {m s:ℕ}(hm:0<m){J:Type*}[Fintype J]
    (u:J→Fin m→ℝ)(hu:∀ j i,|u j i|≤1)(T:ℝ)(hT:0≤T)
    (hsize:(Fintype.card J:ℝ)*((m:ℝ)^s*(s:ℝ)^(2*s))<T^(2*s)):
    ∃ σ:Signs m,∀j,|signedSum (u j) σ|≤T := by
  classical
  by_contra hn
  push Not at hn
  have hσ(σ:Signs m):T^(2*s)≤∑ j:J,(signedSum (u j) σ)^(2*s) := by
    obtain ⟨j,hj⟩:=hn σ
    have hp:T^(2*s)≤(signedSum (u j) σ)^(2*s) := by
      have hh:=pow_le_pow_left₀ hT hj.le (2*s)
      rw [pow_mul,pow_mul,sq_abs] at hh
      simpa only [pow_mul] using hh
    exact hp.trans (Finset.single_le_sum (f:=fun j=>signedSum (u j) σ^(2*s))
      (fun j hj => by rw [pow_mul];positivity) (Finset.mem_univ j))
  have hl:(2:ℝ)^m*T^(2*s)≤∑ σ:Signs m,∑ j:J,(signedSum (u j) σ)^(2*s) := by
    calc
      _ = ∑ σ:Signs m,T^(2*s) := by simp [Fintype.card_fun,Nat.cast_pow]
      _ ≤ _ := Finset.sum_le_sum (fun σ hσ' => hσ σ)
  rw [Finset.sum_comm] at hl
  have hr:(∑ j:J,∑ σ:Signs m,(signedSum (u j) σ)^(2*s))≤
      (2:ℝ)^m*((Fintype.card J:ℝ)*((m:ℝ)^s*(s:ℝ)^(2*s))) := by
    calc
      _ ≤ ∑ j:J,(2:ℝ)^m*((m:ℝ)^s*(s:ℝ)^(2*s)) :=
        Finset.sum_le_sum (fun j hj=>sign_moment_bound hm (u j) (hu j))
      _ = _ := by simp [mul_left_comm,nsmul_eq_mul]
  have hcontr:=hl.trans hr
  have hpos:0<(2:ℝ)^m:=by positivity
  exact (not_le_of_gt hsize) ((mul_le_mul_iff_of_pos_left hpos).mp hcontr)

#print axioms even_word_count
#print axioms sign_moment_bound
#print axioms exists_small_signed_sums
end BaxterNLFT
