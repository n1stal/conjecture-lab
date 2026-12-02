module
public import SZSpline
public import SZPowerBounds
public import Mathlib.Data.Finset.Powerset
@[expose] public section
namespace SZ
open scoped BigOperators

noncomputable def offset (k:ℕ)(S:Finset ℕ) : ℝ := ∑ i∈S, ((i:ℝ)+1-((k:ℝ)+1)/2)

def revIdx (k i : ℕ) : ℕ := k-1-i
def revSet (k : ℕ) (S : Finset ℕ) := S.image (revIdx k)

theorem revIdx_lt {k i : ℕ} (hi : i<k) : revIdx k i<k := by unfold revIdx; omega

theorem revIdx_invol {k i : ℕ} (hi : i<k) : revIdx k (revIdx k i)=i := by unfold revIdx; omega

theorem revSet_subset {k : ℕ} {S : Finset ℕ} (hS : S⊆Finset.range k) :
    revSet k S⊆Finset.range k := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (revIdx_lt (Finset.mem_range.mp (hS hj)))

theorem revSet_invol {k : ℕ} {S : Finset ℕ} (hS : S⊆Finset.range k) :
    revSet k (revSet k S)=S := by
  unfold revSet
  rw [Finset.image_image]
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    have hr := revIdx_invol (Finset.mem_range.mp (hS hj))
    simp [hr] at he
    rwa [←he]
  · intro hi
    exact Finset.mem_image.mpr ⟨i,hi,revIdx_invol (Finset.mem_range.mp (hS hi))⟩

theorem revIdx_injOn {k : ℕ} {S : Finset ℕ} (hS : S⊆Finset.range k) :
    Set.InjOn (revIdx k) (S:Set ℕ) := by
  intro x hx y hy he
  have hx' := revIdx_invol (Finset.mem_range.mp (hS hx))
  have hy' := revIdx_invol (Finset.mem_range.mp (hS hy))
  rw [←hx',←hy',he]

theorem revSet_card {k : ℕ} {S : Finset ℕ} (hS : S⊆Finset.range k) :
    (revSet k S).card=S.card := Finset.card_image_of_injOn (revIdx_injOn hS)

theorem offset_rev {k : ℕ} {S : Finset ℕ} (hS : S⊆Finset.range k) :
    offset k (revSet k S)= -offset k S := by
  unfold offset revSet
  rw [Finset.sum_image (revIdx_injOn hS),←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hil := Finset.mem_range.mp (hS hi)
  have he : ((revIdx k i):ℝ)=(k:ℝ)-1-i := by
    unfold revIdx
    rw [Nat.cast_sub (by omega : i≤k-1),Nat.cast_sub (by omega : 1≤k)]
    push_cast
    ring
  rw [he]
  ring

theorem offset_bound {k : ℕ} {S : Finset ℕ} (hS : S⊆Finset.range k) :
    |offset k S|≤(k:ℝ)^2 := by
  unfold offset
  calc
    _ ≤ ∑ i∈S, |(i:ℝ)+1-((k:ℝ)+1)/2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i∈S, (k:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hil : (i:ℝ)<k := by exact_mod_cast (Finset.mem_range.mp (hS hi))
      have hi0 : 0≤(i:ℝ) := by positivity
      have hil1 : (i:ℝ)+1≤k := by exact_mod_cast (show i+1≤k from Nat.succ_le_of_lt (Finset.mem_range.mp (hS hi)))
      apply abs_le.mpr
      constructor <;> linarith
    _ = (S.card:ℝ)*(k:ℝ) := by simp
    _ ≤ (k:ℝ)^2 := by
      have hcard : (S.card:ℝ)≤k := by exact_mod_cast (show S.card≤k from
        (Finset.card_le_card hS).trans_eq (Finset.card_range k))
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem subset_reflect (k : ℕ) (M X : ℝ) :
    (∑ S∈(Finset.range k).powerset, (-1:ℝ)^S.card * (max (X-(S.card:ℝ)*M-offset k S) 0)^(k-2))
    = ∑ S∈(Finset.range k).powerset, (-1:ℝ)^S.card * (max (X-(S.card:ℝ)*M+offset k S) 0)^(k-2) := by
  classical
  apply Finset.sum_bij' (fun S _=>revSet k S) (fun S _=>revSet k S)
  · intro S hS
    exact Finset.mem_powerset.mpr (revSet_subset (Finset.mem_powerset.mp hS))
  · intro S hS
    exact Finset.mem_powerset.mpr (revSet_subset (Finset.mem_powerset.mp hS))
  · intro S hS
    exact revSet_invol (Finset.mem_powerset.mp hS)
  · intro S hS
    exact revSet_invol (Finset.mem_powerset.mp hS)
  · intro S hS
    have h := Finset.mem_powerset.mp hS
    rw [revSet_card h,offset_rev h,sub_eq_add_neg]

theorem centered_subset_sum (k : ℕ) (M X : ℝ) (hM : 0<M) :
    (∑ S∈(Finset.range k).powerset, (-1:ℝ)^S.card * (max (X-(S.card:ℝ)*M) 0)^(k-2))
      = M^(k-2)*spline k (X/M) := by
  rw [Finset.sum_powerset_apply_card (fun j=> (-1:ℝ)^j * (max (X-(j:ℝ)*M) 0)^(k-2))]
  simp only [Finset.card_range,nsmul_eq_mul]
  unfold spline
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he : max (X-(j:ℝ)*M) 0=M*max (X/M-(j:ℝ)) 0 := by
    rw [mul_max_of_nonneg _ _ hM.le,mul_zero,mul_sub]
    have hd : M*(X/M)=X := by field_simp
    rw [hd,mul_comm M (j:ℝ)]
  rw [he,mul_pow]
  ring

theorem subset_error_unscaled (k:ℕ) (hk:5≤k) :
    ∃ C:ℝ,0≤C ∧ ∀ M X:ℝ, 1≤M → 0≤X → X≤(k:ℝ)*M →
      |(∑ S∈(Finset.range k).powerset, (-1:ℝ)^S.card * (max (X-(S.card:ℝ)*M-offset k S) 0)^(k-2)) -
       (∑ S∈(Finset.range k).powerset, (-1:ℝ)^S.card * (max (X-(S.card:ℝ)*M) 0)^(k-2))|
        ≤ C*M^(k-4) := by
  classical
  let P := (Finset.range k).powerset
  let p := k-4
  let B := (k:ℝ)^2
  obtain ⟨C,hC,hbound⟩ := trunc_sym_pow_bound p B (by positivity)
  let D := (P.card:ℝ)*C*((k:ℝ)+1)^p
  have hD : 0≤D := by positivity
  refine ⟨D,hD,?_⟩
  intro M X hM hX hXM
  let t := fun S : Finset ℕ => X-(S.card:ℝ)*M
  let f := fun S => (-1:ℝ)^S.card * (max (t S-offset k S) 0)^(k-2)
  let g := fun S => (-1:ℝ)^S.card * (max (t S+offset k S) 0)^(k-2)
  let h := fun S => (-1:ℝ)^S.card * (max (t S) 0)^(k-2)
  let a := fun S => (-1:ℝ)^S.card *
    ((max (t S-offset k S) 0)^(k-2)+(max (t S+offset k S) 0)^(k-2)-2*(max (t S) 0)^(k-2))
  have href : ∑ S∈P,f S = ∑ S∈P,g S := subset_reflect k M X
  have he : 2*((∑ S∈P,f S)-(∑ S∈P,h S)) = ∑ S∈P,a S := by
    have he1 : ∑ S∈P,a S = ∑ S∈P,(f S+g S-2*h S) := by
      apply Finset.sum_congr rfl
      intro S hS
      dsimp [a,f,g,h]
      ring
    rw [he1,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←href]
    ring
  have hterm (S : Finset ℕ) (hS : S∈P) : |a S|≤C*((k:ℝ)+1)^p*M^p := by
    have hs := Finset.mem_powerset.mp hS
    have hoff : |offset k S|≤B := offset_bound hs
    have hh := hbound (t S) (offset k S) hoff
    have hp : p+2=k-2 := by dsimp [p]; omega
    rw [hp] at hh
    have ht : max (t S) 0+1≤((k:ℝ)+1)*M := by
      have ht0 : t S≤X := by
        dsimp [t]
        have hh0 : 0≤(S.card:ℝ)*M := by positivity
        linarith
      have hmax : max (t S) 0≤X := max_le ht0 hX
      nlinarith
    have hpow := pow_le_pow_left₀ (show 0≤max (t S) 0+1 by positivity) ht p
    rw [mul_pow] at hpow
    dsimp [a]
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    calc
      _ ≤ C*(max (t S) 0+1)^p := by
        simpa [add_comm] using hh
      _ ≤ C*(((k:ℝ)+1)^p*M^p) := mul_le_mul_of_nonneg_left hpow hC
      _ = _ := by ring
  have hsum : |∑ S∈P,a S|≤D*M^p := by
    calc
      _ ≤ ∑ S∈P,|a S| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S∈P,C*((k:ℝ)+1)^p*M^p := Finset.sum_le_sum hterm
      _ = _ := by simp [D]; ring
  rw [←he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hsum
  change |(∑ S∈P,f S)-(∑ S∈P,h S)|≤D*M^p
  have ha0 : 0≤|(∑ S∈P,f S)-(∑ S∈P,h S)| := abs_nonneg _
  linarith

theorem subset_spline_error (k:ℕ)(hk:5≤k) :
    ∃ C:ℝ,0≤C ∧ ∀ M X:ℝ, 1≤M → 0≤X → X≤(k:ℝ)*M →
      |(∑ S∈(Finset.range k).powerset, (-1:ℝ)^S.card * (max (X-(S.card:ℝ)*M-offset k S) 0)^(k-2)) -
        M^(k-2)*spline k (X/M)| ≤ C*M^(k-4) := by
  obtain ⟨C,hC,hh⟩ := subset_error_unscaled k hk
  refine ⟨C,hC,?_⟩
  intro M X hM hX hXM
  rw [←centered_subset_sum k M X (by linarith)]
  exact hh M X hM hX hXM

end SZ
