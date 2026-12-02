module
public import SZResidue
public import SZSubset
@[expose] public section
open Finset
namespace SZ

noncomputable def width (k A:ℕ) : ℝ := (A:ℝ)+((k:ℝ)+1)/2
noncomputable def centeredIndex (k r:ℕ) : ℝ := (r:ℝ)+center (k-1)

lemma center_eq (k:ℕ) (hk:1≤k) : center (k-1)=((k:ℝ)-1)*((k:ℝ)+2)/4 := by
  unfold center
  rw [Nat.cast_sub hk,Nat.cast_one]
  ring

lemma width_ge_one (k A:ℕ) (hk:5≤k) : 1≤width k A := by
  have hkR:(5:ℝ)≤k:=by exact_mod_cast hk
  unfold width
  linarith [(Nat.cast_nonneg A : (0:ℝ)≤A)]

lemma centered_margin (k A r:ℕ) (hk:5≤k) (hr:2*r≤k*A) :
    centeredIndex k r ≤ (k:ℝ)*width k A/2-1/2 := by
  have hh:(2:ℝ)*(r:ℝ)≤(k:ℝ)*(A:ℝ):=by exact_mod_cast hr
  unfold centeredIndex width
  rw [center_eq k (by omega)]
  nlinarith

lemma centered_ge_half (k A r:ℕ) (hk:5≤k) (hr:A≤r) :
    width k A/2 ≤ centeredIndex k r := by
  have hkR:(5:ℝ)≤k:=by exact_mod_cast hk
  have hrR:(A:ℝ)≤r:=by exact_mod_cast hr
  have hA:(0:ℝ)≤A:=by positivity
  unfold width centeredIndex
  rw [center_eq k (by omega)]
  nlinarith

lemma weighted_sum_offset (k A r:ℕ) (S:Finset ℕ) :
    ((r:ℝ)-(∑ i∈S,(A+i+1:ℕ):ℕ))+center (k-1) =
      centeredIndex k r-(S.card:ℝ)*width k A-offset k S := by
  unfold centeredIndex width offset
  push_cast
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma arg_upper (k A r:ℕ) (hk:5≤k) (hr:2*r≤k*A) (u:ℤ) (hu:u≤(r:ℤ)) :
    max (u:ℝ) 0+1≤((k:ℝ)+1)*width k A := by
  have huR:(u:ℝ)≤(r:ℝ):=by exact_mod_cast hu
  have hmax:max (u:ℝ) 0≤r:=max_le huR (by positivity)
  have hkR:(5:ℝ)≤k:=by exact_mod_cast hk
  have hrR:(2:ℝ)*(r:ℝ)≤(k:ℝ)*(A:ℝ):=by exact_mod_cast hr
  have hM:1≤width k A:=width_ge_one k A hk
  have hMA:(A:ℝ)≤width k A:=by unfold width; linarith
  have hmul:(k:ℝ)*(A:ℝ)≤(k:ℝ)*width k A:=mul_le_mul_of_nonneg_left hMA (by positivity)
  nlinarith

lemma cast_firstDiff (k A:ℕ) (r:ℤ) :
    (firstDiff k A r:ℝ)=∑ S∈(range k).powerset,
      (-1:ℝ)^S.card*(partZ (k-1) (r-(∑ i∈S,(A+i+1:ℕ):ℕ)):ℝ) := by
  unfold firstDiff
  push_cast
  rfl

theorem firstDiff_spline_approx (k:ℕ) (hk:5≤k) :
    ∃ a E:ℝ,0<a ∧ 0≤E ∧ ∀ A r:ℕ,2*r≤k*A →
      |(firstDiff k A r:ℝ)-a*(width k A)^(k-2)*spline k (centeredIndex k r/width k A)|≤E*(width k A)^(k-4) := by
  obtain ⟨a,C,ha,hC,hpart⟩:=part_asym_Z k hk
  obtain ⟨D,hD,hsubset⟩:=subset_spline_error k hk
  let E0:= (2:ℝ)^k*C*((k:ℝ)+1)^(k-4)
  refine ⟨a,E0+a*D,ha,by dsimp [E0]; positivity,?_⟩
  intro A r hr
  let M:=width k A
  let X:=centeredIndex k r
  let U:ℝ:=∑ S∈(range k).powerset,
      (-1:ℝ)^S.card*(max (X-(S.card:ℝ)*M-offset k S) 0)^(k-2)
  have hM:1≤M:=width_ge_one k A hk
  have hX:0≤X:=by dsimp [X,centeredIndex]; have hc:=center_nonneg (k-1); positivity
  have hkR:(5:ℝ)≤k:=by exact_mod_cast hk
  have hXM:X≤(k:ℝ)*M:=by
    have hh:=centered_margin k A r hk hr
    have hkm:0≤(k:ℝ)*M:=by positivity
    dsimp [X,M] at *
    linarith
  have hp : |(firstDiff k A r:ℝ)-a*U|≤E0*M^(k-4) := by
    rw [cast_firstDiff]
    unfold U
    rw [mul_sum,←sum_sub_distrib]
    calc
      _ ≤ ∑ S∈(range k).powerset,
          |(-1:ℝ)^S.card*(partZ (k-1) ((r:ℤ)-(∑ i∈S,(A+i+1:ℕ):ℕ)):ℝ)-
             a*((-1:ℝ)^S.card*(max (X-(S.card:ℝ)*M-offset k S) 0)^(k-2))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S∈(range k).powerset, C*(((k:ℝ)+1)*M)^(k-4) := by
        apply sum_le_sum
        intro S hS
        let t:ℤ:=(r:ℤ)-(∑ i∈S,(A+i+1:ℕ):ℕ)
        have ht:t≤(r:ℤ):=by dsimp [t]; omega
        have hteq:(t:ℝ)+center (k-1)=X-(S.card:ℝ)*M-offset k S:=by
          dsimp [t,X,M]
          push_cast
          simpa using weighted_sum_offset k A r S
        have hh:=hpart t
        rw [hteq] at hh
        have heq: (-1:ℝ)^S.card*(partZ (k-1) t:ℝ)-
             a*((-1:ℝ)^S.card*(max (X-(S.card:ℝ)*M-offset k S) 0)^(k-2)) =
           (-1:ℝ)^S.card*((partZ (k-1) t:ℝ)-
             a*(max (X-(S.card:ℝ)*M-offset k S) 0)^(k-2)) := by ring
        change |(-1:ℝ)^S.card*(partZ (k-1) t:ℝ)-
             a*((-1:ℝ)^S.card*(max (X-(S.card:ℝ)*M-offset k S) 0)^(k-2))|≤_
        rw [heq,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        apply hh.trans
        gcongr
        exact arg_upper k A r hk hr t ht
      _ = _ := by
        simp only [sum_const,card_powerset,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
        unfold E0
        ring
  have hs := hsubset M X hM hX hXM
  change |U-M^(k-2)*spline k (X/M)|≤D*M^(k-4) at hs
  change |(firstDiff k A r:ℝ)-a*M^(k-2)*spline k (X/M)|≤_
  rw [show (firstDiff k A r:ℝ)-a*M^(k-2)*spline k (X/M)=
    ((firstDiff k A r:ℝ)-a*U)+a*(U-M^(k-2)*spline k (X/M)) by ring]
  calc
    _ ≤ |(firstDiff k A r:ℝ)-a*U|+|a*(U-M^(k-2)*spline k (X/M))|:=abs_add_le _ _
    _ ≤ E0*M^(k-4)+a*(D*M^(k-4)):=by rw [abs_mul,abs_of_pos ha]; gcongr
    _ = _ := by ring

lemma partZ_upper (h:ℕ) (hh:2≤h) (t:ℤ) (r:ℕ) (ht:t≤(r:ℤ)) :
    |(partZ (h-1) t:ℝ)|≤((r:ℝ)+1)^(h-2) := by
  by_cases ht0:t<0
  · rw [partZ,ite_eq_left ht0,Int.cast_zero,abs_zero]
    positivity
  · have htN:t.toNat≤r:=by omega
    have hn:1≤h-1:=by omega
    have hp:=part_upper hn t.toNat
    rw [partZ,ite_eq_right ht0,Int.cast_natCast,abs_of_nonneg (by positivity)]
    have hpR:(part (h-1) t.toNat:ℝ)≤((t.toNat:ℝ)+1)^(h-1-1):=by exact_mod_cast hp
    rw [show h-1-1=h-2 by omega] at hpR
    apply hpR.trans
    gcongr

lemma firstDiff_upper (h B r:ℕ) (hh:2≤h) (u:ℤ) (hu:u≤(r:ℤ)) :
    |(firstDiff h B u:ℝ)|≤(2:ℝ)^h*((r:ℝ)+1)^(h-2) := by
  rw [cast_firstDiff]
  calc
    _ ≤ ∑ S∈(range h).powerset,
      |(-1:ℝ)^S.card*(partZ (h-1) (u-(∑ i∈S,(B+i+1:ℕ):ℕ)):ℝ)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S∈(range h).powerset, ((r:ℝ)+1)^(h-2) := by
      apply sum_le_sum
      intro S hS
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply partZ_upper h hh _ r
      omega
    _ = _ := by simp [card_powerset,nsmul_eq_mul]

lemma early_comparison (k A B s r:ℕ) (hk:5≤k)
    (hcenter:2*s+(k-2)*B=k*A) (hs:s≠1) (hr:r≤A) :
    firstDiff (k-2) B ((r:ℤ)-s)≤firstDiff k A r := by
  have hkpos:0<k:=by omega
  have hA:A≤s+B:=by
    have h1:2*s≤k*s:=Nat.mul_le_mul_right _ (by omega)
    have h2:(k-2)*B≤k*B:=Nat.mul_le_mul_right _ (by omega)
    apply Nat.le_of_mul_le_mul_left (c:=k) _ hkpos
    rw [←hcenter,Nat.mul_add]
    omega
  have hrB:(r:ℤ)-s≤B:=by omega
  rw [firstDiff_early _ _ _ hrB,firstDiff_early _ _ _ (by exact_mod_cast hr)]
  by_cases hneg:(r:ℤ)-s<0
  · rw [partZ,ite_eq_left hneg]
    exact partZ_nonneg _ _
  · rw [partZ,ite_eq_right hneg,partZ,ite_eq_right (by omega)]
    have hnat:((r:ℤ)-s).toNat=r-s:=by omega
    rw [hnat,Int.toNat_natCast]
    have hmono:part (k-2-1) (r-s)≤part (k-1) (r-s):=by
      have h1:=part_mono (k-3) (r-s)
      have h2:=part_mono (k-2) (r-s)
      rw [show k-3+1=k-2 by omega] at h1
      rw [show k-2+1=k-1 by omega] at h2
      simpa [show k-2-1=k-3 by omega] using h1.trans h2
    have h1:=part_shift_other (k-1) (r-s) s (by omega) hs
    have hrw:r-s+s=r:=by omega
    rw [hrw] at h1
    exact_mod_cast hmono.trans h1

/-- Full asymptotic Stanley–Zanello Conjecture 1.1(iv), in rectangle coordinates.
For each fixed k≥5 there is one width threshold, uniform in all comparator
rectangles and all coefficients up to the common symmetry center. -/
theorem stanley_zanello (k:ℕ) (hk:5≤k) :
    ∃ A0:ℕ, ∀ A B s:ℕ, A0≤A →
      2*s+(k-2)*B=k*A → s≠1 →
      ∀ r:ℕ, 2*r≤k*A →
        firstDiff (k-2) B ((r:ℤ)-s)≤firstDiff k A r := by
  obtain ⟨a,E,ha,hE,happrox⟩:=firstDiff_spline_approx k hk
  obtain ⟨c,hc,hspline⟩:=spline_lower hk
  let F:ℝ:=(2:ℝ)^(k-2)*((k:ℝ)+1)^(k-4)
  let L:ℝ:=a*c/2
  have hL:0<L:=by dsimp [L]; positivity
  have hF:0≤F:=by dsimp [F]; positivity
  obtain ⟨A0,hA0⟩:=exists_nat_gt ((E+F)/L+1)
  refine ⟨A0,?_⟩
  intro A B s hA hscenter hs r hr
  by_cases hsmall:r≤A
  · exact early_comparison k A B s r hk hscenter hs hsmall
  let M:=width k A
  let X:=centeredIndex k r
  have hM:1≤M:=width_ge_one k A hk
  have hMp:0<M:=by linarith
  have hXlo:M/2≤X:=centered_ge_half k A r hk (by omega)
  have hXhi:X≤(k:ℝ)*M/2-1/2:=centered_margin k A r hk hr
  have hlo:1/2≤X/M:=(le_div_iff₀ hMp).2 (by linarith)
  have hhi:X/M≤(k:ℝ)/2:=(div_le_iff₀ hMp).2 (by linarith)
  have hsp:=hspline (X/M) hlo hhi
  have hmarg:1/(2*M)≤(k:ℝ)/2-X/M:=by
    apply (div_le_iff₀ (by positivity : 0<2*M)).2
    have heq:((k:ℝ)/2-X/M)*(2*M)=(k:ℝ)*M-2*X:=by field_simp
    rw [heq]
    linarith
  have hsp' : c/(2*M)≤spline k (X/M):=by
    rw [div_eq_mul_inv]
    apply le_trans _ hsp
    apply mul_le_mul_of_nonneg_left _ hc.le
    simpa [one_div] using hmarg
  have hP:0≤M^(k-4):=by positivity
  have hpow:M^(k-2)=M^(k-4)*M^2:=by rw [←pow_add]; congr 1; omega
  have hlead : L*M*M^(k-4)≤a*M^(k-2)*spline k (X/M):=by
    calc
      _ = a*M^(k-2)*(c/(2*M)):=by rw [hpow]; dsimp [L]; field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_left hsp' (by positivity)
  have hmargin : E+F<L*M := by
    have hAR:(A0:ℝ)≤A:=by exact_mod_cast hA
    have hAM:(A:ℝ)≤M:=by dsimp [M,width]; linarith [(Nat.cast_nonneg k : (0:ℝ)≤k)]
    have hbig:(E+F)/L<M:=by linarith
    simpa only [mul_comm] using (div_lt_iff₀ hL).mp hbig
  have hd := (abs_le.mp (happrox A r hr)).1
  change -(E*M^(k-4))≤(firstDiff k A r:ℝ)-a*M^(k-2)*spline k (X/M) at hd
  have hlow:F*M^(k-4)≤(firstDiff k A r:ℝ):=by
    have hh:=mul_le_mul_of_nonneg_right hmargin.le hP
    nlinarith
  have hu:=firstDiff_upper (k-2) B r (by omega) ((r:ℤ)-s) (by omega)
  have hupper : (firstDiff (k-2) B ((r:ℤ)-s):ℝ)≤F*M^(k-4):=by
    apply (le_abs_self _).trans
    apply hu.trans
    rw [show k-2-2=k-4 by omega]
    have hB:(r:ℝ)+1≤((k:ℝ)+1)*M:=by
      simpa [max_eq_left (show (0:ℝ)≤r by positivity)] using arg_upper k A r hk hr (r:ℤ) (le_refl _)
    calc
      _ ≤ (2:ℝ)^(k-2)*(((k:ℝ)+1)*M)^(k-4):=by gcongr
      _ = _:=by unfold F; rw [mul_pow]; ring
  exact_mod_cast hupper.trans hlow

#print axioms stanley_zanello
end SZ
