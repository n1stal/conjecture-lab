/- Independent elementary arithmetic interface for the licensed alternate
   proof. No private prior code imported. -/
module
public import LicensedPriorBase

@[expose] public section
namespace Erdos272Prior
open Finset Filter Asymptotics
open scoped Classical

def summatoryTotient (N : ℕ) : ℕ := ∑ b∈Icc 1 N,b.totient

def coprimeSquare (N : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p=>p.1.Coprime p.2)
def noncoprimeSquare (N : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p=>¬p.1.Coprime p.2)

def upperCoprime (N : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 N).sigma (fun b=>(Icc 1 b).filter (fun a=>b.Coprime a))).image
    (fun p : (Σ _ : ℕ,ℕ)=>(p.2,p.1))

theorem mem_upperCoprime {N a b : ℕ} :
    (a,b)∈upperCoprime N ↔ b∈Icc 1 N ∧ a∈Icc 1 b ∧ b.Coprime a := by
  unfold upperCoprime
  constructor
  · rintro h
    obtain ⟨⟨j,i⟩,hij,heq⟩ := Finset.mem_image.mp h
    have ha : i=a := congrArg Prod.fst heq
    have hb : j=b := congrArg Prod.snd heq
    subst i
    subst j
    obtain ⟨hb,hi⟩ := Finset.mem_sigma.mp hij
    exact ⟨hb,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
  · rintro ⟨hb,ha,hcop⟩
    exact Finset.mem_image.mpr ⟨⟨b,a⟩,
      Finset.mem_sigma.mpr ⟨hb,Finset.mem_filter.mpr ⟨ha,hcop⟩⟩,rfl⟩

private lemma totient_positive_card {b : ℕ} (hb : 1≤b) :
    ((Icc 1 b).filter (fun a=>b.Coprime a)).card=b.totient := by
  by_cases h : b=1
  · subst b; decide
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
  by_cases ha : b.Coprime a
  · have h0 : a≠0 := by
      intro hz;subst a
      exact h (by simpa [Nat.Coprime] using ha)
    have h1 : a≠b := by
      intro he;subst a
      exact h (by simpa [Nat.Coprime] using ha)
    omega
  · simp [ha]

theorem card_upperCoprime (N : ℕ) :
    (upperCoprime N).card=summatoryTotient N := by
  unfold upperCoprime summatoryTotient
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun b hb=>totient_positive_card (Finset.mem_Icc.mp hb).1)
  · rintro ⟨i,j⟩ ⟨k,l⟩ he
    have h1 : j=l := congrArg Prod.fst he
    have h2 : i=k := congrArg Prod.snd he
    subst k;subst l;rfl

def axisPairs (m : ℕ) : Finset (ℕ×ℕ) :=
  ((upperCoprime m).erase (1,1)).erase (1,2)

theorem mem_axisPairs {m a b : ℕ} :
    (a,b)∈axisPairs m ↔ 1≤a ∧ a<b ∧ 3≤b ∧ b≤m ∧ a.Coprime b := by
  constructor
  · intro h
    obtain ⟨h12,hh⟩ := Finset.mem_erase.mp h
    obtain ⟨h11,hh⟩ := Finset.mem_erase.mp hh
    obtain ⟨hb,ha,hcop⟩ := mem_upperCoprime.mp hh
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have hlt : a<b := by
      by_contra hn
      have he : a=b := by omega
      have h1 : b=1 := by simpa [he,Nat.Coprime] using hcop
      exact h11 (Prod.ext (he.trans h1) h1)
    have hb3 : 3≤b := by
      by_contra hn
      have h1 : a=1 := by omega
      have h2 : b=2 := by omega
      exact h12 (Prod.ext h1 h2)
    exact ⟨ha'.1,hlt,hb3,hb'.2,hcop.symm⟩
  · rintro ⟨ha,hab,hb,hbm,hcop⟩
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,?_⟩⟩
    · intro h;have hh : b=2 := congrArg Prod.snd h;omega
    · intro h;have hh : b=1 := congrArg Prod.snd h;omega
    · exact mem_upperCoprime.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hbm⟩,
        Finset.mem_Icc.mpr ⟨ha,hab.le⟩,hcop.symm⟩

theorem card_axisPairs_add_two {m : ℕ} (hm : 2≤m) :
    (axisPairs m).card+2=summatoryTotient m := by
  have ha : (1,1)∈upperCoprime m := mem_upperCoprime.mpr ⟨
    Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by simp,by decide⟩
  have hb : (1,2)∈(upperCoprime m).erase (1,1) := Finset.mem_erase.mpr
    ⟨by decide,mem_upperCoprime.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hm⟩,
      by decide,by decide⟩⟩
  have h1 := Finset.card_erase_add_one ha
  have h2 := Finset.card_erase_add_one hb
  unfold axisPairs
  rw [card_upperCoprime] at h1
  omega

private lemma tail_odd_square (N : ℕ) :
    (∑ k∈range N,1/(2*(k:ℝ)+5)^2) ≤ 1/8-1/(4*((N:ℝ)+2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hpos : 0≤(N:ℝ) := Nat.cast_nonneg N
    have htel : 1/(2*(N:ℝ)+5)^2 ≤
        1/(4*((N:ℝ)+2))-1/(4*((N:ℝ)+3)) := by
      have hden : 0<2*(N:ℝ)+5 := by positivity
      field_simp
      nlinarith
    push_cast
    rw [show (N:ℝ)+1+2=(N:ℝ)+3 by ring]
    linarith only [ih,htel]

theorem odd_reciprocal_sq_sum (N : ℕ) :
    (∑ k∈range N,1/(2*(k:ℝ)+3)^2) ≤ 17/72 := by
  cases N with
  | zero => norm_num
  | succ N =>
    rw [Finset.sum_range_succ']
    have hh : (∑ k∈range N,1/(2*((k+1:ℕ):ℝ)+3)^2)=
        ∑ k∈range N,1/(2*(k:ℝ)+5)^2 := by
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    rw [hh]
    norm_num
    have ht := tail_odd_square N
    have hp : 0≤1/(4*((N:ℝ)+2)) := by positivity
    simp only [one_div] at ht hp ⊢
    linarith only [ht,hp]

private def multiples (n d : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x=>d∣x)

private lemma multiples_card {n d : ℕ} (hd : 0<d) :
    (multiples n d).card≤n/d := by
  have hh : (multiples n d).card≤(Icc 1 (n/d)).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ=>x/d)
    · intro x hx
      obtain ⟨hxn,hxd⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx1,hxn⟩ := Finset.mem_Icc.mp hxn
      have hdiv := Nat.div_mul_cancel hxd
      exact Finset.mem_Icc.mpr ⟨by
        by_contra h
        have h0 : x/d=0 := Nat.eq_zero_of_not_pos h
        rw [h0,zero_mul] at hdiv
        omega,Nat.div_le_div_right hxn⟩
    · intro x hx y hy heq
      have hx' := Nat.div_mul_cancel (Finset.mem_filter.mp hx).2
      have hy' := Nat.div_mul_cancel (Finset.mem_filter.mp hy).2
      change x/d=y/d at heq
      rw [heq,hy'] at hx'
      exact hx'.symm
  simpa using hh

private lemma common_divisor_cover (n : ℕ) :
    noncoprimeSquare n⊆
      ((multiples n 2) ×ˢ (multiples n 2)) ∪
      (range n).biUnion (fun k=>(multiples n (2*k+3)) ×ˢ (multiples n (2*k+3))) := by
  intro p hp
  rcases p with ⟨x,y⟩
  obtain ⟨hxy,hcop⟩ := Finset.mem_filter.mp hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨hx1,hxn⟩ := Finset.mem_Icc.mp hx
  let g := x.gcd y
  have hgpos : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgne : g≠1 := hcop
  have hgn : g≤n := (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left x y)).trans hxn
  have hblock (d : ℕ) (hd : d∣g) : (x,y)∈(multiples n d) ×ˢ (multiples n d) :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx,hd.trans (Nat.gcd_dvd_left x y)⟩,
      Finset.mem_filter.mpr ⟨hy,hd.trans (Nat.gcd_dvd_right x y)⟩⟩
  by_cases h2 : 2∣g
  · exact Finset.mem_union_left _ (hblock 2 h2)
  · have hmod : g%2=1 := by
      have h0 : g%2≠0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h2
      have hb := Nat.mod_lt g (by decide : 0<2)
      omega
    let k := g/2-1
    have hkg : 2*k+3=g := by dsimp [k];have hh:=Nat.mod_add_div g 2;omega
    have hkn : k<n := by dsimp [k];omega
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,
      Finset.mem_range.mpr hkn,by rw [hkg];exact hblock g dvd_rfl⟩)

private lemma divisor_product_real_le (n d : ℕ) (hd : 0<d) :
    (((multiples n d) ×ˢ (multiples n d)).card:ℝ)≤((n:ℝ)/d)^2 := by
  rw [Finset.card_product,Nat.cast_mul]
  have h1 : ((multiples n d).card:ℝ)≤((n/d:ℕ):ℝ) := by exact_mod_cast multiples_card hd
  have h2 : ((n/d:ℕ):ℝ)≤(n:ℝ)/d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
    exact_mod_cast Nat.div_mul_le_self n d
  have hsq := (sq_le_sq₀ (Nat.cast_nonneg (multiples n d).card) (by positivity)).mpr (h1.trans h2)
  nlinarith only [hsq]

private lemma noncoprime_square_upper (n : ℕ) :
    ((noncoprimeSquare n).card:ℝ)≤(35:ℝ)/72*(n:ℝ)^2 := by
  have hh := Finset.card_le_card (common_divisor_cover n)
  have hU := Finset.card_union_le ((multiples n 2) ×ˢ (multiples n 2))
    ((range n).biUnion (fun k=>(multiples n (2*k+3)) ×ˢ (multiples n (2*k+3))))
  have hB := Finset.card_biUnion_le (s:=range n)
    (t:=fun k=>(multiples n (2*k+3)) ×ˢ (multiples n (2*k+3)))
  have hnat : (noncoprimeSquare n).card≤((multiples n 2) ×ˢ (multiples n 2)).card+
      ∑ k∈range n,((multiples n (2*k+3)) ×ˢ (multiples n (2*k+3))).card := by omega
  have hr : ((noncoprimeSquare n).card:ℝ)≤
      (((multiples n 2) ×ˢ (multiples n 2)).card:ℝ)+
      ∑ k∈range n,(((multiples n (2*k+3)) ×ˢ (multiples n (2*k+3))).card:ℝ) := by
    exact_mod_cast hnat
  have h2 := divisor_product_real_le n 2 (by decide)
  have ho : (∑ k∈range n,(((multiples n (2*k+3)) ×ˢ (multiples n (2*k+3))).card:ℝ))≤
      ∑ k∈range n,((n:ℝ)/(2*(k:ℝ)+3))^2 := by
    apply Finset.sum_le_sum
    intro k hk
    have h := divisor_product_real_le n (2*k+3) (by omega)
    push_cast at h
    exact h
  have he : (∑ k∈range n,((n:ℝ)/(2*(k:ℝ)+3))^2)=
      (n:ℝ)^2*(∑ k∈range n,1/(2*(k:ℝ)+3)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring_nf
    field_simp [show 2*(k:ℝ)+3≠0 by positivity]
    <;> ring
  rw [he] at ho
  have hp := mul_le_mul_of_nonneg_left (odd_reciprocal_sq_sum n) (sq_nonneg (n:ℝ))
  nlinarith only [hr,h2,ho,hp]

theorem summatoryTotient_lower (n : ℕ) :
    (37:ℝ)/144*(n:ℝ)^2≤summatoryTotient n := by
  have hpart : (coprimeSquare n).card+(noncoprimeSquare n).card=n^2 := by
    have h := Finset.card_filter_add_card_filter_not
      (s:=(Icc 1 n) ×ˢ (Icc 1 n)) (fun p : ℕ×ℕ=>p.1.Coprime p.2)
    simpa [coprimeSquare,noncoprimeSquare,pow_two] using h
  have hcov : coprimeSquare n⊆upperCoprime n∪(upperCoprime n).image Prod.swap := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hab,hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    by_cases h : a≤b
    · exact Finset.mem_union_left _ (mem_upperCoprime.mpr ⟨hb,
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1,h⟩,hcop.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b,a),
        mem_upperCoprime.mpr ⟨ha,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1,by omega⟩,hcop⟩,
        rfl⟩)
  have hnat := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ Prod.swap_injective,card_upperCoprime] at hnat
  have hR : ((coprimeSquare n).card:ℝ)≤2*(summatoryTotient n:ℝ) := by exact_mod_cast (by omega : (coprimeSquare n).card≤2*summatoryTotient n)
  have hp : ((coprimeSquare n).card:ℝ)+(noncoprimeSquare n).card=(n:ℝ)^2 := by exact_mod_cast hpart
  linarith only [hR,hp,noncoprime_square_upper n]

noncomputable def reciprocalSum (n : ℕ) : ℝ := ∑ i∈Icc 1 n,(i:ℝ)⁻¹

theorem reciprocalSum_nonneg (n : ℕ) : 0≤reciprocalSum n := by
  unfold reciprocalSum
  positivity

theorem reciprocalSum_le_natLog (n : ℕ) :
    reciprocalSum n≤2*((Nat.log 2 n:ℝ)+1) := by
  by_cases hn : n=0
  · simp [hn,reciprocalSum]
  have hH : reciprocalSum n=(harmonic n:ℝ) := by
    simp [reciprocalSum,harmonic_eq_sum_Icc]
  have hlog := harmonic_le_one_add_log n
  have hpow : (n:ℝ)<2 ^ (Nat.log 2 n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  have hl := Real.log_le_log (by positivity : (0:ℝ)<n) hpow.le
  rw [Real.log_pow] at hl
  have h2 : Real.log 2≤1 := by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0≤((Nat.log 2 n+1:ℕ):ℝ))
  push_cast at hm hl
  rw [hH]
  linarith only [hlog,hl,hm,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)]

theorem residue_interval_card_le {a d u v : ℕ} {S : Finset ℕ}
    (hsub : S⊆Icc u v) (hmod : ∀ x∈S,Nat.ModEq d a x) :
    S.card≤(v-u)/d+1 := by
  have hcard : S.card≤(range ((v-u)/d+1)).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ=>(x-u)/d)
    · intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.sub_le_sub_right (Finset.mem_Icc.mp (hsub hx)).2 _)))
    · intro x hx y hy heq
      have hxu := (Finset.mem_Icc.mp (hsub hx)).1
      have hyu := (Finset.mem_Icc.mp (hsub hy)).1
      have hm := (hmod x hx).symm.trans (hmod y hy)
      have hs := Nat.ModEq.sub_right hxu hyu hm
      change (x-u)%d=(y-u)%d at hs
      change (x-u)/d=(y-u)/d at heq
      have h1 := Nat.mod_add_div (x-u) d
      have h2 := Nat.mod_add_div (y-u) d
      rw [hs,heq] at h1
      omega
  simpa using hcard

theorem eventually_const_mul_natLog_pow_le (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop,C*(Nat.log 2 n+1)^k≤n := by
  by_cases hc : C=0
  · simp [hc]
  let K : ℝ := (C:ℝ)*2^k
  have hK : 0<K := by dsimp [K];positivity
  have hlittle : (fun x : ℝ=>(Real.logb 2 x)^k)=o[atTop] id :=
    Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=k)
  have hh := hlittle.bound (show 0<1/K by positivity)
  have hhn := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh
  filter_upwards [hhn,eventually_ge_atTop (2:ℕ)] with n hn h2
  have hnpos : (0:ℝ)<n := by positivity
  have hpow : (2:ℝ)^(Nat.log 2 n)≤n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n≠0)
  have hl := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hpow
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hl
  have hlog1 : 1≤Real.logb 2 n := by
    have hh := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num)
      (by exact_mod_cast h2 : (2:ℝ)≤n)
    rwa [Real.logb_self_eq_one (by norm_num)] at hh
  have hlogN : (Nat.log 2 n:ℝ)+1≤2*Real.logb 2 n := by norm_num at hl;linarith
  have hpow' := pow_le_pow_left₀ (by positivity : 0≤(Nat.log 2 n:ℝ)+1) hlogN k
  have hnorm : (Real.logb 2 n)^k≤(1/K)*(n:ℝ) := by
    have hlog0 : 0≤Real.logb 2 n := by linarith only [hlog1]
    simpa [Real.norm_eq_abs,abs_of_nonneg hlog0,abs_of_nonneg (pow_nonneg hlog0 k),abs_of_pos hnpos] using hn
  have hmul := mul_le_mul_of_nonneg_left hpow' (Nat.cast_nonneg (α:=ℝ) C)
  rw [mul_pow] at hmul
  have hk := mul_le_mul_of_nonneg_left hnorm hK.le
  have hcancel : K*(1/K*(n:ℝ))=n := by field_simp [hK.ne']
  rw [hcancel] at hk
  apply Nat.cast_le (α:=ℝ).mp
  push_cast
  dsimp [K] at hk
  nlinarith only [hmul,hk]

end Erdos272Prior
