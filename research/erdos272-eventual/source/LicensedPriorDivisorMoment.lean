/- Elementary second moment of the divisor function, using the injection
   (n,d,e) ↦ (gcd d e,d/gcd,e/gcd,n/lcm d e).
   Independent proof; no private prior source. -/
module
public import LicensedPriorArithmetic

@[expose] public section
namespace Erdos272Prior
open Finset
open scoped Classical

private def divisorPairs (m : ℕ) : Finset (Σ _ : ℕ, ℕ×ℕ) :=
  (Icc 1 m).sigma (fun n=>n.divisors.product n.divisors)

private def divisorBox (m : ℕ) : Finset (Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,ℕ) :=
  (Icc 1 m).sigma (fun g=>(Icc 1 m).sigma (fun a=>
    (Icc 1 m).sigma (fun b=>Icc 1 (m/(g*a*b)))))

private def divisorCode (p : Σ _ : ℕ,ℕ×ℕ) : Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,ℕ :=
  let n := p.1
  let d := p.2.1
  let e := p.2.2
  let g := d.gcd e
  ⟨g,⟨d/g,⟨e/g,n/(d.lcm e)⟩⟩⟩

private theorem divisor_code_factor {m n d e : ℕ} (hn : n∈Icc 1 m)
    (hd : d∈n.divisors) (he : e∈n.divisors) :
    0<d.gcd e ∧
    d.gcd e*(d/(d.gcd e))*(e/(d.gcd e))=d.lcm e ∧
    d.lcm e*(n/(d.lcm e))=n ∧
    d.gcd e*(d/(d.gcd e))=d ∧
    d.gcd e*(e/(d.gcd e))=e := by
  have hdpos := Nat.pos_of_mem_divisors hd
  have hepos := Nat.pos_of_mem_divisors he
  have hg : 0<d.gcd e := Nat.gcd_pos_of_pos_left _ hdpos
  have hgd := Nat.gcd_dvd_left d e
  have hge := Nat.gcd_dvd_right d e
  have hgd' : d.gcd e*(d/(d.gcd e))=d := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hgd]
  have hge' : d.gcd e*(e/(d.gcd e))=e := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hge]
  have hprod : d.gcd e*(d.gcd e*(d/(d.gcd e))*(e/(d.gcd e)))=d*e := by
    calc
      _ = (d.gcd e*(d/(d.gcd e)))*(d.gcd e*(e/(d.gcd e))) := by ac_rfl
      _ = d*e := by rw [hgd',hge']
  have hl : d.gcd e*(d/(d.gcd e))*(e/(d.gcd e))=d.lcm e :=
    Nat.eq_of_mul_eq_mul_left hg (hprod.trans (Nat.gcd_mul_lcm d e).symm)
  have hld := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
  have hk : d.lcm e*(n/(d.lcm e))=n := by
    rw [Nat.mul_comm,Nat.div_mul_cancel hld]
  exact ⟨hg,hl,hk,hgd',hge'⟩

private theorem divisor_code_mem {m : ℕ} {p : Σ _ : ℕ,ℕ×ℕ}
    (hp : p∈divisorPairs m) : divisorCode p∈divisorBox m := by
  rcases p with ⟨n,d,e⟩
  obtain ⟨hn,hde⟩ := Finset.mem_sigma.mp hp
  change n∈Icc 1 m at hn
  change (d,e)∈n.divisors.product n.divisors at hde
  obtain ⟨hd,he⟩ := Finset.mem_product.mp hde
  change d∈n.divisors at hd
  change e∈n.divisors at he
  obtain ⟨hg,hl,hk,hgd,hge⟩ := divisor_code_factor hn hd he
  have hn' := Finset.mem_Icc.mp hn
  have hdpos := Nat.pos_of_mem_divisors hd
  have hepos := Nat.pos_of_mem_divisors he
  have hdN : d≤m := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hn'.2
  have heN : e≤m := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he)).trans hn'.2
  have hgN : d.gcd e≤m := (Nat.le_of_dvd hdpos (Nat.gcd_dvd_left d e)).trans hdN
  have ha : 0<d/(d.gcd e) := by
    by_contra hh
    have hz : d/(d.gcd e)=0 := Nat.eq_zero_of_not_pos hh
    simp [hz] at hgd
    omega
  have hb : 0<e/(d.gcd e) := by
    by_contra hh
    have hz : e/(d.gcd e)=0 := Nat.eq_zero_of_not_pos hh
    simp [hz] at hge
    omega
  have hlpos : 0<d.lcm e := by rw [←hl];positivity
  have ht : 0<n/(d.lcm e) := by
    by_contra hh
    have hz : n/(d.lcm e)=0 := Nat.eq_zero_of_not_pos hh
    simp [hz] at hk
    omega
  have hbound : n/(d.lcm e)≤m/(d.gcd e*(d/(d.gcd e))*(e/(d.gcd e))) := by
    rw [hl]
    exact Nat.div_le_div_right hn'.2
  change (⟨d.gcd e,⟨d/(d.gcd e),⟨e/(d.gcd e),n/(d.lcm e)⟩⟩⟩ : Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,ℕ)∈divisorBox m
  refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hg,hgN⟩,?_⟩
  refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha,(Nat.div_le_self _ _).trans hdN⟩,?_⟩
  refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hb,(Nat.div_le_self _ _).trans heN⟩,?_⟩
  exact Finset.mem_Icc.mpr ⟨ht,hbound⟩

private theorem divisor_code_inj {m : ℕ} {p q : Σ _ : ℕ,ℕ×ℕ}
    (hp : p∈divisorPairs m) (hq : q∈divisorPairs m)
    (heq : divisorCode p=divisorCode q) : p=q := by
  rcases p with ⟨n,d,e⟩
  rcases q with ⟨n',d',e'⟩
  obtain ⟨hn,hde⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hd,he⟩ := Finset.mem_product.mp hde
  obtain ⟨hn',hde'⟩ := Finset.mem_sigma.mp hq
  obtain ⟨hd',he'⟩ := Finset.mem_product.mp hde'
  obtain ⟨hg,hl,hk,hgd,hge⟩ := divisor_code_factor hn hd he
  obtain ⟨hg',hl',hk',hgd',hge'⟩ := divisor_code_factor hn' hd' he'
  have h1 : d.gcd e=d'.gcd e' :=
    congrArg (fun x : Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,ℕ=>x.1) heq
  have h2 : d/(d.gcd e)=d'/(d'.gcd e') :=
    congrArg (fun x : Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,ℕ=>x.2.1) heq
  have h3 : e/(d.gcd e)=e'/(d'.gcd e') :=
    congrArg (fun x : Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,ℕ=>x.2.2.1) heq
  have h4 : n/(d.lcm e)=n'/(d'.lcm e') :=
    congrArg (fun x : Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,ℕ=>x.2.2.2) heq
  have hdd : d=d' :=
    hgd.symm.trans ((congrArg₂ Nat.mul h1 h2).trans hgd')
  have hee : e=e' :=
    hge.symm.trans ((congrArg₂ Nat.mul h1 h3).trans hge')
  have hnn : n=n' := by
    calc
      n = d.lcm e*(n/(d.lcm e)) := hk.symm
      _ = d'.lcm e'*(n'/(d'.lcm e')) := by rw [h4,hdd,hee]
      _ = n' := hk'
  subst n';subst d';subst e';rfl

theorem divisor_second_moment_le_reciprocalSum (m : ℕ) :
    ∑ n∈Icc 1 m,(n.divisors.card:ℝ)^2 ≤ (m:ℝ)*reciprocalSum m^3 := by
  have hc : (divisorPairs m).card≤(divisorBox m).card :=
    Finset.card_le_card_of_injOn divisorCode (fun _=>divisor_code_mem)
      (fun _ hp _ hq=>divisor_code_inj hp hq)
  have h1 : (divisorPairs m).card=
      ∑ n∈Icc 1 m,n.divisors.card^2 := by
    simp [divisorPairs,Finset.card_sigma,Finset.card_product,pow_two]
  have h2 : (divisorBox m).card=
      ∑ g∈Icc 1 m,∑ a∈Icc 1 m,∑ b∈Icc 1 m,m/(g*a*b) := by
    simp [divisorBox,Finset.card_sigma,Nat.card_Icc]
  rw [h1,h2] at hc
  have hcR : ∑ n∈Icc 1 m,(n.divisors.card:ℝ)^2 ≤
      ∑ g∈Icc 1 m,∑ a∈Icc 1 m,∑ b∈Icc 1 m,((m/(g*a*b):ℕ):ℝ) := by exact_mod_cast hc
  apply hcR.trans
  calc
    _ ≤ ∑ g∈Icc 1 m,∑ a∈Icc 1 m,∑ b∈Icc 1 m,(m:ℝ)*((g:ℝ)⁻¹)*((a:ℝ)⁻¹)*((b:ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro g hg
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have hg0 : (0:ℝ)<g := by exact_mod_cast (Finset.mem_Icc.mp hg).1
      have ha0 : (0:ℝ)<a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      have hb0 : (0:ℝ)<b := by exact_mod_cast (Finset.mem_Icc.mp hb).1
      have hp : (0:ℝ)<(g:ℝ)*a*b := by positivity
      have hd : ((m/(g*a*b):ℕ):ℝ)*((g:ℝ)*a*b)≤m := by exact_mod_cast Nat.div_mul_le_self m (g*a*b)
      have h := (le_div_iff₀ hp).mpr hd
      convert h using 1 <;> field_simp [hg0.ne',ha0.ne',hb0.ne'] <;> ring
    _ = ∑ g∈Icc 1 m,∑ a∈Icc 1 m,(m:ℝ)*((g:ℝ)⁻¹)*((a:ℝ)⁻¹)*reciprocalSum m := by
      apply Finset.sum_congr rfl
      intro g hg
      apply Finset.sum_congr rfl
      intro a ha
      rw [reciprocalSum, Finset.mul_sum]
    _ = ∑ g∈Icc 1 m,(m:ℝ)*((g:ℝ)⁻¹)*reciprocalSum m*reciprocalSum m := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    _ = (m:ℝ)*reciprocalSum m^3 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      change (m:ℝ)*reciprocalSum m*reciprocalSum m*reciprocalSum m = _
      ring

end Erdos272Prior
