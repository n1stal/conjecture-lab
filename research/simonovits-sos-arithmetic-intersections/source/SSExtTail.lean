module

public import SSExtBase
public import SSExtTailSums
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace SimonovitsSos
open Finset

/-- Finite subset of the positive multiples of g, satisfying x*A≤B.
Division by g injects it into the corresponding integer interval. -/
private theorem multiples_card_mul {g A B : ℕ} (hg : 0<g) (hA : 0<A)
    (S : Finset ℕ) (hS : ∀ x∈S,0<x ∧ g∣x ∧ x*A≤B) :
    S.card*(A*g)≤B := by
  have hc : S.card≤B/(A*g) := by
    calc
      S.card ≤ (Icc 1 (B/(A*g))).card := by
        apply card_le_card_of_injOn (fun x : ℕ=>x/g)
        · intro x hx
          obtain ⟨hx0,hxd,hxb⟩:=hS x hx
          have hq0 : 0<x/g := Nat.div_pos (Nat.le_of_dvd hx0 hxd) hg
          have hqB : x/g*(A*g)≤B := by
            calc
              _ = (x/g*g)*A := by ac_rfl
              _ = x*A := by rw [Nat.div_mul_cancel hxd]
              _ ≤ B := hxb
          change x/g∈Icc 1 (B/(A*g))
          exact mem_Icc.mpr ⟨hq0,(Nat.le_div_iff_mul_le (Nat.mul_pos hA hg)).mpr hqB⟩
        · intro x hx y hy he
          have hx' := (hS x hx).2.1
          have hy' := (hS y hy).2.1
          change x/g=y/g at he
          calc
            x = x/g*g := (Nat.div_mul_cancel hx').symm
            _ = y/g*g := by rw [he]
            _ = y := Nat.div_mul_cancel hy'
      _ = _ := by simp
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos hA hg)).mp hc

private def cutRel (n D d g : ℕ) : Prop := g∣d ∧ d*D≤n*g

private instance (n D d g : ℕ) : Decidable (cutRel n D d g) := by
  unfold cutRel
  infer_instance

private noncomputable def reciprocalRow (n D R d : ℕ) : ℚ := by
  classical
  exact ∑ g∈Icc (R*R) (2*D),if cutRel n D d g then 1/(g:ℚ) else 0

/-- Every allowed large step pays enough reciprocal divisor mass, because
all directions in the genuine dense band give such a divisor. -/
private theorem reciprocalRow_ge {n D R d : ℕ} (hD : 0<D) (hR : 0<R)
    (E : Finset ℕ) (hE : E⊆Icc D (2*D)) (hEc : D≤2*E.card)
    (_hd : 0<d) (hbig : n*(R*R)<d*D)
    (hcompat : ∀ e∈E,d*e≤n*Nat.gcd d e) :
    (1/4:ℚ)≤reciprocalRow n D R d := by
  classical
  let G:=Icc (R*R) (2*D)
  let T:=G.filter (fun g=>cutRel n D d g)
  have hg0 (g : ℕ) (hg : g∈T) : 0<g :=
    lt_of_lt_of_le (Nat.mul_pos hR hR) (mem_Icc.mp (mem_filter.mp hg).1).1
  have hmap : Set.MapsTo (fun e=>Nat.gcd d e) (E : Set ℕ) T := by
    intro e he
    obtain ⟨hel,heu⟩:=mem_Icc.mp (hE he)
    have he0 : 0<e := hD.trans_le hel
    have hx : d*D≤n*Nat.gcd d e :=
      (Nat.mul_le_mul_left d hel).trans (hcompat e he)
    have hlo : R*R≤Nat.gcd d e := by
      by_contra! hh
      have := Nat.mul_le_mul_left n (Nat.le_of_lt hh)
      omega
    have hhi : Nat.gcd d e≤2*D := by
      rw [Nat.gcd_comm]
      exact (Nat.gcd_le_left _ he0).trans heu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,hhi⟩,Nat.gcd_dvd_left _ _,hx⟩
  have hcount (g : ℕ) (hg : g∈T) :
      ((E.filter (fun e=>Nat.gcd d e=g)).card:ℚ)≤2*(D:ℚ)/(g:ℚ) := by
    have hn := multiples_card_mul (g:=g) (A:=1) (B:=2*D) (hg0 g hg)
      (by decide) (E.filter (fun e=>Nat.gcd d e=g)) (by
        intro e he
        obtain ⟨he,hg⟩:=mem_filter.mp he
        obtain ⟨hel,heu⟩:=mem_Icc.mp (hE he)
        exact ⟨hD.trans_le hel, hg ▸ Nat.gcd_dvd_right _ _,by simpa using heu⟩)
    simp only [one_mul] at hn
    have hq : (0:ℚ)<g := by exact_mod_cast hg0 g hg
    apply (le_div_iff₀ hq).mpr
    exact_mod_cast hn
  have he := card_eq_sum_card_fiberwise hmap
  have heq := congrArg (fun a:ℕ=>(a:ℚ)) he
  push_cast at heq
  have htotal : (E.card:ℚ)≤(2*(D:ℚ))*reciprocalRow n D R d := by
    calc
      _ = ∑ g∈T,((E.filter (fun e=>Nat.gcd d e=g)).card:ℚ) := heq
      _ ≤ ∑ g∈T,2*(D:ℚ)/(g:ℚ) := sum_le_sum hcount
      _ = _ := by
        unfold reciprocalRow
        change _ = (2*(D:ℚ))*∑g∈G,if cutRel n D d g then 1/(g:ℚ) else 0
        rw [← sum_filter,mul_sum]
        apply sum_congr rfl
        intro g _
        ring
  have hdq : (0:ℚ)<D := by exact_mod_cast hD
  have hEcq : (D:ℚ)≤2*(E.card:ℚ) := by exact_mod_cast hEc
  by_contra! hlt
  have hlt' := mul_lt_mul_of_pos_left hlt (show (0:ℚ)<2*(D:ℚ) by positivity)
  linarith

private theorem reciprocalRow_nonneg (n D R d : ℕ) :
    0≤reciprocalRow n D R d := by
  classical
  unfold reciprocalRow
  apply sum_nonneg
  intro g _
  split
  · positivity
  · exact le_rfl

private theorem reciprocalRow_expand (n D R d : ℕ) :
    (reciprocalRow n D R d)^2 =
      ∑g∈Icc (R*R) (2*D),∑h∈Icc (R*R) (2*D),
        if cutRel n D d g ∧ cutRel n D d h then 1/((g:ℚ)*(h:ℚ)) else 0 := by
  classical
  unfold reciprocalRow
  rw [pow_two,sum_mul]
  apply sum_congr rfl
  intro g _
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  by_cases hg : cutRel n D d g <;> by_cases hh : cutRel n D d h <;>
    simp [hg,hh,mul_comm]

/-- Pair of divisors bounds the number of compatible steps, each a
positive multiple of their lcm and no greater than n*min(g,h)/D. -/
private theorem reciprocal_pair_bound {n D g h : ℕ} (hD : 0<D) (hg : 0<g) (hh : 0<h)
    (F : Finset ℕ) (hF : ∀ d∈F,0<d) :
    ((F.filter (fun d=>cutRel n D d g ∧ cutRel n D d h)).card:ℚ) *
          (1/((g:ℚ)*(h:ℚ)))
      ≤ (n:ℚ)/(D:ℚ) * ((Nat.gcd g h:ℚ)/((g:ℚ)*(h:ℚ)*(max g h:ℕ))) := by
  classical
  let A:=F.filter (fun d=>cutRel n D d g ∧ cutRel n D d h)
  have hlcm : 0<Nat.lcm g h := Nat.lcm_pos hg hh
  have hc := multiples_card_mul (g:=Nat.lcm g h) (A:=D) (B:=n*min g h) hlcm hD A (by
    intro d hd
    obtain ⟨hdF,⟨hgd,hgB⟩,⟨hhd,hhB⟩⟩:=mem_filter.mp hd
    exact ⟨hF d hdF,Nat.lcm_dvd hgd hhd,
      by
        rcases le_total g h with hle|hle
        · simpa only [min_eq_left hle] using hgB
        · simpa only [min_eq_right hle] using hhB⟩)
  have hcq : (A.card:ℚ)*((D:ℚ)*(Nat.lcm g h:ℚ))≤(n:ℚ)*(min g h:ℕ) := by
    exact_mod_cast hc
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hgq : (0:ℚ)<g := by exact_mod_cast hg
  have hhq : (0:ℚ)<h := by exact_mod_cast hh
  have hlq : (0:ℚ)<Nat.lcm g h := by exact_mod_cast hlcm
  have hmq : (0:ℚ)<(max g h:ℕ) := by
    exact_mod_cast (lt_of_lt_of_le hg (le_max_left g h))
  have hcdiv : (A.card:ℚ)≤((n:ℚ)*(min g h:ℕ))/((D:ℚ)*(Nat.lcm g h:ℚ)) :=
    (le_div_iff₀ (mul_pos hDq hlq)).mpr hcq
  have heq : ((min g h:ℕ):ℚ)*(max g h:ℕ) = (Nat.gcd g h:ℚ)*(Nat.lcm g h:ℚ) := by
    exact_mod_cast (show min g h * max g h=Nat.gcd g h * Nat.lcm g h by
      rw [Nat.gcd_mul_lcm]
      rcases le_total g h with hle|hle
      · simp [min_eq_left hle,max_eq_right hle]
      · simp [min_eq_right hle,max_eq_left hle,Nat.mul_comm])
  have hratio : ((min g h:ℕ):ℚ)/(Nat.lcm g h:ℚ) =
      (Nat.gcd g h:ℚ)/(max g h:ℕ) :=
    (div_eq_div_iff hlq.ne' hmq.ne').mpr heq
  change (A.card:ℚ)*(1/((g:ℚ)*(h:ℚ))) ≤ _
  calc
    _ ≤ (((n:ℚ)*(min g h:ℕ))/((D:ℚ)*(Nat.lcm g h:ℚ))) *
          (1/((g:ℚ)*(h:ℚ))) :=
      mul_le_mul_of_nonneg_right hcdiv (by positivity)
    _ = (n:ℚ)/(D:ℚ) * (((min g h:ℕ):ℚ)/(Nat.lcm g h:ℚ)) * (1/((g:ℚ)*(h:ℚ))) := by
      simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
      ring
    _ = _ := by
      rw [hratio]
      simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
      ring

/-- Direct second-moment count of all large compatible directions, no
dyadic splitting of the actual finite family. -/
theorem large_compatible_card {n D R : ℕ} (hD : 0<D) (hR : 0<R)
    (E F : Finset ℕ) (hE : E⊆Icc D (2*D)) (hEc : D≤2*E.card)
    (hF : ∀ d∈F,0<d ∧ n*(R*R)<d*D ∧ ∀ e∈E,d*e≤n*Nat.gcd d e) :
    (F.card:ℚ) ≤ 512*((n:ℚ)/(D:ℚ))/(R:ℚ) := by
  classical
  let G:=Icc (R*R) (2*D)
  have hpay (d : ℕ) (hd : d∈F) : (1:ℚ)≤16*(reciprocalRow n D R d)^2 := by
    obtain ⟨hd0,hbig,hcompat⟩:=hF d hd
    have h := reciprocalRow_ge hD hR E hE hEc hd0 hbig hcompat
    have hz := reciprocalRow_nonneg n D R d
    have hh := mul_le_mul h h (by norm_num : (0:ℚ)≤1/4) hz
    nlinarith
  have hmass : (F.card:ℚ)≤16*∑d∈F,(reciprocalRow n D R d)^2 := by
    rw [mul_sum]
    calc
      (F.card:ℚ) = ∑d∈F,(1:ℚ) := by simp
      _ ≤ _ := sum_le_sum hpay
  have hswap : (∑d∈F,(reciprocalRow n D R d)^2) =
      ∑g∈G,∑h∈G,
        ((F.filter (fun d=>cutRel n D d g ∧ cutRel n D d h)).card:ℚ) *
          (1/((g:ℚ)*(h:ℚ))) := by
    simp_rw [reciprocalRow_expand]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [← sum_filter]
    simp
  have hpair : (∑g∈G,∑h∈G,
        ((F.filter (fun d=>cutRel n D d g ∧ cutRel n D d h)).card:ℚ) *
          (1/((g:ℚ)*(h:ℚ)))) ≤
      (n:ℚ)/(D:ℚ) * (∑g∈G,∑h∈G,
        (Nat.gcd g h:ℚ)/((g:ℚ)*(h:ℚ)*(max g h:ℕ))) := by
    rw [mul_sum]
    apply sum_le_sum
    intro g hg
    rw [mul_sum]
    apply sum_le_sum
    intro h hh
    have hg0 : 0<g := lt_of_lt_of_le (Nat.mul_pos hR hR) (mem_Icc.mp hg).1
    have hh0 : 0<h := lt_of_lt_of_le (Nat.mul_pos hR hR) (mem_Icc.mp hh).1
    exact reciprocal_pair_bound hD hg0 hh0 F (fun d hd=>(hF d hd).1)
  have htail := reciprocal_gcd_tail R (2*D) hR
  have htail' : (∑g∈G,∑h∈G,(Nat.gcd g h:ℚ)/((g:ℚ)*(h:ℚ)*(max g h:ℕ)))
      ≤ 32/(R:ℚ) := htail
  calc
    _ ≤ 16*∑d∈F,(reciprocalRow n D R d)^2 := hmass
    _ ≤ 16*((n:ℚ)/(D:ℚ) * (∑g∈G,∑h∈G,
        (Nat.gcd g h:ℚ)/((g:ℚ)*(h:ℚ)*(max g h:ℕ)))) := by
      rw [hswap]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 16*((n:ℚ)/(D:ℚ)*(32/(R:ℚ))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htail' (by positivity)) (by norm_num)
    _ = _ := by ring

/-- A uniform integer weighted bound for the large-step tail.  Parameters
may be fixed in this order: M,H,Q, then A,N and finally n and actual E. -/
theorem large_step_tail (M H Q : ℕ) (hM : 1≤M) (hH : 1≤H) (hQ : 1≤Q) :
    ∃ A N : ℕ, 1≤A ∧ ∀ n≥N, ∀ E : Finset ℕ,
      E⊆Icc (n.sqrt/M) (2*(n.sqrt/M)) →
      n.sqrt/M≤2*E.card →
      Q * (∑ d∈(allowedSteps n E).filter (fun d=>A*(n.sqrt+1)<d),
        (n/(n.sqrt/M))*ticketWeight n H d) ≤ n := by
  classical
  let R:=8192*Q*(2+2*H)*M*M
  let A:=4*M*R*R
  have hM0 : 0<M := by omega
  have hQ0 : 0<Q := by omega
  have hH0 : 0<H := by omega
  have hR : 0<R := by
    dsimp [R]
    positivity
  have hA : 1≤A := by
    have h : 0<A := by dsimp [A]; positivity
    omega
  refine ⟨A,(M+1)^2,hA,?_⟩
  intro n hn E hE hEc
  let s:=n.sqrt
  let D:=s/M
  let F:=(allowedSteps n E).filter (fun d=>A*(s+1)<d)
  have hsM : M+1≤s := Nat.le_sqrt'.mpr hn
  have hD : 0<D := Nat.div_pos (by omega) (by omega)
  have hs0 : 0<s := by omega
  have hroot : n<(s+1)*(s+1) := Nat.lt_succ_sqrt n
  have hsD : s+1≤4*M*D := by
    have hdivmod := Nat.mod_add_div s M
    have hmod := Nat.mod_lt s (show 0<M by omega)
    change s%M+M*D=s at hdivmod
    have hMD : M≤M*D := by
      simpa using Nat.mul_le_mul_left M (show 1≤D by omega)
    calc
      s+1 ≤ 2*(M*D) := by omega
      _ ≤ 4*(M*D) := by omega
      _ = 4*M*D := by ring
  have hnd : n≤16*M*M*D*D := by
    calc
      n ≤ (s+1)*(s+1) := by omega
      _ ≤ (4*M*D)*(4*M*D) := Nat.mul_le_mul hsD hsD
      _ = _ := by ring
  have hF (d : ℕ) (hd : d∈F) :
      0<d ∧ n*(R*R)<d*D ∧ ∀ e∈E,d*e≤n*Nat.gcd d e := by
    obtain ⟨hdE,hdA⟩:=mem_filter.mp hd
    obtain ⟨hdM,hdCompat⟩:=mem_filter.mp hdE
    have hd0 : 0<d := by have := (mem_Icc.mp hdM).1; omega
    have hlt : A*(s+1)*D<d*D := Nat.mul_lt_mul_of_pos_right hdA hD
    have he : n*(R*R)≤A*(s+1)*D := by
      calc
        _ ≤ ((s+1)*(s+1))*(R*R) :=
          Nat.mul_le_mul_right _ (by omega)
        _ ≤ ((s+1)*(4*M*D))*(R*R) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsD)
        _ = _ := by dsimp [A]; ring
    exact ⟨hd0,lt_of_le_of_lt he hlt,hdCompat⟩
  have hc := large_compatible_card (D:=D) (R:=R) hD hR E F hE hEc hF
  have ht (d : ℕ) (hd : d∈F) : ticketWeight n H d≤2+2*H := by
    have hdA : A*(s+1)<d := (mem_filter.mp hd).2
    have hsd : s+1≤d := (Nat.le_trans
      (by simpa using Nat.mul_le_mul_right (s+1) hA) (Nat.le_of_lt hdA))
    unfold ticketWeight
    change 2+(2*H*(s+1))/d≤2+2*H
    have hdiv : (2*H*(s+1))/d≤2*H := by
      have hmul : 2*H*(s+1)≤(2*H)*d := Nat.mul_le_mul_left _ hsd
      exact (Nat.div_le_div_right hmul).trans (by simp [Nat.mul_div_cancel _ (hF d hd).1])
    omega
  have hsum : (∑ d∈F,(n/D)*ticketWeight n H d) ≤ F.card*((n/D)*(2+2*H)) := by
    calc
      _ ≤ ∑d∈F,(n/D)*(2+2*H) := sum_le_sum
        (fun d hd=>Nat.mul_le_mul_left _ (ht d hd))
      _ = _ := by simp
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hRq : (0:ℚ)<R := by exact_mod_cast hR
  have hdivq : ((n/D:ℕ):ℚ)≤(n:ℚ)/(D:ℚ) := by
    apply (le_div_iff₀ hDq).mpr
    exact_mod_cast Nat.div_mul_le_self n D
  have hndq : (n:ℚ)≤16*(M:ℚ)*M*D*D := by exact_mod_cast hnd
  have htq : (Q:ℚ)*(F.card:ℚ)*((n/D:ℕ):ℚ)*(2+2*(H:ℚ))≤n := by
    have h1 : (F.card:ℚ)*((n/D:ℕ):ℚ) ≤
        (512*((n:ℚ)/(D:ℚ))/(R:ℚ))*((n:ℚ)/(D:ℚ)) :=
      mul_le_mul hc hdivq (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1 (show (0:ℚ)≤2+2*(H:ℚ) by positivity))
      (show (0:ℚ)≤Q by positivity)
    have hRident : (R:ℚ)=8192*(Q:ℚ)*(2+2*(H:ℚ))*M*M := by
      dsimp [R]
      push_cast
      ring
    calc
      _ ≤ (Q:ℚ)*(512*((n:ℚ)/(D:ℚ))/(R:ℚ))*((n:ℚ)/(D:ℚ))*(2+2*(H:ℚ)) := by
        convert h2 using 1 <;> ring
      _ = ((n:ℚ)/(16*(M:ℚ)*M*D*D))*(n:ℚ) := by
        rw [hRident]
        have hMq : (0:ℚ)<M := by exact_mod_cast (show 0<M by omega)
        have hQq : (0:ℚ)<Q := by exact_mod_cast (show 0<Q by omega)
        field_simp [hDq.ne',hMq.ne',hQq.ne',
          (show (2+2*(H:ℚ))≠0 by positivity)]; ring
      _ ≤ 1*(n:ℚ) := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).mpr hndq) (by positivity)
      _ = _ := by ring
  have hnat : Q*(F.card*((n/D)*(2+2*H)))≤n := by
    exact_mod_cast (show (Q:ℚ)*((F.card:ℚ)*(((n/D:ℕ):ℚ)*(2+2*(H:ℚ))))≤n by
      convert htq using 1
      ring)
  exact (Nat.mul_le_mul_left Q hsum).trans hnat

#print axioms large_compatible_card
#print axioms large_step_tail
end SimonovitsSos
