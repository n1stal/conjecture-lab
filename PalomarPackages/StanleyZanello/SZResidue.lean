module
public import SZBase
public import SZPowerBounds
@[expose] public section
open Finset
namespace SZ

noncomputable def center (n:ℕ) : ℝ := (n:ℝ)*((n:ℝ)+3)/4
lemma center_nonneg (n:ℕ) : 0≤center n := by unfold center; positivity
lemma center_step (n:ℕ) : center (n+1)=center n+((n:ℝ)+2)/2 := by
  unfold center; push_cast; ring

lemma part_upper {n:ℕ} (hn:1≤n) (t:ℕ) : part n t ≤ (t+1)^(n-1) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases hz:n=0
    · subst n
      rw [show 0+1=1 by rfl,part_one]; split <;> simp
    rw [part_succ]
    calc
      _ ≤ ∑ j ∈ range (t/(n+2)+1), (t+1)^(n-1) := by
        apply sum_le_sum
        intro j hj
        apply (ih (by omega) _).trans
        gcongr
        exact Nat.sub_le _ _
      _ = (t/(n+2)+1)*(t+1)^(n-1) := by simp
      _ ≤ (t+1)*(t+1)^(n-1) := by gcongr; exact Nat.div_le_self _ _
      _ = _ := by
        rw [←pow_succ']; congr 1; omega

lemma sum_abs_error (s : Finset ℕ) (f:ℕ→ℝ) (B:ℝ)
    (h : ∀ i∈s, |f i|≤B) : |∑ i ∈ s, f i|≤(s.card:ℝ)*B := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, B := sum_le_sum h
    _ = _ := by simp

/-- Induction step for the centered two-term asymptotic of restricted partitions.
The only analytic ingredient is the explicit odd central-power remainder. -/
lemma part_asym_step (p:ℕ) (a C : ℝ) (ha:0<a) (hC:0≤C)
    (h : ∀ t:ℕ, |(part (p+4) t:ℝ)-a*((t:ℝ)+center (p+4))^(p+3)|≤C*((t:ℝ)+1)^(p+1))
    (E:ℝ) (hE:0≤E)
    (hpow:∀ x:ℝ,0≤x →
      |(x+((p:ℝ)+6)/2)^(p+4)-(x-((p:ℝ)+6)/2)^(p+4)-
        ((p:ℝ)+6)*((p:ℝ)+4)*x^(p+3)|≤E*(x+1)^(p+1)) :
    ∃ a' C':ℝ, 0<a' ∧ 0≤C' ∧ ∀ t:ℕ,
      |(part (p+5) t:ℝ)-a'*((t:ℝ)+center (p+5))^(p+4)|≤C'*((t:ℝ)+1)^(p+2) := by
  let d : ℕ := p+6
  let c : ℝ := center (p+4)
  let K : ℝ := (d:ℝ)*((p:ℝ)+4)
  let a' := a/K
  let E' := E*(c+1)^(p+1)
  let H := (c+(d:ℝ)+1)^(p+4)
  let C' := C+a'*(E'+H)
  have hd : 0<d := by dsimp [d]; omega
  have hc : 0≤c := center_nonneg _
  have hK : 0<K := by dsimp [K]; positivity
  have ha' : 0<a' := div_pos ha hK
  have hE' : 0≤E' := by dsimp [E']; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have hC' : 0≤C' := by dsimp [C']; positivity
  refine ⟨a', C', ha', hC', ?_⟩
  intro t
  let q := t/d
  let T : ℝ := (t:ℝ)+1
  let x : ℕ → ℝ := fun j => (t:ℝ)+c-(d:ℝ)*(j:ℝ)
  let U : ℝ := ∑ j ∈ range (q+1), x j^(p+3)
  have hT : 1≤T := by dsimp [T]; linarith [(Nat.cast_nonneg t : (0:ℝ)≤t)]
  have hq : q≤t := Nat.div_le_self _ _
  have hqR : (q:ℝ)≤t := by exact_mod_cast hq
  have hqmul : d*q≤t := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hqrem : t-d*q<d := by
    dsimp [q]
    rw [Nat.mul_comm, ←Nat.mod_eq_sub_div_mul]
    exact Nat.mod_lt _ hd
  have hx (j:ℕ) (hj:j∈range (q+1)) : 0≤x j ∧ x j≤(t:ℝ)+c := by
    have hjq:j≤q := by simpa [mem_range] using hj
    have hjmul : d*j≤t := le_trans (Nat.mul_le_mul_left _ hjq) hqmul
    have hjR : (d:ℝ)*(j:ℝ)≤(t:ℝ) := by exact_mod_cast hjmul
    dsimp [x]
    constructor <;> nlinarith
  have hxcast (j:ℕ) (hj:j∈range (q+1)) :
      ((t-d*j:ℕ):ℝ)+c=x j := by
    have hjq:j≤q := by simpa [mem_range] using hj
    have hjmul : d*j≤t := le_trans (Nat.mul_le_mul_left _ hjq) hqmul
    rw [Nat.cast_sub hjmul,Nat.cast_mul]
    unfold x
    ring
  have hp : |(part (p+5) t:ℝ)-a*U|≤C*T^(p+2) := by
    rw [show p+5=(p+4)+1 by omega,part_succ,Nat.cast_sum]
    change |(∑ j ∈ range (q+1), (part (p+4) (t-d*j):ℝ))-a*U|≤_
    unfold U
    rw [mul_sum,←sum_sub_distrib]
    calc
      _ ≤ ((q+1:ℕ):ℝ)*(C*T^(p+1)) := by
        have hh' (j:ℕ)(hj:j∈range (q+1)) :
          |(part (p+4) (t-d*j):ℝ)-a*x j^(p+3)|≤C*T^(p+1) := by
          have hh := h (t-d*j)
          rw [show center (p+4)=c by rfl,hxcast j hj] at hh
          apply hh.trans
          gcongr
          have hsR: ((t-d*j:ℕ):ℝ)≤t := by exact_mod_cast Nat.sub_le t (d*j)
          dsimp [T]; linarith
        simpa only [card_range] using sum_abs_error (range (q+1)) _ _ hh' 
      _ ≤ T*(C*T^(p+1)) := by
        gcongr
        dsimp [T]; push_cast; linarith [hqR]
      _ = _ := by rw [pow_succ']; ring
  have hpow' (j:ℕ) (hj:j∈range (q+1)) :
      |(x j+(d:ℝ)/2)^(p+4)-(x j-(d:ℝ)/2)^(p+4)-K*x j^(p+3)|≤E'*T^(p+1) := by
    have hh := hpow (x j) (hx j hj).1
    change |(x j+((p:ℝ)+6)/2)^(p+4)-(x j-((p:ℝ)+6)/2)^(p+4)-
      ((p:ℝ)+6)*((p:ℝ)+4)*x j^(p+3)|≤_ at hh
    simp only [d,Nat.cast_add,Nat.cast_ofNat] at *
    change _ ≤ _
    have hh' : x j+1≤(c+1)*T := by dsimp [T]; nlinarith [(hx j hj).2, mul_nonneg hc (Nat.cast_nonneg t : (0:ℝ)≤t)]
    have hbound : E*(x j+1)^(p+1)≤E*((c+1)*T)^(p+1) := by
      have hx1 : 0≤x j+1:=by linarith [(hx j hj).1]
      gcongr
    have heq : E*((c+1)*T)^(p+1)=E'*T^(p+1) := by rw [mul_pow]; dsimp [E']; ring
    have hresult := hh.trans (hbound.trans_eq heq)
    simpa [K,d] using hresult
  have herr : |(∑ j ∈ range (q+1),
      ((x j+(d:ℝ)/2)^(p+4)-(x j-(d:ℝ)/2)^(p+4)))-K*U|≤E'*T^(p+2) := by
    unfold U
    rw [mul_sum,←sum_sub_distrib]
    calc
      _ ≤ ((q+1:ℕ):ℝ)*(E'*T^(p+1)) := by simpa using sum_abs_error (range (q+1)) _ _ hpow'
      _ ≤ T*(E'*T^(p+1)) := by gcongr; dsimp [T]; push_cast; linarith [hqR]
      _ = _ := by rw [pow_succ']; ring
  have htel : ∑ j ∈ range (q+1),
      ((x j+(d:ℝ)/2)^(p+4)-(x j-(d:ℝ)/2)^(p+4)) =
      ((t:ℝ)+c+(d:ℝ)/2)^(p+4)-(x q-(d:ℝ)/2)^(p+4) := by
    let f : ℕ → ℝ := fun j => (x j+(d:ℝ)/2)^(p+4)
    have he (j:ℕ) : x j-(d:ℝ)/2=x (j+1)+(d:ℝ)/2 := by dsimp [x]; push_cast; ring
    calc
      _ = ∑ j ∈ range (q+1), (f j-f (j+1)) := by
        apply sum_congr rfl
        intro j hj
        dsimp [f]
        rw [←he]
      _ = _ := by
        rw [sum_range_sub']
        dsimp [f]
        rw [←he q]
        simp [x]
  have hremR : 0≤(t:ℝ)-(d:ℝ)*(q:ℝ) ∧ (t:ℝ)-(d:ℝ)*(q:ℝ)<(d:ℝ) := by
    have hm : (d:ℝ)*(q:ℝ)≤(t:ℝ) := by exact_mod_cast hqmul
    have hcast : ((t-d*q:ℕ):ℝ)=(t:ℝ)-(d:ℝ)*(q:ℝ) := by rw [Nat.cast_sub hqmul,Nat.cast_mul]
    constructor
    · linarith
    · rw [←hcast]; exact_mod_cast hqrem
  have hend : |(x q-(d:ℝ)/2)^(p+4)|≤H*T^(p+2) := by
    have hf : |x q-(d:ℝ)/2|≤c+(d:ℝ)+1 := by
      rw [abs_le]
      dsimp [x]
      constructor <;> linarith [hremR.1,hremR.2,show (0:ℝ)≤d by positivity]
    rw [abs_pow]
    calc
      _ ≤ H := by unfold H; gcongr
      _ ≤ H*T^(p+2) := by
        have hh:1≤T^(p+2) := one_le_pow₀ hT
        nlinarith
  have hsum : |K*U-((t:ℝ)+c+(d:ℝ)/2)^(p+4)|≤(E'+H)*T^(p+2) := by
    rw [htel] at herr
    rw [show K*U-((t:ℝ)+c+(d:ℝ)/2)^(p+4) =
      -((((t:ℝ)+c+(d:ℝ)/2)^(p+4)-(x q-(d:ℝ)/2)^(p+4))-K*U) -
        (x q-(d:ℝ)/2)^(p+4) by ring]
    calc
      _ ≤ |-((((t:ℝ)+c+(d:ℝ)/2)^(p+4)-(x q-(d:ℝ)/2)^(p+4))-K*U)|+
        |(x q-(d:ℝ)/2)^(p+4)| := by simpa [sub_eq_add_neg] using abs_add_le (-((((t:ℝ)+c+(d:ℝ)/2)^(p+4)-(x q-(d:ℝ)/2)^(p+4))-K*U)) (-(x q-(d:ℝ)/2)^(p+4))
      _ ≤ E'*T^(p+2)+H*T^(p+2) := by rw [abs_neg]; gcongr
      _ = _ := by ring
  have hcstep : center (p+5)=c+(d:ℝ)/2 := by
    rw [show p+5=(p+4)+1 by omega,center_step]
    simp [c,d]; ring
  have haeq : a'*K=a := by dsimp [a']; exact div_mul_cancel₀ _ (ne_of_gt hK)
  rw [hcstep,←add_assoc]
  rw [show (part (p+5) t:ℝ)-a'*((t:ℝ)+c+(d:ℝ)/2)^(p+4)=
    ((part (p+5) t:ℝ)-a*U)+a'*(K*U-((t:ℝ)+c+(d:ℝ)/2)^(p+4)) by
      rw [←haeq]; ring]
  calc
    _ ≤ |(part (p+5) t:ℝ)-a*U|+
      |a'*(K*U-((t:ℝ)+c+(d:ℝ)/2)^(p+4))| := abs_add_le _ _
    _ ≤ C*T^(p+2)+a'*((E'+H)*T^(p+2)) := by
      rw [abs_mul,abs_of_pos ha']; gcongr
    _ = _ := by dsimp [C']; ring

theorem part_asym_nat (p:ℕ) :
    ∃ a C:ℝ,0<a ∧ 0≤C ∧ ∀ t:ℕ,
      |(part (p+4) t:ℝ)-a*((t:ℝ)+center (p+4))^(p+3)|≤C*((t:ℝ)+1)^(p+1) := by
  induction p with
  | zero =>
    refine ⟨1/720,2000,by norm_num,by norm_num,?_⟩
    intro t
    have hc:center 4=7 := by norm_num [center]
    simpa [hc] using part_four_error t
  | succ p ih =>
    obtain ⟨a,C,ha,hC,h⟩:=ih
    obtain ⟨E,hE,hpow⟩:=central_pow_bound (p+1) (((p:ℝ)+6)/2) (by positivity)
    apply part_asym_step p a C ha hC h E hE
    intro x hx
    have hh:=hpow x hx
    have he : 2*((↑p+6)/2:ℝ)*(↑(p+1+3):ℝ)=((p:ℝ)+6)*((p:ℝ)+4) := by push_cast; ring
    rw [he] at hh
    exact hh

theorem part_asym_Z (k:ℕ) (hk:5≤k) :
    ∃ a C:ℝ,0<a ∧ 0≤C ∧ ∀ t:ℤ,
      |(partZ (k-1) t:ℝ)-a*(max ((t:ℝ)+center (k-1)) 0)^(k-2)|≤C*(max (t:ℝ) 0+1)^(k-4) := by
  obtain ⟨p,hp⟩:=Nat.exists_eq_add_of_le hk
  have hn:k-1=p+4 := by omega
  have he:k-2=p+3 := by omega
  have herr:k-4=p+1 := by omega
  obtain ⟨a,C,ha,hC,h⟩:=part_asym_nat p
  let c := center (p+4)
  have hc:0≤c:=center_nonneg _
  refine ⟨a,C+a*c^(p+3),ha,by positivity,?_⟩
  intro t
  rw [hn,he,herr]
  change |(partZ (p+4) t:ℝ)-a*(max ((t:ℝ)+c) 0)^(p+3)|≤_
  by_cases ht:t<0
  · rw [partZ,ite_eq_left ht,Int.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    have htR:(t:ℝ)<0:= by exact_mod_cast ht
    rw [max_eq_right htR.le,zero_add,one_pow,mul_one]
    have hb:max ((t:ℝ)+c) 0≤c := max_le (by linarith) hc
    have hle:a*(max ((t:ℝ)+c) 0)^(p+3)≤a*c^(p+3) := by gcongr
    linarith
  · have ht0:0≤t:=le_of_not_gt ht
    have htR:0≤(t:ℝ):=by exact_mod_cast ht0
    rw [partZ,ite_eq_right ht,Int.cast_natCast,max_eq_left htR,max_eq_left (by linarith : 0≤(t:ℝ)+c)]
    have htcast : (t.toNat:ℝ)=(t:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht0
    have hh:=h t.toNat
    rw [htcast] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right
    · exact le_add_of_nonneg_right (by positivity)
    · positivity

end SZ
