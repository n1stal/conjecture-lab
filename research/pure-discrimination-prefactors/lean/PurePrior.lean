module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators
open Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

abbrev Prior (m:ℕ) := Fin m→ℝ
def PositivePrior {m:ℕ}(p:Prior m):Prop := ∀i,0≤p i
def mass {m:ℕ}(p:Prior m):ℝ := ∑i,p i

-- Division by zero is zero, so these continuous homogeneous
-- formulas implement the intended zero-weight convention literally.
def harm (a b:ℝ):ℝ := a*b/(a+b)
def pairU (a b:ℝ):ℝ := Real.sqrt a*Real.sqrt b/(a+b)
def fourth (a b:ℝ):ℝ := (a*b)^2/(a+b)^3

lemma mass_nonneg {m:ℕ}{p:Prior m}(hp:PositivePrior p):0≤mass p :=
  sum_nonneg (fun i _=>hp i)
lemma harm_nonneg {a b:ℝ}(ha:0≤a)(hb:0≤b):0≤harm a b := by unfold harm;positivity
lemma u_nonneg {a b:ℝ}(ha:0≤a)(hb:0≤b):0≤pairU a b := by unfold pairU;positivity
lemma fourth_nonneg {a b:ℝ}(ha:0≤a)(hb:0≤b):0≤fourth a b := by unfold fourth;positivity
lemma harm_sym (a b:ℝ):harm a b=harm b a := by unfold harm;rw [add_comm b a,mul_comm b a]
lemma fourth_sym (a b:ℝ):fourth a b=fourth b a := by unfold fourth;rw [add_comm b a,mul_comm b a]

lemma sqrt_pair_sq {a b:ℝ}(ha:0≤a)(hb:0≤b):
    (Real.sqrt a*Real.sqrt b)^2=a*b := by
  rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]

lemma sqrt_pair_le_half {a b:ℝ}(ha:0≤a)(hb:0≤b):
    Real.sqrt a*Real.sqrt b≤(a+b)/2 := by
  nlinarith [sq_nonneg (Real.sqrt a-Real.sqrt b),Real.sq_sqrt ha,Real.sq_sqrt hb]

lemma u_le_half {a b:ℝ}(ha:0≤a)(hb:0≤b):pairU a b≤1/2 := by
  by_cases h:a+b=0
  · simp [pairU,h]
  · unfold pairU
    exact (div_le_iff₀ (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h))).mpr (by
      linarith [sqrt_pair_le_half ha hb])

lemma sqrt_pair_eq_Au {a b:ℝ}(ha:0≤a)(hb:0≤b):
    Real.sqrt a*Real.sqrt b=(a+b)*pairU a b := by
  by_cases h:a+b=0
  · have ha':a=0:=by linarith
    have hb':b=0:=by linarith
    simp [ha',hb',pairU]
  · unfold pairU
    field_simp <;> ring

lemma harm_eq_Au2 {a b:ℝ}(ha:0≤a)(hb:0≤b):
    harm a b=(a+b)*pairU a b^2 := by
  by_cases h:a+b=0
  · simp [harm,pairU,h]
  · unfold harm pairU
    field_simp <;> nlinarith [sqrt_pair_sq ha hb]

lemma fourth_eq_Au4 {a b:ℝ}(ha:0≤a)(hb:0≤b):
    fourth a b=(a+b)*pairU a b^4 := by
  by_cases h:a+b=0
  · simp [fourth,pairU,h]
  · have hs: (Real.sqrt a*Real.sqrt b)^4=(a*b)^2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,sqrt_pair_sq ha hb]
    unfold fourth pairU
    field_simp <;> nlinarith [hs]

/-- Ordered pair sum divided by two; all functions below symmetric. -/
def pairTotal {m:ℕ}(f:Fin m→Fin m→ℝ):ℝ :=
  (∑i:Fin m,∑j:Fin m,if i≠j then f i j else 0)/2

def C {m:ℕ}(p:Prior m):ℝ := pairTotal (fun i j=>harm (p i) (p j))
def G {m:ℕ}(p:Prior m):ℝ := pairTotal (fun i j=>fourth (p i) (p j))
def B {m:ℕ}(p:Prior m):ℝ := pairTotal (fun i j=>Real.sqrt (p i)*Real.sqrt (p j))

lemma pairTotal_nonneg {m:ℕ}{f:Fin m→Fin m→ℝ}(h:∀i j,0≤f i j):0≤pairTotal f := by
  unfold pairTotal
  exact div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>by split_ifs <;> simp [h]) (by norm_num)
lemma C_nonneg {m:ℕ}{p:Prior m}(hp:PositivePrior p):0≤C p :=
  pairTotal_nonneg (fun i j=>harm_nonneg (hp i) (hp j))
lemma G_nonneg {m:ℕ}{p:Prior m}(hp:PositivePrior p):0≤G p :=
  pairTotal_nonneg (fun i j=>fourth_nonneg (hp i) (hp j))
lemma B_nonneg {m:ℕ}(p:Prior m):0≤B p :=
  pairTotal_nonneg (fun _ _=>by positivity)

lemma pairTotal_mono {m:ℕ}{f g:Fin m→Fin m→ℝ}(h:∀i j,i≠j→f i j≤g i j):
    pairTotal f≤pairTotal g := by
  unfold pairTotal
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases he:i≠j
  · simpa [he] using h i j he
  · simp [he]

lemma pairTotal_sum {m:ℕ}{ι:Type*}[Fintype ι](f:ι→Fin m→Fin m→ℝ):
    pairTotal (fun i j=>∑y,f y i j)=∑y,pairTotal (f y) := by
  classical
  unfold pairTotal
  rw [←sum_div]
  have he(i j:Fin m):(if i≠j then ∑y,f y i j else 0)=
      ∑y,if i≠j then f y i j else 0 := by by_cases h:i≠j <;> simp [h]
  simp_rw [he]
  apply congrArg (fun x:ℝ=>x/2)
  calc
    (∑i:Fin m,∑j:Fin m,∑y:ι,if i≠j then f y i j else 0)=
        ∑i:Fin m,∑y:ι,∑j:Fin m,if i≠j then f y i j else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _=∑y:ι,∑i:Fin m,∑j:Fin m,if i≠j then f y i j else 0 := by rw [sum_comm]

lemma pairTotal_smul {m:ℕ}(a:ℝ)(f:Fin m→Fin m→ℝ):
    pairTotal (fun i j=>a*f i j)=a*pairTotal f := by
  unfold pairTotal
  have h(i j:Fin m):(if i≠j then a*f i j else 0)=a*(if i≠j then f i j else 0) := by
    split_ifs <;> simp
  simp_rw [h,←mul_sum]
  ring

lemma pairTotal_add {m:ℕ}(f g:Fin m→Fin m→ℝ):
    pairTotal (fun i j=>f i j+g i j)=pairTotal f+pairTotal g := by
  unfold pairTotal
  have h(i j:Fin m):(if i≠j then f i j+g i j else 0)=
      (if i≠j then f i j else 0)+(if i≠j then g i j else 0) := by split_ifs <;> simp
  simp_rw [h,sum_add_distrib]
  ring

lemma pairTotal_sub {m:ℕ}(f g:Fin m→Fin m→ℝ):
    pairTotal (fun i j=>f i j-g i j)=pairTotal f-pairTotal g := by
  unfold pairTotal
  have h(i j:Fin m):(if i≠j then f i j-g i j else 0)=
      (if i≠j then f i j else 0)-(if i≠j then g i j else 0) := by split_ifs <;> simp
  simp_rw [h,sum_sub_distrib]
  ring

lemma pairTotal_const {m:ℕ}(c:ℝ):
    pairTotal (m:=m) (fun _ _=>c)=(m:ℝ)*((m-1:ℕ):ℝ)*c/2 := by
  classical
  unfold pairTotal
  have h(i:Fin m):(∑j:Fin m,if i≠j then c else 0)=((m-1:ℕ):ℝ)*c := by
    rw [←sum_erase_add _ _ (mem_univ i)]
    simp only [ne_eq,eq_self,not_true_eq_false,ite_false,add_zero]
    have he:(∑j∈(univ:Finset (Fin m)).erase i,if i≠j then c else 0)=
        ∑j∈(univ:Finset (Fin m)).erase i,c := by
      apply sum_congr rfl
      intro j hj
      rw [ite_eq_left (Ne.symm (ne_of_mem_erase hj))]
    rw [he,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [h]
  simp [nsmul_eq_mul,mul_assoc]

/-- Remove a distinguished label in a symmetric pair sum. -/
lemma pairTotal_split {m:ℕ}(f:Fin m→Fin m→ℝ)(w:Fin m)
    (hs:∀i j,f i j=f j i):
    pairTotal f=(∑i∈(univ:Finset (Fin m)).erase w,f w i)+
      (∑i∈(univ:Finset (Fin m)).erase w,∑j∈(univ:Finset (Fin m)).erase w,
        if i≠j then f i j else 0)/2 := by
  classical
  let S:Finset (Fin m):=univ.erase w
  have hsplit(g:Fin m→ℝ):(∑i,g i)=(∑i∈S,g i)+g w :=
    (sum_erase_add _ _ (mem_univ w)).symm
  have hw:(∑j:Fin m,if w≠j then f w j else 0)=∑j∈S,f w j := by
    rw [hsplit]
    simp only [ne_eq,eq_self,not_true_eq_false,ite_false,add_zero]
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_left (Ne.symm (ne_of_mem_erase hj))]
  have hi(i:Fin m)(hi:i∈S):
      (∑j:Fin m,if i≠j then f i j else 0)=
      (∑j∈S,if i≠j then f i j else 0)+f w i := by
    rw [hsplit,ite_eq_left (ne_of_mem_erase hi),hs i w]
  unfold pairTotal
  rw [hsplit,hw]
  have hh:(∑i∈S,∑j:Fin m,if i≠j then f i j else 0)=
      ∑i∈S,((∑j∈S,if i≠j then f i j else 0)+f w i) :=
    sum_congr rfl (fun i hi' => hi i hi')
  rw [hh,sum_add_distrib]
  ring

lemma pairTotal_top_le {m:ℕ}(f:Fin m→Fin m→ℝ)(w:Fin m)
    (hs:∀i j,f i j=f j i)(hn:∀i j,0≤f i j):
    (∑i∈(univ:Finset (Fin m)).erase w,f w i)≤pairTotal f := by
  rw [pairTotal_split f w hs]
  have h:0≤(∑i∈(univ:Finset (Fin m)).erase w,∑j∈(univ:Finset (Fin m)).erase w,
      if i≠j then f i j else 0)/2 := by
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun i _=>sum_nonneg fun j _=>by split_ifs <;> simp [hn]
  linarith

variable {m:ℕ}[NeZero m]

def winner (p:Prior m):Fin m :=
  Classical.choose (Finset.exists_max_image (univ:Finset (Fin m)) p Finset.univ_nonempty)

lemma winner_max (p:Prior m)(i:Fin m):p i≤p (winner p) :=
  (Classical.choose_spec (Finset.exists_max_image (univ:Finset (Fin m)) p Finset.univ_nonempty)).2
    i (mem_univ i)

def mapError (p:Prior m):ℝ := mass p-p (winner p)
def topRoot (p:Prior m):ℝ := Real.sqrt (p (winner p))
def restRoot (p:Prior m):ℝ := ∑i∈(univ:Finset (Fin m)).erase (winner p),Real.sqrt (p i)
def ell (p:Prior m):ℝ := max 0 (topRoot p-restRoot p)
def R (p:Prior m):ℝ := mass p-ell p^2
def T (p:Prior m):ℝ := (R p)^2/(4*mass p)

lemma mapError_sum (p:Prior m):
    mapError p=∑i∈(univ:Finset (Fin m)).erase (winner p),p i := by
  unfold mapError mass
  rw [←sum_erase_add _ _ (mem_univ (winner p))]
  ring
lemma mapError_nonneg {p:Prior m}(hp:PositivePrior p):0≤mapError p := by
  rw [mapError_sum];exact sum_nonneg fun i _=>hp i
lemma topRoot_nonneg (p:Prior m):0≤topRoot p:=Real.sqrt_nonneg _
lemma restRoot_nonneg (p:Prior m):0≤restRoot p:=sum_nonneg fun _ _=>Real.sqrt_nonneg _
lemma topRoot_sq {p:Prior m}(hp:PositivePrior p):(topRoot p)^2=p (winner p) :=
  Real.sq_sqrt (hp _)
lemma topRoot_le_mass {p:Prior m}(hp:PositivePrior p):topRoot p^2≤mass p := by
  rw [topRoot_sq hp]
  exact single_le_sum (fun i _=>hp i) (mem_univ _)
lemma ell_nonneg (p:Prior m):0≤ell p:=le_max_left _ _
lemma ell_le_top (p:Prior m):ell p≤topRoot p := by
  unfold ell
  exact max_le (topRoot_nonneg _) (sub_le_self _ (restRoot_nonneg _))
lemma R_nonneg {p:Prior m}(hp:PositivePrior p):0≤R p := by
  unfold R
  have hh:=pow_le_pow_left₀ (ell_nonneg p) (ell_le_top p) 2
  exact sub_nonneg.mpr (hh.trans (topRoot_le_mass hp))
lemma R_le_mass (p:Prior m):R p≤mass p:=sub_le_self _ (sq_nonneg _)
lemma T_nonneg {p:Prior m}(hp:PositivePrior p):0≤T p := by
  unfold T;exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (mass_nonneg hp))

lemma R_le_two_roots {p:Prior m}(hp:PositivePrior p):
    R p≤2*topRoot p*restRoot p := by
  let w:=winner p
  let a:=topRoot p
  let b:=restRoot p
  have ha:0≤a:=topRoot_nonneg p
  have hb:0≤b:=restRoot_nonneg p
  have hm:mass p=a^2+mapError p:=by rw [topRoot_sq hp,mapError];ring
  have hminor:mapError p≤b^2:=by
    rw [mapError_sum]
    have h:=sum_sq_le_sq_sum_of_nonneg (s:=(univ:Finset (Fin m)).erase w)
      (f:=fun i=>Real.sqrt (p i)) (fun i _=>Real.sqrt_nonneg _)
    simp_rw [Real.sq_sqrt (hp _)] at h
    exact h
  have hm2:mapError p≤a*b:=by
    rw [mapError_sum]
    change _≤a*(∑i∈(univ:Finset (Fin m)).erase w,Real.sqrt (p i))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hroot:Real.sqrt (p i)≤a:=Real.sqrt_le_sqrt (winner_max p i)
    have he:0≤Real.sqrt (p i):=Real.sqrt_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) he,Real.sq_sqrt (hp i)]
  change mass p-(max 0 (a-b))^2≤2*a*b
  by_cases hab:b≤a
  · rw [max_eq_right (sub_nonneg.mpr hab)]
    nlinarith
  · rw [max_eq_left (by linarith : a-b≤0)]
    have hh:a^2≤a*b:=by simpa [pow_two] using mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hab)) ha
    nlinarith

lemma roots_le_B {p:Prior m}(hp:PositivePrior p):
    topRoot p*restRoot p≤B p := by
  unfold topRoot restRoot B
  rw [mul_sum]
  exact pairTotal_top_le (fun i j=>Real.sqrt (p i)*Real.sqrt (p j)) (winner p)
    (fun i j=>mul_comm _ _) (fun i j=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma T_le_restSquare {p:Prior m}(hp:PositivePrior p):T p≤restRoot p^2 := by
  by_cases hm:mass p=0
  · simp [T,hm] <;> positivity
  · have hm0:0<mass p:=lt_of_le_of_ne (mass_nonneg hp) (Ne.symm hm)
    unfold T
    apply (div_le_iff₀ (mul_pos (by norm_num) hm0)).mpr
    have h1:=pow_le_pow_left₀ (R_nonneg hp) (R_le_two_roots hp) 2
    have h2:=mul_le_mul_of_nonneg_right (topRoot_le_mass hp) (sq_nonneg (restRoot p))
    nlinarith

lemma harm_major_half {a b:ℝ}(ha:0≤a)(hb:0≤b)(hle:b≤a):b/2≤harm a b := by
  by_cases h:a+b=0
  · have hb':b=0:=by linarith
    simp [harm,hb']
  · unfold harm
    apply (le_div_iff₀ (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h))).mpr
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hle)]

lemma major_map_le_harm_fourth {a b:ℝ}(ha:0≤a)(hb:0≤b)(hle:b≤a):
    b≤harm a b+4*fourth a b := by
  by_cases h:a+b=0
  · have hb':b=0:=by linarith
    simp [harm,fourth,hb']
  · have hpos:0<a+b:=lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    have hsq:(a+b)^2≤4*a^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0≤3*a+b by positivity)]
    have hmul:=mul_le_mul_of_nonneg_right hsq (sq_nonneg b)
    have ht:(harm a b+4*fourth a b)*(a+b)^3=
        a*b*(a+b)^2+4*(a*b)^2 := by
      unfold harm fourth
      field_simp <;> ring
    apply (mul_le_mul_iff_of_pos_right (pow_pos hpos 3)).mp
    rw [ht]
    nlinarith only [hmul]

lemma map_le_two_C {p:Prior m}(hp:PositivePrior p):mapError p≤2*C p := by
  have hh:=pairTotal_top_le (fun i j=>harm (p i) (p j)) (winner p)
      (fun i j=>harm_sym _ _) (fun i j=>harm_nonneg (hp i) (hp j))
  have hm:(∑i∈(univ:Finset (Fin m)).erase (winner p),p i/2)≤
      ∑i∈(univ:Finset (Fin m)).erase (winner p),harm (p (winner p)) (p i) :=
    sum_le_sum fun i _=>harm_major_half (hp _) (hp _) (winner_max p i)
  rw [←sum_div,←mapError_sum] at hm
  unfold C
  linarith

lemma map_le_C_fourG {p:Prior m}(hp:PositivePrior p):mapError p≤C p+4*G p := by
  rw [mapError_sum]
  have hh:=pairTotal_top_le (fun i j=>harm (p i) (p j)) (winner p)
      (fun i j=>harm_sym _ _) (fun i j=>harm_nonneg (hp i) (hp j))
  have hg:=pairTotal_top_le (fun i j=>fourth (p i) (p j)) (winner p)
      (fun i j=>fourth_sym _ _) (fun i j=>fourth_nonneg (hp i) (hp j))
  have hm:(∑i∈(univ:Finset (Fin m)).erase (winner p),p i)≤
      ∑i∈(univ:Finset (Fin m)).erase (winner p),
        (harm (p (winner p)) (p i)+4*fourth (p (winner p)) (p i)) :=
    sum_le_sum fun i _=>major_map_le_harm_fourth (hp _) (hp _) (winner_max p i)
  rw [sum_add_distrib,←mul_sum] at hm
  unfold C G
  linarith

/-- A linearized fourth-moment bound, useful for terminal priors.
It avoids fractional powers in the asymptotic aggregate comparison. -/
lemma root_le_delta_fourth {a b δ:ℝ}(ha:0≤a)(hb:0≤b)(hd:0<δ):
    Real.sqrt a*Real.sqrt b≤δ*(a+b)+δ⁻¹^3*fourth a b := by
  rw [sqrt_pair_eq_Au ha hb,fourth_eq_Au4 ha hb]
  let u:=pairU a b
  have hu:0≤u:=u_nonneg ha hb
  have hA:0≤a+b:=add_nonneg ha hb
  by_cases h:u≤δ
  · have hsmall:=mul_le_mul_of_nonneg_left h hA
    have hnon:0≤δ⁻¹^3*((a+b)*u^4):=by positivity
    nlinarith only [hsmall,hnon]
  · have hdu:δ≤u:=le_of_not_ge h
    have hpow:δ^3≤u^3:=pow_le_pow_left₀ hd.le hdu 3
    have hh:=mul_le_mul_of_nonneg_right hpow hu
    have hinv:0<δ⁻¹^3:=by positivity
    have he:δ⁻¹^3*δ^3=1:=by rw [←mul_pow,inv_mul_cancel₀ hd.ne',one_pow]
    have hh2:=mul_le_mul_of_nonneg_left hh hinv.le
    have hh3:u≤δ⁻¹^3*u^4:=by calc
      u=δ⁻¹^3*(δ^3*u):=by rw [←mul_assoc,he,one_mul]
      _≤δ⁻¹^3*(u^3*u):=hh2
      _=δ⁻¹^3*u^4:=by ring
    have h4:=mul_le_mul_of_nonneg_left hh3 hA
    have h5:0≤δ*(a+b):=mul_nonneg hd.le hA
    nlinarith only [h4,h5]

#print axioms R_le_two_roots
#print axioms map_le_C_fourG
#print axioms root_le_delta_fourth
end PurePrefactor
end

