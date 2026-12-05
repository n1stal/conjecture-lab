module
public import SSExtStrongGeometry
public import SSExtSaturationDir

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- Any fixed multiple of sqrt(n)+1 is eventually below n. -/
lemma eventually_scale (C : ℕ) :
    ∃ N : ℕ, ∀ n≥N,C*(n.sqrt+1)≤n := by
  refine ⟨(2*C+2)^2,?_⟩
  intro n hn
  have hs : 2*C+2≤n.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hn)
  have hsq := Nat.sqrt_le n
  have hq : n.sqrt+1≤2*n.sqrt := by omega
  calc
    C*(n.sqrt+1) ≤ C*(2*n.sqrt) := Nat.mul_le_mul_left _ hq
    _ = (2*C)*n.sqrt := by ring
    _ ≤ n.sqrt*n.sqrt := Nat.mul_le_mul_right _ (by omega)
    _ ≤ n := hsq

lemma deficit_term {n d : ℕ} {F : Finset (Finset ℕ)} (hd : 1≤d) (hdn : d≤n) :
    upperCell n d-(apDir F d).card≤deficit n F := by
  unfold deficit
  exact Finset.single_le_sum (f:=fun e=>upperCell n e-(apDir F e).card)
    (fun _ _=>Nat.zero_le _) (mem_Icc.mpr ⟨hd,hdn⟩)

lemma upperCell_lower {n d : ℕ} (hd : 0<d) : n*n≤4*d*d*upperCell n d := by
  let q:=n/d
  have hm:=Nat.mod_lt n hd
  have he:=Nat.mod_add_div n d
  have hq : n≤d*(q+1) := by
    rw [Nat.mul_succ]
    change n%d+d*q=n at he
    omega
  have hs := Nat.mul_le_mul hq hq
  have hmod := Nat.mod_lt ((q+3)^2) (by decide : 0<4)
  have hdiv := Nat.mod_add_div ((q+3)^2) 4
  have hU : (q+1)*(q+1)≤4*upperCell n d := by
    unfold upperCell
    change (q+1)*(q+1)≤4*((q+3)^2/4)
    nlinarith only [hmod,hdiv,Nat.zero_le q]
  calc
    n*n ≤ (d*(q+1))*(d*(q+1)) := hs
    _ = (d*d)*((q+1)*(q+1)) := by ring
    _ ≤ (d*d)*(4*upperCell n d) := Nat.mul_le_mul_left _ hU
    _ = _ := by ring

/-- A fixed positive direction must occur entirely in the safe middle once
the AP deficit is O(n sqrt n). Threshold explicit in K. -/
theorem fixed_direction_strong {k n m B L K : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hK : 1≤K) (hm : m≤n)
    (hmL : m≤L*(n.sqrt+1)) (hdef : deficit n F≤B*n*(n.sqrt+1))
    (hn : (4*K*K*(4*(L+2)+B)+K+2)*(n.sqrt+1)≤n) :
    K∈strongSteps n m F := by
  let q:=n.sqrt+1
  let V:=4*K*K*(4*(L+2)+B)
  have hq : 1≤q := by dsimp [q];omega
  change (V+K+2)*q≤n at hn
  have hsum := Nat.le_trans (Nat.le_mul_of_pos_right (V+K+2) (by omega : 0<q)) hn
  have hKn : K≤n := by omega
  have hnpos : 0<n := by omega
  by_contra hno
  have hcard := nonstrong_upper hF hK hKn hm hno
  have hm' : m/K+2≤(L+2)*q := by
    calc
      m/K+2 ≤ m+2 := Nat.add_le_add_right (Nat.div_le_self _ _) _
      _ ≤ L*q+2*q := Nat.add_le_add hmL (Nat.mul_le_mul_left 2 hq)
      _ = _ := by ring
  have hn' : n/K+1≤2*n := by have:=Nat.div_le_self n K;omega
  have ha : (apDir F K).card≤4*(L+2)*n*q := by
    calc
      _ ≤ 2*(m/K+2)*(n/K+1) := hcard
      _ ≤ (2*((L+2)*q))*(2*n) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm') hn'
      _ = _ := by ring
  have hU : upperCell n K≤(4*(L+2)+B)*n*q := by
    have hh:=(deficit_term (F:=F) hK hKn).trans hdef
    change upperCell n K-(apDir F K).card≤B*n*q at hh
    have hU' : upperCell n K≤(apDir F K).card+B*n*q := by omega
    calc
      _ ≤ (apDir F K).card+B*n*q := hU'
      _ ≤ 4*(L+2)*n*q+B*n*q := Nat.add_le_add_right ha _
      _ = _ := by ring
  have hlower := upperCell_lower (n:=n) hK
  have hmul : n*n≤V*n*q := by
    calc
      _ ≤ 4*K*K*upperCell n K := hlower
      _ ≤ (4*K*K)*((4*(L+2)+B)*n*q) := Nat.mul_le_mul_left _ hU
      _ = V*n*q := by dsimp [V];ring
  have hlt : V*q<n := by
    have hh : V*q+q≤(V+K+2)*q := by
      calc
        V*q+q = (V+1)*q := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcontr := Nat.mul_lt_mul_of_pos_right hlt hnpos
  have hb0 : n*n≤(V*q)*n := hmul.trans_eq (by ring)
  omega

def directionM (B : ℕ) : ℕ := 512*(B+1)

def bandConst (M L : ℕ) : ℕ := 2*(4*L*M+2)*(4*M+1)

def bandScale (M L : ℕ) : ℕ := 32*bandConst M L+8*M+16

noncomputable def strongBand (n m M : ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  (Icc (n.sqrt/M) (2*(n.sqrt/M))).filter fun d=>d∈strongSteps n m F

lemma strongBand_sub {n m M : ℕ} {F : Finset (Finset ℕ)} :
    strongBand n m M F⊆Icc (n.sqrt/M) (2*(n.sqrt/M)) := filter_subset _ _

/-- A positive-density band of actual safe AP directions of order sqrt(n).
All integer rounding and finite family deficits are retained. -/
theorem strong_band_dense {k n m B L : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hm : m≤n)
    (hmL : m≤L*(n.sqrt+1)) (hdef : deficit n F≤B*n*(n.sqrt+1))
    (hn : bandScale (directionM B) L*(n.sqrt+1)≤n) :
    0<n.sqrt/directionM B ∧
      n.sqrt/directionM B≤2*(strongBand n m (directionM B) F).card := by
  classical
  let s:=n.sqrt
  let q:=s+1
  let M:=directionM B
  let D:=s/M
  let C:=bandConst M L
  have hM : 1≤M := by change 1≤512*(B+1);omega
  have hMB : 512*B≤M := by change 512*B≤512*(B+1);omega
  have hq : 1≤q := by dsimp [q]; omega
  change (32*C+8*M+16)*q≤n at hn
  have hbase := Nat.le_trans (Nat.le_mul_of_pos_right (32*C+8*M+16) (by omega : 0<q)) hn
  have hs0 : 0<n := by omega
  have hnroot : n<q*q := Nat.lt_succ_sqrt n
  have hroot : s*s≤n := Nat.sqrt_le n
  have hlarge : (32*C+8*M+16)*q≤n := hn
  have hqM : 8*M+16<q := by
    by_contra hnot
    have hh : q≤8*M+16 := by omega
    have hmul:=Nat.mul_le_mul_right q hh
    have hmul' := Nat.mul_le_mul_right q (show 8*M+16≤32*C+8*M+16 by omega)
    omega
  have hsM : 2*M≤s := by dsimp [q] at hqM;omega
  have hD : 0<D := Nat.div_pos (by omega) (by omega)
  have hmod := Nat.mod_lt s (by omega : 0<M)
  have hEq := Nat.mod_add_div s M
  have hMD : M*D≤s := by
    dsimp [D]
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self s M
  have hqD : q≤4*M*D := by
    have hD1 : 1≤D := by omega
    have hh := Nat.mul_le_mul_left M hD1
    change s%M+M*D=s at hEq
    dsimp [q]
    nlinarith only [hmod,hEq,hh]
  have hDn : 2*D≤n := by
    have hDs : D≤s := Nat.div_le_self _ _
    have hss : 2*s≤s*s := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.mul_le_mul_left 2 hDs).trans (hss.trans hroot)
  have hnd : n/D≤4*M*q := by
    apply Nat.div_le_of_le_mul
    calc
      n ≤ q*q := hnroot.le
      _ ≤ (4*M*D)*q := Nat.mul_le_mul_right q hqD
      _ = D*(4*M*q) := by ring
  let I := Icc D (2*D)
  let E := I.filter fun e=>e∈strongSteps n m F
  let Bad := I.filter fun e=>e∉strongSteps n m F
  have hbad : ∀ e∈Bad, M*M*n≤32*(upperCell n e-(apDir F e).card) := by
    intro e he
    have hI := mem_Icc.mp (mem_filter.mp he).1
    have hno := (mem_filter.mp he).2
    have hep : 0<e := hD.trans_le hI.1
    have hen : e≤n := hI.2.trans hDn
    have hcard:=nonstrong_upper hF hep hen hm hno
    have hme : m/e+2≤4*L*M+2 := by
      have hx : m≤(4*L*M)*e := by
        calc
          m ≤ L*q := hmL
          _ ≤ L*(4*M*D) := Nat.mul_le_mul_left L hqD
          _ = (4*L*M)*D := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hI.1
      exact Nat.add_le_add_right (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hx)) _
    have hne : n/e+1≤(4*M+1)*q := by
      have hx : n/e≤n/D := (Nat.le_div_iff_mul_le hD).mpr (by
        exact (Nat.mul_le_mul_left (n/e) hI.1).trans (Nat.div_mul_le_self n e))
      calc
        n/e+1≤4*M*q+q := Nat.add_le_add (hx.trans hnd) hq
        _ = _ := by ring
    have ha : (apDir F e).card≤C*q := by
      calc
        _ ≤ 2*(m/e+2)*(n/e+1) := hcard
        _ ≤ (2*(4*L*M+2))*((4*M+1)*q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hme) hne
        _ = _ := by dsimp [C,bandConst];ring
    have hae : 32*(apDir F e).card≤n := by
      calc
        _ ≤ 32*(C*q) := Nat.mul_le_mul_left 32 ha
        _ = (32*C)*q := by ring
        _ ≤ (32*C+8*M+16)*q := Nat.mul_le_mul_right q (by omega)
        _ ≤ n := hlarge
    have hUlow := upperCell_lower (n:=n) hep
    have hMe : M*e≤2*s := by
      calc
        M*e≤M*(2*D) := Nat.mul_le_mul_left M hI.2
        _ = 2*(M*D) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hMD
    have hMeN : M*M*e*e≤4*n := by
      calc
        M*M*e*e = (M*e)*(M*e) := by ring
        _ ≤ (2*s)*(2*s) := Nat.mul_le_mul hMe hMe
        _ = 4*(s*s) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hroot
    have hU : M*M*n≤16*upperCell n e := by
      have hcancel : (M*M*n)*n≤(16*upperCell n e)*n := by
        calc
          _ = (M*M)*(n*n) := by ring
          _ ≤ (M*M)*(4*e*e*upperCell n e) := Nat.mul_le_mul_left _ hUlow
          _ = (M*M*e*e)*(4*upperCell n e) := by ring
          _ ≤ (4*n)*(4*upperCell n e) := Nat.mul_le_mul_right _ hMeN
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hcancel hs0
    have hMBn : n≤M*M*n := by
      have hh := Nat.mul_le_mul hM hM
      simpa using Nat.mul_le_mul_right n hh
    have hupper := apDir_upper hF hep
    have hsub : upperCell n e=(upperCell n e-(apDir F e).card)+(apDir F e).card := by omega
    omega
  have hBadSub : Bad⊆Icc 1 n := by
    intro e he
    have hI := mem_Icc.mp (mem_filter.mp he).1
    exact mem_Icc.mpr ⟨hD.trans_le hI.1,hI.2.trans hDn⟩
  have hsum : M*M*n*Bad.card≤32*deficit n F := by
    calc
      _ = ∑ e∈Bad,M*M*n := by simp [Nat.mul_comm]
      _ ≤ ∑ e∈Bad,32*(upperCell n e-(apDir F e).card) :=
        Finset.sum_le_sum (fun e he=>hbad e he)
      _ = 32*∑ e∈Bad,(upperCell n e-(apDir F e).card) := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        unfold deficit
        exact Finset.sum_le_sum_of_subset_of_nonneg hBadSub (fun _ _ _=>Nat.zero_le _))
  have hsum' : M*M*Bad.card≤32*B*q := by
    have hnineq : (M*M*Bad.card)*n≤(32*B*q)*n := by
      calc
        _ = M*M*n*Bad.card := by ring
        _ ≤ 32*deficit n F := hsum
        _ ≤ 32*(B*n*q) := Nat.mul_le_mul_left _ hdef
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hnineq hs0
  have hbadsmall : 2*Bad.card≤D := by
    have hm1 := Nat.mul_le_mul_left (32*B) hqD
    have h1 : (M*Bad.card)*M≤(128*B*D)*M := by
      calc
        _ = M*M*Bad.card := by ring
        _ ≤ 32*B*q := hsum'
        _ ≤ (32*B)*(4*M*D) := hm1
        _ = _ := by ring
    have h2 : M*Bad.card≤128*B*D := Nat.le_of_mul_le_mul_right h1 hM
    have h3 := Nat.mul_le_mul_right D hMB
    have h4 : (2*Bad.card)*M≤D*M := by
      calc
        _ = 2*(M*Bad.card) := by ring
        _ ≤ 2*(128*B*D) := Nat.mul_le_mul_left _ h2
        _ ≤ 512*B*D := by nlinarith only [Nat.zero_le (B*D)]
        _ ≤ M*D := h3
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h4 hM
  have heq : E.card+Bad.card=I.card := Finset.card_filter_add_card_filter_not (s:=I) (fun e=>e∈strongSteps n m F)
  have hIc : I.card=D+1 := by simp [I,Nat.card_Icc];omega
  have hE : D≤2*E.card := by omega
  exact ⟨hD,hE⟩

end SimonovitsSos
