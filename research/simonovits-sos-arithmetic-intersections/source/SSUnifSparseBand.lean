module
public import SSUnifSparseFixed

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

noncomputable def scaledStrongBand (g n m M : ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  (Icc (g.sqrt/M) (2*(g.sqrt/M))).filter fun d=>d∈strongSteps n m F

lemma scaledStrongBand_sub {g n m M : ℕ} {F : Finset (Finset ℕ)} :
    scaledStrongBand g n m M F⊆Icc (g.sqrt/M) (2*(g.sqrt/M)) := filter_subset _ _

/-- The effective ground g=floor(n/(k-1)) controls directions. All actual
rows and their cardinality deficit still live in the original ground n. -/
theorem strong_band_dense_scaled {k n m B L s g : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hs : 1≤s) (hsg : s*g≤n)
    (hns : n<s*(g+1)) (hm : m≤n)
    (hmL : m≤L*(s*(g.sqrt+1))) (hdef : deficit n F≤B*n*(s*(g.sqrt+1)))
    (hn : bandScale (directionM B) L*(g.sqrt+1)≤g) :
    0<g.sqrt/directionM B ∧
      g.sqrt/directionM B≤2*(scaledStrongBand g n m (directionM B) F).card := by
  classical
  let r:=g.sqrt
  let q:=r+1
  let M:=directionM B
  let D:=r/M
  let C:=bandConst M L
  have hM : 1≤M := by change 1≤512*(B+1);omega
  have hMB : 512*B≤M := by change 512*B≤512*(B+1);omega
  have hq : 1≤q := by dsimp [q]; omega
  change (32*C+8*M+16)*q≤g at hn
  have hbase := Nat.le_trans (Nat.le_mul_of_pos_right (32*C+8*M+16) (by omega : 0<q)) hn
  have hg0 : 0<g := by omega
  have hgn : g≤n := (Nat.le_mul_of_pos_left _ hs).trans hsg
  have hn0 : 0<n := hg0.trans_le hgn
  have hgsq : g<q*q := Nat.lt_succ_sqrt g
  have hnroot : n<s*(q*q) := by
    exact hns.trans_le (Nat.mul_le_mul_left s (by omega))
  have hroot : r*r≤g := Nat.sqrt_le g
  have hqM : 8*M+16<q := by
    by_contra hnot
    have hh : q≤8*M+16 := by omega
    have hmul:=Nat.mul_le_mul_right q hh
    have hmul' := Nat.mul_le_mul_right q (show 8*M+16≤32*C+8*M+16 by omega)
    omega
  have hrM : 2*M≤r := by dsimp [q] at hqM;omega
  have hD : 0<D := Nat.div_pos (by omega) (by omega)
  have hmod := Nat.mod_lt r (by omega : 0<M)
  have hEq := Nat.mod_add_div r M
  have hMD : M*D≤r := by
    dsimp [D]
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self r M
  have hqD : q≤4*M*D := by
    have hD1 : 1≤D := by omega
    have hh := Nat.mul_le_mul_left M hD1
    change r%M+M*D=r at hEq
    dsimp [q]
    nlinarith only [hmod,hEq,hh]
  have hDn : 2*D≤n := by
    have hDs : D≤r := Nat.div_le_self _ _
    have hss : 2*r≤r*r := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.mul_le_mul_left 2 hDs).trans (hss.trans (hroot.trans hgn))
  have hnd : n/D≤(4*M)*(s*q) := by
    apply Nat.div_le_of_le_mul
    calc
      n ≤ s*(q*q) := hnroot.le
      _ ≤ s*((4*M*D)*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q hqD)
      _ = D*((4*M)*(s*q)) := by ring
  let I := Icc D (2*D)
  let E := I.filter fun e=>e∈strongSteps n m F
  let Bad := I.filter fun e=>e∉strongSteps n m F
  have hbad : ∀ e∈Bad, M*M*s*n≤32*(upperCell n e-(apDir F e).card) := by
    intro e he
    have hI := mem_Icc.mp (mem_filter.mp he).1
    have hno := (mem_filter.mp he).2
    have hep : 0<e := hD.trans_le hI.1
    have hen : e≤n := hI.2.trans hDn
    have hcard:=nonstrong_upper hF hep hen hm hno
    have hme : m/e+2≤(4*L*M+2)*s := by
      have hx : m≤((4*L*M)*s)*e := by
        calc
          m ≤ L*(s*q) := hmL
          _ ≤ L*(s*(4*M*D)) := Nat.mul_le_mul_left L (Nat.mul_le_mul_left s hqD)
          _ = ((4*L*M)*s)*D := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hI.1
      have hmx : m/e≤(4*L*M)*s := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hx)
      calc
        m/e+2≤(4*L*M)*s+2*s := Nat.add_le_add hmx (by omega)
        _ = _ := by ring
    have hne : n/e+1≤(4*M+1)*(s*q) := by
      have hx : n/e≤n/D := (Nat.le_div_iff_mul_le hD).mpr (by
        exact (Nat.mul_le_mul_left (n/e) hI.1).trans (Nat.div_mul_le_self n e))
      have hsq : 1≤s*q := Nat.mul_pos hs hq
      calc
        n/e+1≤4*M*(s*q)+s*q := Nat.add_le_add (hx.trans hnd) hsq
        _ = _ := by ring
    have ha : (apDir F e).card≤C*(s*s*q) := by
      calc
        _ ≤ 2*(m/e+2)*(n/e+1) := hcard
        _ ≤ (2*((4*L*M+2)*s))*((4*M+1)*(s*q)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hme) hne
        _ = _ := by dsimp [C,bandConst];ring
    have hae : 32*(apDir F e).card≤s*n := by
      have hCq : 32*C*q≤g := (Nat.mul_le_mul_right q (by omega)).trans hn
      calc
        _ ≤ 32*(C*(s*s*q)) := Nat.mul_le_mul_left 32 ha
        _ = s*(s*(32*C*q)) := by ring
        _ ≤ s*(s*g) := Nat.mul_le_mul_left s (Nat.mul_le_mul_left s hCq)
        _ ≤ s*n := Nat.mul_le_mul_left s hsg
    have hUlow := upperCell_lower (n:=n) hep
    have hMe : M*e≤2*r := by
      calc
        M*e≤M*(2*D) := Nat.mul_le_mul_left M hI.2
        _ = 2*(M*D) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hMD
    have hMeN : M*M*s*e*e≤4*n := by
      calc
        M*M*s*e*e = s*((M*e)*(M*e)) := by ring
        _ ≤ s*((2*r)*(2*r)) := Nat.mul_le_mul_left s (Nat.mul_le_mul hMe hMe)
        _ = 4*(s*(r*r)) := by ring
        _ ≤ 4*(s*g) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s hroot)
        _ ≤ 4*n := Nat.mul_le_mul_left 4 hsg
    have hU : M*M*s*n≤16*upperCell n e := by
      have hcancel : (M*M*s*n)*n≤(16*upperCell n e)*n := by
        calc
          _ = (M*M*s)*(n*n) := by ring
          _ ≤ (M*M*s)*(4*e*e*upperCell n e) := Nat.mul_le_mul_left _ hUlow
          _ = (M*M*s*e*e)*(4*upperCell n e) := by ring
          _ ≤ (4*n)*(4*upperCell n e) := Nat.mul_le_mul_right _ hMeN
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hcancel hn0
    have hMBn : s*n≤M*M*s*n := by
      have hh := Nat.mul_le_mul hM hM
      calc
        s*n≤(M*M)*(s*n) := by simpa using Nat.mul_le_mul_right (s*n) hh
        _ = _ := by ring
    have hupper := apDir_upper hF hep
    have hsub : upperCell n e=(upperCell n e-(apDir F e).card)+(apDir F e).card := by omega
    omega
  have hBadSub : Bad⊆Icc 1 n := by
    intro e he
    have hI := mem_Icc.mp (mem_filter.mp he).1
    exact mem_Icc.mpr ⟨hD.trans_le hI.1,hI.2.trans hDn⟩
  have hsum : M*M*s*n*Bad.card≤32*deficit n F := by
    calc
      _ = ∑ e∈Bad,M*M*s*n := by simp [Nat.mul_comm]
      _ ≤ ∑ e∈Bad,32*(upperCell n e-(apDir F e).card) :=
        Finset.sum_le_sum (fun e he=>hbad e he)
      _ = 32*∑ e∈Bad,(upperCell n e-(apDir F e).card) := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        unfold deficit
        exact Finset.sum_le_sum_of_subset_of_nonneg hBadSub (fun _ _ _=>Nat.zero_le _))
  have hsum' : M*M*Bad.card≤32*B*q := by
    have hnineq : (M*M*Bad.card)*(s*n)≤(32*B*q)*(s*n) := by
      calc
        _ = M*M*s*n*Bad.card := by ring
        _ ≤ 32*deficit n F := hsum
        _ ≤ 32*(B*n*(s*q)) := Nat.mul_le_mul_left _ hdef
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hnineq (Nat.mul_pos hs hn0)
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
