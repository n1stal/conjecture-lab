module
public import EH1962P1DigitCore
public import EH1962P1Margins
public import EH1962P1Geometric

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

/-- Later spikes have at most c0 times the current scale, plus the
entire (bounded) filler budget. -/
theorem digit_tail_mass_le (p : P1Param) {j i : ℕ} (hj:1≤j) (hi:i≤6*j) :
    (∑ n ∈ Finset.Ioc (p.digitCut j i) (p.clusterEnd j),p.seq n) ≤
      p.c0*(p.scale j i:ℝ)+(p.fillerCount j:ℝ) := by
  rw [←p.digitCut_clusterEnd hj,p.digit_unsigned_between hj hi le_rfl]
  exact add_le_add (p.tail_mass_le hi) (p.digit_tail_gap_bound j i)

private theorem digit_cut_abs (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε) {L : ℝ}
    {j i : ℕ} (hj:1≤j) (hi:i≤6*j) :
    |partialSum p.seq ε (p.digitCut j i)-L|≤
      p.c0*(p.scale j i:ℝ)+(p.fillerCount j:ℝ)+
        |partialSum p.seq ε (p.clusterEnd j)-L| := by
  have hle := p.digitCut_mono j hi
  rw [p.digitCut_clusterEnd hj] at hle
  have htail := (p.partial_abs_le_sum hs hle).trans (p.digit_tail_mass_le hj hi)
  calc
    _ ≤ |partialSum p.seq ε (p.digitCut j i)-partialSum p.seq ε (p.clusterEnd j)|+
        |partialSum p.seq ε (p.clusterEnd j)-L| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm (partialSum p.seq ε (p.digitCut j i))]; exact add_le_add htail le_rfl

private theorem startup_opposite (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε) {L : ℝ}
    {j : ℕ} (hj:1≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ))
    (hafter:|partialSum p.seq ε (p.clusterEnd j)-L|<2*(p.pad j:ℝ))
    (hmargin:4*(p.pad j:ℝ)+(p.fillerCount j:ℝ)<(p.lam/4)*(p.scale j 0:ℝ)) :
    ε (p.center j+1)= - ε (p.center j) := by
  by_contra hnot
  have hn := p.center_ge_index j
  have h1 := hs (p.center j) (by omega)
  have h2 := hs (p.center j+1) (by omega)
  have hsame : ε (p.center j+1)=ε (p.center j) := by
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · rw [h1,h2]
    · exfalso
      exact hnot (by norm_num [h1,h2])
    · exfalso
      exact hnot (by norm_num [h1,h2])
    · rw [h1,h2]
  have hstep := p.startup_step (ε:=ε) hj
  have hscale : 0<(p.scale j 0:ℝ) := by exact_mod_cast p.scale_pos j 0
  have hlam := p.lam_pos
  have ha : |ε (p.center j)*(1+p.lam)+ε (p.center j+1)|=2+p.lam := by
    rw [hsame]
    rcases h1 with h|h
    · rw [h]
      rw [show (-1:ℝ)*(1+p.lam)+ -1=-(2+p.lam) by ring,abs_neg,
        abs_of_pos (by linarith)]
    · rw [h]
      rw [show (1:ℝ)*(1+p.lam)+1=2+p.lam by ring,abs_of_pos (by linarith)]
  have hlarge :
      |partialSum p.seq ε (p.digitCut j 0)-partialSum p.seq ε (p.center j-1)| =
        (2+p.lam)*(p.scale j 0:ℝ) := by
    rw [hstep,abs_mul,ha,abs_of_pos hscale]
  have hcut := p.digit_cut_abs hs (L:=L) hj (Nat.zero_le (6*j))
  have htri := abs_sub_le (partialSum p.seq ε (p.digitCut j 0)) L
    (partialSum p.seq ε (p.center j-1))
  rw [hlarge,abs_sub_comm L] at htri
  have hgap : 2+p.lam-p.c0=4*p.lam := by rw [p.c0_eq]; ring
  have hgap' : (2+p.lam)*(p.scale j 0:ℝ)-p.c0*(p.scale j 0:ℝ)=
      4*p.lam*(p.scale j 0:ℝ) := by rw [←hgap]; ring
  nlinarith [mul_pos hlam hscale]

private theorem wrong_digit_ideal (p : P1Param) {σ d : ℝ}
    (hσ : σ=-1 ∨ σ=1) (hd : ∃ z : ℤ, (z:ℝ)=d ∧ z%2=1)
    (hwrong : d≠ -σ) :
    2-p.lam≤|σ*(1+p.lam)+d| := by
  obtain ⟨z,hz,hpar⟩ := hd
  have hl := p.lam_pos
  rcases hσ with hσ|hσ
  · have hn : z≠1 := by
      intro h
      apply hwrong
      rw [hσ,←hz,h]
      norm_num
    have hcases : z≤ -1 ∨ 3≤z := by omega
    rw [hσ,←hz]
    rcases hcases with h|h
    · have hr : (z:ℝ)≤ -1 := by exact_mod_cast h
      have hb := neg_le_abs ((-1:ℝ)*(1+p.lam)+(z:ℝ))
      linarith
    · have hr : (3:ℝ)≤z := by exact_mod_cast h
      have hb := le_abs_self ((-1:ℝ)*(1+p.lam)+(z:ℝ))
      linarith
  · have hn : z≠ -1 := by
      intro h
      apply hwrong
      rw [hσ,←hz,h]
      norm_num
    have hcases : z≤ -3 ∨ 1≤z := by omega
    rw [hσ,←hz]
    rcases hcases with h|h
    · have hr : (z:ℝ)≤ -3 := by exact_mod_cast h
      have hb := neg_le_abs ((1:ℝ)*(1+p.lam)+(z:ℝ))
      linarith
    · have hr : (1:ℝ)≤z := by exact_mod_cast h
      have hb := le_abs_self ((1:ℝ)*(1+p.lam)+(z:ℝ))
      linarith

/-- Parity and the geometric tail capacity force the ideal residual
to retain the same sign at every focused group, uniformly in the
growing number of groups. The only error is the starting deviation
and the number of unit filler steps already traversed. -/
theorem focused_residual (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε) {L : ℝ}
    {j : ℕ} (hj:1≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ))
    (hafter:|partialSum p.seq ε (p.clusterEnd j)-L|<2*(p.pad j:ℝ))
    (hmargin:∀ i≤j,4*(p.pad j:ℝ)+(p.fillerCount j:ℝ) <
      (p.lam/4)*(p.scale j i:ℝ)) :
    ∃ σ : ℝ, (σ=-1 ∨ σ=1) ∧
      (∀ i≤j,
        |partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ)| ≤
          |partialSum p.seq ε (p.center j-1)-L|+p.digitFill j i) := by
  let σ : ℝ := ε (p.center j)
  have hσ : σ=-1 ∨ σ=1 := hs _ (hj.trans (p.center_ge_index j))
  have hop := p.startup_opposite hs hj hbefore hafter (hmargin 0 (Nat.zero_le j))
  have hstart := p.startup_step (ε:=ε) hj
  change ε (p.center j+1)= -σ at hop
  refine ⟨σ,hσ,?_⟩
  intro i
  induction i with
  | zero =>
      intro hi
      rw [p.digitFill_zero,add_zero]
      have heq : partialSum p.seq ε (p.digitCut j 0)-L-σ*p.lam*(p.scale j 0:ℝ)=
          partialSum p.seq ε (p.center j-1)-L := by
        rw [hop] at hstart
        change partialSum p.seq ε (p.digitCut j 0)-partialSum p.seq ε (p.center j-1)=
          (σ*(1+p.lam)+ -σ)*(p.scale j 0:ℝ) at hstart
        nlinarith only [hstart]
      rw [heq]
  | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hnext : i+1≤6*j := by omega
      have hstep := p.digit_group_step (ε:=ε) hj hnext
      have hgap := p.digit_gap_abs hs hj (i:=i)
        (n:=p.digitCut j i+p.gap j i) (Nat.le_add_right _ _) le_rfl
      have hscale : 0<(p.scale j (i+1):ℝ) := by exact_mod_cast p.scale_pos j (i+1)
      have hrel : σ*p.lam*(p.scale j i:ℝ)=
          σ*(1+p.lam)*(p.scale j (i+1):ℝ) := by
        have hh : (p.scale j i:ℝ)=(p.D:ℝ)*(p.scale j (i+1):ℝ) := by
          exact_mod_cast (show p.scale j i=p.D*p.scale j (i+1) from
            by simpa using p.scale_prev (j:=j) (i:=i+1) (by omega) (by omega))
        rw [hh]
        calc
          _ = σ*(p.lam*(p.D:ℝ))*(p.scale j (i+1):ℝ) := by ring
          _ = _ := by rw [p.lam_mul_D]
      let B : ℝ := (p.scale j (i+1):ℝ)
      let q : ℝ := (σ*(1+p.lam)+p.groupDigit ε j (i+1))*B
      have herr :
          |partialSum p.seq ε (p.digitCut j (i+1))-L-q| ≤
            |partialSum p.seq ε (p.center j-1)-L|+p.digitFill j (i+1) := by
        calc
          _ = |(partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ))+
              (partialSum p.seq ε (p.digitCut j i+p.gap j i)-partialSum p.seq ε (p.digitCut j i))| := by
            congr 1
            dsimp [q,B]
            rw [hrel]
            nlinarith only [hstep]
          _ ≤ |partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ)|+
              |partialSum p.seq ε (p.digitCut j i+p.gap j i)-partialSum p.seq ε (p.digitCut j i)| :=
            abs_add_le _ _
          _ ≤ _ := by rw [p.digitFill_succ]; linarith
      have hd : p.groupDigit ε j (i+1)= -σ := by
        by_contra hbad
        have hodd := p.group_digit_odd hs j (i+1)
        have hlarge := p.wrong_digit_ideal hσ hodd hbad
        have hq : (2-p.lam)*B≤|q| := by
          dsimp [q]
          rw [abs_mul,abs_of_pos hscale]
          exact mul_le_mul_of_nonneg_right hlarge hscale.le
        have hcut := p.digit_cut_abs hs (L:=L) hj hnext
        have htri := abs_sub_le q (partialSum p.seq ε (p.digitCut j (i+1))-L) 0
        simp only [sub_zero,abs_sub_comm q] at htri
        have hfill := p.digitFill_le_total j (i+1)
        have hmargin' := hmargin (i+1) hi
        have hlam := p.lam_pos
        have hF : 0≤(p.fillerCount j:ℝ) := by positivity
        have hP : 0≤(p.pad j:ℝ) := by positivity
        dsimp [B] at hq
        have hgap' := p.gap_margin
        have hgapmul : (2-p.lam)*(p.scale j (i+1):ℝ)-p.c0*(p.scale j (i+1):ℝ)=
            2*p.lam*(p.scale j (i+1):ℝ) := by rw [←hgap']; ring
        nlinarith [mul_pos hlam hscale]
      have hq : q = σ*p.lam*B := by
        dsimp [q]
        rw [hd]
        ring
      rw [hq] at herr
      exact herr

end ErdosHanani1962.P1Param
