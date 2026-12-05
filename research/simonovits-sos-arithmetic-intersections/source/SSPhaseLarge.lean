module
public import SSPhaseLargeCount
public import SSUnifMiddleLower

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- If the minimum physical intersection span is strictly above one sixth
the ambient span, the eventual extremizer uses only native steps one and two.
No exceptional sparse large-step row can survive. -/
theorem phase_large_steps_excluded :
    ∃ N : ℕ, ∀ n≥N,∀ k : ℕ,2≤k→k<n→n-1<6*(k-1)→
      ∀ F : Finset (Finset ℕ), IsExtremalK k n F →
      ∀ S∈F,HasStep S 1 ∨ HasStep S 2 := by
  classical
  obtain ⟨N,hN⟩:=uniform_extremizer_purity
  refine ⟨max N 100000,?_⟩
  intro n hn k hk hkn hcut F hF
  have hn0 : 100000≤n := (le_max_right _ _).trans hn
  have hpure := hN n ((le_max_left _ _).trans hn) k hk hkn F hF
  have hbig := extremal_card_two hk hkn hF
  let s:=k-1
  let X:=n-1
  let h:=n-k
  have hs : 0<s := by dsimp [s];omega
  have hX : h+s=X := by dsimp [h,s,X];omega
  let E:=(Icc 1 5).filter fun d=>(apDir F d).Nonempty
  have hrow : ∀ S∈F,∃ d∈E,S∈apDir F d := by
    intro S hS
    obtain ⟨d,hd⟩:=hasStep_of_prog (hpure S hS)
      (hk.trans (ext_row_card hF.1 hbig hS))
    have hdF : S∈apDir F d := mem_filter.mpr ⟨hS,hd⟩
    have hcap:=phase_step_span_cap hk hbig hF.1 ⟨S,hdF⟩
    have hd5 : d≤5 := by
      by_contra hh
      have hmul := Nat.mul_le_mul_left (k-1) (show 6≤d by omega)
      rw [Nat.mul_comm (k-1) 6] at hmul
      omega
    exact ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd.1,hd5⟩,⟨S,hdF⟩⟩,hdF⟩
  have hE : E.Nonempty := by
    obtain ⟨S,hS⟩:=card_pos.mp (show 0<F.card by omega)
    obtain ⟨d,hd,_⟩:=hrow S hS
    exact ⟨d,hd⟩
  obtain ⟨D,hDE,hDmax⟩:=E.exists_max_image id hE
  have hD : (apDir F D).Nonempty := (mem_filter.mp hDE).2
  obtain ⟨hD1,hD5⟩:=mem_Icc.mp (mem_filter.mp hDE).1
  have hAll (d : ℕ) (hd : (apDir F d).Nonempty) : d≤D := by
    obtain ⟨S,hS⟩:=hd
    obtain ⟨e,he,hSe⟩:=hrow S (mem_filter.mp hS).1
    have hde:=hasStep_unique (mem_filter.mp hS).2 (mem_filter.mp hSe).2
    rw [hde]
    exact hDmax e he
  have hzero (d : ℕ) (hd : D<d) : (apDir F d).card=0 := by
    apply card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hp
    exact not_lt_of_ge (hAll d hp) hd
  have hcover : F⊆(Icc 1 5).biUnion (apDir F) := by
    intro S hS
    obtain ⟨d,hd,hSd⟩:=hrow S hS
    exact mem_biUnion.mpr ⟨d,(mem_filter.mp hd).1,hSd⟩
  have hcount : F.card≤(apDir F 1).card+(apDir F 2).card+(apDir F 3).card+
      (apDir F 4).card+(apDir F 5).card := by
    have hh:=(card_le_card hcover).trans Finset.card_biUnion_le
    change F.card≤∑ d∈Icc 1 5,(apDir F d).card at hh
    rw [show (Icc 1 5 : Finset ℕ)={1,2,3,4,5} by decide] at hh
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
  let L:=s*D
  let Y:=X-L
  have hL : L≤X := phase_step_span_cap hk hbig hF.1 hD
  have hY : Y+L=X := by dsimp [Y];omega
  have htri (d : ℕ) (hd : 1≤d) (hd5 : d≤5) :
      2*d*d*(apDir F d).card≤Y^2+512*n := by
    by_cases hh : d≤D
    · exact phase_class_upper hk hbig hF.1 (by omega) (by omega) (by omega) hh hD
    · rw [hzero d (by omega),Nat.mul_zero]
      exact Nat.zero_le _
  have ha1:=htri 1 (by decide) (by decide)
  have ha2:=htri 2 (by decide) (by decide)
  have ha3:=htri 3 (by decide) (by decide)
  have ha4:=htri 4 (by decide) (by decide)
  have ha5:=htri 5 (by decide) (by decide)
  have hlow := balanced_interval_lower hk hkn.le hF
  change ((h+2)/2)*((h+3)/2)≤F.card at hlow
  have hbal : h^2≤4*F.card := by
    have h1 : h≤2*((h+2)/2) := by omega
    have h2 : h≤2*((h+3)/2) := by omega
    have hh:=Nat.mul_le_mul h1 h2
    nlinarith only [hh,hlow]
  have hD2 : D≤2 := by
    by_contra hh
    have hD3 : 3≤D := by omega
    have h3L : 3*s≤L := by
      dsimp [L]
      rw [Nat.mul_comm 3 s]
      exact Nat.mul_le_mul_left s hD3
    have hXcut : X<6*s := hcut
    have hXn : X+1=n := by dsimp [X];omega
    have hnh : n≤2*h := by omega
    have hnSq : n*n≤16*F.card := by
      have hh' := Nat.mul_le_mul hnh hnh
      nlinarith only [hh',hbal]
    have hFsmall : 9*F.card≤12800*n := by
      by_cases hD4 : 4≤D
      · have h4L : 4*s≤L := by
          dsimp [L]
          rw [Nat.mul_comm 4 s]
          exact Nat.mul_le_mul_left s hD4
        have hratio : 5*Y≤2*h := by omega
        have hratioSq : 25*Y^2≤4*h^2 := by
          have hs' := Nat.pow_le_pow_left hratio 2
          nlinarith only [hs']
        have hmass : F.card≤Y^2+512*n := by omega
        omega
      · have hDexact : D=3 := by omega
        have hnone : ¬(apDir F 2).Nonempty := by
          intro he
          have h3D : (apDir F 3).Nonempty := hDexact ▸ hD
          have hLcm := phase_steps_lcm hk hF.1 (by decide : (2:ℕ)≠3) he h3D
          rw [show Nat.lcm 2 3=6 by decide,Nat.mul_comm (k-1) 6] at hLcm
          omega
        have htwo0 : (apDir F 2).card=0 :=
          card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnone)
        have hfour0 := hzero 4 (by omega)
        have hfive0 := hzero 5 (by omega)
        have hratio : 5*Y≤3*h := by
          have hL3 : L=3*s := by change s*D=3*s; rw [hDexact,Nat.mul_comm]
          omega
        have hratioSq : 25*Y^2≤9*h^2 := by
          have hs' := Nat.pow_le_pow_left hratio 2
          nlinarith only [hs']
        have hmass : 18*F.card≤10*(Y^2+512*n) := by omega
        omega
    have hlarge := Nat.mul_le_mul_right n hn0
    nlinarith only [hnSq,hFsmall,hlarge,show 0<n by omega]
  intro S hS
  obtain ⟨d,hdE,hd⟩:=hrow S hS
  obtain ⟨hd1,hd5⟩:=mem_Icc.mp (mem_filter.mp hdE).1
  have hdD : d≤D := hDmax d hdE
  have hh : d=1 ∨ d=2 := by omega
  rcases hh with rfl|rfl
  · exact Or.inl (mem_filter.mp hd).2
  · exact Or.inr (mem_filter.mp hd).2

end SimonovitsSos

#print axioms SimonovitsSos.phase_large_steps_excluded
