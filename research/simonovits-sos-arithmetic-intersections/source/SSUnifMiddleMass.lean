module
public import SSUnifMiddleLower
public import SSUnifMiddleDir
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

lemma middle_square_sum (h g : ℕ) :
    4*(∑ d∈Icc 2 g, (h/d)^2)≤3*h^2 := by
  classical
  by_cases hg : g<2
  · rw [Finset.Icc_eq_empty_of_lt hg,Finset.sum_empty];omega
  have hpart : Icc 2 g = insert 2 (Icc 3 g) := by ext d;simp only [mem_Icc,mem_insert];omega
  have hnot : 2∉Icc 3 g := by simp
  rw [hpart,sum_insert hnot]
  have h2 : 4*(h/2)^2 ≤ h^2 := by
    have hh : (h/2)*2≤h := Nat.div_mul_le_self _ _
    have hp:=Nat.pow_le_pow_left hh 2
    nlinarith only [hp]
  have ht:=sat_tail_squares h 2 (g-2) (by decide)
  rw [show 2+(g-2)=g by omega] at ht
  change (∑ d∈Icc 3 g,(h/d)^2)+h^2/g≤h^2/2 at ht
  have hm:=Nat.div_mul_le_self (h^2) 2
  have ht' : (∑ d∈Icc 3 g,(h/d)^2) ≤ h^2/2 := (Nat.le_add_right _ _).trans ht
  omega

lemma middle_nonunit_mass {k n G : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hkn : k≤n) (hbig : 2≤F.card)
    (hF : AdmissibleK k n F) (hG : n/(k-1)≤G) :
    16*(apPart F).card ≤ 16*(apDir F 1).card+
        3*(n-k)^2 +4*G*(6*n+9) := by
  classical
  let h:=n-k
  have hep : (apPart F).card ≤ (apDir F 1).card + ∑ d∈Icc 2 G,(apDir F d).card := by
    let T:=(Icc 2 G).biUnion (apDir F)
    have hsub : apPart F⊆apDir F 1∪T := by
      intro S hs
      obtain ⟨hin,hp⟩:=mem_filter.mp hs
      obtain ⟨d,hstep⟩:=hasStep_of_prog hp (hk.trans (ext_row_card hF hbig hin))
      by_cases hd:d=1
      · subst d;exact mem_union_left _ (mem_filter.mpr ⟨hin,hstep⟩)
      · have hle:=(middle_step_cap hF hbig hk hin hstep).trans hG
        exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by have:=hstep.1;omega,hle⟩,
          mem_filter.mpr ⟨hin,hstep⟩⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le) _))
  have hup : 4*(∑ d∈Icc 2 G,(apDir F d).card) ≤
      (∑ d∈Icc 2 G,(h/d)^2)+G*(6*n+9) := by
    calc
      _ = ∑ d∈Icc 2 G, 4*(apDir F d).card := Finset.mul_sum ..
      _ ≤ ∑ d∈Icc 2 G, ((h/d)^2+(6*n+9)) := by
        apply sum_le_sum
        intro d hd
        have hq : h/d≤n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
        have ha:=apDir_lowerLength_upper hF hbig hk hkn (by have:= (mem_Icc.mp hd).1;omega : 0<d)
        change 4*(apDir F d).card≤(h/d+3)^2 at ha
        nlinarith only [hq,ha]
      _ ≤ _ := by
        simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
        have hc : (Icc 2 G).card≤G := by rw [Nat.card_Icc];omega
        have hc' := Nat.mul_le_mul_right (6*n+9) hc
        exact Nat.add_le_add_left (by simpa [Nat.mul_add] using hc') _
  have sq:=middle_square_sum h G
  change 16*(apPart F).card ≤ 16*(apDir F 1).card+3*h^2+4*G*(6*n+9)
  nlinarith only [hep,hup,sq]

theorem middle_unit_mass (G : ℕ) : ∃ N : ℕ, ∀ k n F, 2≤k → k<n →
    2*k≤n+1 → N≤n → n/(k-1)≤G → IsExtremalK k n F →
    n*n≤288*(apDir F 1).card := by
  obtain ⟨C,hC⟩:=croat_bound
  obtain ⟨N,hN⟩:=eventually_scale (1024*(C+G+1))
  refine ⟨max N 3,?_⟩
  intro k n F hk hkn hm hn hG hF
  have hn0 : 3≤n := le_trans (le_max_right _ _) hn
  have hnN := hN n ((le_max_left _ _).trans hn)
  have hbig:=extremal_card_two hk hkn hF
  have hcroat:=hC k n F hk hF.1
  have hpart:=apPart_add_croatPart F
  have ha:=middle_nonunit_mass hk hkn.le hbig hF.1 hG
  have hl:=balanced_interval_lower hk hkn.le hF
  let h:=n-k
  have hm1 : n≤3*h := by dsimp [h];omega
  have hprod:=Nat.mul_le_mul hm1 hm1
  have h1 : h≤2*((n-k+2)/2) := by dsimp [h];omega
  have h2 : h≤2*((n-k+3)/2) := by dsimp [h];omega
  have hlower:=Nat.mul_le_mul h1 h2
  have hu : 4*h^2 ≤ 16*F.card := by nlinarith only [hlower,hl]
  have hxy : 6*n+9≤9*n := by omega
  have herr := Nat.mul_le_mul_left G hxy
  have hn' : n+1≤2*n := by omega
  have hc1:=Nat.mul_le_mul_right (n.sqrt+1) (Nat.mul_le_mul_left C hn')
  have hscale:=Nat.mul_le_mul_right n hnN
  have hg1:=Nat.le_mul_of_pos_right (G*n) (Nat.succ_pos n.sqrt)
  have he : 288*(croatPart F).card + 72*G*(6*n+9) ≤ n*n := by
    nlinarith only [hcroat,hc1,herr,hscale,hg1,Nat.zero_le (n*(n.sqrt+1))]
  change 16*(apPart F).card ≤ 16*(apDir F 1).card+3*h^2+4*G*(6*n+9) at ha
  nlinarith only [hu,hpart,ha,hprod,he]

end SimonovitsSos
