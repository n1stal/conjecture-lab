import DenseFCNearArithmetic

/-! Actual bad stable fibre forces a dense codimension-one pure core. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree (weight IsLower rootFamily SimplyRooted)
open EcclesDimensionFree.Elem (W W_pow W_eq_colex)
open scoped BigOperators
noncomputable section
variable {α:Type*}[DecidableEq α][Fintype α]

theorem omit_union_count {C G:Family α}(hc:C⊆G)(y:α) :
    (omitRows G y).card+C.card≤(omitRows C y).card+G.card := by
  let A:=omitRows G y
  have hAC:(A\C)⊆G\C:=fun B hb=>Finset.mem_sdiff.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1,(Finset.mem_sdiff.mp hb).2⟩
  have hI:A∩C⊆omitRows C y:=fun B hb=>Finset.mem_filter.mpr
    ⟨(Finset.mem_inter.mp hb).2,(Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2⟩
  have h1:=card_le_card hAC
  have h2:=card_le_card hI
  have hl:=card_sdiff_add_card_inter A C
  have hr:=card_sdiff_add_card_eq_card hc
  change A.card+C.card≤(omitRows C y).card+G.card
  omega

theorem omit_inter_cube {C:Family α}{J:Finset α}(hC:support C J)(y:α) :
    (J.erase y).powerset∩C=omitRows C y := by
  ext A
  constructor
  · intro hA
    obtain ⟨ha,hc⟩:=mem_inter.mp hA
    exact mem_filter.mpr ⟨hc,fun hh=>(mem_erase.mp ((mem_powerset.mp ha) hh)).1 rfl⟩
  · intro hA
    obtain ⟨hc,hy⟩:=mem_filter.mp hA
    exact mem_inter.mpr ⟨mem_powerset.mpr (fun z hz=>mem_erase.mpr
      ⟨fun he=>hy (he ▸ hz),hC _ hc hz⟩),hc⟩

theorem root_holes {H:Family α}{J:Finset α}(_hH:support H J)
    (huc:UnionClosed H)(hJ:J.Nonempty) :
    ∃x∈J,((J.erase x).powerset\H).card≤rootRate*rootLoss (J.powerset\H) := by
  classical
  let B:=J.powerset\H
  have hroot:SimplyRooted B:=UCSizeStability.complement_simplyRooted J huc
  have hs:support B J:=fun A ha=>Finset.mem_powerset.mp (Finset.mem_sdiff.mp ha).1
  obtain ⟨x,hx,h⟩:=actual_majority_root J hJ B hroot hs
  have hsub:rootFamily B x⊆B:=Finset.filter_subset _ _
  have hh:=Finset.card_sdiff_add_card_eq_card hsub
  have hs':(J.erase x).powerset\H⊆B\rootFamily B x:=by
    intro A ha
    obtain ⟨ha,hNH⟩:=Finset.mem_sdiff.mp ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp ha).trans (Finset.erase_subset _ _)),hNH⟩,?_⟩
    intro hr
    have hX:= (Finset.mem_filter.mp hr).2.1
    exact (Finset.mem_erase.mp ((Finset.mem_powerset.mp ha) hX)).1 rfl
  have hle:=Finset.card_le_card hs'
  refine ⟨x,hx,?_⟩
  change ((J.erase x).powerset\H).card≤rootRate*rootLoss B
  omega

theorem bad_fibre_near_core (J:Finset α)(C H:Family α)
    (hn:2≤J.card)(hC:UnionClosed C)(hCS:support C J)
    (hH:UnionClosed H)(hHS:support H J)(hab:unionsInto H C H)
    (hden:(2/3-fcEps)*((2^J.card:ℕ):ℝ)≤(C.card:ℝ))
    (hbad:2*weight H<J.card*H.card) :
    ∃x∈J,2^J.card≤3*(omitRows C x).card := by
  classical
  let n:=J.card
  let M:=2^n
  let c:=C.card
  let h:=H.card
  let G:=H∪C
  let a:=G.card
  let D:=relLower G H J
  let d:=deficit D
  let gap:=∑A∈H,relativeWidth G J A
  let box:=∑A∈H,2^(relativeWidth G J A)
  let s:=(relShifted G H J).card
  let ε:=fcEps
  have hJ:J.Nonempty:=Finset.card_pos.mp (by omega)
  have hG:UnionClosed G := by
    intro A hA B hB
    rcases Finset.mem_union.mp hA with ha|ha <;> rcases Finset.mem_union.mp hB with hb|hb
    · exact Finset.mem_union_left _ (hH _ ha _ hb)
    · exact Finset.mem_union_left _ (hab _ ha _ hb)
    · exact Finset.mem_union_left _ (by simpa [Finset.union_comm] using hab _ hb _ ha)
    · exact Finset.mem_union_right _ (hC _ ha _ hb)
  have hGS:support G J := by
    intro A hA
    rcases Finset.mem_union.mp hA with hh|hh
    · exact hHS _ hh
    · exact hCS _ hh
  have hUp:upperIn G H := by
    refine ⟨Finset.subset_union_left,?_⟩
    intro A ha B hb hAB
    rcases Finset.mem_union.mp hb with hb|hb
    · exact hb
    · simpa only [Finset.union_eq_right.mpr hAB] using hab A ha B hb
  have hcG:C⊆G:=Finset.subset_union_right
  have hHa:h≤a:=Finset.card_le_card hUp.1
  have hcA:c≤a:=Finset.card_le_card hcG
  change 2*weight H<n*h at hbad
  have hh:0<h:=by
    by_contra! hh0
    have h0:h=0:=by omega
    rw [h0,Nat.mul_zero] at hbad
    omega
  have ha:0<a:=by omega
  obtain ⟨hDL,hDS,hDc,heq⟩:=rel_lower_exact hG hGS hUp
  change D.card=h at hDc
  change weight H+weight D+gap=n*h at heq
  have hdef:=weight_add_deficit hDL
  change weight D+d=W D.card at hdef
  rw [hDc] at hdef
  have hW:2*W h≤(n-1)*h:=by
    have hHlo:3*h<2*M:=by
      by_contra! hhlo
      have h:=bbe_density_weight J H hH hHS hhlo
      exact (Nat.not_lt_of_ge h) hbad
    apply W_third_bound (n-1) h
    have he:n-1+2=n+1:=by dsimp [n];omega
    rw [he,pow_succ]
    change 3*h≤M*2
    omega
  have hprod:(n-1)*h+h=n*h:=by
    calc
      _=(n-1)*h+1*h:=by simp
      _=(n-1+1)*h:=(Nat.add_mul _ _ _).symm
      _=_:=by rw [show n-1+1=n by dsimp [n];omega]
  have hgap:h+2*d<2*gap:=by omega
  have hahi:3*a<2*M:=by
    by_contra! haHi
    have hg:=dense_relative_displacement hG hGS hUp haHi
    change 2*gap≤h at hg
    omega
  have hvol: a*box≤M*h:=(relative_rise_ledger hG hGS hUp).1
  have hwidth:gap+h≤box:=by
    have hh: (∑A∈H,(relativeWidth G J A+1))≤∑A∈H,2^(relativeWidth G J A):=by
      apply Finset.sum_le_sum
      intro A _
      have hh:=width_ge (relativeWidth G J A)
      have hp:=Nat.two_pow_pos (relativeWidth G J A)
      omega
    rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at hh
    exact hh
  have hShift:2*gap+h≤box+s:=rel_shift_sum G H J
  have hdenA:(2/3-ε)*(M:ℝ)≤a:=hden.trans ((Nat.cast_le (α:=ℝ)).mpr hcA)
  have hM0:(0:ℝ)≤M:=Nat.cast_nonneg _
  have haR:(0:ℝ)<a:=Nat.cast_pos.mpr ha
  have hhR:(0:ℝ)≤h:=Nat.cast_nonneg _
  have hε:0<ε:=fc_guard.1
  have hεh:ε≤1/24:=fc_guard.2.1
  have hvolR:(a:ℝ)*box≤(M:ℝ)*h:=by exact_mod_cast hvol
  have hwidthR:(gap:ℝ)+h≤box:=by exact_mod_cast hwidth
  have hshiftR:2*(gap:ℝ)+h≤(box:ℝ)+s:=by exact_mod_cast hShift
  have hgapR:(h:ℝ)+2*d<2*(gap:ℝ):=by exact_mod_cast hgap
  obtain ⟨hgapU,hdU,hsL⟩:=relative_near_numbers hε.le hεh hM0 haR hhR hdenA hvolR hwidthR hshiftR
    (Nat.cast_nonneg d) hgapR
  have hnW:n*h<2*W h+2*gap:=by omega
  have hnWR:(n:ℝ)*h<2*(W h:ℝ)+2*gap:=by exact_mod_cast hnW
  have hprodR:((n-1:ℕ):ℝ)*h+h=(n:ℝ)*h:=by exact_mod_cast hprod
  have hWnear:((n-1:ℕ):ℝ)*h-2*(W h:ℝ)≤6*ε*h:=by
    nlinarith only [hnWR,hprodR,hgapU]
  have hhalf:=near_half_colex n h hn hh hε.le hεh hWnear
  change (((2^(n-1)-h:ℕ):ℝ))≤3*ε*(M:ℝ) at hhalf
  obtain ⟨y,hy,hL⟩:=close_present_cube hG hGS hUp hJ
  let L:=(keepCube J y\relativeImage G H J).card
  change L≤(2^(n-1)-h)+scale*d at hL
  have hLR: (L:ℝ)≤(((2^(n-1)-h:ℕ):ℝ))+(scale:ℝ)*d:=by
    have hh := (Nat.cast_le (α:=ℝ)).mpr hL
    simpa only [Nat.cast_add,Nat.cast_mul] using hh
  have hscale: (0:ℝ)≤scale:=Nat.cast_nonneg _
  have hcastHD := mul_le_mul_of_nonneg_left hdU hscale
  have hhM:(h:ℝ)≤M:=by exact_mod_cast (show h≤M by omega)
  have hcastM := mul_le_mul_of_nonneg_left hhM (mul_nonneg (show (0:ℝ)≤3*scale by positivity) hε.le)
  have hLupper:(L:ℝ)≤3*(1+(scale:ℝ))*ε*(M:ℝ):=by
    nlinarith only [hLR,hhalf,hcastHD,hcastM]
  let c0:=(omitRows C y).card
  by_cases hlarge:M≤3*c0
  · exact ⟨y,hy,hlarge⟩
  have hcount:=relative_omit_count hG hGS hUp.1 y hy
  change a+s≤(omitRows G y).card+h+2*L at hcount
  have hGC:=omit_union_count hcG y
  change (omitRows G y).card+c≤c0+a at hGC
  have hcount2:c+s≤c0+h+2*L:=by omega
  have hcountR:(c:ℝ)+s≤(c0:ℝ)+h+2*L:=by exact_mod_cast hcount2
  have hhRhi:(h:ℝ)≤(2/3)*M:=by
    have hhi:3*h≤2*M:=by omega
    have hh:(3:ℝ)*h≤2*(M:ℝ):=by exact_mod_cast hhi
    linarith only [hh]
  have hc0R:(c0:ℝ)<M/3:=by
    have hh: (3:ℝ)*c0<(M:ℝ):=by exact_mod_cast (show 3*c0<M by omega)
    linarith only [hh]
  have hsurv:(2/3-fcLambda*ε)*(M:ℝ)<h:=surviving_fibre_size hM0 hhRhi hden hc0R hsL hLupper hcountR
  let B:=J.powerset\H
  obtain ⟨hBcard,hBw⟩:=relative_complement_card_weight hHS
  change B.card+h=M at hBcard
  change weight B+weight H=W M at hBw
  have hPow:2*W M=n*M:=W_pow n
  have hwp:n*B.card+n*h=n*M:=by rw [←Nat.mul_add,hBcard]
  have hBbad:n*B.card<2*weight B:=by omega
  have hBroot:SimplyRooted B:=UCSizeStability.complement_simplyRooted J hH
  have hRootLoss:=rootLoss_add hBroot
  rw [←W_eq_colex] at hRootLoss
  have hBupper:2*W B.card+M≤(n+1)*B.card:=W_above_third n B.card (by omega) (by omega)
  have hBprod:(n+1)*B.card=n*B.card+B.card:=by rw [Nat.add_mul,Nat.one_mul]
  have hRoot:2*rootLoss B+3*h≤2*M:=by omega
  have hRootR:(2:ℝ)*(rootLoss B:ℝ)+3*(h:ℝ)≤2*(M:ℝ):=by exact_mod_cast hRoot
  have hRootU:(rootLoss B:ℝ)≤(3/2)*fcLambda*ε*(M:ℝ):=by nlinarith only [hRootR,hsurv]
  obtain ⟨x,hx,hHole⟩:=root_holes hHS hH hJ
  let Q:=(J.erase x).powerset
  let holes:=(Q\C).card
  let missHC:=(H\C).card
  have htri:=missing_triangle Q H C
  have hpd:missHC+c=a:=by
    change (H\C).card+C.card=(H∪C).card
    have he:(H\C)∪C=H∪C:=by ext A;simp
    have hdis:Disjoint (H\C) C:=Finset.disjoint_left.mpr (fun A ha hc =>(Finset.mem_sdiff.mp ha).2 hc)
    rw [←he,Finset.card_union_of_disjoint hdis]
  have hpdR:(missHC:ℝ)+c=a:=by exact_mod_cast hpd
  have hahiR:(3:ℝ)*a≤2*(M:ℝ):=by exact_mod_cast (show 3*a≤2*M by omega)
  have hmiss:(missHC:ℝ)≤ε*(M:ℝ):=by nlinarith only [hpdR,hahiR,hden]
  have hlambda:0≤fcLambda:=by unfold fcLambda;positivity
  have hmissU:(missHC:ℝ)≤(fcLambda+1)*ε*(M:ℝ):=by
    nlinarith only [hmiss,mul_nonneg (mul_nonneg hlambda hε.le) hM0]
  have hHoleN : (Q\H).card≤rootRate*rootLoss B:=hHole
  have hhN:holes≤missHC+rootRate*rootLoss B:=by omega
  have hhC:(holes:ℝ)≤(missHC:ℝ)+(rootRate:ℝ)*(rootLoss B:ℝ):=by
    have hh: ((holes:ℕ):ℝ)≤((missHC+rootRate*rootLoss B:ℕ):ℝ):=(Nat.cast_le (α:=ℝ)).mpr hhN
    simpa only [Nat.cast_add,Nat.cast_mul] using hh
  have hpay:(holes:ℝ)≤(M:ℝ)/6:=density_final_payment hM0 hmissU hRootU hhC
  have hhPay:6*holes≤M:=by
    have hh:(6:ℝ)*holes≤(M:ℝ):=by linarith only [hpay]
    exact_mod_cast hh
  have hQ:(Q\C).card+(Q∩C).card=Q.card:=Finset.card_sdiff_add_card_inter _ _
  have hM2:2*Q.card=M:=by
    change 2*(J.erase x).powerset.card=2^J.card
    calc
      _=2*2^(J.erase x).card:=by rw [Finset.card_powerset]
      _=2^((J.erase x).card+1):=by rw [pow_succ,Nat.mul_comm]
      _=_:=by rw [Finset.card_erase_add_one hx]
  rw [show Q∩C=omitRows C x from omit_inter_cube hCS x] at hQ
  change holes+(omitRows C x).card=Q.card at hQ
  exact ⟨x,hx,by change M≤3*(omitRows C x).card;omega⟩

#print axioms bad_fibre_near_core
end
end UCSizeStability.DenseFC
