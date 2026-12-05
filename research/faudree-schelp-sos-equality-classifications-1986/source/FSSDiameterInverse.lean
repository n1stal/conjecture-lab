module
public import FSSDiameterKneser

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped Classical BigOperators
variable {α:Type*} [DecidableEq α]

theorem sdist_xor_center (C R:Finset α):SDist (sxor C R) C=R.card:=by
  calc
    _ = SDist (sxor C R) (sxor C ∅) := by simp
    _ = _ := by rw [sdist_translate,sdist_empty]

theorem sdist_insert_center {z:α} {A C:Finset α} (hA:z∉A)(hC:z∉C):
    SDist (insert z A) C=SDist A C+1 := by
  rw [sdist_split z (insert z A) C,erase_insert hA,erase_eq_of_notMem hC]
  simp [hC]

theorem sdist_insert_both {z:α} {A C:Finset α}(hA:z∉A)(hC:z∉C):
    SDist (insert z A) (insert z C)=SDist A C:=by
  rw [sdist_split z (insert z A) (insert z C),erase_insert hA,erase_insert hC]
  simp

theorem down_ball_center_absent {S C:Finset α}{F:Finset (Finset α)}{r:ℕ}{z:α}
    (hS:2*r+2≤S.card)(hz:z∈S)(hC:C⊆S)
    (hEq:Down.compression z F=Ball S r C) : z∉C := by
  classical
  intro hzC
  have hr:r≤(S.erase z).card:=by rw [card_erase_of_mem hz]; omega
  obtain ⟨R,hR,hcR⟩:=exists_subset_card_eq hr
  let X:=sxor C R
  have hzR:z∉R:=fun h=>(mem_erase.mp (hR h)).1 rfl
  have hzX:z∈X:=mem_sxor.mpr (Or.inl ⟨hzC,hzR⟩)
  have hX: X∈Ball S r C:=mem_ball.mpr
    ⟨sxor_subset hC (hR.trans (erase_subset _ _)),by rw [sdist_xor_center,hcR]⟩
  rw [←hEq] at hX
  have hm:=Down.erase_mem_compression_of_mem_compression hX
  rw [hEq] at hm
  have hD: SDist X C=r:=by rw [sdist_xor_center,hcR]
  have h0:=sdist_split z X C
  have h1:=sdist_split z (X.erase z) C
  rw [ite_eq_left (by simp [hzX,hzC])] at h0
  rw [erase_idem,ite_eq_right (by simp [hzC])] at h1
  have hbad:SDist (X.erase z) C≤r:=(mem_ball.mp hm).2
  omega

theorem inverse_ball_fibre {S C:Finset α}{F:Finset (Finset α)}{z:α}{r:ℕ}
    (hz:z∈S)(hCz:z∉C)(hEq:Down.compression z F=Ball S r C)
    {A:Finset α}(hAS:A⊆S.erase z):
    (A∈F∨insert z A∈F↔SDist A C≤r) ∧
      (A∈F∧insert z A∈F↔SDist A C+1≤r) := by
  have hzA:z∉A:=fun h=>(mem_erase.mp (hAS h)).1 rfl
  have hs:A⊆S:=hAS.trans (erase_subset _ _)
  have hIS:insert z A⊆S:=insert_subset hz hs
  constructor
  · rw [←down_lower_mem hzA,hEq,mem_ball]
    simp [hs]
  · rw [and_comm,←down_upper_mem hzA,hEq,mem_ball,sdist_insert_center hzA hCz]
    simp [hIS]

theorem inverse_ball_boundary {S C:Finset α}{F:Finset (Finset α)}{z:α}{r:ℕ}
    (hz:z∈S)(hCz:z∉C)(hEq:Down.compression z F=Ball S r C)
    {A:Finset α}(hAS:A⊆S.erase z)(hd:SDist A C=r) :
    A∈F↔insert z A∉F := by
  obtain ⟨h1,h2⟩:=inverse_ball_fibre hz hCz hEq hAS
  rw [hd] at h1 h2
  have h1':A∈F∨insert z A∈F:=h1.mpr le_rfl
  have h2':¬(A∈F∧insert z A∈F):=fun h=>by have hbad:=h2.mp h; omega
  tauto

theorem inverse_down_ball {S:Finset α}{F:Finset (Finset α)}{z:α}{r:ℕ}{C:Finset α}
    (hSize:2*r+2≤S.card)(hz:z∈S)(hFS:Supported S F)(hD:SDiameter (2*r) F)
    (hCS:C⊆S)(hEq:Down.compression z F=Ball S r C) :
    ∃ C':Finset α,C'⊆S∧F=Ball S r C' := by
  classical
  have hzC:=down_ball_center_absent hSize hz hCS hEq
  have hCsmall:C⊆S.erase z:=by
    intro x hx
    exact mem_erase.mpr ⟨fun e=>hzC (e ▸ hx),hCS hx⟩
  have hSmall:2*r+1≤(S.erase z).card:=by rw [card_erase_of_mem hz]; omega
  let f:Finset α→Bool:=fun R=>decide (sxor C R∈F)
  have heq:∀A B:Finset α,A⊆S.erase z→B⊆S.erase z→A.card=r→B.card=r→Disjoint A B→f A=f B:=by
    intro A B ha hb hca hcb hd
    let X:=sxor C A
    let Y:=sxor C B
    have hXs:X⊆S.erase z:=sxor_subset hCsmall ha
    have hYs:Y⊆S.erase z:=sxor_subset hCsmall hb
    have hzX:z∉X:=fun h=>(mem_erase.mp (hXs h)).1 rfl
    have hzY:z∉Y:=fun h=>(mem_erase.mp (hYs h)).1 rfl
    have hx:SDist X C=r:=by rw [sdist_xor_center,hca]
    have hy:SDist Y C=r:=by rw [sdist_xor_center,hcb]
    have hxb:=inverse_ball_boundary hz hzC hEq hXs hx
    have hyb:=inverse_ball_boundary hz hzC hEq hYs hy
    have hdist:SDist X Y=2*r:=by
      rw [sdist_translate,sdist_disjoint hd,hca,hcb]
      omega
    have hiff:X∈F↔Y∈F:=by
      constructor
      · intro hX
        by_contra hY
        have hY':insert z Y∈F:=by
          by_contra hn
          exact hY (hyb.mpr hn)
        have hbad:=hD X hX _ hY'
        rw [sdist_comm X (insert z Y),sdist_insert_center hzY hzX,sdist_comm Y X,hdist] at hbad
        omega
      · intro hY
        by_contra hX
        have hX':insert z X∈F:=by
          by_contra hn
          exact hX (hxb.mpr hn)
        have hbad:=hD _ hX' Y hY
        rw [sdist_insert_center hzX hzY,hdist] at hbad
        omega
    simp only [f]
    change decide (X∈F)=decide (Y∈F)
    by_cases hx:X∈F
    · have hy:=hiff.mp hx
      simp [hx,hy]
    · have hy:Y∉F:=fun hy=>hx (hiff.mpr hy)
      simp [hx,hy]
  obtain ⟨R0,hR0,hRc⟩:=exists_subset_card_eq (show r≤(S.erase z).card by omega)
  have hconst:∀R:Finset α,R⊆S.erase z→R.card=r→f R=f R0:=
    fun R hR hRc'=>kneser_constant hSmall f heq hR hR0 hRc' hRc
  let e:Bool:=f R0
  have hbdy:∀ A:Finset α,A⊆S.erase z→SDist A C=r→(A∈F↔e=true):=by
    intro A hA hd
    let R:=sxor C A
    have hRs:R⊆S.erase z:=sxor_subset hCsmall hA
    have hRc':R.card=r:=by
      rw [←sdist_eq_card,sdist_comm]
      exact hd
    have hm:=hconst R hRs hRc'
    simp only [f,R,sxor_cancel] at hm
    change decide (A∈F)=e at hm
    rw [←hm]
    simp
  let C':Finset α:=if e then C else insert z C
  have hC's:C'⊆S:=by
    cases he:e <;> simp [C',he,hCS,insert_subset hz hCS]
  refine ⟨C',hC's,?_⟩
  ext U
  rw [mem_ball]
  by_cases hUS:U⊆S
  · simp only [hUS,true_and]
    let A:=U.erase z
    have hAS:A⊆S.erase z:=by
      intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,hUS (mem_erase.mp hx).2⟩
    have hzA:z∉A:=notMem_erase _ _
    obtain ⟨hl,hu⟩:=inverse_ball_fibre hz hzC hEq hAS
    have hb:SDist A C=r→(A∈F↔e=true):=hbdy A hAS
    have hor:SDist A C=r→(insert z A∈F↔e=false):=by
      intro hd
      have hbb:=inverse_ball_boundary hz hzC hEq hAS hd
      have hhere:=hb hd
      cases he:e <;> simp [he] at hhere ⊢ <;> tauto
    have hc:∀h:SDist A C<r,A∈F∧insert z A∈F:=fun h=>hu.mpr (by omega)
    have hn:∀h:r<SDist A C,A∉F∧insert z A∉F:=by
      intro h
      have hnot:¬(A∈F∨insert z A∈F):=fun hM=>by have hh:=hl.mp hM; omega
      tauto
    by_cases hzU:z∈U
    · have hU:U=insert z A:=(insert_erase hzU).symm
      rw [hU]
      cases he:e
      · rw [show C'=insert z C by simp [C',he],sdist_insert_both hzA hzC]
        rcases lt_trichotomy (SDist A C) r with hh|hh|hh
        · simp [(hc hh).2,hh.le]
        · have hmem:insert z A∈F:=(hor hh).mpr he
          simp [hmem,hh]
        · simp [(hn hh).2,not_le.mpr hh]
      · rw [show C'=C by simp [C',he],sdist_insert_center hzA hzC]
        rcases lt_trichotomy (SDist A C) r with hh|hh|hh
        · simp [(hc hh).2,show SDist A C+1≤r by omega]
        · have hmem:insert z A∉F:=by intro hM; have hx:=(hor hh).mp hM; simp [he] at hx
          simp [hmem,hh]
        · simp [(hn hh).2,show ¬SDist A C+1≤r by omega]
    · have hU:U=A:=(erase_eq_of_notMem hzU).symm
      rw [hU]
      cases he:e
      · have hDS:SDist A (insert z C)=SDist A C+1:=by
          rw [sdist_comm A (insert z C),sdist_insert_center hzC hzA,sdist_comm C A]
        rw [show C'=insert z C by simp [C',he],hDS]
        rcases lt_trichotomy (SDist A C) r with hh|hh|hh
        · simp [(hc hh).1,show SDist A C+1≤r by omega]
        · have hmem:A∉F:=by intro hM; have hx:=(hb hh).mp hM; simp [he] at hx
          simp [hmem,hh]
        · simp [(hn hh).1,show ¬SDist A C+1≤r by omega]
      · rw [show C'=C by simp [C',he]]
        rcases lt_trichotomy (SDist A C) r with hh|hh|hh
        · simp [(hc hh).1,hh.le]
        · have hmem:A∈F:=(hb hh).mpr he
          simp [hmem,hh]
        · simp [(hn hh).1,not_le.mpr hh]
  · exact ⟨fun h=>(hUS (hFS U h)).elim,fun h=>(hUS h.1).elim⟩

end FSS1986.DiameterProof
