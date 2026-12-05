module
public import FSSDiameterOddGeometry

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped Classical BigOperators
variable {α:Type*} [DecidableEq α]

theorem odd_diameter_finsets {S:Finset α}{r:ℕ}
    (hr:2*r+3≤S.card)(F:Finset (Finset α))(hS:Supported S F)(hD:SDiameter (2*r+1) F)
    {z:α}(hz:z∈S):
    F.card≤2*(LowBall (S.erase z) r).card ∧
      (F.card=2*(LowBall (S.erase z) r).card→
        ∃j∈S,∃C:Finset α,C⊆S∧F=EdgeBall S r j C) :=by
  classical
  let G0:=paritySlice F z 0
  let G1:=paritySlice F z 1
  have hSmall:2*r+2≤(S.erase z).card:=by rw [card_erase_of_mem hz]; omega
  obtain ⟨hB0,hE0⟩:=even_diameter_finsets hSmall G0
    (parity_slice_supported hS z 0) (parity_slice_diam hD z 0)
  obtain ⟨hB1,hE1⟩:=even_diameter_finsets hSmall G1
    (parity_slice_supported hS z 1) (parity_slice_diam hD z 1)
  have hPart:G0.card+G1.card=F.card:=parity_card F z
  refine ⟨by omega,?_⟩
  intro hEq
  obtain ⟨C0,hC0,hG0⟩:=hE0 (by omega)
  obtain ⟨C1,hC1,hG1⟩:=hE1 (by omega)
  have hclose:SDist C0 C1≤1:=by
    by_contra! hd
    obtain ⟨A,hA,B,hB,hFar⟩:=far_ball_pair hSmall hC0 hC1 (by omega)
    rw [←hG0] at hA
    rw [←hG1] at hB
    obtain ⟨U,hU,hUA⟩:=mem_image.mp hA
    obtain ⟨V,hV,hVB⟩:=mem_image.mp hB
    have hbad:=hD U (mem_filter.mp hU).1 V (mem_filter.mp hV).1
    rw [sdist_split z U V,hUA,hVB] at hbad
    omega
  have hMem:∀U:Finset α,U⊆S→
      (U∈F↔SDist (U.erase z) (if U.card%2=0 then C0 else C1)≤r):=by
    intro U hUS
    have hUsub:U.erase z⊆S.erase z:=by
      intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,hUS (mem_erase.mp hx).2⟩
    by_cases hp:U.card%2=0
    · rw [ite_eq_left hp]
      constructor
      · intro hU
        have he:U.erase z∈G0:=mem_parity_slice_iff z U 0 hU hp
        rw [hG0] at he
        exact (mem_ball.mp he).2
      · intro hD'
        have he:U.erase z∈G0:=by rw [hG0]; exact mem_ball.mpr ⟨hUsub,hD'⟩
        exact mem_of_parity_slice z U (by simpa [hp] using he)
    · rw [ite_eq_right hp]
      have h1:U.card%2=1:=by omega
      constructor
      · intro hU
        have he:U.erase z∈G1:=mem_parity_slice_iff z U 1 hU h1
        rw [hG1] at he
        exact (mem_ball.mp he).2
      · intro hD'
        have he:U.erase z∈G1:=by rw [hG1]; exact mem_ball.mpr ⟨hUsub,hD'⟩
        exact mem_of_parity_slice z U (by simpa [h1] using he)
  by_cases hC:C0=C1
  · have hzC0:z∉C0:=fun hh=>(mem_erase.mp (hC0 hh)).1 rfl
    refine ⟨z,hz,C0,hC0.trans (erase_subset _ _),?_⟩
    ext U
    rw [mem_edgeBall,erase_eq_of_notMem hzC0]
    by_cases hUS:U⊆S
    · simp only [hUS,true_and]
      simpa [←hC] using hMem U hUS
    · exact ⟨fun h=>(hUS (hS U h)).elim,fun h=>(hUS h.1).elim⟩
  · have hneq:sxor C0 C1≠∅:=by
      intro he
      have h:=congrArg (sxor C0) he
      simp only [sxor_cancel,sxor_empty] at h
      exact hC h.symm
    have hpos:0<(sxor C0 C1).card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hneq)
    have hclose' : (sxor C0 C1).card≤1:=hclose
    have he : (sxor C0 C1).card=1:=by omega
    obtain ⟨j,hj⟩:=card_eq_one.mp he
    have hjS':j∈S.erase z:=sxor_subset hC0 hC1 (by rw [hj]; simp)
    have hjS:j∈S:=(mem_erase.mp hjS').2
    have hjz:j≠z:=(mem_erase.mp hjS').1
    have hC1eq:C1=sxor C0 {j}:=by
      calc
        _ = sxor C0 (sxor C0 C1):=(sxor_cancel _ _).symm
        _ = _ := by rw [hj]
    have hzC0:z∉C0:=fun hh=>(mem_erase.mp (hC0 hh)).1 rfl
    let C':Finset α:=if (C0.card+r)%2=1 then insert z (C0.erase j) else C0.erase j
    have hC's:C'⊆S:=by
      have hh:(C0.erase j)⊆S:=(erase_subset _ _).trans (hC0.trans (erase_subset _ _))
      by_cases h:(C0.card+r)%2=1
      · simpa only [C',ite_eq_left h] using insert_subset hz hh
      · simpa only [C',ite_eq_right h] using hh
    have hjC':j∉C':=by
      by_cases h:(C0.card+r)%2=1 <;> simp [C',h,hjz]
    refine ⟨j,hjS,C',hC's,?_⟩
    ext U
    rw [mem_edgeBall,erase_eq_of_notMem hjC']
    by_cases hUS:U⊆S
    · simp only [hUS,true_and]
      rw [hMem U hUS,hC1eq]
      exact parity_center_geometry hjz hzC0 r
    · exact ⟨fun h=>(hUS (hS U h)).elim,fun h=>(hUS h.1).elim⟩

end FSS1986.DiameterProof

namespace FSS1986
open Finset
open scoped Classical BigOperators

theorem cubeDist_erase_ones {l:ℕ}(j:Fin l)(a b:Fin l→Bool):
    ((univ.erase j).filter (fun i=>a i≠b i)).card=
      DiameterProof.SDist ((DiameterProof.ones a).erase j) ((DiameterProof.ones b).erase j):=by
  rw [DiameterProof.sdist_eq_card]
  congr 1
  ext i
  simp only [mem_filter,mem_erase,mem_univ,and_true,DiameterProof.mem_sxor,DiameterProof.mem_ones]
  cases a i <;> cases b i <;> simp

theorem cube_edge_ball_card {l:ℕ}(r:ℕ)(j:Fin l)(c:Fin l→Bool):
    (univ.filter (fun a:Fin l→Bool=>((univ.erase j).filter (fun i=>a i≠c i)).card≤r)).card
      =2*diamBallCard (l-1) r:=by
  classical
  let A:=univ.filter (fun a:Fin l→Bool=>((univ.erase j).filter (fun i=>a i≠c i)).card≤r)
  let F:=A.image DiameterProof.ones
  have hFCard:F.card=A.card:=card_image_of_injective _ DiameterProof.ones_injective
  have hF: F=DiameterProof.EdgeBall univ r j (DiameterProof.ones c):=by
    ext B
    constructor
    · intro hB
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hB
      exact DiameterProof.mem_edgeBall.mpr ⟨subset_univ _,by
        rw [←cubeDist_erase_ones]; exact (mem_filter.mp ha).2⟩
    · intro hB
      refine mem_image.mpr ⟨DiameterProof.indicator B,mem_filter.mpr ⟨mem_univ _,?_⟩,
        DiameterProof.ones_indicator _⟩
      rw [cubeDist_erase_ones,DiameterProof.ones_indicator]
      exact (DiameterProof.mem_edgeBall.mp hB).2
  change A.card=_
  rw [←hFCard,hF,DiameterProof.edgeBall_card (mem_univ _) (subset_univ _),
    DiameterProof.lowBall_card,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,diamBallCard]

/-- Frankl's parity reduction, fully literal finite Boolean words,
with the prior even equality theorem checked by local proof.
Credit Frankl (2017), Theorem 1 and Section 4. -/
theorem odd_cube_diameter {l r:ℕ}(h:2*r+3≤l)
    (A:Finset (Fin l→Bool))(hA:CubeDiam (2*r+1) A) :
    A.card≤2*diamBallCard (l-1) r ∧
      (A.card=2*diamBallCard (l-1) r→∃j:Fin l,∃c:Fin l→Bool,∀a,
        a∈A↔((univ.erase j).filter (fun i=>a i≠c i)).card≤r) :=by
  classical
  let F:=A.image DiameterProof.ones
  have hFCard:F.card=A.card:=card_image_of_injective _ DiameterProof.ones_injective
  have hFS:DiameterProof.Supported (univ:Finset (Fin l)) F:=fun _ _=>subset_univ _
  have hFD:DiameterProof.SDiameter (2*r+1) F:=by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
    rw [←cubeDist_ones]
    exact hA x hx y hy
  let z:Fin l:=⟨0,by omega⟩
  have hN:2*r+3≤(univ:Finset (Fin l)).card:=by simpa using h
  obtain ⟨hB,hE⟩:=DiameterProof.odd_diameter_finsets hN F hFS hFD (mem_univ z)
  have hCard:(DiameterProof.LowBall ((univ:Finset (Fin l)).erase z) r).card=
      diamBallCard (l-1) r:=by
    rw [DiameterProof.lowBall_card,card_erase_of_mem (mem_univ z),card_univ,Fintype.card_fin,diamBallCard]
  refine ⟨by omega,?_⟩
  intro hEq
  obtain ⟨j,hj,C,hCS,hFC⟩:=hE (by omega)
  refine ⟨j,DiameterProof.indicator C,?_⟩
  intro a
  have hm:a∈A↔DiameterProof.ones a∈F:=by
    constructor
    · exact fun ha=>mem_image.mpr ⟨a,ha,rfl⟩
    · intro ha
      obtain ⟨b,hb,he⟩:=mem_image.mp ha
      exact (DiameterProof.ones_injective he) ▸ hb
  rw [hm,hFC,DiameterProof.mem_edgeBall,cubeDist_erase_ones,DiameterProof.ones_indicator]
  simp

#print axioms odd_cube_diameter
#print axioms cube_edge_ball_card

end FSS1986
