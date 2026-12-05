/- Actual family reflection and AP depletion for the licensed mixed branch.
No unlicensed prior dependencies. -/
module
public import LicensedCenteredDepletion

@[expose] public section
namespace Erdos272Licensed
open Finset Filter Szabo272
open Real (log)

structure MixedFamilies (N:ℕ) where
  center : ℕ
  crooked : Finset (Finset ℕ)
  centeredAP : Finset (Finset ℕ)
  awayAP : Finset (Finset ℕ)
  center_mem : center∈Icc 1 N
  admissible : Erdos272.IsArithInterSet N (crooked∪centeredAP∪awayAP)
  disj_c_p : Disjoint crooked centeredAP
  disj_c_n : Disjoint crooked awayAP
  disj_p_n : Disjoint centeredAP awayAP
  crooked_spec : ∀S∈crooked,¬Szabo272.IsAP S ∧ center∈S
  centered_spec : ∀A∈centeredAP,Szabo272.IsAP A ∧ 2≤A.card ∧ center∈A
  away_spec : ∀A∈awayAP,Szabo272.IsAP A ∧ 2≤A.card ∧ center∉A

namespace MixedFamilies
variable {N:ℕ}(D:MixedFamilies N)

lemma subCrooked : ∀S∈D.crooked,S⊆Icc 1 N :=by
  intro S hS
  exact Finset.mem_powerset.mp (D.admissible.1 (Finset.mem_union_left _
    (Finset.mem_union_left _ hS)))

lemma subCentered : ∀S∈D.centeredAP,S⊆Icc 1 N :=by
  intro S hS
  exact Finset.mem_powerset.mp (D.admissible.1 (Finset.mem_union_left _
    (Finset.mem_union_right _ hS)))

lemma subAway : ∀S∈D.awayAP,S⊆Icc 1 N :=by
  intro S hS
  exact Finset.mem_powerset.mp (D.admissible.1 (Finset.mem_union_right _ hS))

noncomputable def unitAway : Finset (Finset ℕ) :=
  D.awayAP.filter (fun A=>apStep A=1)

noncomputable def nonunitAway : Finset (Finset ℕ) :=
  D.awayAP.filter (fun A=>2≤apStep A)

lemma away_partition : D.awayAP.card=D.unitAway.card+D.nonunitAway.card:=by
  have hd:Disjoint D.unitAway D.nonunitAway:=by
    rw [Finset.disjoint_left]
    intro A hA hB
    have h1:apStep A=1:=(Finset.mem_filter.mp hA).2
    have h2:2≤apStep A:=(Finset.mem_filter.mp hB).2
    omega
  have hu:D.awayAP=D.unitAway∪D.nonunitAway:=by
    ext A
    simp only [unitAway,nonunitAway,Finset.mem_union,Finset.mem_filter]
    constructor
    ·intro hA
     have hpos:1≤apStep A:=(Qg (D.subAway A hA) (D.away_spec A hA).1
       (D.away_spec A hA).2.1).1
     by_cases h1:apStep A=1
     ·exact Or.inl ⟨hA,h1⟩
     ·exact Or.inr ⟨hA,by omega⟩
    ·rintro (⟨hA,_⟩|⟨hA,_⟩) <;> exact hA
  rw [hu,Finset.card_union_of_disjoint hd]

lemma unit_mem_away {A:Finset ℕ}(hA:A∈D.unitAway):A∈D.awayAP:=
  (Finset.mem_filter.mp hA).1

lemma unit_step {A:Finset ℕ}(hA:A∈D.unitAway):apStep A=1:=
  (Finset.mem_filter.mp hA).2

lemma unit_nonempty_rows : ∀A∈D.unitAway,A.Nonempty:=by
  intro A hA
  exact Finset.card_pos.mp (by have h:2≤A.card:=(D.away_spec A (D.unit_mem_away hA)).2.1;omega)

lemma unit_orientation :
    (∀A∈D.unitAway,A⊆Icc 1 (D.center-1)) ∨
      (∀A∈D.unitAway,A⊆Icc (D.center+1) N):=by
  have hsub:D.unitAway⊆D.crooked∪D.centeredAP∪D.awayAP:=
    (Finset.filter_subset _ _).trans Finset.subset_union_right
  apply Wu (actual_admissible_subfamily D.admissible hsub) D.unit_nonempty_rows
  intro A hA
  have hA':A∈D.awayAP:=D.unit_mem_away hA
  apply Wj (D.subAway A hA') (D.away_spec A hA').1
    (D.away_spec A hA').2.1 (D.away_spec A hA').2.2
  intro x hx
  rw [D.unit_step hA]
  exact (Nat.mod_one x).trans (Nat.mod_one D.center).symm

lemma unit_is_interval {A:Finset ℕ}(hA:A∈D.unitAway):
    ∃a b:ℕ,a≤b ∧ A=Icc a b:=by
  have hA':A∈D.awayAP:=D.unit_mem_away hA
  obtain ⟨_,_,a,k,hk,hcard,hX⟩:=Qg (D.subAway A hA') (D.away_spec A hA').1
    (D.away_spec A hA').2.1
  rw [D.unit_step hA] at hX
  refine ⟨a,a+k-1,by omega,?_⟩
  ext x
  rw [hX x,Finset.mem_Icc]
  simp only [mul_one]
  constructor
  ·rintro ⟨i,hi,rfl⟩
   omega
  ·rintro ⟨ha,hb⟩
   exact ⟨x-a,by omega,by omega⟩

/-- Exact reflection, retaining all actual membership, step and
admissibility hypotheses. -/
noncomputable def reflect : MixedFamilies N :=by
  let c':=N+1-D.center
  have hc':c'∈Icc 1 N:=by
    have h:=Finset.mem_Icc.mp D.center_mem
    dsimp [c']
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hF':Erdos272.IsArithInterSet N
      (Ql N D.crooked∪Ql N D.centeredAP∪Ql N D.awayAP):=by
    have he:Ql N (D.crooked∪D.centeredAP∪D.awayAP)=
        Ql N D.crooked∪Ql N D.centeredAP∪Ql N D.awayAP:=by simp [Ql,Finset.image_union]
    rw [←he]
    exact W1 D.admissible
  refine ⟨c',Ql N D.crooked,Ql N D.centeredAP,Ql N D.awayAP,hc',hF',
    Q3 D.subCrooked D.subCentered D.disj_c_p,
    Q3 D.subCrooked D.subAway D.disj_c_n,
    Q3 D.subCentered D.subAway D.disj_p_n,?_,?_,?_⟩
  ·intro S hS
   obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hS
   exact ⟨mt (Q8 (D.subCrooked T hT)).mp (D.crooked_spec T hT).1,
     (Q5 (D.subCrooked T hT) D.center_mem).mpr (D.crooked_spec T hT).2⟩
  ·intro A hA
   obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hA
   exact ⟨(Q8 (D.subCentered T hT)).mpr (D.centered_spec T hT).1,
     by rw [Q9 (D.subCentered T hT)];exact (D.centered_spec T hT).2.1,
     (Q5 (D.subCentered T hT) D.center_mem).mpr (D.centered_spec T hT).2.2⟩
  ·intro A hA
   obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hA
   exact ⟨(Q8 (D.subAway T hT)).mpr (D.away_spec T hT).1,
     by rw [Q9 (D.subAway T hT)];exact (D.away_spec T hT).2.1,
     mt (Q5 (D.subAway T hT) D.center_mem).mp (D.away_spec T hT).2.2⟩

lemma reflect_center : D.reflect.center=N+1-D.center:=rfl
lemma reflect_crooked : D.reflect.crooked=Ql N D.crooked:=rfl
lemma reflect_centeredAP : D.reflect.centeredAP=Ql N D.centeredAP:=rfl
lemma reflect_awayAP : D.reflect.awayAP=Ql N D.awayAP:=rfl

lemma reflect_cards :
    D.reflect.crooked.card=D.crooked.card ∧
    D.reflect.centeredAP.card=D.centeredAP.card ∧
    D.reflect.awayAP.card=D.awayAP.card:=
  ⟨Wi D.subCrooked,Wi D.subCentered,Wi D.subAway⟩

lemma reflect_unit_eq : D.reflect.unitAway=Ql N D.unitAway:=by
  ext A
  change A∈(Ql N D.awayAP).filter (fun S=>apStep S=1) ↔
    A∈Ql N (D.awayAP.filter (fun S=>apStep S=1))
  simp only [Finset.mem_filter,Ql,Finset.mem_image]
  constructor
  ·rintro ⟨⟨T,hT,rfl⟩,hst⟩
   have he:=Xe (D.subAway T hT) (D.away_spec T hT).1 (D.away_spec T hT).2.1
   exact ⟨T,⟨hT,he ▸ hst⟩,rfl⟩
  ·rintro ⟨T,⟨hT,hst⟩,rfl⟩
   refine ⟨⟨T,hT,rfl⟩,?_⟩
   rw [Xe (D.subAway T hT) (D.away_spec T hT).1 (D.away_spec T hT).2.1,hst]

lemma reflect_unit_nonempty (h:D.unitAway.Nonempty):D.reflect.unitAway.Nonempty:=by
  rw [D.reflect_unit_eq]
  exact h.image _

lemma reflect_unit_card : D.reflect.unitAway.card=D.unitAway.card:=by
  rw [D.reflect_unit_eq]
  exact Wi (fun A hA=>D.subAway A (D.unit_mem_away hA))

lemma reflect_left_unit (h:∀A∈D.unitAway,A⊆Icc (D.center+1) N):
    ∀A∈D.reflect.unitAway,A⊆Icc 1 (D.reflect.center-1):=by
  intro A hA
  rw [D.reflect_unit_eq] at hA
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hA
  exact Xg D.center_mem (h T hT)

lemma reflect_right_unit (h:∀A∈D.unitAway,A⊆Icc 1 (D.center-1)):
    ∀A∈D.reflect.unitAway,A⊆Icc (D.reflect.center+1) N:=by
  intro A hA x hx
  rw [D.reflect_unit_eq] at hA
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hA
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
  have hyb:=Finset.mem_Icc.mp (h T hT hy)
  have hc:=Finset.mem_Icc.mp D.center_mem
  rw [D.reflect_center]
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

lemma exists_shortest_away (h:D.awayAP.Nonempty):
    ∃A∈D.awayAP,∀B∈D.awayAP,A.card≤B.card:=by
  obtain ⟨A,hA,hmin⟩:=Finset.exists_min_image D.awayAP Finset.card h
  exact ⟨A,hA,hmin⟩

lemma exists_shortest_unit (h:D.unitAway.Nonempty):
    ∃A∈D.unitAway,∀B∈D.unitAway,A.card≤B.card:=by
  obtain ⟨A,hA,hmin⟩:=Finset.exists_min_image D.unitAway Finset.card h
  exact ⟨A,hA,hmin⟩

/-- Count centered AP rows when the unit-step avoiders lie to the left.
This is the actual Xh bound with endpoint c-1. -/
lemma left_centered_AP_upper (hN:1≤N)(hne:D.unitAway.Nonempty)
    (hleft:∀B∈D.unitAway,B⊆Icc 1 (D.center-1)):
    (D.centeredAP.card:ℝ)≤
      2*(N:ℝ)*((N-D.center:ℕ):ℝ)+6*(N:ℝ)*(log (N:ℝ)+2):=by
  classical
  obtain ⟨B,hB⟩:=hne
  have hB':B∈D.awayAP:=D.unit_mem_away hB
  have hhit:∀A∈D.centeredAP,∃z∈A,z≤D.center-1:=by
    intro A hA
    have hneAB:A≠B:=by
      intro he
      exact (D.away_spec B hB').2.2 (he ▸ (D.centered_spec A hA).2.2)
    obtain ⟨z,hz⟩:=Qe D.admissible
      (Finset.mem_union_left _ (Finset.mem_union_right _ hA))
      (Finset.mem_union_right _ hB') hneAB
    exact ⟨z,(Finset.mem_inter.mp hz).1,
      (Finset.mem_Icc.mp (hleft B hB (Finset.mem_inter.mp hz).2)).2⟩
  have hc:=Finset.mem_Icc.mp D.center_mem
  have hbd:=Xh N D.center (D.center-1) hN D.center_mem (by omega)
      D.centeredAP D.subCentered D.centered_spec hhit
  let P1:=D.centeredAP.filter (fun A=>apStep A=1)
  let P2:=D.centeredAP.filter (fun A=>2≤apStep A)
  have hd:Disjoint P1 P2:=by
    rw [Finset.disjoint_left]
    intro A hA hB
    have hs1:apStep A=1:=(Finset.mem_filter.mp hA).2
    have hs2:2≤apStep A:=(Finset.mem_filter.mp hB).2
    omega
  have hu:D.centeredAP=P1∪P2:=by
    ext A
    simp only [P1,P2,Finset.mem_union,Finset.mem_filter]
    constructor
    ·intro hA
     have hp:1≤apStep A:=(Qg (D.subCentered A hA) (D.centered_spec A hA).1
       (D.centered_spec A hA).2.1).1
     by_cases h1:apStep A=1
     ·exact Or.inl ⟨hA,h1⟩
     ·exact Or.inr ⟨hA,by omega⟩
    ·rintro (⟨hA,_⟩|⟨hA,_⟩) <;> exact hA
  have hpart:(D.centeredAP.card:ℝ)=(P1.card:ℝ)+(P2.card:ℝ):=by
    rw [hu,Finset.card_union_of_disjoint hd,Nat.cast_add]
  have h1:(P1.card:ℝ)≤((D.center-1:ℕ):ℝ)*((N-D.center:ℕ):ℝ)+2*(N:ℝ):=hbd.1
  have h2:(P2.card:ℝ)≤(645/1000:ℝ)*((D.center-1:ℕ):ℝ)*((N-D.center:ℕ):ℝ)+
        4*(N:ℝ)*(log (N:ℝ)+2):=hbd.2.1
  have hR:((D.center-1:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast (by omega:D.center-1≤N)
  have hp:=mul_le_mul_of_nonneg_right hR (show 0≤((N-D.center:ℕ):ℝ) by positivity)
  have hlog0:0≤log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  have hprod:0≤(N:ℝ)*((N-D.center:ℕ):ℝ):=by positivity
  nlinarith only [hpart,h1,h2,hp,hprod,mul_nonneg (show 0≤(N:ℝ) by positivity) hlog0]

lemma right_centered_AP_upper (hN:1≤N)(hne:D.unitAway.Nonempty)
    (hright:∀B∈D.unitAway,B⊆Icc (D.center+1) N):
    (D.centeredAP.card:ℝ)≤
       2*(N:ℝ)*(D.center:ℝ)+6*(N:ℝ)*(log (N:ℝ)+2):=by
  have h:=D.reflect.left_centered_AP_upper hN (D.reflect_unit_nonempty hne)
    (D.reflect_left_unit hright)
  rw [D.reflect_cards.2.1,D.reflect_center] at h
  have hc:=Finset.mem_Icc.mp D.center_mem
  have he:N-(N+1-D.center)=D.center-1:=by omega
  rw [he] at h
  have hle:((D.center-1:ℕ):ℝ)≤(D.center:ℝ):=by exact_mod_cast Nat.sub_le D.center 1
  have hp:=mul_le_mul_of_nonneg_left hle (show 0≤2*(N:ℝ) by positivity)
  linarith only [h,hp]

/-- Non-unit AP avoiders are negligible once every avoider has size at
least (1/2−δ)N. The only possible non-unit step is two. -/
lemma nonunit_AP_upper (hN:100≤N)(m:ℕ)(hm:∀A∈D.awayAP,m≤A.card)
    (δ:ℝ)(hδ:0≤δ)(hδ5:δ≤5/100)
    (hmR:(1/2-δ)*(N:ℝ)≤(m:ℝ)):
    (D.nonunitAway.card:ℝ)≤δ^2/2*(N:ℝ)^2+8*(N:ℝ):=by
  classical
  have hN1:1≤N:=by omega
  have hNpos:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have hN100:(100:ℝ)≤(N:ℝ):=by exact_mod_cast hN
  have hm45:(45/100:ℝ)*(N:ℝ)≤(m:ℝ):=by
    have hp:=mul_le_mul_of_nonneg_right (show (45/100:ℝ)≤1/2-δ by linarith only [hδ5]) hNpos.le
    exact hp.trans hmR
  have hn_big:N≤3*(m-1):=by
    have hm1:1≤m:=by
      have h:(1:ℝ)≤(m:ℝ):=by linarith only [hm45,hN100]
      exact_mod_cast h
    have hR:(N:ℝ)≤3*((m-1:ℕ):ℝ):=by rw[Nat.cast_sub hm1,Nat.cast_one];linarith only [hm45,hN100]
    exact_mod_cast hR
  have hsub:D.nonunitAway⊆D.crooked∪D.centeredAP∪D.awayAP:=
    (Finset.filter_subset _ _).trans Finset.subset_union_right
  have hraw:=Wg N 2 2 m hN1 (by omega) D.nonunitAway
    (actual_admissible_subfamily D.admissible hsub)
    (fun A hA=>by
      obtain ⟨hA',hst⟩:=Finset.mem_filter.mp hA
      have hs:=D.away_spec A hA'
      exact ⟨hs.1,hs.2.1,hm A hA',Finset.mem_Icc.mpr
        ⟨hst,Xp (D.subAway A hA') hs.1 hs.2.1 (hm A hA') hn_big⟩⟩)
  have hI:Icc (2:ℕ) 2={2}:=by ext x;simp
  rw[hI,Finset.sum_singleton] at hraw
  norm_num at hraw
  have hmdiv:1/2-δ≤(m:ℝ)/(N:ℝ):=(le_div_iff₀ hNpos).mpr hmR
  have hf:fInt (1/2) ((m:ℝ)/(N:ℝ))≤δ^2/2:=by
    have hm0:0≤1/2-δ:=by linarith only [hδ5]
    have hmono:=Wb hm0 hmdiv (by norm_num:0≤(1/2:ℝ))
    have he:fInt (1/2) (1/2-δ)=δ^2/2:=by
      unfold fInt
      rw [if_neg (by linarith only [hδ]),if_neg (by linarith only [hδ5])]
      ring
    exact hmono.trans_eq he
  have hp:=mul_le_mul_of_nonneg_right hf (sq_nonneg (N:ℝ))
  linarith only [hraw,hp]

end MixedFamilies

/-- Reflection yields the desired right-oriented boundary estimate,
with the one-point endpoint shift paid uniformly. -/
theorem eventually_right_boundary (ε:ℝ)(hε:0<ε):
  ∀ᶠ N:ℕ in Filter.atTop,∀(D:MixedFamilies N)(A_min:Finset ℕ),
    A_min∈D.awayAP→(∀B∈D.awayAP,A_min.card≤B.card)→
    D.unitAway.Nonempty→(∀A∈D.unitAway,A⊆Icc (D.center+1) N)→
    (N:ℝ)^2/2-100*(N:ℝ)^((5:ℝ)/3)≤
       (D.crooked.card:ℝ)+(D.centeredAP.card:ℝ)+(D.awayAP.card:ℝ)→
    (1/2-ε)*(N:ℝ)<(A_min.card:ℝ) ∧ (D.center:ℝ)≤ε*(N:ℝ):=by
  have hevent:=licensed_left_interval_shape (ε/2) (by positivity)
  obtain ⟨K,hK⟩:=exists_nat_ge (2/ε)
  filter_upwards [hevent,Filter.eventually_ge_atTop K,
    Filter.eventually_ge_atTop (1:ℕ)] with N hleft hNK hN
  have hNpos:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  intro D A_min hAmin hmin hne hright hnear
  let R:=D.reflect
  have hA':Qm N A_min∈R.awayAP:=by
    change Qm N A_min∈Ql N D.awayAP
    exact Finset.mem_image_of_mem _ hAmin
  have hcard':(Qm N A_min).card=A_min.card:=Q9 (D.subAway A_min hAmin)
  have hmin':∀B∈R.awayAP,A_min.card≤B.card:=by
    intro B hB
    change B∈Ql N D.awayAP at hB
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hB
    rw [Q9 (D.subAway T hT)]
    exact hmin T hT
  have hnear':(N:ℝ)^2/2-100*(N:ℝ)^((5:ℝ)/3)≤
       (R.crooked.card:ℝ)+(R.centeredAP.card:ℝ)+(R.awayAP.card:ℝ):=by
    change _≤(D.reflect.crooked.card:ℝ)+(D.reflect.centeredAP.card:ℝ)+(D.reflect.awayAP.card:ℝ)
    rw[D.reflect_cards.1,D.reflect_cards.2.1,D.reflect_cards.2.2]
    exact hnear
  have hb:=hleft R.center A_min.card R.crooked R.centeredAP R.awayAP (Qm N A_min)
    R.center_mem R.admissible R.disj_c_p R.disj_c_n R.disj_p_n R.crooked_spec R.centered_spec
    (fun B hB=>⟨(R.away_spec B hB).1,(R.away_spec B hB).2.1,
       (R.away_spec B hB).2.2,hmin' B hB⟩)
    hA' hcard' (D.reflect_unit_nonempty hne) (D.reflect_left_unit hright) hnear'
  have hm:= (lt_div_iff₀ hNpos).mp hb.1
  have hc:=Finset.mem_Icc.mp D.center_mem
  have he:N-R.center=D.center-1:=by change N-(N+1-D.center)=D.center-1;omega
  have hcRatio:= (div_lt_iff₀ hNpos).mp hb.2
  rw [he,Nat.cast_sub hc.1,Nat.cast_one] at hcRatio
  have hNK' :(K:ℝ)≤(N:ℝ):=by exact_mod_cast hNK
  have hbig:2/ε≤(N:ℝ):=hK.trans hNK'
  have hone:1≤(ε/2)*(N:ℝ):=by
    have h:2≤(N:ℝ)*ε:=(div_le_iff₀ hε).mp hbig
    linarith only [h]
  refine ⟨?_,by linarith only [hcRatio,hone]⟩
  have hmul:=mul_nonneg (show 0≤ε/2 by positivity) hNpos.le
  nlinarith only [hm,hmul]

#print axioms MixedFamilies.reflect_cards
#print axioms MixedFamilies.right_centered_AP_upper
#print axioms MixedFamilies.nonunit_AP_upper
#print axioms eventually_right_boundary
end Erdos272Licensed
