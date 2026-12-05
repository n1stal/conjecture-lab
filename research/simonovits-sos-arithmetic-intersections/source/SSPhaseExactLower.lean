module
public import SSPhaseExactLowerGeometry

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

private lemma exactBox_mem {a b:ℕ} {p:ℕ×ℕ} :
    p∈phaseBox a b ↔ p.1≤a ∧ p.2≤b := by
  simp [phaseBox,Nat.lt_succ_iff]

private lemma exactUnitRow_inj {X s lam rho L R:ℕ}
    (hX:s≤X) (hLR:L+R≤X-s) :
    Set.InjOn (exactUnitRow X) (exactRoundClip lam rho L R (phaseExactT X s lam rho)) := by
  intro p hp q hq he
  obtain ⟨hp1,hp2,_⟩:=mem_exactRoundClip.mp hp
  obtain ⟨hq1,hq2,_⟩:=mem_exactRoundClip.mp hq
  have hm (z:ℕ×ℕ) (h1:z.1≤L) (h2:z.2≤R) :
      1+z.1∈exactUnitRow X z ∧ 1+X-z.2∈exactUnitRow X z := by
    exact ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  have h1:=mem_Icc.mp (show 1+p.1∈exactUnitRow X q by rw [←he];exact (hm p hp1 hp2).1)
  have h2:=mem_Icc.mp (show 1+q.1∈exactUnitRow X p by rw [he];exact (hm q hq1 hq2).1)
  have h3:=mem_Icc.mp (show 1+X-p.2∈exactUnitRow X q by rw [←he];exact (hm p hp1 hp2).2)
  have h4:=mem_Icc.mp (show 1+X-q.2∈exactUnitRow X p by rw [he];exact (hm q hq1 hq2).2)
  exact Prod.ext (by omega) (by omega)

private lemma exactTwoRow_inj {X s lam rho a b:ℕ}
    (hM:s≤exactParityLast X lam rho) (hab:a+b≤phaseExactT X s lam rho) :
    Set.InjOn (exactTwoRow X lam rho) (phaseBox a b) := by
  intro p hp q hq he
  obtain ⟨hp1,hp2⟩:=exactBox_mem.mp hp
  obtain ⟨hq1,hq2⟩:=exactBox_mem.mp hq
  have hT:phaseExactT X s lam rho=exactParityLast X lam rho-s:=rfl
  have hP:p.1+p.2≤exactParityLast X lam rho:=by omega
  have hQ:q.1+q.2≤exactParityLast X lam rho:=by omega
  have h1 : 1+lam+2*p.1∈exactTwoRow X lam rho q := by
    rw [←he];exact (exactTwoRow_mem hP _).mpr (by omega)
  have h2 : 1+lam+2*q.1∈exactTwoRow X lam rho p := by
    rw [he];exact (exactTwoRow_mem hQ _).mpr (by omega)
  have hl1:=(exactTwoRow_mem hQ _).mp h1
  have hl2:=(exactTwoRow_mem hP _).mp h2
  have hcard := congrArg Finset.card he
  change (nativeAP 2 _ _ _).card=(nativeAP 2 _ _ _).card at hcard
  rw [native_card (by decide),native_card (by decide)] at hcard
  exact Prod.ext (by omega) (by omega)

/-- Exact cardinality and both native directions of the actual realized
family, with no use of a weighted surrogate for the family itself. -/
theorem exactMixedFamily_card {X s lam rho L R a b:ℕ}
    (hs:0<s) (hX:s≤X) (hM:s≤exactParityLast X lam rho)
    (hLR:L+R≤X-s) (hab:a+b≤phaseExactT X s lam rho) :
    (exactMixedFamily X s lam rho L R a b).card=
      (exactRoundClip lam rho L R (phaseExactT X s lam rho)).card+(a+1)*(b+1) := by
  classical
  unfold exactMixedFamily
  have hd:Disjoint ((exactRoundClip lam rho L R (phaseExactT X s lam rho)).image (exactUnitRow X))
      ((phaseBox a b).image (exactTwoRow X lam rho)) := by
    apply disjoint_left.mpr
    intro S hS hT
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
    obtain ⟨q,hq,he⟩:=mem_image.mp hT
    have hU:=mem_exactRoundClip.mp hp
    have h1:=exactUnitRow_step hs hLR hX ⟨hU.1,hU.2.1⟩
    have h2:=exactTwoRow_step hs hab hM (exactBox_mem.mp hq)
    rw [he] at h2
    have heq:=hasStep_unique h1 h2
    omega
  rw [card_union_of_disjoint hd,card_image_of_injOn (exactUnitRow_inj hX hLR),
    card_image_of_injOn (exactTwoRow_inj hM hab)]
  simp [phaseBox,card_product]

theorem exactMixedFamily_directions {X s lam rho L R a b:ℕ}
    (hs:0<s) (hl:lam≤1) (hr:rho≤1) (hX:s≤X) (hM:s≤exactParityLast X lam rho)
    (hLR:L+R≤X-s) (hab:a+b≤phaseExactT X s lam rho) :
    ((apDir (exactMixedFamily X s lam rho L R a b) 1).Nonempty) ∧
    ((apDir (exactMixedFamily X s lam rho L R a b) 2).Nonempty) ∧
    ∀ S∈exactMixedFamily X s lam rho L R a b,HasStep S 1 ∨ HasStep S 2 := by
  classical
  have hp : (0,0)∈exactRoundClip lam rho L R (phaseExactT X s lam rho) := by
    apply mem_exactRoundClip.mpr
    simp [marginRound_zero lam hl,marginRound_zero rho hr]
  have hq:(0,0)∈phaseBox a b := exactBox_mem.mpr (by simp)
  refine ⟨?_,?_,?_⟩
  · refine ⟨exactUnitRow X (0,0),mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr ⟨(0,0),hp,rfl⟩),?_⟩⟩
    exact exactUnitRow_step hs hLR hX (by simp)
  · refine ⟨exactTwoRow X lam rho (0,0),mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨(0,0),hq,rfl⟩),?_⟩⟩
    exact exactTwoRow_step hs hab hM (by simp)
  · intro S hS
    rcases mem_union.mp hS with hS|hS
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      have h:=mem_exactRoundClip.mp hp
      exact Or.inl (exactUnitRow_step hs hLR hX ⟨h.1,h.2.1⟩)
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      exact Or.inr (exactTwoRow_step hs hab hM (exactBox_mem.mp hp))

/-- The maximizing parity and balanced rounded-arm candidate is realized
as an actual admissible mixed family of sets on the literal ground. -/
theorem phaseExact_mixed_attained {X s:ℕ} (hb:ExactPhaseBand X s) :
    ∃ F:Finset (Finset ℕ),AdmissibleK (s+1) (X+1) F ∧
      (apDir F 1).Nonempty ∧ (apDir F 2).Nonempty ∧
      (∀ S∈F,HasStep S 1 ∨ HasStep S 2) ∧
      16*(F.card:ℤ)=phaseExactInterval16 X s+phaseExactR X s := by
  classical
  obtain ⟨lam,rho,e,h,hl,hr,he,hh,hpar,hgate⟩:=
    phaseExact_parity_attained (exactPhaseBand_room hb)
  let T:=phaseExactT X s lam rho
  let z:=phaseExactZ X s lam rho e h
  let c:=lam+1-e
  let d:=rho+1-h
  let u:=phaseExactBalU z c d
  let v:=phaseExactBalV z c d
  let L:=lam+2*u-e
  let R:=rho+2*v-h
  let a:=T-v
  let b:=T-u
  have hz : u+v=z := phaseExact_balance_sum z c d
  have hbal:=phaseExact_balance_bounds z c d
  have hzT : T<z ∧ z+4≤2*T := exactPhaseBand_params hb hl hr he hh
  obtain ⟨hX,hlo,hhi⟩:=hb
  have hs:0<s := by omega
  have hu:u≤T := by omega
  have hv:v≤T := by omega
  have hup:0<u := by omega
  have hvp:0<v := by omega
  have hL:marginRound lam L=u := marginRound_top hl he (by omega)
  have hR:marginRound rho R=v := marginRound_top hr hh (by omega)
  have hLR:L+R≤X-s := by dsimp [L,R,z,phaseExactZ] at *;omega
  have hM:s≤exactParityLast X lam rho := by unfold exactParityLast;omega
  have hp:lam+rho+2*exactParityLast X lam rho=X := by unfold exactParityLast;omega
  have hab:a+b≤T := by dsimp [a,b];omega
  have hub:marginRound lam L+b≤T := by rw [hL];dsimp [b];omega
  have hva:marginRound rho R+a≤T := by rw [hR];dsimp [a];omega
  let F:=exactMixedFamily X s lam rho L R a b
  have hF:AdmissibleK (s+1) (X+1) F :=
    exactMixedFamily_good hs hl hr hp hM hLR hab hub hva
  have hdir:=exactMixedFamily_directions hs hl hr (by omega:s≤X) hM hLR hab
  refine ⟨F,hF,hdir.1,hdir.2.1,hdir.2.2,?_⟩
  have hcard:=exactMixedFamily_card hs (by omega:s≤X) hM hLR hab
  change F.card=_ at hcard
  rw [hcard]
  have hraw:=phaseExact_raw_card hl hr he hh hu hv (by omega:T<u+v)
  have hEq:phaseExactRaw16 T u v c d e h=phaseExactScore16 T z c d e h :=
    phaseExact_balance_attained T z c d e h
  calc
    _=phaseExactRaw16 T u v c d e h:=hraw
    _=phaseExactScore16 T z c d e h:=hEq
    _=phaseExactInterval16 X s+phaseExactR X s:=hgate

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_mixed_attained
