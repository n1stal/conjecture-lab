module
public import SSPhaseExactGeometry

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def exactParityLast (X lam rho:ℕ) : ℕ := (X-lam-rho)/2

def exactUnitRow (X:ℕ) (p:ℕ×ℕ) : Finset ℕ := Icc (1+p.1) (1+X-p.2)

/-- Native step-two progression on the specified actual parity lattice. -/
def exactTwoRow (X lam rho:ℕ) (p:ℕ×ℕ) : Finset ℕ :=
  nativeAP 2 ((1+lam)%2) ((1+lam)/2+p.1) (exactParityLast X lam rho-p.2-p.1+1)

def exactMixedFamily (X s lam rho L R a b:ℕ) : Finset (Finset ℕ) :=
  ((exactRoundClip lam rho L R (phaseExactT X s lam rho)).image (exactUnitRow X))∪
    ((phaseBox a b).image (exactTwoRow X lam rho))

lemma exactTwoRow_mem {X lam rho:ℕ} {p:ℕ×ℕ}
    (hp : p.1 + p.2 ≤ exactParityLast X lam rho) (idx : ℕ) :
    1 + lam + 2 * idx ∈ exactTwoRow X lam rho p ↔
      p.1 ≤ idx ∧ idx + p.2 ≤ exactParityLast X lam rho := by
  unfold exactTwoRow
  rw [mem_nativeAP]
  constructor
  · rintro ⟨j,hj1,hj2,he⟩
    omega
  · rintro ⟨h1,h2⟩
    refine ⟨(1+lam)/2+idx,by omega,by omega,by omega⟩

lemma exactUnitRow_step {X s L R:ℕ} (hs:0<s) (hLR:L+R≤X-s)
    (hX:s≤X) {p:ℕ×ℕ} (hp:p.1≤L ∧ p.2≤R) :
    HasStep (exactUnitRow X p) 1 := by
  apply interval_hasStep
  omega

lemma exactTwoRow_step {X lam rho s a b:ℕ} (hs:0<s)
    (hab:a+b≤phaseExactT X s lam rho)
    (hM:s≤exactParityLast X lam rho) {p:ℕ×ℕ} (hp:p.1≤a ∧ p.2≤b) :
    HasStep (exactTwoRow X lam rho p) 2 := by
  have hcard:(exactTwoRow X lam rho p).card=exactParityLast X lam rho-p.2-p.1+1 :=
    native_card (by decide)
  have ht : phaseExactT X s lam rho=exactParityLast X lam rho-s := rfl
  refine ⟨by decide,by omega,(1+lam)%2,(1+lam)/2+p.1,by omega,?_⟩
  rw [hcard]
  rfl

private lemma exact_common_embed {s:ℕ} {A B:Finset ℕ} (f:ℕ→ℕ)
    (hinj:Function.Injective f) (h:∀i,i≤s→f i∈A∩B) :
    s+1≤(A∩B).card := by
  have hs:(range (s+1)).image f⊆A∩B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact h i (by have hh:=mem_range.mp hi;omega)
  simpa only [card_image_of_injective _ hinj,card_range] using card_le_card hs

private lemma exactUnit_unit_card {X s L R:ℕ} (hX:s≤X) (hLR:L+R≤X-s)
    {p q:ℕ×ℕ} (hp:p.1≤L∧p.2≤R) (hq:q.1≤L∧q.2≤R) :
    s+1≤(exactUnitRow X p∩exactUnitRow X q).card := by
  let z:=max p.1 q.1
  apply exact_common_embed (fun i=>1+z+i) (by intro a b he; change 1+z+a=1+z+b at he; omega)
  intro i hi
  have hz1:p.1≤z:=le_max_left _ _
  have hz2:q.1≤z:=le_max_right _ _
  have hz3:z≤L:=max_le hp.1 hq.1
  apply mem_inter.mpr
  constructor <;> apply mem_Icc.mpr <;> omega

private lemma exactTwo_two_card {X s lam rho a b:ℕ}
    (hab:a+b≤phaseExactT X s lam rho) (hM:s≤exactParityLast X lam rho)
    {p q:ℕ×ℕ} (hp:p.1≤a∧p.2≤b) (hq:q.1≤a∧q.2≤b) :
    s+1≤(exactTwoRow X lam rho p∩exactTwoRow X lam rho q).card := by
  let z:=max p.1 q.1
  have ht:phaseExactT X s lam rho=exactParityLast X lam rho-s:=rfl
  have hp0:p.1+p.2≤exactParityLast X lam rho := by omega
  have hq0:q.1+q.2≤exactParityLast X lam rho := by omega
  apply exact_common_embed (fun i=>1+lam+2*(z+i)) (by intro x y he; change 1+lam+2*(z+x)=1+lam+2*(z+y) at he; omega)
  intro i hi
  have hz1:p.1≤z:=le_max_left _ _
  have hz2:q.1≤z:=le_max_right _ _
  have hz3:z≤a:=max_le hp.1 hq.1
  apply mem_inter.mpr
  constructor
  · apply (exactTwoRow_mem hp0 (z+i)).mpr
    constructor <;> omega
  · apply (exactTwoRow_mem hq0 (z+i)).mpr
    constructor <;> omega

private lemma exactUnit_two_card {X s lam rho L R a b:ℕ}
    (hl:lam≤1) (hr:rho≤1) (hpar:lam+rho+2*exactParityLast X lam rho=X)
    (hM:s≤exactParityLast X lam rho) (hab:a+b≤phaseExactT X s lam rho)
    (hub:marginRound lam L+b≤phaseExactT X s lam rho)
    (hva:marginRound rho R+a≤phaseExactT X s lam rho)
    {p q:ℕ×ℕ} (hp:p∈exactRoundClip lam rho L R (phaseExactT X s lam rho))
    (hq:q.1≤a ∧ q.2≤b) :
    s+1≤(exactUnitRow X p∩exactTwoRow X lam rho q).card := by
  let T:=phaseExactT X s lam rho
  have hT:T=exactParityLast X lam rho-s:=rfl
  obtain ⟨hp1,hp2,hp3⟩:=mem_exactRoundClip.mp hp
  let z:=max (marginRound lam p.1) q.1
  let w:=max (marginRound rho p.2) q.2
  have h1:=marginRound_monotone lam hp1
  have h2:=marginRound_monotone rho hp2
  have hZ:z+w≤T := by
    have hpa:marginRound lam p.1+q.2≤T := by omega
    have hpb:q.1+marginRound rho p.2≤T := by omega
    have hqq:q.1+q.2≤T := by omega
    dsimp [z,w]
    rcases max_choice (marginRound lam p.1) q.1 with h|h <;>
      rcases max_choice (marginRound rho p.2) q.2 with h'|h' <;> rw [h,h'] <;> omega
  have hq0:q.1+q.2≤exactParityLast X lam rho := by omega
  have hzl:marginRound lam p.1≤z:=le_max_left _ _
  have hzr:q.1≤z:=le_max_right _ _
  have hwl:marginRound rho p.2≤w:=le_max_left _ _
  have hwr:q.2≤w:=le_max_right _ _
  have hpl:p.1≤lam+2*marginRound lam p.1 := by unfold marginRound;omega
  have hpr:p.2≤rho+2*marginRound rho p.2 := by unfold marginRound;omega
  apply exact_common_embed (fun i=>1+lam+2*(z+i)) (by intro x y he; change 1+lam+2*(z+x)=1+lam+2*(z+y) at he; omega)
  intro i hi
  apply mem_inter.mpr
  constructor
  · apply mem_Icc.mpr
    omega
  · apply (exactTwoRow_mem hq0 (z+i)).mpr
    constructor <;> omega

private lemma exactPhaseBox_mem {a b:ℕ} {p:ℕ×ℕ} :
    p∈phaseBox a b ↔ p.1≤a ∧ p.2≤b := by
  simp [phaseBox]

/-- Literal realized mixed family: sufficient constraints, on the
rounded margins of actual APs, guarantee every complete intersection. -/
theorem exactMixedFamily_good {X s lam rho L R a b:ℕ}
    (hs:0<s) (hl:lam≤1) (hr:rho≤1) (hpar:lam+rho+2*exactParityLast X lam rho=X)
    (hM:s≤exactParityLast X lam rho) (hLR:L+R≤X-s)
    (hab:a+b≤phaseExactT X s lam rho)
    (hub:marginRound lam L+b≤phaseExactT X s lam rho)
    (hva:marginRound rho R+a≤phaseExactT X s lam rho) :
    AdmissibleK (s+1) (X+1) (exactMixedFamily X s lam rho L R a b) := by
  classical
  have hX:s≤X := by omega
  have hsrow : ∀ S∈exactMixedFamily X s lam rho L R a b,S⊆Icc 1 (X+1) ∧ IsProg S := by
    intro S hS
    rcases mem_union.mp hS with hh|hh
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hh
      have hrow:=mem_exactRoundClip.mp hp
      exact ⟨by intro x hx;have h:=mem_Icc.mp hx;apply mem_Icc.mpr;omega,
        hasStep_prog (exactUnitRow_step hs hLR hX ⟨hrow.1,hrow.2.1⟩)⟩
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hh
      have hh:=exactPhaseBox_mem.mp hp
      refine ⟨?_,hasStep_prog (exactTwoRow_step hs hab hM hh)⟩
      intro x hx
      obtain ⟨i,hi,hj,rfl⟩:=mem_nativeAP.mp hx
      have hT:phaseExactT X s lam rho=exactParityLast X lam rho-s:=rfl
      apply mem_Icc.mpr
      omega
  have hinter : ∀ S∈exactMixedFamily X s lam rho L R a b,
      ∀ V∈exactMixedFamily X s lam rho L R a b,s+1≤(S∩V).card := by
    intro S hS V hV
    rcases mem_union.mp hS with hS|hS <;> rcases mem_union.mp hV with hV|hV
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hV
      have h1:=mem_exactRoundClip.mp hp
      have h2:=mem_exactRoundClip.mp hq
      exact exactUnit_unit_card hX hLR ⟨h1.1,h1.2.1⟩ ⟨h2.1,h2.2.1⟩
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hV
      exact exactUnit_two_card hl hr hpar hM hab hub hva hp (exactPhaseBox_mem.mp hq)
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hV
      rw [inter_comm]
      exact exactUnit_two_card hl hr hpar hM hab hub hva hq (exactPhaseBox_mem.mp hp)
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hV
      exact exactTwo_two_card hab hM (exactPhaseBox_mem.mp hp) (exactPhaseBox_mem.mp hq)
  refine ⟨⟨fun S h=>mem_powerset.mpr (hsrow S h).1,?_⟩,fun S h V h' _=>hinter S h V h'⟩
  intro S h V h' _
  exact ap_inter_positive (hsrow S h).2 (hsrow V h').2 ((by omega:2≤s+1).trans (hinter S h V h'))

end SimonovitsSos
#print axioms SimonovitsSos.exactMixedFamily_good
