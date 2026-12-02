module
public import CPPSupport
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V:Type u} [Fintype V] [DecidableEq V] [PartialOrder V] {t:ℕ} [NeZero t]

noncomputable def outsideMaps (B C:Finset V) (b:V→Fin t) : Finset (V→Fin t) := by
  classical exact (mapsOn C).filter (fun a=>∀ u∈C,∀ v∈B,u≤v → a u≤b v)

noncomputable def outsideWeight (B C:Finset V) (b:V→Fin t) : ℕ :=
  (outsideMaps B C b).card

lemma mem_outside {B C:Finset V} {a b:V→Fin t} :
    a∈outsideMaps B C b ↔ a∈mapsOn C ∧ ∀ u∈C,∀ v∈B,u≤v → a u≤b v := by
  classical simp [outsideMaps]

lemma outsideWeight_monotone (B C:Finset V) :
    Monotone (outsideWeight (t:=t) B C) := by
  intro b b' h
  apply card_le_card
  intro a ha
  obtain ⟨hm,hc⟩:=mem_outside.mp ha
  exact mem_outside.mpr ⟨hm,fun u hu v hv huv=>(hc u hu v hv huv).trans (h v)⟩

def upperWithin (B S:Finset V) : Prop :=
  B⊆S ∧ ∀ u∈B,∀ v∈S,u≤v → v∈B

def glue (B:Finset V) (b a:V→Fin t) : V→Fin t :=
  fun v=>if v∈B then b v else a v

noncomputable def splitPairs (B S:Finset V) :
    Finset ((_b:V→Fin t) × (V→Fin t)) := by
  classical exact (mapsOn B).sigma (outsideMaps B (S\B))

lemma splitPairs_mono {B S:Finset V} (hB:upperWithin B S)
    (p:(_b:V→Fin t) × (V→Fin t)) (hp:p∈splitPairs B S) :
    glue B p.1 p.2∈mapsOn S := by
  have h := mem_sigma.mp hp
  have hb := mem_mapsOn.mp h.1
  have ha := mem_outside.mp h.2
  have ha' := mem_mapsOn.mp ha.1
  apply mem_mapsOn.mpr
  constructor
  · intro v hv
    have hnot:v∉B:=fun hh=>hv (hB.1 hh)
    have hc:v∉S\B:=fun hh=>hv (mem_sdiff.mp hh).1
    simp [glue,hnot,ha'.1 v hc]
  · intro u hu v hv huv
    by_cases h1:u∈B
    · have h2:=hB.2 u h1 v hv huv
      simpa [glue,h1,h2] using hb.2 u h1 v h2 huv
    · have hc:u∈S\B:=mem_sdiff.mpr ⟨hu,h1⟩
      by_cases h2:v∈B
      · simpa [glue,h1,h2] using ha.2 u hc v h2 huv
      · have hc2:v∈S\B:=mem_sdiff.mpr ⟨hv,h2⟩
        simpa [glue,h1,h2] using ha'.2 u hc v hc2 huv

lemma splitPairs_inj {B S:Finset V}
    (p q:(_b:V→Fin t) × (V→Fin t)) (hp:p∈splitPairs B S) (hq:q∈splitPairs B S)
    (he:glue B p.1 p.2=glue B q.1 q.2) : p=q := by
  have hp' := mem_sigma.mp hp
  have hq' := mem_sigma.mp hq
  have hb1 : p.1=q.1 := by
    funext v
    by_cases hv:v∈B
    · simpa [glue,hv] using congrFun he v
    · rw [(mem_mapsOn.mp hp'.1).1 v hv,(mem_mapsOn.mp hq'.1).1 v hv]
  have ha1 : p.2=q.2 := by
    funext v
    by_cases hv:v∈B
    · have hnot:v∉S\B:=fun hh=>(mem_sdiff.mp hh).2 hv
      rw [(mem_mapsOn.mp (mem_outside.mp hp'.2).1).1 v hnot,
        (mem_mapsOn.mp (mem_outside.mp hq'.2).1).1 v hnot]
    · simpa [glue,hv] using congrFun he v
  cases p;cases q;simp_all

lemma splitPairs_surj {B S:Finset V} (hB:upperWithin B S)
    (f:V→Fin t) (hf:f∈mapsOn S) :
    ∃ p,∃ _hp:p∈splitPairs B S,glue B p.1 p.2=f := by
  let b:=mask B f
  let a:=mask (S\B) f
  have hb:b∈mapsOn B:=mask_mem hB.1 hf
  have ha:a∈mapsOn (S\B):=mask_mem sdiff_subset hf
  have hcross:a∈outsideMaps B (S\B) b:=by
    apply mem_outside.mpr
    refine ⟨ha,?_⟩
    intro u hu v hv huv
    have hm:=(mem_mapsOn.mp hf).2 u (mem_sdiff.mp hu).1 v (hB.1 hv) huv
    simpa [a,b,mask,hu,hv] using hm
  refine ⟨⟨b,a⟩,mem_sigma.mpr ⟨hb,hcross⟩,?_⟩
  funext v
  by_cases hv:v∈B
  · simp [glue,b,mask,hv]
  · by_cases hs:v∈S
    · have hc:v∈S\B:=mem_sdiff.mpr ⟨hs,hv⟩
      simp [glue,hv,a,mask,hc]
    · have hc:v∉S\B:=fun h=>(mem_sdiff.mp h).1 |> hs
      simp [glue,hv,a,mask,hc,(mem_mapsOn.mp hf).1 v hs]

omit [PartialOrder V] [NeZero t] in
lemma minOn_glue (B:Finset V) (a b:V→Fin t) :
    minOn B (glue B b a)=minOn B b := by
  unfold minOn
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h v hv; simpa [glue,hv] using h v hv
  · intro h v hv; simpa [glue,hv] using h v hv

theorem split_sums {B S:Finset V} (hB:upperWithin B S) :
    omegaOn (t:=t) S=∑ b∈mapsOn (t:=t) B,outsideWeight B (S\B) b ∧
    (∑ f∈mapsOn (t:=t) S,minOn B f)=
      ∑ b∈mapsOn (t:=t) B,minOn B b * outsideWeight B (S\B) b := by
  classical
  constructor
  · have h := card_bij (s:=splitPairs (t:=t) B S) (t:=mapsOn (t:=t) S)
      (fun p _=>glue B p.1 p.2) (splitPairs_mono hB)
      (fun p hp q hq h=>splitPairs_inj p q hp hq h) (splitPairs_surj hB)
    unfold splitPairs at h
    rw [card_sigma] at h
    exact h.symm
  · have h := sum_bij (s:=splitPairs (t:=t) B S) (t:=mapsOn (t:=t) S)
      (f:=fun p=>minOn B p.1) (g:=minOn B) (fun p _=>glue B p.1 p.2)
      (splitPairs_mono hB) (fun p hp q hq h=>splitPairs_inj p q hp hq h) (splitPairs_surj hB)
      (fun p _=>(minOn_glue B p.2 p.1).symm)
    unfold splitPairs at h
    rw [sum_sigma] at h
    simp only [sum_const,nsmul_eq_mul] at h
    unfold outsideWeight
    simp_rw [mul_comm (minOn B _)]
    exact h.symm

end
end CPP
