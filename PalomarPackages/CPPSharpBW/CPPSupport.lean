module
public import CPPGapBridge
public import Mathlib.Combinatorics.SetFamily.FourFunctions
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V:Type u} [Fintype V] [DecidableEq V] [PartialOrder V] {t:ℕ} [NeZero t]

def validOn (S:Finset V) (f:V→Fin t) : Prop :=
  (∀ v∉S,f v=0) ∧ ∀ a∈S,∀ b∈S,a≤b → f a≤f b

noncomputable def mapsOn (S:Finset V) : Finset (V→Fin t) := by
  classical exact univ.filter (validOn S)

noncomputable def omegaOn (S:Finset V) : ℕ := (mapsOn (t:=t) S).card

lemma mem_mapsOn {S:Finset V} {f:V→Fin t} : f∈mapsOn S ↔ validOn S f := by
  classical simp [mapsOn]

lemma omegaOn_pos (S:Finset V) : 0<omegaOn (t:=t) S := by
  exact card_pos.mpr ⟨fun _=>0,mem_mapsOn.mpr ⟨fun _ _=>rfl,fun _ _ _ _ _=>le_rfl⟩⟩

def mask (S:Finset V) (f:V→Fin t) (v:V) : Fin t := if v∈S then f v else 0

lemma mask_mem {A S:Finset V} (hAS:A⊆S) {f:V→Fin t} (hf:f∈mapsOn S) :
    mask A f∈mapsOn A := by
  apply mem_mapsOn.mpr
  obtain ⟨h0,hm⟩:=mem_mapsOn.mp hf
  constructor
  · intro v hv; simp [mask,hv]
  · intro a ha b hb hab
    simpa [mask,ha,hb] using hm a (hAS ha) b (hAS hb) hab

def minOn (S:Finset V) (f:V→Fin t) : ℕ :=
  (univ.filter (fun j:Fin t=>∀ v∈S,j≤f v)).card

omit [PartialOrder V] [NeZero t] in
lemma minOn_monotone (S:Finset V) : Monotone (minOn (t:=t) S) := by
  intro a b hab
  apply card_le_card
  intro j hj
  simp only [mem_filter,mem_univ,true_and] at hj ⊢
  exact fun v hv=>(hj v hv).trans (hab v)

omit [PartialOrder V] [NeZero t] in
lemma minOn_empty (f:V→Fin t) : minOn (∅:Finset V) f=t := by simp [minOn]

omit [PartialOrder V] [NeZero t] in
lemma minOn_restrict (S:Finset V) (f:V→Fin t) :
    minOn S f=minCount (fun v:↥S=> f v.val) := by
  unfold minOn minCount
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h v=>h v.val v.property,fun h v hv=>h ⟨v,hv⟩⟩

noncomputable def extendZero (S:Finset V) (f:↥S→Fin t) (v:V) : Fin t :=
  if h:v∈S then f ⟨v,h⟩ else 0

lemma extendZero_mono (S:Finset V) (f:↥S→Fin t) (hf:f∈maps t) :
    extendZero S f∈mapsOn S := by
  apply mem_mapsOn.mpr
  constructor
  · intro v hv; simp [extendZero,hv]
  · intro a ha b hb hab
    simp only [extendZero,dite_eq_left ha,dite_eq_left hb]
    exact mem_maps.mp hf (show (⟨a,ha⟩:↥S)≤⟨b,hb⟩ from hab)

theorem sumsOn (S:Finset V) :
    omegaOn (t:=t) S=omega (V:=↥S) t ∧
    (∑ f∈mapsOn (t:=t) S,minOn S f)=(∑ f∈maps (V:=↥S) t,minCount f) := by
  classical
  let r (f:V→Fin t) : ↥S→Fin t := fun v=>f v.val
  have hr (f:V→Fin t) (hf:f∈mapsOn S) : r f∈maps t := by
    apply mem_maps.mpr
    intro a b hab
    exact (mem_mapsOn.mp hf).2 _ a.property _ b.property hab
  have hs (f g:V→Fin t) (hf:f∈mapsOn S) (hg:g∈mapsOn S) (h:r f=r g) : f=g := by
    funext v
    by_cases hv:v∈S
    · exact congrFun h ⟨v,hv⟩
    · rw [(mem_mapsOn.mp hf).1 v hv,(mem_mapsOn.mp hg).1 v hv]
  have hj (g:↥S→Fin t) (hg:g∈maps t) : ∃ f,∃ hf:f∈mapsOn S,r f=g:=by
    refine ⟨extendZero S g,extendZero_mono S g hg,?_⟩
    funext v
    simp [r,extendZero,v.property]
  constructor
  · exact card_bij (fun f _=>r f) hr (fun f hf g hg h=>hs f g hf hg h) hj
  · exact sum_bij (fun f _=>r f) hr (fun f hf g hg h=>hs f g hf hg h) hj
      (fun f _=>minOn_restrict S f)

theorem minOn_average (S:Finset V) (p:ℕ) (hS:S.card=p+1) :
    (2*t+p+2)*omegaOn (t:=t) S ≤ 2*(p+2)*(∑ f∈mapsOn (t:=t) S,minOn S f) := by
  rcases sumsOn (t:=t) S with ⟨h1,h2⟩
  rw [h1,h2]
  exact min_average_lower (V:=↥S) (by simpa using hS)

lemma omegaOn_univ : omegaOn (t:=t) (univ:Finset V)=omega (V:=V) t := by
  unfold omegaOn omega
  congr 1
  ext f
  rw [mem_mapsOn,mem_maps,validOn]
  simp [Monotone]

lemma omegaOn_empty : omegaOn (t:=t) (∅:Finset V)=1 := by
  unfold omegaOn
  have h : mapsOn (t:=t) (∅:Finset V) = {fun _=>0} := by
    ext f
    rw [mem_mapsOn,mem_singleton,validOn]
    simp only [notMem_empty,IsEmpty.forall_iff,imp_true_iff,and_true]
    exact ⟨fun h=>funext (fun v=>h v (by simp)),fun h v _=>congrFun h v⟩
  rw [h,card_singleton]

end
end CPP
