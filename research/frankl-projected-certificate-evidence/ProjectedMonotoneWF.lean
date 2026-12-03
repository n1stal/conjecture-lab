import JoinImageEquivalenceWF
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
open FranklWeighted
variable {V : Type} [Fintype V] [DecidableEq V]

def score (lmb : V→ℝ) (A : Finset V) : ℝ := ∑ x, lmb x*(if x∈A then 1 else 0)

theorem score_sum (lmb : V→ℝ) (W : Finset (Finset V)) :
    ∑ A ∈ W, score lmb A = ∑ x, lmb x * ((W.filter (fun A=>x∈A)).card:ℝ) := by
  classical
  unfold score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.mul_sum,←Finset.natCast_card_filter]

theorem rate_score (lmb : V→ℝ) (W : Finset (Finset V)) (hne : W.Nonempty) :
    (∑ x,lmb x*rate W x)*(W.card:ℝ) = ∑ A ∈ W, score lmb A := by
  rw [score_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have hp : 0<(W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  unfold rate
  field_simp

theorem upsets_to_monotone (c : ℝ) (G : Finset (Finset V)) (lmb : V→ℝ)
    (h : ∀ W, W.Nonempty → UpperIn G W → c≤∑ x,lmb x*rate W x)
    (w : G→ℝ) (hw : ∀ a,0≤w a) (hmono : Monotone w) (hn : ∑ a,w a=1) :
    c≤∑ a:G,w a * score lmb a.val := by
  classical
  by_contra! hn'
  let c' := (c+(∑ a:G,w a*score lmb a.val))/2
  have hc' : c'<c := by
    change (c+(∑ a:G,w a*score lmb a.val))/2<c
    linarith
  let g : G→ℝ := fun a=>score lmb a.val-c'
  have hpos : ∃ a:G,0<w a := by
    by_contra! hneg
    have he : ∑ a:G,w a=0 := Finset.sum_eq_zero (fun a _=>le_antisymm (hneg a) (hw a))
    linarith
  have hneg : ∑ a:G,w a*g a ≤ 0 := by
    simp only [g,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hn,one_mul]
    change (∑ a:G,w a*score lmb a.val)-(c+(∑ a:G,w a*score lmb a.val))/2≤0
    linarith
  obtain ⟨t,ht,hne,hsmall⟩ := exists_good_positive_level w g hw hpos hneg
  let s := Finset.univ.filter (fun a:G=>t≤w a)
  let E : G ↪ Finset V := ⟨Subtype.val,Subtype.val_injective⟩
  let W := s.map E
  have hW : W.Nonempty := Finset.Nonempty.map (f:=E) hne
  have hup : UpperIn G W := by
    constructor
    · intro A hA
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hA
      exact a.prop
    · intro A hA B hB hAB
      obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hA
      let b : G := ⟨B,hB⟩
      have hb : b∈s := by
        have ha' := (Finset.mem_filter.mp ha).2
        have hab : a≤b := by
          change a.val⊆B
          change a.val=A at he
          rwa [he]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'.trans (hmono hab)⟩
      exact Finset.mem_map.mpr ⟨b,hb,rfl⟩
  have hsum : c*(W.card:ℝ) ≤ ∑ A∈W,score lmb A := by
    rw [←rate_score lmb W hW]
    exact mul_le_mul_of_nonneg_right (h W hW hup) (by positivity)
  have hcount : W.card=s.card := Finset.card_map _
  have he : ∑ A∈W,score lmb A = ∑ a∈s,score lmb a.val := by simp [W,E]
  rw [hcount,he] at hsum
  change ∑ a∈s,g a≤0 at hsmall
  simp only [g,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hsmall
  have hsc : 0<(s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  nlinarith [mul_pos (sub_pos.mpr hc') hsc]

def ProjectedMonotoneCertificate (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
    UnionClosed H → Finset.univ∈H → Nonempty V →
    ∃ lmb : V→ℝ, (∀ x,0≤lmb x) ∧ (∑ x,lmb x=1) ∧
      ∀ (B : Finset V) (w : (maskImage H B)→ℝ),
        (∀ a,0≤w a) → Monotone w → (∑ a,w a=1) →
          c≤∑ a : maskImage H B, w a*score lmb a.val

theorem projected_to_monotone (c : ℝ) (hcert : ProjectedCertificate c) :
    ProjectedMonotoneCertificate c := by
  intro V _ _ H hH ht hV
  obtain ⟨lmb,hn,hs,hh⟩ := hcert V H hH ht hV
  exact ⟨lmb,hn,hs,fun B w hw hm hn=>upsets_to_monotone c (maskImage H B) lmb (hh B) w hw hm hn⟩

theorem monotone_to_projected (c : ℝ) (hcert : ProjectedMonotoneCertificate c) :
    ProjectedCertificate c := by
  classical
  intro V _ _ H hH hTop hV
  obtain ⟨lmb,hl,hs,hh⟩ := hcert V H hH hTop hV
  refine ⟨lmb,hl,hs,?_⟩
  intro B W hne hup
  let G := maskImage H B
  let w (a : G) : ℝ := if a.val∈W then (1:ℝ)/W.card else 0
  have hp : 0<(W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hw : ∀ a,0≤w a := by intro a; unfold w; split_ifs <;> positivity
  have hm : Monotone w := by
    intro a b hab
    unfold w
    split_ifs with ha hb hb
    · exact le_rfl
    · exact False.elim (hb (hup.2 _ ha _ b.prop hab))
    · positivity
    · exact le_rfl
  let s := (Finset.univ : Finset G).filter (fun a=>a.val∈W)
  let E : G ↪ Finset V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : s.map E = W := by
    ext A
    constructor
    · intro ha
      obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp ha').2
    · intro ha
      exact Finset.mem_map.mpr ⟨⟨A,hup.1 ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
  have hn : ∑ a:G,w a=1 := by
    unfold w
    rw [←Finset.sum_filter]
    change ∑ _a∈s,(1:ℝ)/W.card=1
    rw [Finset.sum_const,nsmul_eq_mul,←Finset.card_map E,he]
    field_simp
  have hres := hh B w hw hm hn
  change c≤∑ a:G,w a*score lmb a.val at hres
  unfold w at hres
  simp only [ite_mul,zero_mul] at hres
  rw [←Finset.sum_filter,←Finset.mul_sum] at hres
  change c ≤ (1/(W.card:ℝ))*∑ a∈s,score lmb a.val at hres
  rw [←show (∑ a ∈ s.map E,score lmb a) = ∑ a∈s,score lmb a.val from Finset.sum_map _ _ _,
      he,←rate_score lmb W hne] at hres
  have H : (1/(W.card:ℝ))*((∑ x,lmb x*rate W x)*(W.card:ℝ))=∑ x,lmb x*rate W x := by field_simp
  rwa [H] at hres

theorem uniform_iff_projected_monotone (noEmpty : Bool) (c : ℝ) :
    UniformBound noEmpty c ↔ ProjectedMonotoneCertificate c :=
  (uniform_iff_projected_certificate_all noEmpty c).trans
    ⟨projected_to_monotone c,monotone_to_projected c⟩

#print axioms uniform_iff_projected_monotone
end FranklJoinImage
