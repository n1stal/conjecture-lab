module
public import BE1974OrdinaryBase
public import BE1974FiniteMeasure
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 500000

/-- Actual independent prime draw tuples, with repetitions allowed. -/
noncomputable def drawSupport (P : Finset ℕ) (k : ℕ) : Finset (Fin k→ℕ) :=
  Fintype.piFinset (fun _ : Fin k=>P)

lemma mem_drawSupport {P : Finset ℕ} {k : ℕ} {f : Fin k→ℕ} :
    f∈drawSupport P k ↔ ∀i,f i∈P := by
  exact Fintype.mem_piFinset

noncomputable def drawWeight (P : Finset ℕ) (p : ℕ) : ℝ := (p:ℝ)⁻¹/harmMass P
noncomputable def drawMass {k : ℕ} (P : Finset ℕ) (f : Fin k→ℕ) : ℝ :=
  ∏ i,drawWeight P (f i)
noncomputable def drawAvg (P : Finset ℕ) (k : ℕ) (f : (Fin k→ℕ)→ℝ) : ℝ :=
  ∑ a∈drawSupport P k,drawMass P a*f a
noncomputable def drawProb (P : Finset ℕ) (k : ℕ) (E : (Fin k→ℕ)→Prop) : ℝ :=
  drawAvg P k (fun f=>eventIndicator (E f))
noncomputable def pairProb (P Q : Finset ℕ) (k l : ℕ)
    (E : (Fin k→ℕ)→(Fin l→ℕ)→Prop) : ℝ :=
  drawAvg P k (fun f=>drawProb Q l (E f))

lemma drawWeight_nonneg {P : Finset ℕ} (hP:0<harmMass P) (p:ℕ) :
    0≤drawWeight P p := by
  unfold drawWeight
  positivity

lemma drawWeight_sum_one {P : Finset ℕ} (hP:0<harmMass P) :
    ∑p∈P,drawWeight P p=1 := by
  unfold drawWeight
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  change harmMass P*(harmMass P)⁻¹=1
  exact mul_inv_cancel₀ hP.ne'

lemma drawMass_nonneg {P : Finset ℕ} {k : ℕ} (hP:0<harmMass P) (f:Fin k→ℕ) :
    0≤drawMass P f := Finset.prod_nonneg (fun i _=>drawWeight_nonneg hP (f i))

lemma drawMass_sum_one {P : Finset ℕ} (k : ℕ) (hP:0<harmMass P) :
    ∑a∈drawSupport P k,drawMass P a=1 := by
  unfold drawSupport drawMass
  rw [←Finset.prod_univ_sum]
  simp only [drawWeight_sum_one hP,Finset.prod_const_one]

lemma drawAvg_congr {P : Finset ℕ} {k : ℕ} {f g : (Fin k→ℕ)→ℝ}
    (h : ∀a∈drawSupport P k,f a=g a) : drawAvg P k f=drawAvg P k g := by
  unfold drawAvg
  apply Finset.sum_congr rfl
  intro a ha
  rw [h a ha]

lemma drawAvg_mono {P : Finset ℕ} {k : ℕ} (hP:0<harmMass P) {f g : (Fin k→ℕ)→ℝ}
    (h : ∀a∈drawSupport P k,f a≤g a) : drawAvg P k f≤drawAvg P k g := by
  unfold drawAvg
  apply Finset.sum_le_sum
  intro a ha
  exact mul_le_mul_of_nonneg_left (h a ha) (drawMass_nonneg hP a)

lemma drawAvg_const {P : Finset ℕ} (k : ℕ) (hP:0<harmMass P) (c:ℝ) :
    drawAvg P k (fun _=>c)=c := by
  unfold drawAvg
  rw [←Finset.sum_mul,drawMass_sum_one k hP,one_mul]

lemma drawAvg_smul (P : Finset ℕ) (k : ℕ) (c:ℝ) (f:(Fin k→ℕ)→ℝ) :
    drawAvg P k (fun a=>c*f a)=c*drawAvg P k f := by
  unfold drawAvg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

lemma drawAvg_sub (P : Finset ℕ) (k : ℕ) (f g:(Fin k→ℕ)→ℝ) :
    drawAvg P k (fun a=>f a-g a)=drawAvg P k f-drawAvg P k g := by
  simp only [drawAvg,mul_sub,Finset.sum_sub_distrib]

lemma drawAvg_finset_sum {ι : Type*} (P : Finset ℕ) (k : ℕ) (T:Finset ι)
    (f:ι→(Fin k→ℕ)→ℝ) :
    drawAvg P k (fun a=>∑i∈T,f i a)=∑i∈T,drawAvg P k (f i) := by
  unfold drawAvg
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

lemma drawIndicator_nonneg (A:Prop) : 0≤eventIndicator A := by
  by_cases h:A <;> simp [h]

lemma drawIndicator_mono {A B:Prop} (h:A→B) : eventIndicator A≤eventIndicator B := by
  by_cases ha:A
  · simp [ha,h ha]
  · rw [eventIndicator_neg ha]
    exact drawIndicator_nonneg B

lemma drawIndicator_union_le {ι : Type*} (T:Finset ι) (E:ι→Prop) :
    eventIndicator (∃i∈T,E i)≤∑i∈T,eventIndicator (E i) := by
  by_cases h : ∃i∈T,E i
  · obtain ⟨i,hi,hei⟩ := h
    have hsum := Finset.single_le_sum (fun j (_:j∈T)=>drawIndicator_nonneg (E j)) hi
    rw [eventIndicator_pos hei] at hsum
    rw [eventIndicator_pos ⟨i,hi,hei⟩]
    exact hsum
  · rw [eventIndicator_neg h]
    exact Finset.sum_nonneg (fun i _=>drawIndicator_nonneg (E i))

lemma drawProb_univ {P : Finset ℕ} (k:ℕ) (hP:0<harmMass P) :
    drawProb P k (fun _=>True)=1 := by
  unfold drawProb
  simp only [eventIndicator_pos trivial]
  exact drawAvg_const k hP 1

lemma drawProb_empty {P : Finset ℕ} (k:ℕ) : drawProb P k (fun _=>False)=0 := by
  simp only [drawProb,drawAvg,eventIndicator_neg (not_false),mul_zero,Finset.sum_const_zero]

lemma drawProb_congr {P:Finset ℕ} {k:ℕ} {E F:(Fin k→ℕ)→Prop}
    (h:∀f∈drawSupport P k,E f↔F f) : drawProb P k E=drawProb P k F := by
  apply drawAvg_congr
  intro f hf
  exact congrArg eventIndicator (propext (h f hf))

lemma drawProb_mono {P:Finset ℕ} {k:ℕ} (hP:0<harmMass P) {E F:(Fin k→ℕ)→Prop}
    (h:∀f∈drawSupport P k,E f→F f) : drawProb P k E≤drawProb P k F := by
  apply drawAvg_mono hP
  intro f hf
  exact drawIndicator_mono (h f hf)

lemma drawProb_union_le {ι : Type*} (P:Finset ℕ) (k:ℕ) (hP:0<harmMass P)
    (T:Finset ι) (E:ι→(Fin k→ℕ)→Prop) :
    drawProb P k (fun f=>∃i∈T,E i f)≤∑i∈T,drawProb P k (E i) := by
  calc
    _ ≤ drawAvg P k (fun f=>∑i∈T,eventIndicator (E i f)) :=
      drawAvg_mono hP (fun f _=>drawIndicator_union_le T (fun i=>E i f))
    _ = _ := drawAvg_finset_sum P k T (fun i f=>eventIndicator (E i f))

lemma drawProb_compl {P : Finset ℕ} (k:ℕ) (hP:0<harmMass P) (E:(Fin k→ℕ)→Prop) :
    drawProb P k (fun f=>¬E f)=1-drawProb P k E := by
  have h : ∀f∈drawSupport P k,eventIndicator (¬E f)=1-eventIndicator (E f) := by
    intro f hf
    by_cases he:E f <;> simp [he]
  calc
    _ = drawAvg P k (fun f=>1-eventIndicator (E f)) := drawAvg_congr h
    _ = _ := by rw [drawAvg_sub,drawAvg_const k hP]; rfl

lemma pairProb_univ (P Q : Finset ℕ) (k l : ℕ) (hP:0<harmMass P) (hQ:0<harmMass Q) :
    pairProb P Q k l (fun _ _=>True)=1 := by
  unfold pairProb
  simp only [drawProb_univ l hQ]
  exact drawAvg_const k hP 1

lemma pairProb_mono {P Q : Finset ℕ} {k l : ℕ} (hP:0<harmMass P) (hQ:0<harmMass Q)
    {E F:(Fin k→ℕ)→(Fin l→ℕ)→Prop}
    (h:∀f∈drawSupport P k,∀g∈drawSupport Q l,E f g→F f g) :
    pairProb P Q k l E≤pairProb P Q k l F := by
  unfold pairProb
  apply drawAvg_mono hP
  intro f hf
  exact drawProb_mono hQ (h f hf)

lemma pairProb_congr {P Q : Finset ℕ} {k l : ℕ}
    {E F:(Fin k→ℕ)→(Fin l→ℕ)→Prop}
    (h:∀f∈drawSupport P k,∀g∈drawSupport Q l,E f g↔F f g) :
    pairProb P Q k l E=pairProb P Q k l F := by
  unfold pairProb
  apply drawAvg_congr
  intro f hf
  exact drawProb_congr (h f hf)

lemma pairProb_union_le {ι : Type*} (P Q : Finset ℕ) (k l : ℕ)
    (hP:0<harmMass P) (hQ:0<harmMass Q) (T:Finset ι)
    (E:ι→(Fin k→ℕ)→(Fin l→ℕ)→Prop) :
    pairProb P Q k l (fun f g=>∃i∈T,E i f g)≤∑i∈T,pairProb P Q k l (E i) := by
  unfold pairProb
  calc
    _ ≤ drawAvg P k (fun f=>∑i∈T,drawProb Q l (E i f)) :=
      drawAvg_mono hP (fun f _=>drawProb_union_le Q l hQ T (fun i=>E i f))
    _ = _ := drawAvg_finset_sum P k T (fun i f=>drawProb Q l (E i f))

lemma pairProb_compl (P Q:Finset ℕ) (k l:ℕ) (hP:0<harmMass P) (hQ:0<harmMass Q)
    (E:(Fin k→ℕ)→(Fin l→ℕ)→Prop) :
    pairProb P Q k l (fun f g=>¬E f g)=1-pairProb P Q k l E := by
  unfold pairProb
  simp only [drawProb_compl l hQ,drawAvg_sub,drawAvg_const k hP]

lemma drawProb_const_and {P:Finset ℕ} (k:ℕ) (A:Prop) (E:(Fin k→ℕ)→Prop) :
    drawProb P k (fun f=>A∧E f)=eventIndicator A*drawProb P k E := by
  have he : ∀f∈drawSupport P k,eventIndicator (A∧E f)=eventIndicator A*eventIndicator (E f) := by
    intro f hf
    by_cases ha:A <;> simp [ha]
  calc
    _ = drawAvg P k (fun f=>eventIndicator A*eventIndicator (E f)) := drawAvg_congr he
    _ = _ := drawAvg_smul P k _ _

lemma pairProb_and_prod (P Q:Finset ℕ) (k l:ℕ)
    (E:(Fin k→ℕ)→Prop) (F:(Fin l→ℕ)→Prop) :
    pairProb P Q k l (fun f g=>E f∧F g)=drawProb P k E*drawProb Q l F := by
  unfold pairProb
  have he : ∀f∈drawSupport P k,drawProb Q l (fun g=>E f∧F g)=
      drawProb Q l F*eventIndicator (E f) := by
    intro f hf
    rw [drawProb_const_and,mul_comm]
  calc
    _ = drawAvg P k (fun f=>drawProb Q l F*eventIndicator (E f)) := drawAvg_congr he
    _ = drawProb Q l F*drawAvg P k (fun f=>eventIndicator (E f)) := drawAvg_smul P k _ _
    _ = _ := mul_comm _ _

lemma pairProb_left (P Q : Finset ℕ) (k l : ℕ) (hQ:0<harmMass Q)
    (E:(Fin k→ℕ)→Prop) : pairProb P Q k l (fun f _=>E f)=drawProb P k E := by
  have he : pairProb P Q k l (fun f _=>E f)=pairProb P Q k l (fun f (_:Fin l→ℕ)=>E f∧True) :=
    pairProb_congr (fun _ _ _ _=>by simp)
  rw [he,pairProb_and_prod P Q k l E (fun _=>True),drawProb_univ l hQ,mul_one]

lemma pairProb_right (P Q : Finset ℕ) (k l : ℕ) (hP:0<harmMass P)
    (E:(Fin l→ℕ)→Prop) : pairProb P Q k l (fun _ g=>E g)=drawProb Q l E := by
  unfold pairProb
  exact drawAvg_const k hP _

lemma pairProb_or_le (P Q:Finset ℕ) (k l:ℕ) (hP:0<harmMass P) (hQ:0<harmMass Q)
    (E F:(Fin k→ℕ)→(Fin l→ℕ)→Prop) :
    pairProb P Q k l (fun f g=>E f g∨F f g)≤pairProb P Q k l E+pairProb P Q k l F := by
  classical
  let G : Bool→(Fin k→ℕ)→(Fin l→ℕ)→Prop := fun b=>if b then E else F
  have he : pairProb P Q k l (fun f g=>E f g∨F f g)=
      pairProb P Q k l (fun f g=>∃b∈(univ:Finset Bool),G b f g) := by
    apply pairProb_congr
    intro f hf g hg
    constructor
    · rintro (he|hf)
      · exact ⟨true,mem_univ _,by simpa [G] using he⟩
      · exact ⟨false,mem_univ _,by simpa [G] using hf⟩
    · rintro ⟨b,hb,hg⟩
      cases b
      · exact Or.inr (by simpa [G] using hg)
      · exact Or.inl (by simpa [G] using hg)
  rw [he]
  have hs := pairProb_union_le P Q k l hP hQ (univ:Finset Bool) G
  simpa [G,Fintype.univ_bool,add_comm] using hs

end BenkoskiErdos1974
