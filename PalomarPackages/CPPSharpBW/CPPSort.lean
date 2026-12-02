module
public import CPPModel
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V:Type u} [Fintype V]

noncomputable def labelBound (lab:V→ℕ) : ℕ := univ.sup lab + 1

lemma label_lt_bound (lab:V→ℕ) (v:V) : lab v<labelBound lab := by
  unfold labelBound
  exact Nat.lt_succ_of_le (le_sup (mem_univ v))

noncomputable def key (lab:V→ℕ) {t:ℕ} (f:V→Fin t) (v:V) : ℕ :=
  (f v).val * labelBound lab + lab v

lemma key_lt_iff (lab:V→ℕ) {t:ℕ} (f:V→Fin t) (a b:V) :
    key lab f a<key lab f b ↔ f a<f b ∨ f a=f b ∧ lab a<lab b := by
  have ha:=label_lt_bound lab a
  have hb:=label_lt_bound lab b
  have hsmall (x y:V) (h:f x<f y) : key lab f x<key lab f y:=by
    have h' : (f x).val+1≤(f y).val:=h
    have hmul:=Nat.mul_le_mul_right (labelBound lab) h'
    have hx:=label_lt_bound lab x
    unfold key
    rw [Nat.add_mul,one_mul] at hmul
    omega
  rcases lt_trichotomy (f a) (f b) with h|h|h
  · simp [h,hsmall a b h]
  · simp [h,key]
  · have hh:=hsmall b a h
    simp [not_lt.mpr h.le,ne_of_gt h,not_lt.mpr hh.le]

lemma key_injective (lab:V→ℕ) (hi:Function.Injective lab) {t:ℕ} (f:V→Fin t) :
    Function.Injective (key lab f) := by
  intro a b h
  by_contra hn
  rcases lt_trichotomy (f a) (f b) with hh|hh|hh
  · exact ((key_lt_iff lab f a b).mpr (Or.inl hh)).ne h
  · rcases lt_or_gt_of_ne (fun h=>hn (hi h)) with hl|hl
    · exact ((key_lt_iff lab f a b).mpr (Or.inr ⟨hh,hl⟩)).ne h
    · exact ((key_lt_iff lab f b a).mpr (Or.inr ⟨hh.symm,hl⟩)).ne h.symm
  · exact ((key_lt_iff lab f b a).mpr (Or.inl hh)).ne h.symm

noncomputable def sortEquiv (k:V→ℕ) (hi:Function.Injective k) (n:ℕ) (hn:Fintype.card V=n) : Fin n ≃ V := by
  letI : LinearOrder (ULift.{0} V) := LinearOrder.lift' (fun v=>k v.down) (fun a b h=>ULift.ext (hi h))
  exact (Fintype.orderIsoFinOfCardEq (ULift.{0} V) ((Fintype.card_ulift V).trans hn)).toEquiv.trans Equiv.ulift

lemma sort_strictMono (k:V→ℕ) (hi:Function.Injective k) (n:ℕ) (hn:Fintype.card V=n) :
    StrictMono (fun i=>k (sortEquiv k hi n hn i)) := by
  unfold sortEquiv
  intro i j h
  let : LinearOrder (ULift.{0} V) := LinearOrder.lift' (fun v=>k v.down) (fun a b h=>ULift.ext (hi h))
  exact (Fintype.orderIsoFinOfCardEq (ULift.{0} V) ((Fintype.card_ulift V).trans hn)).strictMono h

omit [Fintype V] in
lemma sort_unique (k:V→ℕ) {n:ℕ} (e e':Fin n ≃ V)
    (he:StrictMono (fun i=>k (e i))) (he':StrictMono (fun i=>k (e' i))) : e=e' := by
  have h1:StrictMono (fun i=>e'.symm (e i)):=by
    intro i j hij
    by_contra! hn
    have hh:=he'.monotone hn
    simp only [Equiv.apply_symm_apply] at hh
    exact (not_le_of_gt (he hij)) hh
  have h2:StrictMono (fun i=>e.symm (e' i)):=by
    intro i j hij
    by_contra! hn
    have hh:=he.monotone hn
    simp only [Equiv.apply_symm_apply] at hh
    exact (not_le_of_gt (he' hij)) hh
  apply Equiv.ext
  intro i
  have hleft := h1.id_le i
  have hright := h2.id_le (e'.symm (e i))
  simp only [id,Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hright hleft
  exact (e'.apply_symm_apply _).symm.trans (congrArg e' (le_antisymm hright hleft))

noncomputable def sorted (lab:V→ℕ) (hi:Function.Injective lab) {t:ℕ} (f:V→Fin t)
    (n:ℕ) (hn:Fintype.card V=n) : Fin n≃V :=
  sortEquiv (key lab f) (key_injective lab hi f) n hn

lemma sorted_strictMono (lab:V→ℕ) (hi:Function.Injective lab) {t:ℕ} (f:V→Fin t)
    (n:ℕ) (hn:Fintype.card V=n) :
    StrictMono (fun i=>key lab f (sorted lab hi f n hn i)) :=
  sort_strictMono _ _ _ _

def seqValid (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (u:Fin (p+1)→Fin t) : Prop :=
  Monotone u ∧ ∀ i:Fin p, desc lab e i=1 → u i.castSucc<u i.succ

lemma sorted_iff_seqValid (lab:V→ℕ) (hi:Function.Injective lab) {p t:ℕ}
    (e:Fin (p+1)≃V) (f:V→Fin t) :
    StrictMono (fun i=>key lab f (e i)) ↔ seqValid lab e (fun i=>f (e i)) := by
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro hs
    constructor
    · rw [Fin.monotone_iff_le_succ]
      intro i
      rcases (key_lt_iff lab f _ _).mp (hs i) with h|h
      · exact h.le
      · exact h.1.le
    · intro i hd
      rcases (key_lt_iff lab f _ _).mp (hs i) with h|h
      · exact h
      · have hnot:¬lab (e i.succ)<lab (e i.castSucc):=not_lt.mpr h.2.le
        simp [desc,hnot] at hd
  · rintro ⟨hm,hd⟩ i
    apply (key_lt_iff lab f _ _).mpr
    rcases lt_or_eq_of_le (hm (show i.castSucc≤i.succ by exact Nat.le_succ _)) with h|h
    · exact Or.inl h
    · right
      refine ⟨h,?_⟩
      by_contra! hbad
      have hne:lab (e i.castSucc)≠lab (e i.succ):=by
        intro hh
        have heq:=e.injective (hi hh)
        have hv:=congrArg Fin.val heq
        change i.val=i.val+1 at hv
        omega
      have hlt:lab (e i.succ)<lab (e i.castSucc):=lt_of_le_of_ne hbad (Ne.symm hne)
      have hh:desc lab e i=1:=by simp [desc,hlt]
      exact (hd i hh).ne h

end

section
variable {V:Type u} [Fintype V] [PartialOrder V]

lemma sorted_mem_ext (lab:V→ℕ) (hi:Function.Injective lab) (hm:Monotone lab)
    {t:ℕ} {f:V→Fin t} (hf:f∈maps t) (n:ℕ) (hn:Fintype.card V=n) :
    sorted lab hi f n hn ∈ ext n := by
  apply mem_ext.mpr
  intro i j hij h
  have h1:=sorted_strictMono lab hi f n hn hij
  rcases (key_lt_iff lab f _ _).mp h1 with hlt|hEq
  · exact (not_le_of_gt hlt) (mem_maps.mp hf h)
  · exact (not_le_of_gt hEq.2) (hm h)

lemma map_from_seq_mono {p t:ℕ} {e:Fin (p+1)≃V} (he:e∈ext (p+1))
    {u:Fin (p+1)→Fin t} (hu:Monotone u) : Monotone (fun v=>u (e.symm v)) := by
  intro a b hab
  apply hu
  have hh:e (e.symm a)≤e (e.symm b):=by simpa using hab
  exact ext_mono he hh

end
end CPP
