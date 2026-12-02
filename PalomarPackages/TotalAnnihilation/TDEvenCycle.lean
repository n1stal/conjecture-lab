module
public import TDModel
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {I : Type*} [DecidableEq I]

def SeqPath (A : Finset I) (R : I→I→Prop) (n : ℕ) (f : Fin (n+1)→I) : Prop :=
  Function.Injective f ∧ (∀i, f i ∈ A) ∧
    ∀ k (hk : k+1<n+1), R (f ⟨k,by omega⟩) (f ⟨k+1,hk⟩)

theorem seqPath_length {A : Finset I} {R : I→I→Prop} {n : ℕ} {f : Fin (n+1)→I}
    (h : SeqPath A R n f) : n+1 ≤ A.card := by
  have hh := Fintype.card_le_of_injective (fun i : Fin (n+1) => (⟨f i,h.2.1 i⟩ : ↥A))
    (fun a b hab => h.1 (congrArg Subtype.val hab))
  simpa using hh

theorem longest_path (A : Finset I) (R : I→I→Prop) (rs : ∀u v,R u v→R v u)
    (hne : A.Nonempty) :
    ∃ (n : ℕ) (f : Fin (n+1)→I), SeqPath A R n f ∧
      ∀ u∈A, R (f 0) u → ∃ i, f i = u := by
  classical
  let P := fun n : ℕ => ∃ f : Fin (n+1)→I, SeqPath A R n f
  have h0 : P 0 := by
    obtain ⟨u,hu⟩ := hne
    refine ⟨fun _ => u, ?_, ?_, ?_⟩
    · intro a b _
      exact Fin.ext (by omega)
    · intro i
      exact hu
    · intro k hk
      omega
  let n := Nat.findGreatest P A.card
  have hP : P n := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨f,hf⟩ := hP
  refine ⟨n,f,hf,?_⟩
  intro u hu hr
  by_contra! hn
  let g : Fin (n+1+1) → I := Fin.cons (α := fun _ => I) u f
  have hg : SeqPath A R (n+1) g := by
    refine ⟨Fin.cons_injective_of_injective (by simpa [Set.mem_range] using hn) hf.1,?_,?_⟩
    · intro i
      refine Fin.cases hu (fun j => ?_) i
      exact hf.2.1 j
    · intro k hk
      cases k with
      | zero =>
        simpa [g] using rs _ _ hr
      | succ k =>
        have hkk : k+1<n+1 := by omega
        have he1 : (⟨k+1,by omega⟩ : Fin (n+1+1)) = (⟨k,by omega⟩ : Fin (n+1)).succ := by rfl
        have he2 : (⟨k+1+1,hk⟩ : Fin (n+1+1)) = (⟨k+1,hkk⟩ : Fin (n+1)).succ := by rfl
        simpa only [g,he1,he2,Fin.cons_succ] using hf.2.2 k hkk
  have hl := seqPath_length hg
  have hbig : P (n+1) := ⟨g,hg⟩
  have hbound : n+1 ≤ A.card := by omega
  have hmax : n+1 ≤ n := Nat.le_findGreatest hbound hbig
  omega

/-- An abstract finite loopless symmetric graph of minimum degree at least three
contains an even simple cycle. -/
theorem exists_even_cycle (A : Finset I) (R : I→I→Prop) [DecidableRel R]
    (rs : ∀u v,R u v→R v u) (rr : ∀u, ¬ R u u)
    (hne : A.Nonempty) (hd : ∀u∈A, 3 ≤ (A.filter (R u)).card) :
    ∃ l : ℕ, 2≤l ∧ ∃ f : Fin (2*l)→I, Function.Injective f ∧
      (∀i, f i∈A) ∧
      (∀ k (hk:k+1<2*l), R (f ⟨k,by omega⟩) (f ⟨k+1,hk⟩)) ∧
      ∀ s t : Fin (2*l), s.val=2*l-1 → t.val=0 → R (f s) (f t) := by
  classical
  obtain ⟨n,f,hf,hm⟩ := longest_path A R rs hne
  let B := A.filter (R (f 0))
  have hB : 3≤B.card := hd _ (hf.2.1 0)
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := (Finset.two_lt_card.mp (show 2<B.card by omega))
  obtain ⟨i,hi⟩ := hm a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  obtain ⟨j,hj⟩ := hm b (mem_filter.mp hb).1 (mem_filter.mp hb).2
  obtain ⟨k,hk⟩ := hm c (mem_filter.mp hc).1 (mem_filter.mp hc).2
  have hip : i.val ≠ 0 := by
    intro h
    have he : i=0 := Fin.ext h
    exact rr _ (by simpa [← hi,he] using (mem_filter.mp ha).2)
  have hjp : j.val ≠ 0 := by
    intro h
    have he : j=0 := Fin.ext h
    exact rr _ (by simpa [← hj,he] using (mem_filter.mp hb).2)
  have hkp : k.val ≠ 0 := by
    intro h
    have he : k=0 := Fin.ext h
    exact rr _ (by simpa [← hk,he] using (mem_filter.mp hc).2)
  have hij : i≠j := by intro h; exact hab (by simpa [hi,hj] using congrArg f h)
  have hik : i≠k := by intro h; exact hac (by simpa [hi,hk] using congrArg f h)
  have hjk : j≠k := by intro h; exact hbc (by simpa [hj,hk] using congrArg f h)
  have hRi : R (f 0) (f i) := hi ▸ (mem_filter.mp ha).2
  have hRj : R (f 0) (f j) := hj ▸ (mem_filter.mp hb).2
  have hRk : R (f 0) (f k) := hk ▸ (mem_filter.mp hc).2
  have hpair : ∃ p q : Fin (n+1), p.val<q.val ∧ 0<p.val ∧
      p.val%2=q.val%2 ∧ R (f 0) (f p) ∧ R (f 0) (f q) := by
    have ord_pair (p q:Fin (n+1)) (hp:0<p.val)(hq:0<q.val)(hne:p≠q)
        (hpar:p.val%2=q.val%2) (hpR:R (f 0) (f p))(hqR:R (f 0) (f q)) :
        ∃ p q : Fin (n+1), p.val<q.val ∧ 0<p.val ∧
        p.val%2=q.val%2 ∧ R (f 0) (f p) ∧ R (f 0) (f q) := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact ⟨p,q,hlt,hp,hpar,hpR,hqR⟩
      · exact ⟨q,p,hgt,hq,hpar.symm,hqR,hpR⟩
    by_cases h1 : i.val%2=j.val%2
    · exact ord_pair i j (by omega) (by omega) hij h1 hRi hRj
    by_cases h2 : i.val%2=k.val%2
    · exact ord_pair i k (by omega) (by omega) hik h2 hRi hRk
    · exact ord_pair j k (by omega) (by omega) hjk (by omega) hRj hRk
  obtain ⟨p,q,hpq,hp,hpar,hRp,hRq⟩ := hpair
  let l := (q.val-p.val)/2+1
  have hl : 2*l=q.val-p.val+2 := by dsimp [l]; omega
  have hl2 : 2≤l := by omega
  let g : Fin (2*l)→I := fun t =>
    if ht : t.val=0 then f 0 else f ⟨p.val+t.val-1,by omega⟩
  refine ⟨l,hl2,g,?_,?_,?_,?_⟩
  · intro s t h
    by_cases hs:s.val=0 <;> by_cases ht:t.val=0
    · exact Fin.ext (by omega)
    · simp only [g,hs,ht,dite_true,dite_false] at h
      have he := congrArg Fin.val (hf.1 h)
      simp only [Fin.val_zero] at he
      omega
    · simp only [g,hs,ht,dite_true,dite_false] at h
      have he := congrArg Fin.val (hf.1 h)
      simp only [Fin.val_zero] at he
      omega
    · simp only [g,hs,ht,dite_false] at h
      exact Fin.ext (by have he := congrArg Fin.val (hf.1 h); change p.val+s.val-1=p.val+t.val-1 at he; omega)
  · intro i
    unfold g
    split <;> apply hf.2.1
  · intro u hu
    by_cases hz:u=0
    · subst u
      have h1 : g ⟨0,by omega⟩ = f 0 := by rfl
      have h2 : g ⟨1,hu⟩ = f p := by
        dsimp [g]
        congr 1
      exact h1 ▸ h2 ▸ hRp
    · have hstep := hf.2.2 (p.val+u-1) (by omega)
      dsimp [g]
      rw [dite_eq_right hz]
      convert hstep using 2; apply Fin.ext; simp; omega
  · intro s t hs ht
    have hlast : p.val+(2*l-1)-1=q.val := by omega
    unfold g
    rw [dite_eq_right (by omega : s.val ≠ 0),dite_eq_left ht]
    convert rs _ _ hRq using 2
    apply Fin.ext
    change p.val+s.val-1=q.val
    omega

#print axioms exists_even_cycle
end TotalAnnihilation
