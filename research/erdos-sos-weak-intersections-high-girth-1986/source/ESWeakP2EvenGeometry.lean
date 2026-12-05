module
public import ESWeakP2GraphBridge
public import ESWeakP2EvenPredicate
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Push

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical
variable {n : ℕ}

private def CycleOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ (m : ℕ), 2≤m ∧ ∃ a b : Fin m→Fin n, CycPair G a b ∧
    (∀i,a i∈S) ∧ (∀i,b i∈S)

/-- An injective path p(0)..p(l), expressed with natural indices so that
extracting a consecutive segment uses only ordinary integer arithmetic. -/
private def IsPathOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p : ℕ→Fin n) (l : ℕ) :=
  (∀ i≤l, p i∈S) ∧ (∀ i≤l,∀ j≤l, p i=p j→i=j) ∧ (∀i<l,G.Adj (p i) (p (i+1)))

private theorem cycle_of_two_chords {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : ℕ→Fin n} {l i j : ℕ} (hp : IsPathOn G S p l) (hi : 0 < i) (hij : i < j)
    (hj : j ≤ l) (hpar : i % 2 = j % 2) (hai : G.Adj (p 0) (p i)) (haj : G.Adj (p 0) (p j)) : CycleOn G S := by
  let k := (j-i)/2
  have hk : j=i+2*k := by dsimp [k]; omega
  have hk' : 0<k := by omega
  let A (t : Fin (k+1)) := if t.val=0 then 0 else i+2*t.val-1
  let B (t : Fin (k+1)) := i+2*t.val
  have ma (t : Fin (k+1)) : A t≤l := by have ht:=t.isLt; dsimp [A]; split <;> omega
  have mb (t : Fin (k+1)) : B t≤l := by have ht:=t.isLt; dsimp [B]; omega
  refine ⟨k+1,by omega,fun t=>p (A t),fun t=>p (B t),?_,fun t=>hp.1 _ (ma t),fun t=>hp.1 _ (mb t)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro t u he; apply Fin.ext
    have he' := hp.2.1 _ (ma t) _ (ma u) he
    dsimp [A] at he'; split at he' <;> split at he' <;> omega
  · intro t u he; apply Fin.ext
    have he' := hp.2.1 _ (mb t) _ (mb u) he
    dsimp [B] at he'; omega
  · intro t u he
    have he' := hp.2.1 _ (ma t) _ (mb u) he
    dsimp [A,B] at he'; split at he' <;> omega
  · intro t; constructor
    · change G.Adj (p (A t)) (p (B t))
      by_cases ht : t.val=0
      · have ha : A t = 0 := by dsimp only [A]; exact ite_eq_left ht
        have hb : B t = i := by dsimp only [B]; rw [ht] <;> omega
        rw [ha,hb]
        exact hai
      · have hb : B t=A t+1 := by
          dsimp only [A,B]
          rw [ite_eq_right ht]
          omega
        rw [hb]
        apply hp.2.2
        have hh := mb t
        omega
    · change G.Adj (p (B t)) (p (A (finRotate (k+1) t)))
      by_cases ht : t=Fin.last k
      · subst t
        simpa [A,B,finRotate_last,←hk] using haj.symm
      · have hrot := coe_finRotate_of_ne_last ht
        have hnz : (finRotate (k+1) t).val ≠ 0 := by rw [hrot]; omega
        have hbr : A (finRotate (k+1) t)=B t+1 := by
          dsimp only [A,B]
          rw [ite_eq_right hnz,hrot]
          omega
        rw [hbr]
        apply hp.2.2
        have hh := ma (finRotate (k+1) t)
        omega

private theorem path_high_degree {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hne : S.Nonempty) (hdeg : ∀u∈S,2<(S.filter (G.Adj u)).card) : CycleOn G S := by
  classical
  obtain ⟨v,hv⟩:=hne
  let lens := (range (n+1)).filter (fun l=>∃p : ℕ→Fin n, IsPathOn G S p l)
  have he : 0∈lens := by
    apply mem_filter.mpr; refine ⟨mem_range.mpr (by omega),?_⟩
    exact ⟨fun _=>v,fun _ _=>hv,fun _ hi _ hj _=>by omega,fun i hi=>by omega⟩
  let l := lens.max' ⟨0,he⟩
  have hl : l∈lens := lens.max'_mem _
  obtain ⟨p,hp⟩ := (mem_filter.mp hl).2
  have bound : l+1≤n := by
    have hI : Function.Injective (fun i : Fin (l+1)=>p i.val) := by
      intro i j h; apply Fin.ext
      exact hp.2.1 i.val (by omega) j.val (by omega) h
    simpa using Fintype.card_le_of_injective _ hI
  have covered (x : Fin n) (hx : x∈S) (ha : G.Adj (p 0) x) : ∃i≤l,p i=x := by
    by_contra hn
    push Not at hn
    let q : ℕ→Fin n := fun j=>match j with | 0=>x | j+1=>p j
    have hq : IsPathOn G S q (l+1) := by
      refine ⟨?_,?_,?_⟩
      · intro i hi; cases i with
        | zero => exact hx
        | succ i => exact hp.1 i (by omega)
      · intro i hi j hj hij; cases i with
        | zero => cases j with
                  | zero => rfl
                  | succ j => exact False.elim (hn j (by omega) hij.symm)
        | succ i => cases j with
                    | zero => exact False.elim (hn i (by omega) hij)
                    | succ j => exact congrArg Nat.succ (hp.2.1 i (by omega) j (by omega) hij)
      · intro i hi; cases i with
        | zero => exact ha.symm
        | succ i => exact hp.2.2 i (by omega)
    have hin : l+1∈lens := mem_filter.mpr ⟨mem_range.mpr (by omega),q,hq⟩
    have hh : l+1≤l := lens.le_max' _ hin
    omega
  obtain ⟨u,v,w,hu,hv',hw,huv,huw,hvw⟩ := two_lt_card_iff.mp (hdeg _ (hp.1 0 (Nat.zero_le _)))
  obtain ⟨i,hi,hu'⟩ := covered u (mem_filter.mp hu).1 (mem_filter.mp hu).2
  obtain ⟨j,hj,hv''⟩ := covered v (mem_filter.mp hv').1 (mem_filter.mp hv').2
  obtain ⟨k,hk,hw'⟩ := covered w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  subst u; subst v; subst w
  have oi := (mem_filter.mp hu).2; have oj := (mem_filter.mp hv').2; have ok := (mem_filter.mp hw).2
  have aux (a b : ℕ) (ha : a≤l) (hb : b≤l) (oa : G.Adj (p 0) (p a)) (ob : G.Adj (p 0) (p b))
      (hne' : p a≠p b) (hpar : a%2=b%2) : CycleOn G S := by
    have a0 : 0 < a := by
      by_contra h
      have ha0 : a=0 := by omega
      subst a
      exact G.loopless.irrefl _ oa
    have b0 : 0 < b := by
      by_contra h
      have hb0 : b=0 := by omega
      subst b
      exact G.loopless.irrefl _ ob
    rcases lt_or_gt_of_ne (fun h:a=b=>hne' (congrArg p h)) with hab|hab
    · exact cycle_of_two_chords hp a0 hab hb hpar oa ob
    · exact cycle_of_two_chords hp b0 hab ha hpar.symm ob oa
  rcases (show i%2=j%2 ∨ i%2=k%2 ∨ j%2=k%2 by omega) with hh|hh|hh
  · exact aux i j hi hj oi oj huv hh
  · exact aux i k hi hk oi ok huw hh
  · exact aux j k hj hk oj ok hvw hh

private theorem color_of_no_cycle (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ¬CycleOn G S → ColorOn G S 3 := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih hno
  by_cases hne : S.Nonempty
  · obtain ⟨v,hv,dv⟩ : ∃v∈S,(S.filter (G.Adj v)).card≤2 := by
      by_contra hn; push Not at hn; exact hno (path_high_degree hne hn)
    have hn' : ¬CycleOn G (S.erase v) := by
      rintro ⟨m,hm,a,b,hab,ha,hb⟩
      exact hno ⟨m,hm,a,b,hab,fun i=>Finset.mem_of_mem_erase (ha i),fun i=>Finset.mem_of_mem_erase (hb i)⟩
    obtain ⟨c,hc⟩ := ih (S.erase v) (erase_ssubset hv) hn'
    let used := (S.filter (G.Adj v)).image c
    have lt : used.card < (univ : Finset (Fin 3)).card :=
      lt_of_le_of_lt (Finset.card_image_le.trans dv) (by simp)
    obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card lt
    refine ⟨fun z=>if z=v then d else c z,?_⟩
    intro i hi j hj had
    by_cases hiv : i=v <;> by_cases hjv : j=v
    · subst i; subst j; exact False.elim (G.loopless.irrefl _ had)
    · subst i; simp only [ite_eq_right hjv]
      intro eq; apply hd; exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,had⟩,eq.symm⟩
    · subst j; simp only [ite_eq_right hiv]
      intro eq; apply hd; exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,had.symm⟩,eq⟩
    · simp only [ite_eq_right hiv,ite_eq_right hjv]
      exact hc i (mem_erase.mpr ⟨hiv,hi⟩) j (mem_erase.mpr ⟨hjv,hj⟩) had
  · exact ⟨fun _=>0,fun _ hi _ _ _=>False.elim (hne ⟨_,hi⟩)⟩

/-- Any selected graph which has no proper 3-colouring contains an actual
simple even cycle, presented as two interleaved injective lists of distinct vertices. -/
theorem notMem_threeInd_evenCycleIn {G : SimpleGraph (Fin n)} {y : Bits n}
    (h : y∉threeInd G) : EvenCycleIn G y := by
  by_contra hno
  apply h
  apply threeColorable_mask_mem
  apply color_of_no_cycle
  rintro ⟨m,hm,a,b,hab,ha,hb⟩
  exact hno ⟨m,hm,a,b,hab,fun i=>mem_maskSites.mp (ha i),fun i=>mem_maskSites.mp (hb i)⟩

end ErdosSos1986.P2
