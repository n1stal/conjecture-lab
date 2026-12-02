module
public import MPIbalancedChain
public import Mathlib.Data.Fintype.Pi
@[expose] public section
open Finset
namespace MPI

noncomputable def chainExtensions (n k:ℕ):Finset (List (Fin n)):=
  @extensions (Fin n) (chainOrder n k) inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) (chainOrder n k).toLE a b)) univ

lemma mem_chainExtensions (n k:ℕ) (l:List (Fin n)) :
    l∈chainExtensions n k ↔ l.Nodup ∧ l.toFinset=univ ∧
      l.Pairwise (fun a b=>¬(b.val%k=a.val%k ∧ b.val≤a.val)) := by
  exact @mem_extensions (Fin n) (chainOrder n k) inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) (chainOrder n k).toLE a b)) univ l

lemma chain_color_determines (n k:ℕ) (l m:List (Fin n)) (hl:l.Nodup) (hm:m.Nodup)
    (hpl:l.Pairwise (fun a b=>¬(b.val%k=a.val%k ∧ b.val≤a.val)))
    (hpm:m.Pairwise (fun a b=>¬(b.val%k=a.val%k ∧ b.val≤a.val)))
    (hMs:∀u,u∈l↔u∈m)
    (hC:l.map (fun a=>a.val%k)=m.map (fun a=>a.val%k)) : l=m := by
  induction l generalizing m with
  | nil=>cases m <;> simp_all
  | cons a l ih=>
    cases m with
    | nil=>simp at hC
    | cons b m=>
      simp only [List.map_cons,List.cons.injEq] at hC
      obtain ⟨haN,hlN⟩:=List.nodup_cons.mp hl
      obtain ⟨hbN,hmN⟩:=List.nodup_cons.mp hm
      obtain ⟨haP,hlP⟩:=List.pairwise_cons.mp hpl
      obtain ⟨hbP,hmP⟩:=List.pairwise_cons.mp hpm
      have hab:a=b:=by
        by_contra hne
        have hal:a∈m:=by
          have h: a∈b::m := (hMs a).mp (by simp)
          simpa [hne] using h
        have hbl:b∈l:=by
          have h: b∈a::l := (hMs b).mpr (by simp)
          simpa [Ne.symm hne] using h
        have hb:=haP b hbl
        have ha:=hbP a hal
        exact (not_le_of_gt (Nat.lt_of_not_ge (fun h=>hb ⟨hC.1.symm,h⟩)))
          (Nat.le_of_lt (Nat.lt_of_not_ge (fun h=>ha ⟨hC.1,h⟩)))
      subst b
      congr 1
      apply ih m hlN hmN hlP hmP _ hC.2
      intro u
      by_cases he:u=a
      · subst u
        simp [haN,hbN]
      · simpa [he] using hMs u

def chainEncode (n k:ℕ) (hk:0<k) (l:List (Fin n)) (i:Fin n):Fin k :=
  match l[i.val]? with
  | none => ⟨0,hk⟩
  | some v => ⟨v.val%k,Nat.mod_lt _ hk⟩

lemma chain_count_upper (n k:ℕ) (hk:0<k) :
    countFor n (chainOrder n k)≤k^n := by
  classical
  have h:=Finset.card_le_card_of_injOn (chainEncode n k hk)
    (s:=chainExtensions n k) (t:=(univ:Finset (Fin n→Fin k)))
    (fun _ _=>mem_univ _)
    (by
      intro l hl m hm he
      obtain ⟨hlN,hlSet,hlP⟩:=(mem_chainExtensions n k l).mp hl
      obtain ⟨hmN,hmSet,hmP⟩:=(mem_chainExtensions n k m).mp hm
      have hlenL:l.length=n:=by rw [←List.toFinset_card_of_nodup hlN,hlSet,card_univ,Fintype.card_fin]
      have hlenM:m.length=n:=by rw [←List.toFinset_card_of_nodup hmN,hmSet,card_univ,Fintype.card_fin]
      apply chain_color_determines n k l m hlN hmN hlP hmP
      · intro u
        rw [←List.mem_toFinset,←List.mem_toFinset,hlSet,hmSet]
      · apply List.ext_getElem
        · simp [hlenL,hlenM]
        · intro i hi hj
          have hi':i<n:=by simpa [hlenL] using hi
          have hLi:i<l.length:=by omega
          have hMi:i<m.length:=by omega
          have hh:=congrFun he ⟨i,hi'⟩
          have hhR:=congrArg Fin.val hh
          simp only [chainEncode,List.getElem?_eq_getElem hLi,List.getElem?_eq_getElem hMi] at hhR
          simp only [List.getElem_map]
          exact hhR)
  change (chainExtensions n k).card≤k^n
  simpa [Fintype.card_fun] using h
end MPI
