module

public import WordTrie
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
namespace Pancake
/-- Compact certificate table. Its indexing algorithm need not be trusted:
the verifier checks every admissible word, independently of how the value is stored. -/
def wordCount (l:List (Fin 5)):ℕ:=
  l.length.factorial / ((l.count 0).factorial * (l.count 1).factorial *
    (l.count 2).factorial * (l.count 3).factorial * (l.count 4).factorial)

def wordRank (todo:List (Fin 5)) : List (Fin 5)→ℕ
| []=>0
| a::l=>
  (((todo.eraseDups.filter (fun d=>d.val<a.val)).map fun d=>wordCount (todo.erase d)).sum) +
    wordRank (todo.erase a) l

def packedVal (todo:List (Fin 5)) (bits data:ℕ) (w:List (Fin 5)):ℕ:=
  (data / (2^(bits*wordRank todo w))) % 2^bits

def alphaRank : List (Fin 5)→ℕ
| []=>0
| a::l=>4^(l.length)*(a.val-1)+alphaRank l

def alphaVal (bits data:ℕ) (w:List (Fin 5)):ℕ:=(data / (2^(bits*alphaRank w))) % 2^bits

def wordMask : List (Fin 5)→ℕ
| []=>0
| a::l=>(if a=0 then 0 else 1)+2*wordMask l

def chargeCode : List (Fin 5)→ℕ
| []=>0
| a::l=>if a=0 then chargeCode l else a.val+5*chargeCode l

def maskVal (bits:ℕ) (buckets:ℕ→ℕ) (w:List (Fin 5)):ℕ :=
  (Nat.shiftRight (buckets (chargeCode w)) (bits*wordMask w)) % 2^bits

def packedResidual (n t:ℕ) (val:List (Fin 5)→ℕ) (w:List (Fin 5)):Bool:=
  (0<val w) && (((List.range n).map fun k=>weightA (prefixA (k+1) w)*val (flipA (k+1) w)).sum ≤
    (n*100000000-t)*val w)

def checkPacked (n t:ℕ) (val:List (Fin 5)→ℕ) : ℕ→List (Fin 5)→List (Fin 5)→Bool
| 0,todo,pref=>todo.isEmpty && packedResidual n t val pref.reverse
| fuel+1,todo,pref=>todo.eraseDups.all fun d=>checkPacked n t val fuel (todo.erase d) (d::pref)

def checkAlphaPacked (n t:ℕ) (val:List (Fin 5)→ℕ) : ℕ→List (Fin 5)→Bool
| 0,pref=>packedResidual n t val pref.reverse
| fuel+1,pref=>[1,2,3,4].all fun d=>checkAlphaPacked n t val fuel (d::pref)

theorem checkPacked_correct (n t:ℕ) (val:List (Fin 5)→ℕ) (fuel:ℕ) (todo pref w:List (Fin 5))
    (hn:w.length=fuel) (hp:w.Perm todo) (h:checkPacked n t val fuel todo pref=true):
    packedResidual n t val (pref.reverse++w)=true:=by
  induction fuel generalizing todo pref w with
  | zero =>
    have hw:w=[]:=List.length_eq_zero_iff.mp hn
    subst w
    simp only[checkPacked,Bool.and_eq_true_iff] at h
    simpa using h.2
  | succ fuel ih=>
    cases w with
    | nil=>simp at hn
    | cons d w=>
      have hm:d∈todo:=hp.mem_iff.mp (by simp)
      have ha:checkPacked n t val fuel (todo.erase d) (d::pref)=true :=by
        apply List.all_eq_true.mp h d
        simpa using hm
      have hperm:w.Perm (todo.erase d):=by simpa using hp.erase d
      simpa[List.reverse_cons,List.append_assoc] using ih (todo.erase d) (d::pref) w (by simpa using hn) hperm ha

theorem checkAlphaPacked_correct (n t:ℕ) (val:List (Fin 5)→ℕ) (fuel:ℕ) (pref w:List (Fin 5))
    (hn:w.length=fuel) (hNZ:∀d∈w,d≠0) (h:checkAlphaPacked n t val fuel pref=true):
    packedResidual n t val (pref.reverse++w)=true:=by
  induction fuel generalizing pref w with
  | zero=>
    have hw:w=[]:=List.length_eq_zero_iff.mp hn
    subst w
    simpa[checkAlphaPacked] using h
  | succ fuel ih=>
    cases w with
    | nil=>simp at hn
    | cons d w=>
      have hd:d≠0:=hNZ d (by simp)
      have hmem:d∈([1,2,3,4]:List (Fin 5)):=by
        have hc:∀d:Fin 5,d≠0→d∈([1,2,3,4]:List (Fin 5)):=by decide
        exact hc d hd
      have ha:checkAlphaPacked n t val fuel (d::pref)=true:=List.all_eq_true.mp h d hmem
      simpa[List.reverse_cons,List.append_assoc] using ih (d::pref) w (by simpa using hn) (fun a ha=>hNZ a (by simp[ha])) ha

theorem packed_correct (n t:ℕ) (val:List (Fin 5)→ℕ) (todo w:List (Fin 5))
    (hn:w.length=n) (hp:w.Perm todo) (h:checkPacked n t val n todo []=true):
    0<val w ∧ ((List.range n).map fun k=>weightA (prefixA (k+1) w)*val (flipA (k+1) w)).sum
      ≤(n*100000000-t)*val w:=by
  have he:=checkPacked_correct n t val n todo [] w hn hp h
  simp[packedResidual] at he
  exact ⟨of_decide_eq_true he.1,of_decide_eq_true he.2⟩

theorem alpha_packed_correct (n t:ℕ) (val:List (Fin 5)→ℕ) (w:List (Fin 5))
    (hn:w.length=n) (hNZ:∀d∈w,d≠0) (h:checkAlphaPacked n t val n []=true):
    0<val w ∧ ((List.range n).map fun k=>weightA (prefixA (k+1) w)*val (flipA (k+1) w)).sum
      ≤(n*100000000-t)*val w:=by
  have he:=checkAlphaPacked_correct n t val n [] w hn hNZ h
  simp[packedResidual] at he
  exact ⟨of_decide_eq_true he.1,of_decide_eq_true he.2⟩
end Pancake
