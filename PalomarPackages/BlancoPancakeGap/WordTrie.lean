module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section
namespace Pancake
/-- Fixed-arity tree storing a positive integer indexed by charge word.
Absent branches carry 0, so no missing witness can pass verification. -/
inductive WordTrie
| nil
| leaf (v:ℕ)
| node (a b c d e:WordTrie)
deriving Inhabited

def WordTrie.child (t:WordTrie) (d:Fin 5):WordTrie :=
  match t with
  | .node a b c d' e => if d.val=0 then a else if d.val=1 then b else if d.val=2 then c else if d.val=3 then d' else e
  | _ => .nil

def WordTrie.lookup (t:WordTrie) : List (Fin 5)→ℕ
| [] => match t with | .leaf v => v | _ => 0
| d::w => (t.child d).lookup w

def flipA (k:ℕ) (w:List (Fin 5)):List (Fin 5):=(w.take k).reverse++w.drop k

def prefixA (k:ℕ) (w:List (Fin 5)):ℕ:=((w.take k).map Fin.val).sum%5

def weightA (c:ℕ):ℕ:=if c=0 then 100000000 else if c=1 ∨ c=4 then 30901700 else 80901700

def residualCheck (n t:ℕ) (root:WordTrie) (w:List (Fin 5)):Bool :=
  (0 < root.lookup w) && (((List.range n).map fun k=>weightA (prefixA (k+1) w)*root.lookup (flipA (k+1) w)).sum ≤
    (n*100000000-t)*root.lookup w)

/-- Traverse all distinct arrangements of `todo`, extending reversed prefix. -/
def checkRest (n t:ℕ) (root:WordTrie) : ℕ → List (Fin 5) → List (Fin 5) → Bool
| 0,todo,pref => todo.isEmpty && residualCheck n t root pref.reverse
| fuel+1,todo,pref => todo.eraseDups.all fun d => checkRest n t root fuel (todo.erase d) (d::pref)

theorem checkRest_correct (n t:ℕ) (root:WordTrie) (fuel:ℕ) (todo pref w:List (Fin 5))
    (hn:w.length=fuel) (hp:w.Perm todo) (h:checkRest n t root fuel todo pref=true) :
    residualCheck n t root (pref.reverse++w)=true := by
  induction fuel generalizing todo pref w with
  | zero =>
    have hw:w=[]:=List.length_eq_zero_iff.mp hn
    subst w
    simp only [checkRest, Bool.and_eq_true_iff] at h
    simpa using h.2
  | succ fuel ih =>
    cases w with
    | nil => simp at hn
    | cons d w =>
      have hm:d∈todo:=hp.mem_iff.mp (by simp)
      have ha : checkRest n t root fuel (todo.erase d) (d::pref)=true := by
        apply List.all_eq_true.mp h d
        simpa using hm
      have hperm:w.Perm (todo.erase d) := by
        have he:=hp.erase d
        simpa using he
      have hi:=ih (todo.erase d) (d::pref) w (by simpa using hn) hperm ha
      simpa [List.reverse_cons,List.append_assoc] using hi

def verifyTrie (n t:ℕ) (todo:List (Fin 5)) (root:WordTrie):Bool :=
  checkRest n t root n todo []

theorem verifyTrie_correct (n t:ℕ) (todo:List (Fin 5)) (root:WordTrie)
    (w:List (Fin 5)) (hn:w.length=n) (hp:w.Perm todo) (h:verifyTrie n t todo root=true):
    0<root.lookup w ∧
      ((List.range n).map fun k=>weightA (prefixA (k+1) w)*root.lookup (flipA (k+1) w)).sum
        ≤(n*100000000-t)*root.lookup w := by
  have he:=checkRest_correct n t root n todo [] w hn hp h
  simp [residualCheck] at he
  exact ⟨of_decide_eq_true he.1,of_decide_eq_true he.2⟩
def checkAlphabet (n t:ℕ) (root:WordTrie) : ℕ→List (Fin 5)→Bool
| 0,pref=>residualCheck n t root pref.reverse
| fuel+1,pref=>
  [1,2,3,4].all fun d=>checkAlphabet n t root fuel (d::pref)

theorem checkAlphabet_correct (n t:ℕ) (root:WordTrie) (fuel:ℕ) (pref w:List (Fin 5))
    (hn:w.length=fuel) (hNZ:∀d∈w,d≠0) (h:checkAlphabet n t root fuel pref=true):
    residualCheck n t root (pref.reverse++w)=true:=by
  induction fuel generalizing pref w with
  | zero=>
    have hw:w=[]:=List.length_eq_zero_iff.mp hn
    subst w
    simpa[checkAlphabet] using h
  | succ fuel ih=>
    cases w with
    | nil=>simp at hn
    | cons d w=>
      have hd:d≠0:=hNZ d (by simp)
      have hmem:d∈([1,2,3,4]:List (Fin 5)):=by
        have hc:∀d:Fin 5,d≠0→d∈([1,2,3,4]:List (Fin 5)):=by decide
        exact hc d hd
      have ha:checkAlphabet n t root fuel (d::pref)=true:=List.all_eq_true.mp h d hmem
      have hi:=ih (d::pref) w (by simpa using hn) (fun a ha=>hNZ a (by simp[ha])) ha
      simpa[List.reverse_cons,List.append_assoc] using hi

theorem verifyAlphabet_correct (n t:ℕ) (root:WordTrie) (w:List (Fin 5)) (hn:w.length=n)
    (hNZ:∀d∈w,d≠0) (h:checkAlphabet n t root n []=true):
    0<root.lookup w ∧
      ((List.range n).map fun k=>weightA (prefixA (k+1) w)*root.lookup (flipA (k+1) w)).sum
        ≤(n*100000000-t)*root.lookup w :=by
  have he:=checkAlphabet_correct n t root n [] w hn hNZ h
  simp[residualCheck] at he
  exact ⟨of_decide_eq_true he.1,of_decide_eq_true he.2⟩
end Pancake
