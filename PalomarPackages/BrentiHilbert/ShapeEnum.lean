module
public import Geometry

@[expose] public section
open Finset
namespace BrentiHilbert

def enumLists : ℕ→ℕ→List (List ℕ)
  | 0,n => if n=0 then [[]] else []
  | k+1,n => if n=0 then [[]] else
      (List.range n).flatMap fun a => (enumLists k (n-(a+1))).map ((a+1)::·)

theorem enumLists_complete (w:List ℕ) (k n:ℕ)
    (hpos:∀ a∈w,0<a) (hs:w.sum=n) (hl:w.length≤k) :
    w∈enumLists k n := by
  induction k generalizing w n with
  | zero =>
    have he:w=[]:=List.length_eq_zero_iff.mp (by omega)
    subst w
    simp at hs
    subst n
    simp [enumLists]
  | succ k ih =>
    cases w with
    | nil =>
      simp at hs
      subst n
      simp [enumLists]
    | cons a t =>
      have ha:0<a:=hpos a (by simp)
      have hsm: a+t.sum=n:=by simpa using hs
      have hne:n≠0:=by omega
      rw [enumLists,ite_eq_right hne,List.mem_flatMap]
      refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
      rw [List.mem_map]
      refine ⟨t,ih t _ (fun b hb=>hpos b (List.mem_cons_of_mem _ hb)) (by omega) (by simp at hl;omega),?_⟩
      simp
      omega

theorem length_le_sum_pos (w:List ℕ) (hpos:∀a∈w,0<a) :
    w.length≤w.sum := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha:=hpos a (by simp)
    have ht:=ih (fun b hb=>hpos b (List.mem_cons_of_mem _ hb))
    simp
    omega

def smallLower (n:ℕ) (w:List ℕ) : Prop :=
  let s:=YoungDiagram.cellsOfRowLens w
  let dr:=(s.filter (fun c=>c.1≠0)).card
  let dc:=(s.filter (fun c=>c.2≠0)).card
  w.Pairwise (·≥·) → 2≤dr → 2≤dc → n*(n-3)≤2*countFuel n s

instance (n:ℕ) (w:List ℕ) : Decidable (smallLower n w) := by unfold smallLower; infer_instance

end BrentiHilbert
