module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import NPBad
@[expose] public section
namespace PureMulti
open Matrix

def npBlockTable : Fin 6 → Fin 18 → ZMod 3 :=
  ![![1,0,1,0,0,0,1,0,0,0,1,0,1,0,1,0,0,0],
    ![0,1,0,1,0,0,0,1,0,0,0,1,0,1,0,1,0,0],
    ![0,0,0,0,0,0,1,0,1,0,2,1,0,1,1,0,1,0],
    ![0,0,0,0,0,0,0,2,0,1,2,0,1,2,0,2,0,1],
    ![0,0,1,0,1,0,0,1,0,0,0,1,0,0,1,1,1,0],
    ![0,0,0,1,0,1,2,1,0,0,2,1,0,0,1,0,0,1]]

def npBlock (i : Fin 9) : Matrix (Fin 6) (Fin 2) (ZMod 3) :=
  fun a b => npBlockTable a ⟨2*i.val+b.val, by omega⟩

def npRestriction (S : Finset (Fin 9)) : Matrix (Fin 6) (S × Fin 2) (ZMod 3) :=
  fun a ib => npBlock ib.1 a ib.2

def npTripleChoice (i j k : Fin 9) (r : Fin 3) : Fin 9 := ![i,j,k] r

def npTripleIndex (c : Fin 6) : Fin 3 × Fin 2 := (⟨c.val/2, by omega⟩, ⟨c.val%2, by omega⟩)

def npTriple (i j k : Fin 9) : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  fun a c => npBlock (npTripleChoice i j k (npTripleIndex c).1) a (npTripleIndex c).2

end PureMulti
