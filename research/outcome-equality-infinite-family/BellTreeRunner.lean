module
public import BellTrees
@[expose] public section
namespace BellOrdinary
set_option maxRecDepth 10000
set_option maxHeartbeats 0
abbrev I := Fin 10
abbrev O := Fin 4
abbrev W := Fin 960
def out (a : Nat) (i : I) : O := ⟨(a >>> (2*i.val))%4, Nat.mod_lt _ (by decide)⟩
def aw (s : Nat) := (key s) % (2^20)
def bw (s : Nat) := (key s) >>> 20
def asgA (s : Nat) := out (aw s)
def asgB (s : Nat) := out (bw s)
def tab (x y:I) (a b:O) : Nat := funT (16*(10*x.val+y.val)+4*a.val+b.val)
def xorL (l : List Nat) := l.foldr (· ^^^ ·) 0
def grid (w : I → I → Nat) := xorL (List.ofFn fun x => xorL (List.ofFn (w x)))
def stage (s : Nat) : Nat := grid (fun x y => tab x y (asgA s x) (asgB s y))
def unitTest (s : Nat) : Bool := stage s == 2^s
def blockTest (s t : Nat) : Bool := (List.range t).all fun i => unitTest (s+i)

end BellOrdinary


