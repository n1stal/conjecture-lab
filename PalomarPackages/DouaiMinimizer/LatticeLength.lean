module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
namespace DouaiSharp
open Finset
/-- Actual lattice length of a segment of lattice points. -/
def latticeLength {n:ℕ} (u v:Fin n→ℤ):ℕ := univ.gcd (fun j=>(u j-v j).natAbs)
theorem length_pos {n:ℕ} {u v:Fin n→ℤ} (h:u≠v):0<latticeLength u v:=by
  by_contra! h0
  have he:latticeLength u v=0:=by omega
  have hz:=gcd_eq_zero_iff.mp he
  apply h;funext j
  have hh:=hz j (mem_univ _)
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hh)
theorem even_length {n:ℕ} {u v:Fin n→ℤ} (h:∀j,(u j:ZMod 2)=v j) :
    2∣latticeLength u v:=by
  apply dvd_gcd_iff.mpr;intro j _
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp (h j).symm

end DouaiSharp
