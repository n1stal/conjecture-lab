module
public import PRPalomarDefinitions
public import PRSolution
@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace AllPartialPR

/-- Exact correspondence of a proof-free statement wire with a canonical
Boolean query and both returned-bit output entries. -/
def canonicalPalomarWire (w : Statement.RawWire) : RawWire :=
  ⟨w.1,w.2.1,w.2.2⟩

theorem rawCount_palomar_bridge (a b:Statement.RawWire) (x y:Bool) :
    Statement.rawCount a b x y =
      rawCount (canonicalPalomarWire a) (canonicalPalomarWire b) x y := rfl

theorem onePR_palomar_bridge {X Y:Type} {P:X→Y→Bool→Bool→ℝ}
    (h:Statement.OnePR P) : OnePR P := by
  obtain ⟨K,w,a,b,hw,hs,hp⟩:=h
  refine ⟨K,w,fun k x=>canonicalPalomarWire (a k x),
    fun k y=>canonicalPalomarWire (b k y),hw,hs,?_⟩
  intro x y u v
  simpa only [rawCount_palomar_bridge] using hp x y u v

/-- Erase only the already-proved unit-length field; keep coordinates. -/
def erasePalomar2 (v:Vec2) : Statement.Vec2 := (v.x,v.y)

def erasePalomar3 (v:Vec3) : Statement.Vec3 := (v.x,v.y,v.z)

theorem azimuth_palomar_bridge (m j:ℕ) :
    Statement.azimuth m j = erasePalomar2 (azimuth m j) := by
  unfold Statement.azimuth azimuth
  split_ifs <;> rfl

theorem rowDir_palomar_bridge (q:ℝ)(N m r j:ℕ)(alice:Bool) :
    Statement.rowDir q N m r j alice =
      erasePalomar3 (rowDir q N m r j alice) := by
  unfold Statement.rowDir rowDir
  rw [azimuth_palomar_bridge] <;> rfl

theorem aDir_palomar_bridge (q:ℝ)(N m:ℕ)(x:AInput N (2*m)) :
    Statement.aDir q N m x = erasePalomar3 (aDir q N m x) :=
  rowDir_palomar_bridge q N m (2*x.1.val) x.2.val true

theorem bDir_palomar_bridge (q:ℝ)(N m:ℕ)(y:BInput N (2*m)) :
    Statement.bDir q N m y = erasePalomar3 (bDir q N m y) := by
  cases y with
  | none => rfl
  | some z =>
    exact rowDir_palomar_bridge q N m (2*z.1.val+1) z.2.val false

/-- Compare only the natural-valued indices in the independent statement
to avoid elaborator-generated proofs of finite numeral instances. -/
theorem pauli_palomar_bridge (x:Vec3)(a:Bool)(i j:Fin 2) :
    Statement.pauliProj (erasePalomar3 x) a i j =
      pauliProj x a i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Statement.pauliProj,pauliProj,Statement.signR,signR,erasePalomar3] <;> norm_num

theorem ket_palomar_bridge (q:ℝ)(i j:Fin 2) :
    Statement.ket q i j = ket q i j := by
  fin_cases i <;> fin_cases j <;> simp [Statement.ket,ket] <;> norm_num

/-- Literal complex expectations, not just the computed scalar expression,
agree after erasing the unit-length proof fields. -/
theorem Born_palomar_bridge (q:ℝ)(x y:Vec3)(a b:Bool) :
    Statement.Born q (erasePalomar3 x) (erasePalomar3 y) a b =
      Born q x y a b := by
  unfold Statement.Born Born
  simp_rw [ket_palomar_bridge,pauli_palomar_bridge]

theorem target_palomar_bridge (q:ℝ)(N m:ℕ) :
    Statement.target q N m = target q N m := by
  funext x y o p
  unfold Statement.target target
  rw [aDir_palomar_bridge,bDir_palomar_bridge] <;>
    exact Born_palomar_bridge q (aDir q N m x) (bDir q N m y) o p

end AllPartialPR

namespace AllPartialPR

/-- Gisin 2007, Section III.C item 2. For every 0<q<1 there exist
finite actual binary projective measurement sets on the normalized
Schmidt state whose full Born table cannot be simulated by shared
randomness and at most one PR box without communication. -/
theorem palomar_main_result (q:ℝ)(hq:0<q)(h1:q<1) :
    ∃ N m:ℕ,0<N∧0<m∧¬Statement.OnePR (Statement.target q N m) := by
  obtain ⟨N,m,hN,hm,hn⟩:=all_partial_no_one_PR q hq h1
  refine ⟨N,m,hN,hm,?_⟩
  intro h
  apply hn
  rw [←target_palomar_bridge]
  exact onePR_palomar_bridge h

#print axioms palomar_main_result
end AllPartialPR
