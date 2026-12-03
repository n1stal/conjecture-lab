module
public import QuantumInstance
public import Mathlib.Basic.Complex.BigOperators
@[expose] public section
namespace HLSmells
open scoped BigOperators ComplexConjugate
noncomputable section
abbrev CVec:=O→ℂ
def cdot (u v:CVec):ℂ:=∑s,(star (u s))*v s
def cx (v:Vec):CVec:=fun i=>(v i:ℂ)
theorem cdot_cx (v w:Vec):cdot (cx v) (cx w)=(dp v w:ℂ):=by
  simp only [cdot,cx,Complex.star_def,Complex.conj_ofReal,dp,Complex.ofReal_sum,Complex.ofReal_mul]
def cborn (psi:O→O→ℂ) (A B:O→CVec) (c d:O):ℝ:=
  Complex.normSq (∑i:O,∑j:O,psi i j*star (A c i)*star (B d j))
theorem cborn_cx (A B:O→Vec) (c d:O):
  cborn (fun i j=>(unitBell i j:ℂ)) (fun c=>cx (A c)) (fun d=>cx (B d)) c d =physBorn A B c d:=by
  simp only [cborn,cx,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sum,
    Complex.normSq_ofReal,physBorn,pow_two]
/-- Four complex local dimensions, a normalized pure bipartite state, a full orthonormal
basis on each side at every input, and the squared absolute value of each actual Born amplitude. -/
def complexProjective4 (p:Behavior):Prop:=
  ∃ psi:O→O→ℂ,∃ A B:I→O→CVec,
  (∑i:O,∑j:O,Complex.normSq (psi i j))=1 ∧
  (∀i c d,cdot (A i c) (A i d)=if c=d then 1 else 0) ∧
  (∀j c d,cdot (B j c) (B j d)=if c=d then 1 else 0) ∧
  (∀i j c d,p i j c d=cborn psi (A i) (B j) c d)
theorem pstar_quantum:complexProjective4 pstar:=by
  refine ⟨fun i j=>(unitBell i j:ℂ),fun i c=>cx (basis (aliceRay i) c),
    fun j d=>cx (basis (bobRay j) d),?_,?_,?_,?_⟩
  · simpa only [Complex.normSq_ofReal,←pow_two] using unitBell_normalized
  · intro i c d
    rw [cdot_cx,basis_orthonormal _ (alice_pos i)]
    by_cases he:c=d <;> simp [he]
  · intro j c d
    rw [cdot_cx,basis_orthonormal _ (bob_pos j)]
    by_cases he:c=d <;>simp [he]
  · intro i j c d
    rw [cborn_cx]
    exact pstar_physical.2.2.2 i j c d
#print axioms pstar_quantum
end
end HLSmells
