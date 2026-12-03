module
public import SettingTransport
public import SettingLines
public import SettingPairs
@[expose] public section
namespace SettingSharp
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000

def cutoff (X A:ℕ):ℕ:=A^X-X*(A-1)

theorem binary_all (x a:ℕ):
    ∃ p:Beh (Fin (x+2)) (Fin (cutoff (x+2) (a+2))) (Fin (a+2)) Bool,
      RealQuantum p∧¬Local p∧∀y:Fin (cutoff (x+2) (a+2)),Local (restrict y p):=by
  cases x with
  | zero =>
    obtain ⟨p,hq,hn,hd⟩:=sharp_of_double (Pairs.form a) (Pairs.laws a) (Pairs.double a) (Pairs.other a)
    have size:cutoff (0+2) (a+2)=Fintype.card (Pairs.Y a):=by
      rw[Pairs.exact_count]
      simp[cutoff,show a+2-1=a+1 by omega]
    let e:Fin (cutoff (0+2) (a+2))≃Pairs.Y a:=(finCongr size).trans (Fintype.equivFin _).symm
    exact reindex_sharp e p hq hn hd
  | succ n =>
    obtain ⟨p,hq,hn,hd⟩:=sharp_of_double (cellForm (Lines.cells n a)) (Lines.laws n a) (Lines.double n a) (Lines.other n a)
    have size:cutoff (n.succ+2) (a+2)=Fintype.card (Lines.Y n a):=by
      rw[Lines.exact_count]
      simp[cutoff,show n.succ+2=n+3 by omega,show a+2-1=a+1 by omega]
    let e:Fin (cutoff (n.succ+2) (a+2))≃Lines.Y n a:=(finCongr size).trans (Fintype.equivFin _).symm
    exact reindex_sharp e p hq hn hd

/-- Complete affirmative answer to the quantum-sharpness question following
Theorem 1 of Cruzeiro--Gisin, arXiv:2611.37893v1. For EVERY X,A,B≥2 the
exact K=A^X−X(A−1) Bob cutoff is necessary already for finite-dimensional
tensor-product quantum behaviors. Each deletion, and hence every strict
subset of Bob settings, has an ordinary finite local hidden-variable model. -/
theorem quantum_cutoff_sharp (X A B:ℕ)(hx:2≤X)(ha:2≤A)(hb:2≤B):
    ∃ p:Beh (Fin X) (Fin (cutoff X A)) (Fin A) (Fin B),
      RealQuantum p ∧ ¬Local p ∧
      (∀ y:Fin (cutoff X A),Local (restrict y p)) ∧
      (∀ S:Set (Fin (cutoff X A)),S≠Set.univ→
          Local (fun x (y:S) a b=>p x y.val a b)):=by
  classical
  obtain ⟨x,rfl⟩:∃x:ℕ,X=x+2:=⟨X-2,by omega⟩
  obtain ⟨a,rfl⟩:∃a:ℕ,A=a+2:=⟨A-2,by omega⟩
  obtain ⟨b,rfl⟩:∃b:ℕ,B=b+2:=⟨B-2,by omega⟩
  obtain ⟨p,hq,hn,hd⟩:=binary_all x a
  obtain ⟨q,qq,qn,qd⟩:=inflate_sharp b p hq hn hd
  refine ⟨q,qq,qn,qd,?_⟩
  intro S hS
  obtain ⟨y,hy⟩:∃y:Fin (cutoff (x+2) (a+2)),y∉S:=by
    by_contra h
    apply hS
    ext y
    simp
    by_contra hn
    exact h ⟨y,hn⟩
  exact sectionLocal q S y hy (qd y)
#print axioms quantum_cutoff_sharp
end
end SettingSharp
