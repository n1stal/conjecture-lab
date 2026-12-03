module
public import TernaryProbability
public import Mathlib.Basic.Complex.BigOperators
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
variable {X Y C X' Y' C':Type}[Fintype C][Fintype C']
def amplitude {m n:ℕ}(psi:Fin m→Fin n→ℂ)(A:Fin m→Fin m→ℂ)(B:Fin n→Fin n→ℂ)(u:Fin m)(v:Fin n):ℝ:=
  Complex.normSq (∑s,∑t,psi s t*star (A u s)*star (B v t))
/-- Physical finite-dimensional projective strategy with arbitrary grouping
of an orthonormal basis into the reported output alphabet. In particular
a reported outcome may have a zero projector, or a deterministic identity. -/
def represented (m n:ℕ)(p:Beh X Y C):Prop:=
  ∃psi:Fin m→Fin n→ℂ,
  ∃A:X→Fin m→Fin m→ℂ,∃B:Y→Fin n→Fin n→ℂ,
  ∃La:X→Fin m→C,∃Lb:Y→Fin n→C,
  (∑s,∑t,Complex.normSq (psi s t))=1 ∧
  (∀i a b,(∑s,star (A i a s)*A i b s)=if a=b then 1 else 0) ∧
  (∀j a b,(∑s,star (B j a s)*B j b s)=if a=b then 1 else 0) ∧
  (∀i j c d,p i j c d=group (amplitude psi (A i) (B j)) (La i) (Lb j) c d)
def finiteQuantum (p:Beh X Y C):Prop:=normalised p∧∃m n:ℕ,represented m n p
def ququart (p:Beh X Y C):Prop:=normalised p∧represented 4 4 p
omit [Fintype C'] in
theorem push_rep {m n:ℕ}(p:Beh X Y C)(x:X'→X)(y:Y'→Y)(a:X'→C→C')(b:Y'→C→C')
    (h:represented m n p):represented m n (push p x y a b):=by
  obtain ⟨psi,A,B,La,Lb,t,Ao,Bo,H⟩:=h
  refine ⟨psi,A∘x,B∘y,fun i=>a i∘La (x i),fun j=>b j∘Lb (y j),t,
    fun i=>Ao (x i),fun j=>Bo (y j),?_⟩
  intro i j c d
  unfold push
  have e:p (x i) (y j)=group (amplitude psi (A (x i)) (B (y j))) (La (x i)) (Lb (y j)):=by
    funext u v;exact H _ _ _ _
  rw[e,group_comp]
  rfl
omit [Fintype C'] in
theorem pad_ququart (p:Beh X Y C)(x:X)(y:Y)(h:ququart p):ququart (pad p x y):=by
  exact ⟨push_normal _ _ _ _ _ h.1,push_rep _ _ _ _ _ h.2⟩
omit [Fintype C'] in
theorem diag_bounds (p:Beh X Y C)(h:normalised p)(e:X×Y):0≤diagZ p e∧diagZ p e≤1:=by
  constructor
  · exact Finset.sum_nonneg (fun c _=>h.1 e.1 e.2 c c)
  · calc
      diagZ p e≤∑c,∑d,p e.1 e.2 c d:=Finset.sum_le_sum
        (fun c _=>Finset.single_le_sum (fun d _=>h.1 e.1 e.2 c d) (Finset.mem_univ c))
      _=1:=h.2 _ _
section Score
variable [Fintype X][Fintype Y] {V:Type}
omit [Fintype C'] in
theorem probability_upper (D:Shape X Y V)(p:Beh X Y C)(h:normalised p):
    scoreMap (realW D.w) (diagZ p)≤(posCount D.w:ℝ):=by
  classical
  rw[score_eval]
  unfold posCount
  simp only[Nat.cast_sum]
  apply Finset.sum_le_sum;intro e _
  have q:=diag_bounds p h e
  rcases D.signs e with z|z|z <;>simp[realW,z] <;>linarith
omit [Fintype C'] in
theorem pad_score (D:Shape X Y V)(p:Beh X Y C)(x:X)(y:Y)(h:normalised p):
    scoreMap (realW (liftW D)) (diagZ (pad p x y))=scoreMap (realW D.w) (diagZ p)+1:=by
  classical
  rw[score_eval,score_eval]
  simp only[Fintype.sum_prod_type,Fintype.sum_option]
  have old(i:X)(j:Y):realW (liftW D) (some i,some j)*diagZ (pad p x y) (some i,some j)=
    realW D.w (i,j)*diagZ p (i,j):=by rw[pad_diag_old];rfl
  have A(i:X):realW (liftW D) (some i,none)*diagZ (pad p x y) (some i,none)=0:=by rw[pad_diag_A,mul_zero]
  have B(j:Y):realW (liftW D) (none,some j)*diagZ (pad p x y) (none,some j)=0:=by rw[pad_diag_B,mul_zero]
  have dd:realW (liftW D) (none,none)*diagZ (pad p x y) (none,none)=1:=by rw[pad_diag_new p x y h];norm_num[realW,liftW]
  simp only[old,A,B,dd,Finset.sum_const_zero,zero_add,add_zero]
  ring
end Score
end
end InfiniteEquality
