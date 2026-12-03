module
public import InfiniteProbability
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
omit [Fintype C] [Fintype C'] in
theorem represented_base:represented 4 4 HLSmells.pstar:=by
  obtain ⟨psi,A,B,h,Ao,Bo,H⟩:=HLSmells.pstar_quantum
  refine ⟨psi,A,B,fun _ c=>c,fun _ d=>d,h,Ao,Bo,?_⟩
  intro i j c d
  rw[H]
  change amplitude psi (A i) (B j) c d=group (amplitude psi (A i) (B j)) id id c d
  exact (grouping_id _ _ _).symm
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
-- Exact comparison with the already checked finite functional.
theorem base_scoreMap (z:Arr I I):scoreMap (realW baseW) z=HLSmells.score (fun i j=>z (i,j)):=by
  classical
  have term(p:I×I):realW baseW p*z p=(if p∈HLSmells.pos then z p else 0)-(if p∈HLSmells.neg then z p else 0):=by
    by_cases pp:p∈HLSmells.pos <;>by_cases nn:p∈HLSmells.neg
    · exact (neg_disjoint p nn pp).elim
    · simp[realW,baseW,pp,nn]
    · simp[realW,baseW,pp,nn]
    · simp[realW,baseW,pp,nn]
  have pn:HLSmells.pos.Nodup:=by decide +kernel
  have nn:HLSmells.neg.Nodup:=by decide +kernel
  have listSum (l:List (I×I))(nd:l.Nodup):(∑p:I×I,if p∈l then z p else 0)=(l.map z).sum:=by
    rw[←Finset.sum_filter]
    have eq:Finset.univ.filter (fun p:I×I=>p∈l)=l.toFinset:=by ext p;simp
    rw[eq,List.sum_toFinset _ nd]
  rw[score_eval]
  simp_rw[term,Finset.sum_sub_distrib,listSum _ pn,listSum _ nn]
  rfl
def stageP : (n:ℕ)→Beh (Iter I n) (Iter I n) (Iter O n)
  | 0 =>HLSmells.pstar
  | n+1 =>pad (stageP n) (baseInput n) (baseInput n)
theorem stage_ns(n:ℕ):noSignal (stageP n):=by
  induction n with
  | zero =>exact HLSmells.pstar_NS
  | succ n h =>exact push_ns _ _ _ _ _ h
theorem stage_ququart(n:ℕ):ququart (stageP n):=by
  induction n with
  | zero =>exact ⟨HLSmells.pstar_NS.1,represented_base⟩
  | succ n h =>exact pad_ququart _ _ _ h
theorem stage_score(n:ℕ):scoreMap (realW (stage n).w) (diagZ (stageP n))=6+n:=by
  induction n with
  | zero =>
    change scoreMap (realW baseW) (diagZ HLSmells.pstar)=6+(0:ℕ)
    rw[base_scoreMap]
    have e:(fun i j:I=>diagZ HLSmells.pstar (i,j))=HLSmells.eqProb HLSmells.pstar:=by funext i j;rfl
    rw[e]
    simpa using HLSmells.pstar_score
  | succ n h =>
    change scoreMap (realW (liftW (stage n))) (diagZ (pad (stageP n) (baseInput n) (baseInput n)))=_
    rw[pad_score _ _ _ _ (stage_ns n).1,h];push_cast;ring
theorem stage_model_max(n:ℕ)(P:Set (Beh (Iter I n) (Iter I n) (Iter O n)))
    (h:stageP n∈P)(norm:∀p∈P,normalised p):
    IsGreatest ((fun p=>scoreMap (realW (stage n).w) (diagZ p)) '' P) (6+n:ℝ):=by
  refine ⟨⟨stageP n,h,stage_score n⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have u:=probability_upper (stage n) p (norm p hp)
  rw[stage_count] at u
  push_cast at u
  exact u
/-- One proper projected raw-outcome-equality facet for every k=4+n,
at local bound k+1 and attained physical/NS/signalling bound k+2.
The quantum witness uses exactly a normalized four-by-four pure state
and grouped projective measurements, regardless of the number of outputs. -/
theorem infinite_equality_facets (n:ℕ):
    Fintype.card (Iter I n)=10+n ∧ Fintype.card (Iter O n)=4+n ∧
    Module.finrank ℝ (vectorSpan ℝ (localBody (Iter I n) (Iter I n) (Iter O n)))=(10+n)^2 ∧
    Module.finrank ℝ (vectorSpan ℝ (exposed (stage n).w (Iter O n)))+1=(10+n)^2 ∧
    IsGreatest (scoreMap (realW (stage n).w) '' localBody (Iter I n) (Iter I n) (Iter O n)) (5+n:ℝ) ∧
    ququart (stageP n) ∧ noSignal (stageP n) ∧
    scoreMap (realW (stage n).w) (diagZ (stageP n))=6+n ∧
    IsGreatest ((fun p=>scoreMap (realW (stage n).w) (diagZ p)) '' {p:Beh (Iter I n) (Iter I n) (Iter O n)|finiteQuantum p}) (6+n:ℝ) ∧
    IsGreatest ((fun p=>scoreMap (realW (stage n).w) (diagZ p)) '' {p:Beh (Iter I n) (Iter I n) (Iter O n)|noSignal p}) (6+n:ℝ) ∧
    IsGreatest ((fun p=>scoreMap (realW (stage n).w) (diagZ p)) '' {p:Beh (Iter I n) (Iter I n) (Iter O n)|normalised p}) (6+n:ℝ)∧
    (∀P:Set (Beh (Iter I n) (Iter I n) (Iter O n)),stageP n∈P→(∀p∈P,normalised p)→
       IsGreatest ((fun p=>scoreMap (realW (stage n).w) (diagZ p)) '' P) (6+n:ℝ)):=by
  refine ⟨by simp[iter_card],by simp[iter_card],(stage_dims n).1,(stage_dims n).2,stage_max n,
    stage_ququart n,stage_ns n,stage_score n,?_,?_,?_,stage_model_max n⟩
  · exact stage_model_max _ _ ⟨(stage_ququart n).1,4,4,(stage_ququart n).2⟩ (fun _ h=>h.1)
  · exact stage_model_max _ _ (stage_ns n) (fun _ h=>h.1)
  · exact stage_model_max _ _ (stage_ns n).1 (fun _ h=>h)
#print axioms infinite_equality_facets
end
end InfiniteEquality
