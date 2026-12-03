module
public import QuantumReal
@[expose] public section
namespace HLSmells
open scoped BigOperators
noncomputable section
def aliceRay (i:I):Vec:=![![0,1,-1,0],![0,1,0,0],![0,1,1,0],![1,-1,0,0],![1,-1,1,0],
  ![1,0,-1,0],![1,0,0,0],![1,0,1,0],![1,1,0,0],![0,0,0,1]] i
def bobRay (j:I):Vec:=![![0,0,1,0],![0,1,-1,0],![0,1,0,0],![0,1,1,0],![1,-1,-1,0],
  ![1,0,-1,0],![1,1,-1,0],![1,1,0,0],![1,1,1,0],![0,0,0,1]] j
theorem alice_pos (i:I):0<nsq (aliceRay i):=by
  fin_cases i <;>norm_num [nsq,aliceRay,Fin.sum_univ_succ]
theorem bob_pos (i:I):0<nsq (bobRay i):=by
  fin_cases i <;>norm_num [nsq,bobRay,Fin.sum_univ_succ]
def pstar:Behavior:=fun i j c d=>prob (aliceRay i) (bobRay j) c d
def normalized (p:Behavior):Prop:=(∀i j c d,0≤p i j c d) ∧ (∀i j,∑c,∑d,p i j c d=1)
def noSignalling (p:Behavior):Prop:=normalized p ∧
  (∀i j j' c,∑d,p i j c d=∑d,p i j' c d) ∧ (∀i i' j d,∑c,p i j c d=∑c,p i' j c d)
theorem pstar_NS:noSignalling pstar:=by
  have ha (i j:I) (c:O):∑d,pstar i j c d=1/4:=marginalR _ _ (alice_pos _) (bob_pos _) _
  have hb (i j:I) (d:O):∑c,pstar i j c d=1/4:=marginalL _ _ (alice_pos _) (bob_pos _) _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i j c d
    exact div_nonneg (sq_nonneg _) (by positivity [alice_pos i,bob_pos j])
  · intro i j;simp only [ha];norm_num [Finset.sum_const]
  · intro i j j' c;rw [ha,ha]
  · intro i i' j d;rw [hb,hb]
theorem NS_upper (p:Behavior) (hp:normalized p):score (eqProb p)≤6:=by
  apply upper
  · intro i j;exact Finset.sum_nonneg (fun c _=>hp.1 i j c c)
  · intro i j
    calc
      eqProb p i j ≤ ∑ c:O,∑d:O,p i j c d := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.single_le_sum (fun d _=>hp.1 i j c d) (Finset.mem_univ c)
      _ = 1:=hp.2 i j
theorem pstar_physical:
  (∑i:O,∑j:O,unitBell i j^2)=1 ∧
  (∀i:I,∀c d:O,dp (basis (aliceRay i) c) (basis (aliceRay i) d)=(if c=d then 1 else 0)) ∧
  (∀j:I,∀c d:O,dp (basis (bobRay j) c) (basis (bobRay j) d)=(if c=d then 1 else 0)) ∧
  (∀i j c d,pstar i j c d=physBorn (basis (aliceRay i)) (basis (bobRay j)) c d):=by
  exact ⟨unitBell_normalized,fun i=>basis_orthonormal _ (alice_pos i),
    fun j=>basis_orthonormal _ (bob_pos j),fun i j c d=>(born_exact _ _ (alice_pos i) (bob_pos j) c d).symm⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem pstar_score:score (eqProb pstar)=6:=by
  have each (i j:I):eqProb pstar i j=dp (aliceRay i) (bobRay j)^2/(nsq (aliceRay i)*nsq (bobRay j)):=equality_value _ _
  unfold score
  norm_num [pos,neg,each,aliceRay,bobRay,nsq,dp,Fin.sum_univ_succ]
#print axioms pstar_score
#print axioms pstar_physical
#print axioms NS_upper
#print axioms pstar_NS
end
end HLSmells
