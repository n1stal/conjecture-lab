module
public import ESSOrliczLinearSquarefree
public import ESSOrliczSquarePart

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 400000

lemma orlicz_square_error {x:ℝ}(hx:100<x){r:ℕ} :
    (2*Real.sqrt (prescribedL x)/Real.log x)/((r:ℝ)+3)≤
      2*(Real.sqrt (prescribedL x))⁻¹:=by
  let L:=prescribedL x
  let u:=Real.sqrt L
  have hL:1≤L:=orlicz_loglog_ge_one hx.le
  have hu:0<u:=Real.sqrt_pos.2 (by linarith)
  have hu2:u^2=L:=Real.sq_sqrt (by linarith)
  have hl:0<Real.log x:=Real.log_pos (by linarith)
  have hle:L≤Real.log x:=by
    have h:=Real.add_one_le_exp L
    change L+1≤Real.exp (Real.log (Real.log x)) at h
    rw [Real.exp_log hl] at h
    linarith
  have hv : (1:ℝ) ≤ (r:ℝ)+3 := by
    have hr : (0:ℝ) ≤ r := by positivity
    linarith
  change (2*u/Real.log x)/((r:ℝ)+3)≤2*u⁻¹
  calc
    _≤2*u/Real.log x:=div_le_self (by positivity) hv
    _≤2*u⁻¹:=by
      rw [←div_eq_mul_inv]
      apply (div_le_div_iff₀ hl hu).2
      nlinarith

/-- Full primitive sets, not just squarefree sets. Summation over the
square parts is performed before optimizing the tail parameters; there
is no assumption of convexity of the final function in this transfer. -/
theorem orlicz_linear_general (c:ℝ) (hc:0<c):
    ∃D:ℝ,0<D ∧ ∀(x:ℕ→ℝ) (hx:∀i,100<x i) (hg:orliczSeparated c x)
      (A:Set ℕ) (hA:PrimitiveA A) (I:Finset ℕ) (r:ℕ→ℕ),
      (∀i∈I,8≤r i) →
      (∑i∈I,normalizedBelowReal A (x i)/((r i:ℝ)+3))≤
        D+D*(∑i∈I,orliczGaussianErr (r i)):=by
  obtain ⟨C,hC,hlin⟩:=orlicz_linear_squarefree c hc
  let G:=orliczGeoConstant c
  have hG:0<G:=orliczGeoConstant_pos hc
  let D:=2*G+2*C+1
  have hD:0<D:=by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro x hx hg A hA I r hr
  obtain ⟨K,hK⟩:=exists_nat_gt (∑i∈I,x i)
  have hK0:0<K:=by
    have hh:0≤∑i∈I,x i:=Finset.sum_nonneg (fun i _=>by linarith [hx i])
    exact_mod_cast (show (0:ℝ)<K by linarith)
  have hK1: (1:ℝ)≤K:=by exact_mod_cast (show 1≤K by omega)
  have hKx:∀i∈I,x i≤(K:ℝ)^2:=by
    intro i hi
    have hh:x i≤∑j∈I,x j:=Finset.single_le_sum (f:=x) (fun j _=>by linarith [hx j]) hi
    have h1:x i≤(K:ℝ):=hh.trans hK.le
    nlinarith [sq_nonneg ((K:ℝ)-1)]
  let J:=Icc 1 K
  let v:ℕ→ℝ:=fun i=>(r i:ℝ)+3
  let w:ℕ→ℝ:=fun k=>((k:ℝ)^2)⁻¹
  let b:ℕ→ℕ→ℝ:=fun k i=>normalizedBelowReal (squarePartFamily A k) (x i)/v i
  let e:=∑i∈I,orliczGaussianErr (r i)
  have he:0≤e:=Finset.sum_nonneg (fun i _=>by unfold orliczGaussianErr; positivity)
  have hv:∀i,0<v i:=fun i=>by dsimp [v]; positivity
  have hw:∀k,0≤w k:=fun k=>by dsimp [w]; positivity
  have hper:∀i∈I,normalizedBelowReal A (x i)/v i≤
      2*(Real.sqrt (prescribedL (x i)))⁻¹+∑k∈J,w k*b k i:=by
    intro i hi
    have hsq:=orlicz_square_part_le (hx i) (hKx i hi) hA
    have ht:=div_le_div_of_nonneg_right hsq (hv i).le
    change normalizedBelowReal A (x i)/v i≤
      (2*Real.sqrt (prescribedL (x i))/Real.log (x i)+
        ∑k∈J,w k*normalizedBelowReal (squarePartFamily A k) (x i))/v i at ht
    rw [add_div,Finset.sum_div] at ht
    have heq:(∑k∈J,w k*normalizedBelowReal (squarePartFamily A k) (x i)/v i)=
        ∑k∈J,w k*b k i:=by
      apply Finset.sum_congr rfl
      intro k _
      simp only [b,mul_div_assoc]
    rw [heq] at ht
    exact ht.trans (add_le_add (orlicz_square_error (r:=r i) (hx i)) le_rfl)
  have hb:∀k∈J,(∑i∈I,b k i)≤C+C*e:=by
    intro k hk
    have hk0:0<k:=lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hk).1
    exact hlin x hx hg (squarePartFamily A k) (squarePart_family_primitive hA hk0) I r hr
  have hgeo:=orlicz_geo_sum hc hx hg I
  change (∑i∈I,(Real.sqrt (prescribedL (x i)))⁻¹)≤G at hgeo
  change (∑i∈I,normalizedBelowReal A (x i)/v i)≤D+D*e
  calc
    _≤∑i∈I,(2*(Real.sqrt (prescribedL (x i)))⁻¹+∑k∈J,w k*b k i):=
      Finset.sum_le_sum hper
    _=2*(∑i∈I,(Real.sqrt (prescribedL (x i)))⁻¹)+∑k∈J,w k*(∑i∈I,b k i):=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    _≤2*G+∑k∈J,w k*(C+C*e):=add_le_add
      (mul_le_mul_of_nonneg_left hgeo (by norm_num))
      (Finset.sum_le_sum (fun k hk=>mul_le_mul_of_nonneg_left (hb k hk) (hw k)))
    _=2*G+(∑k∈J,w k)*(C+C*e):=by rw [Finset.sum_mul]
    _≤2*G+2*(C+C*e):=add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (orlicz_square_weights_le_two K) (by positivity))
    _≤D+D*e:=by dsimp [D]; nlinarith [mul_nonneg hG.le he]

#print axioms orlicz_linear_general
end
end ESS1967
