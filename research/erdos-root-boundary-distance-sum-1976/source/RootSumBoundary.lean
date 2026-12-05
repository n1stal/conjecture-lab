module
public import RootSumBoundaryVector

@[expose] public section
namespace Erdos1976RootSum
open Finset Set Metric
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

def regularizedPairProduct {n:ℕ}(U:Fin n→Fin n→ℝ)(a:Fin n→ℂ):ℝ :=
  pairProd (fun i j=>‖a i-a j‖^2+U i j)

lemma regularizedPairProduct_continuous {n:ℕ}(U:Fin n→Fin n→ℝ) :
    Continuous (regularizedPairProduct U) := by
  unfold regularizedPairProduct pairProd
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  exact ((continuous_apply i).sub (continuous_apply j)).norm.pow 2 |>.add continuous_const

lemma regularizedPairProduct_small {n:ℕ}(hn:n<2)
    (U:Fin n→Fin n→ℝ)(a:Fin n→ℂ) :
    regularizedPairProduct U a=1 := by
  unfold regularizedPairProduct pairProd
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j hj
  have hij: i<j:=Finset.mem_Ioi.mp hj
  exfalso
  omega

lemma strictPair_exists_ne {n:ℕ}(hn:2≤n)(i:Fin n):∃j:Fin n,i≠j:=by
  let o:Fin n:=⟨0,by omega⟩
  let t:Fin n:=⟨1,by omega⟩
  by_cases hi:i=o
  · refine ⟨t,?_⟩
    rw [hi]
    intro he
    have h:=congrArg Fin.val he
    norm_num [o,t] at h
  · exact ⟨o,hi⟩

/-- An interior coordinate of a maximizer is impossible when there is at
least one pair incident to it. The proof uses the actual strictly convex
Hilbert-valued maximum modulus principle and the singleton component. -/
lemma regularizedPairProduct_max_boundary {n:ℕ}(hn:2≤n)
    (r:Fin n→ℝ)(U:Fin n→Fin n→ℝ)
    (hr:∀i,0<r i)(hu:∀i j,i<j→0<U i j)(a:Fin n→ℂ)
    (ha:∀i,‖a i‖≤r i)
    (hmax:∀b:Fin n→ℂ,(∀i,‖b i‖≤r i)→
      regularizedPairProduct U b≤regularizedPairProduct U a) :
    ∀i,‖a i‖=r i := by
  classical
  intro i
  by_contra hne
  have hi:‖a i‖<r i:=lt_of_le_of_ne (ha i) hne
  obtain ⟨j,hij⟩:=strictPair_exists_ne hn i
  let F:ℂ→EuclideanSpace ℂ (Finset (StrictPair n)) :=
    fun z=>boundaryPairVec U (Function.update a i z)
  have hdiff:Differentiable ℂ F:=boundaryPairVec_update_differentiable U a i
  have hinj:Function.Injective F:=boundaryPairVec_update_injective U hu a hij
  have hmem:a i∈Metric.ball (0:ℂ) (r i):=mem_ball_zero_iff.mpr hi
  have hm:IsMaxOn (norm ∘ F) (Metric.ball (0:ℂ) (r i)) (a i):=by
    intro z hz
    change ‖F z‖≤‖F (a i)‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hupdate:∀k,‖Function.update a i z k‖≤r k:=by
      intro k
      by_cases hk:k=i
      · subst k
        rw [Function.update_self]
        exact (mem_ball_zero_iff.mp hz).le
      · rw [Function.update_of_ne hk]
        exact ha k
    have hs:=hmax (Function.update a i z) hupdate
    change ‖boundaryPairVec U (Function.update a i z)‖^2≤
      ‖boundaryPairVec U (Function.update a i (a i))‖^2
    rw [boundaryPairVec_normSq U hu,boundaryPairVec_normSq U hu,
      Function.update_eq_self]
    exact hs
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0:ℂ) (r i)).isPreconnected isOpen_ball hdiff.differentiableOn hmem hm
  have hz0:(0:ℂ)∈Metric.ball (0:ℂ) (r i):=Metric.mem_ball_self (hr i)
  have hhalf:((r i/2:ℝ):ℂ)∈Metric.ball (0:ℂ) (r i):=by
    apply mem_ball_zero_iff.mpr
    rw [Complex.norm_of_nonneg (by linarith only [hr i])]
    linarith only [hr i]
  have heq:F 0=F ((r i/2:ℝ):ℂ):=(hc hz0).trans (hc hhalf).symm
  have he:=congrArg Complex.re (hinj heq)
  simp at he
  linarith only [he,hr i]

/-- Regularized literal pair product on a polydisk reaches its maximum
on the distinguished boundary. If n>=2, every tuple with an interior
coordinate has strictly smaller product than that maximum. -/
theorem boundary_pair_product {n:ℕ}
    (r:Fin n→ℝ)(U:Fin n→Fin n→ℝ)
    (hr:∀i,0<r i)(hu:∀i j,i<j→0<U i j)
    (a:Fin n→ℂ)(ha:∀i,‖a i‖≤r i) :
    ∃v:Fin n→ℂ,(∀i,‖v i‖=1) ∧
      pairProd (fun i j=>‖a i-a j‖^2+U i j)≤
        pairProd (fun i j=>‖(r i:ℂ)*v i-(r j:ℂ)*v j‖^2+U i j) ∧
      (2≤n→(∃i,‖a i‖<r i)→
        pairProd (fun i j=>‖a i-a j‖^2+U i j)<
          pairProd (fun i j=>‖(r i:ℂ)*v i-(r j:ℂ)*v j‖^2+U i j)) := by
  classical
  by_cases hn:2≤n
  · let D:Set (Fin n→ℂ):=Set.pi Set.univ (fun i=>Metric.closedBall (0:ℂ) (r i))
    have hD (b:Fin n→ℂ):b∈D↔∀i,‖b i‖≤r i:=by
      simp [D,Set.mem_pi,mem_closedBall_zero_iff]
    have hcompact:IsCompact D:=isCompact_univ_pi (fun i=>isCompact_closedBall _ _)
    obtain ⟨b,hb,hmax⟩:=hcompact.exists_isMaxOn ⟨a,(hD a).2 ha⟩
      (regularizedPairProduct_continuous U).continuousOn
    have hmax' (z:Fin n→ℂ)(hz:∀i,‖z i‖≤r i):
        regularizedPairProduct U z≤regularizedPairProduct U b:=
      hmax ((hD z).2 hz)
    have hbnd:=regularizedPairProduct_max_boundary hn r U hr hu b ((hD b).1 hb) hmax'
    let v:Fin n→ℂ:=fun i=>b i / (r i:ℂ)
    have hv(i:Fin n):‖v i‖=1:=by
      dsimp [v]
      rw [Complex.norm_div,hbnd i,Complex.norm_of_nonneg (hr i).le,div_self (hr i).ne']
    have he(i:Fin n):(r i:ℂ)*v i=b i:=by
      dsimp [v]
      rw [mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr i).ne')]
    have hle:=hmax' a ha
    have hstrict: (∃i,‖a i‖<r i)→
        regularizedPairProduct U a<regularizedPairProduct U b:=by
      rintro ⟨i,hi⟩
      by_contra! hnot
      have hEq:=le_antisymm hle hnot
      have hamax(z:Fin n→ℂ)(hz:∀j,‖z j‖≤r j):
          regularizedPairProduct U z≤regularizedPairProduct U a:=
        (hmax' z hz).trans_eq hEq.symm
      have hba:=regularizedPairProduct_max_boundary hn r U hr hu a ha hamax i
      exact (ne_of_lt hi) hba
    refine ⟨v,hv,?_,?_⟩
    · simpa only [he,regularizedPairProduct] using hle
    · intro _ h
      simpa only [he,regularizedPairProduct] using hstrict h
  · let v:Fin n→ℂ:=fun _=>1
    refine ⟨v,fun _=>norm_one,?_,?_⟩
    · change regularizedPairProduct U a≤regularizedPairProduct U (fun i=>(r i:ℂ)*v i)
      rw [regularizedPairProduct_small (by omega),regularizedPairProduct_small (by omega)]
    · intro h _
      exact False.elim (hn h)

#print axioms boundary_pair_product

end
end Erdos1976RootSum
