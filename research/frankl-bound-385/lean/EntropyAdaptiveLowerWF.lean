import EntropyAdaptiveBuildWF
import EntropyUCGateWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

def adaptiveZero (D:Perturbation) (s t:ℝ):ℝ:=s*t+D.f s*D.f t

theorem extendKernel_perturb_falsefalse (D:Perturbation) (s t:ℝ)
    (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    (equalMixture (fun σ=>independent (perturbBern D s hs hs' σ)
      (perturbBern D t ht ht' σ))).mass (false,false)=adaptiveZero D s t := by
  rw [equalMixture_mass]
  simp [independent,perturbBern,perturbProb,adaptiveZero]
  ring

theorem adaptive_last_joint {n:ℕ} (P:Law (Fin (n+1)→Bool)) (D:Fin (n+1)→Perturbation):
    joint (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n)) truncatePairMap=
      attachLaw (adaptivePair n (fun i=>D i.castSucc) (truncate P))
        (fun uv=>push (extendKernel (perturbKernel P (D (Fin.last n))) uv) (fun b=>b.1 || b.2)) := by
  unfold joint
  rw [adaptivePair,push_comp]
  unfold extendPair
  rw [push_comp]
  have he:(((fun z:(Fin (n+1)→Bool)×(Fin (n+1)→Bool)=> (truncatePairMap z,bit (unionBits id) (Fin.last n) z)) ∘
      (fun uv:((Fin n→Bool)×Bool)×((Fin n→Bool)×Bool)=>
        ((splitLast n).symm uv.1,(splitLast n).symm uv.2))) ∘
      (fun ab:((Fin n→Bool)×(Fin n→Bool))×(Bool×Bool)=>
        ((ab.1.1,ab.2.1),(ab.1.2,ab.2.2)))) =
        (fun ab=>(ab.1,ab.2.1 || ab.2.2)) := by
    funext ab
    simp [truncatePairMap,bit,unionBits,splitLast]
    apply Prod.ext
    · funext j; simp [truncateMap]
    · funext j; simp [truncateMap]
  rw [he]
  exact attach_map_right _ _ (fun b:Bool×Bool=>b.1 || b.2)

theorem adaptive_last_pair_cond {n:ℕ} (P:Law (Fin (n+1)→Bool)) (D:Fin (n+1)→Perturbation):
    condH (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n)) truncatePairMap=
      ∑ uv,(adaptivePair n (fun i=>D i.castSucc) (truncate P)).mass uv*
        Real.binEntropy (adaptiveZero (D (Fin.last n)) (native P id (Fin.last n) uv.1)
          (native P id (Fin.last n) uv.2)) := by
  rw [condH,adaptive_last_joint,CE_attach_bool]
  apply Finset.sum_congr rfl
  intro uv _
  rw [orPush_false]
  unfold extendKernel perturbKernel
  rw [extendKernel_perturb_falsefalse]

theorem adaptive_last_lower {n:ℕ} (P:Law (Fin (n+1)→Bool)) (D:Fin (n+1)→Perturbation) (ψ:ℝ→ℝ)
    (hk:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→Real.binEntropy (adaptiveZero (D (Fin.last n)) s t)≥ψ s*ψ t):
    depBase P ψ (Fin.last n)≤
      condH (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n))
        (history (unionBits id) (Fin.last n)) := by
  let R:=adaptivePair n (fun i=>D i.castSucc) (truncate P)
  let f:(Fin n→Bool)→ℝ:=fun u=>ψ (native P id (Fin.last n) u)
  have hl:leftMarg R=histLaw P id (Fin.last n) := by
    rw [←truncate_eq_hist]
    exact adaptivePair_left n _ _
  have hc:CID R:=adaptivePair_CID _ _ _
  have he:(∑ u,(leftMarg R).mass u*f u)^2=depBase P ψ (Fin.last n) := by
    rw [hl]
    rfl
  have hv:=CID_product_ge R hc f
  rw [he] at hv
  have hd:depBase P ψ (Fin.last n)≤
      condH (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n)) truncatePairMap := by
    rw [adaptive_last_pair_cond,Fintype.sum_prod_type]
    refine hv.trans ?_
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    unfold f R
    have h:=hk (native P id (Fin.last n) u) (native P id (Fin.last n) v)
      (native_nonneg _ _ _ _) (native_le_one _ _ _ _)
      (native_nonneg _ _ _ _) (native_le_one _ _ _ _)
    have hm:0≤(adaptivePair n (fun i=>D i.castSucc) (truncate P)).mass (u,v):=(adaptivePair _ _ _).nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h hm]
  have hf:history (unionBits id) (Fin.last n)=
      (fun uv:(Fin n→Bool)×(Fin n→Bool)=>fun j=>uv.1 j || uv.2 j)∘truncatePairMap := rfl
  rw [hf]
  exact hd.trans (condH_reduce _ _ _ _)

/-- Full actual adaptive sign coupling entropy lower bound, with a distinct
scalar product kernel at every native coordinate. -/
theorem adaptive_union_entropy (n:ℕ) (D:Fin n→Perturbation) (ψ:Fin n→ℝ→ℝ)
    (hk:∀i (s t:ℝ),0≤s→s≤1→0≤t→t≤1→Real.binEntropy (adaptiveZero (D i) s t)≥ψ i s*ψ i t)
    (P:Law (Fin n→Bool)):
    (∑ i:Fin n,depBase P (ψ i) i)≤H (push (adaptivePair n D P) (unionBits id)) := by
  induction n with
  | zero => simp only [Finset.sum_empty,Finset.univ_eq_empty]; exact H_nonneg _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,entropy_last_split]
    have hp:(fun ω:(Fin (n+1)→Bool)×(Fin (n+1)→Bool)=>truncateMap (unionBits id ω))=
      (unionBits id)∘truncatePairMap := rfl
    rw [hp,←push_comp,adaptivePair_prefix]
    have h1:=ih (fun i=>D i.castSucc) (fun i=>ψ i.castSucc)
      (fun i s t hs hs' ht ht'=>hk i.castSucc s t hs hs' ht ht') (truncate P)
    simp_rw [depBase_truncate] at h1
    exact add_le_add h1 (adaptive_last_lower P D (ψ (Fin.last n)) (hk (Fin.last n)))

theorem uc_adaptive_budget {n:ℕ} (F:Finset (Fin n→Bool)) (hF:F.Nonempty) (hc:bitUC F)
    (D:Fin n→Perturbation) (ψ:Fin n→ℝ→ℝ)
    (hk:∀i (s t:ℝ),0≤s→s≤1→0≤t→t≤1→Real.binEntropy (adaptiveZero (D i) s t)≥ψ i s*ψ i t):
    (∑ i:Fin n,depBase (uniformBits F hF) (ψ i) i)≤H (uniformBits F hF) := by
  let P:=uniformBits F hF
  exact (adaptive_union_entropy n D ψ hk P).trans
    (uc_union_entropy_upper F hF hc (adaptivePair n D P) (adaptivePair_left _ _ _) (adaptivePair_right _ _ _))

#print axioms adaptive_union_entropy
#print axioms uc_adaptive_budget
end FranklEntropy
