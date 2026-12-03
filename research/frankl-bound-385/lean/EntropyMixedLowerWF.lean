import EntropyMixedBuildWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B C Ω:Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype Ω]

theorem attach_map_right (P:Law A) (K:A→Law B) (f:B→C) :
    push (attachLaw P K) (fun ab=>(ab.1,f ab.2))=
      attachLaw P (fun a=>push (K a) f) := by
  classical
  apply Law.ext_mass
  funext ac
  obtain ⟨a,c⟩:=ac
  simp only [push_mass,pushMass,attachLaw,Fintype.sum_prod_type]
  calc
    (∑ a',∑ b,if (a',f b)=(a,c) then P.mass a'*(K a').mass b else 0)=
      ∑ a',if a'=a then P.mass a'*(∑ b,if f b=c then (K a').mass b else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro a' _
        by_cases ha:a'=a
        · simp [Prod.mk.injEq,ha,Finset.mul_sum]
        · simp [Prod.mk.injEq,ha]
    _ = _ := by simp

theorem CE_attach_bool (P:Law A) (K:A→Law Bool) :
    CE (attachLaw P K)=∑ a,P.mass a*Real.binEntropy ((K a).mass false) := by
  rw [CE_bool,attach_left]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:P.mass a=0
  · simp [ha]
  · have hc:condMass (attachLaw P K) a false=(K a).mass false := by
      unfold condMass
      rw [attach_left]
      change P.mass a*(K a).mass false/P.mass a=_
      field_simp
    rw [hc]

def coupledZero (amp s t:ℝ) :ℝ:=s*t+amp^2*s*(1-s)*t*(1-t)

theorem extendKernel_bern_falsefalse (amp s t:ℝ) (ha:0≤amp) (ha':amp≤1)
    (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    (equalMixture (fun σ=>independent (modBern amp s ha ha' hs hs' σ)
      (modBern amp t ha ha' ht ht' σ))).mass (false,false)=coupledZero amp s t := by
  rw [equalMixture_mass]
  simp [independent,modBern,modProb,coupledZero]
  ring

theorem orPush_false (P:Law (Bool×Bool)) :
    (push P (fun ab=>ab.1 || ab.2)).mass false=P.mass (false,false) := by
  simp [pushMass,Fintype.sum_prod_type]

def depBase {n:ℕ} (P:Law (Fin n→Bool)) (ψ:ℝ→ℝ) (i:Fin n):ℝ:=
    (∑ u,(histLaw P id i).mass u*ψ (native P id i u))^2

theorem histLaw_truncate {n:ℕ} (P:Law (Fin (n+1)→Bool)) (i:Fin n):
    histLaw (truncate P) id i=histLaw P id i.castSucc := by
  unfold histLaw truncate
  rw [push_comp]
  rfl

theorem native_truncate {n:ℕ} (P:Law (Fin (n+1)→Bool)) (i:Fin n) (u:Fin i.val→Bool):
    native (truncate P) id i u=native P id i.castSucc u := by
  unfold native joint truncate
  rw [push_comp]
  rfl

theorem depBase_truncate {n:ℕ} (P:Law (Fin (n+1)→Bool)) (ψ:ℝ→ℝ) (i:Fin n):
    depBase (truncate P) ψ i=depBase P ψ i.castSucc := by
  unfold depBase
  rw [histLaw_truncate]
  simp_rw [native_truncate]
  rfl

theorem mixed_last_joint {n:ℕ} (P:Law (Fin (n+1)→Bool)) (amp:ℝ)
    (ha:0≤amp) (ha':amp≤1):
    joint (mixedPair amp ha ha' (n+1) P) (bit (unionBits id) (Fin.last n)) truncatePairMap=
      attachLaw (mixedPair amp ha ha' n (truncate P))
        (fun uv=>push (extendKernel (finalKernel P amp ha ha') uv) (fun b=>b.1 || b.2)) := by
  unfold joint
  rw [mixedPair,push_comp]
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

theorem mixed_last_pair_cond {n:ℕ} (P:Law (Fin (n+1)→Bool)) (amp:ℝ)
    (ha:0≤amp) (ha':amp≤1):
    condH (mixedPair amp ha ha' (n+1) P) (bit (unionBits id) (Fin.last n)) truncatePairMap=
      ∑ uv,(mixedPair amp ha ha' n (truncate P)).mass uv*
        Real.binEntropy (coupledZero amp (native P id (Fin.last n) uv.1)
          (native P id (Fin.last n) uv.2)) := by
  rw [condH,mixed_last_joint,CE_attach_bool]
  apply Finset.sum_congr rfl
  intro uv _
  rw [orPush_false]
  unfold extendKernel finalKernel
  rw [extendKernel_bern_falsefalse]

theorem mixed_last_lower {n:ℕ} (P:Law (Fin (n+1)→Bool)) (amp:ℝ)
    (ha:0≤amp) (ha':amp≤1) (ψ:ℝ→ℝ)
    (hk:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→Real.binEntropy (coupledZero amp s t)≥ψ s*ψ t):
    depBase P ψ (Fin.last n)≤
      condH (mixedPair amp ha ha' (n+1) P) (bit (unionBits id) (Fin.last n))
        (history (unionBits id) (Fin.last n)) := by
  let R:=mixedPair amp ha ha' n (truncate P)
  let f: (Fin n→Bool)→ℝ:=fun u=>ψ (native P id (Fin.last n) u)
  have hl:leftMarg R=histLaw P id (Fin.last n) := by
    rw [←truncate_eq_hist]
    exact mixedPair_left amp ha ha' n _
  have hc:CID R:=mixedPair_CID _ _ _ _ _
  have he:(∑ u,(leftMarg R).mass u*f u)^2=depBase P ψ (Fin.last n) := by
    rw [hl]
    rfl
  have hv:=CID_product_ge R hc f
  rw [he] at hv
  have hd:depBase P ψ (Fin.last n)≤
      condH (mixedPair amp ha ha' (n+1) P) (bit (unionBits id) (Fin.last n)) truncatePairMap := by
    rw [mixed_last_pair_cond,Fintype.sum_prod_type]
    refine hv.trans ?_
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    unfold f R
    have h:=hk (native P id (Fin.last n) u) (native P id (Fin.last n) v)
      (native_nonneg _ _ _ _) (native_le_one _ _ _ _)
      (native_nonneg _ _ _ _) (native_le_one _ _ _ _)
    have hm:0≤(mixedPair amp ha ha' n (truncate P)).mass (u,v):=(mixedPair _ _ _ _ _).nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h hm]
  have hf:history (unionBits id) (Fin.last n)=
      (fun uv:(Fin n→Bool)×(Fin n→Bool)=>fun j=>uv.1 j || uv.2 j)∘truncatePairMap := rfl
  rw [hf]
  exact hd.trans (condH_reduce _ _ _ _)

theorem entropy_last_split {n:ℕ} (P:Law Ω) (bits:Ω→Fin (n+1)→Bool):
    H (push P bits)=H (push P (fun ω=>truncateMap (bits ω)))+
      condH P (bit bits (Fin.last n)) (history bits (Fin.last n)) := by
  have hJ:joint P (bit bits (Fin.last n)) (history bits (Fin.last n))=
      push (push P bits) (splitLast n) := by
    rw [push_comp]
    rfl
  rw [condH_eq_sub,hJ,H_push_inj _ (splitLast n).injective]
  change H (push P bits)=H (push P (history bits (Fin.last n)))+
    (H (push P bits)-H (push P (history bits (Fin.last n))))
  ring

/-- Actual global dependent coupling entropy bound via the scalar kernel.
All measure construction, prefix conditioning and covariance are finite. -/
theorem mixed_union_entropy (amp:ℝ) (ha:0≤amp) (ha':amp≤1) (ψ:ℝ→ℝ)
    (hk:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→Real.binEntropy (coupledZero amp s t)≥ψ s*ψ t)
    (n:ℕ) (P:Law (Fin n→Bool)):
    (∑ i:Fin n,depBase P ψ i)≤H (push (mixedPair amp ha ha' n P) (unionBits id)) := by
  induction n with
  | zero => simp only [Finset.sum_empty,Finset.univ_eq_empty]; exact H_nonneg _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,entropy_last_split]
    have hp: (fun ω:(Fin (n+1)→Bool)×(Fin (n+1)→Bool)=>truncateMap (unionBits id ω))=
      (unionBits id)∘truncatePairMap := rfl
    rw [hp,←push_comp,mixedPair_prefix]
    have h1:=ih (truncate P)
    simp_rw [depBase_truncate] at h1
    exact add_le_add h1 (mixed_last_lower P amp ha ha' ψ hk)

#print axioms mixed_union_entropy
end FranklEntropy
