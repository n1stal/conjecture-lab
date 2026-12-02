module
public import PatternProb
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
open scoped BigOperators
namespace JiangPolyanskii
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def localEdges {N:ℕ} (σ:LiftSample N) (S:Finset (Vertex N)) : Finset (Vertex N×Vertex N) :=
  (S×ˢS).filter (fun p=> (liftGraph σ).Adj p.1 p.2 ∧ baseCode p.1.1<baseCode p.2.1)

def LocallySparse {N:ℕ} (σ:LiftSample N)(K:ℕ) : Prop :=
  ∀ S:Finset (Vertex N),S.card≤K→(localEdges σ S).card≤S.card

abbrev LocalPattern (N v:ℕ) :=
  (Fin v → Vertex N) × (Fin (v+1) → Fin v × Fin v)

def patternBad {N v:ℕ}(p:LocalPattern N v)(σ:LiftSample N) : Prop :=
  Function.Injective p.1 ∧ Function.Injective p.2 ∧
  ∀ i, let u:=p.1 (p.2 i).1; let w:=p.1 (p.2 i).2
    (liftGraph σ).Adj u w ∧ baseCode u.1<baseCode w.1

def patternEdge {N v:ℕ} {p:LocalPattern N v} {σ:LiftSample N}
    (h:patternBad p σ)(i:Fin (v+1)):LiftEdge :=
  ⟨((p.1 (p.2 i).1).1,(p.1 (p.2 i).2).1),(h.2.2 i).1.choose,(h.2.2 i).2⟩

theorem patternBad_prob {N v:ℕ} (p:LocalPattern N v) (hN:0<N) (hsize:2*(v+1)≤N) :
    uniformProb (LiftSample N) (patternBad p) ≤ (2/(N:ℝ))^(v+1) := by
  classical
  by_cases h:∃σ,patternBad p σ
  · obtain ⟨τ,hτ⟩:=h
    let e:=patternEdge hτ
    let x:=fun i:Fin (v+1)=>(p.1 (p.2 i).1).2
    let y:=fun i:Fin (v+1)=>(p.1 (p.2 i).2).2
    have hi:Function.Injective (fun i=>(e i,x i,y i)) := by
      intro i j hh
      have he : e i=e j:=congrArg Prod.fst hh
      have hx : x i=x j:=congrArg (fun z=>z.2.1) hh
      have hy : y i=y j:=congrArg (fun z=>z.2.2) hh
      have he1:(p.1 (p.2 i).1).1=(p.1 (p.2 j).1).1:=
        congrArg (fun z:LiftEdge=>z.val.1) he
      have he2:(p.1 (p.2 i).2).1=(p.1 (p.2 j).2).1:=
        congrArg (fun z:LiftEdge=>z.val.2) he
      exact hτ.2.1 (Prod.ext (hτ.1 (Prod.ext he1 hx)) (hτ.1 (Prod.ext he2 hy)))
    calc
      _ ≤ uniformProb (LiftSample N) (fun σ=>∀ i,σ (e i) (x i)=y i) := by
        apply uniformProb_mono
        intro σ hσ i
        apply (lift_adj_oriented σ (e i) (x i) (y i)).mp
        exact (hσ.2.2 i).1
      _ ≤ _ := by
        simpa only [Fintype.card_fin] using
          pattern_prob e x y hi hN (by simpa only [Fintype.card_fin] using hsize)
  · rw [uniformProb_empty _ (fun σ hσ=>h ⟨σ,hσ⟩)]
    positivity

theorem not_sparse_pattern {N K:ℕ} {σ:LiftSample N}
    (h:¬LocallySparse σ K) : ∃ v:Fin (K+1), ∃ p:LocalPattern N v.val,patternBad p σ := by
  classical
  unfold LocallySparse at h
  push Not at h
  obtain ⟨S,hS,hbad⟩:=h
  let v:Fin (K+1):=⟨S.card,by omega⟩
  obtain ⟨T,hT,hcardT⟩:=Finset.exists_subset_card_eq (s:=localEdges σ S) (n:=S.card+1) (by omega)
  let se:=S.equivFin
  let te:=T.equivFinOfCardEq hcardT
  let s:Fin v.val→Vertex N:=fun i=>(se.symm i).val
  have hs : Function.Injective s := fun _ _ h=>se.symm.injective (Subtype.ext h)
  have ht (i:Fin (v.val+1)) : ((te.symm i).val.1∈S)∧((te.symm i).val.2∈S) :=
    Finset.mem_product.mp (Finset.mem_filter.mp (hT (te.symm i).property)).1
  let t:Fin (v.val+1)→Fin v.val×Fin v.val:=fun i=>
    (se ⟨(te.symm i).val.1,(ht i).1⟩, se ⟨(te.symm i).val.2,(ht i).2⟩)
  have hst1 (i:Fin (v.val+1)):s (t i).1=(te.symm i).val.1:=by simp [s,t]
  have hst2 (i:Fin (v.val+1)):s (t i).2=(te.symm i).val.2:=by simp [s,t]
  have htinj : Function.Injective t := by
    intro i j h
    apply te.symm.injective
    apply Subtype.ext
    apply Prod.ext
    · rw [←hst1 i,←hst1 j,show (t i).1=(t j).1 from congrArg Prod.fst h]
    · rw [←hst2 i,←hst2 j,show (t i).2=(t j).2 from congrArg Prod.snd h]
  refine ⟨v,(s,t),hs,htinj,?_⟩
  intro i
  change (liftGraph σ).Adj (s (t i).1) (s (t i).2) ∧ baseCode (s (t i).1).1<baseCode (s (t i).2).1
  rw [hst1,hst2]
  exact (Finset.mem_filter.mp (hT (te.symm i).property)).2

lemma card_localPattern (N v:ℕ) : Fintype.card (LocalPattern N v) =
    (4004*N)^v*(v*v)^(v+1) := by
  simp [LocalPattern,Vertex,Base,Fintype.card_prod]

def localConstant (K:ℕ) : ℝ :=
  ∑ v:Fin (K+1), (4004:ℝ)^v.val*(v.val*v.val:ℕ)^(v.val+1)*(2:ℝ)^(v.val+1)

lemma local_pattern_bound (N v:ℕ)(hN:0<N):
    (Fintype.card (LocalPattern N v):ℝ)*(2/(N:ℝ))^(v+1) =
      ((4004:ℝ)^v*(v*v:ℕ)^(v+1)*2^(v+1))/(N:ℝ) := by
  rw [card_localPattern]
  push_cast
  have hn:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  rw [mul_pow,div_pow,pow_succ (N:ℝ) v]
  field_simp

theorem local_sparsity_prob (N K:ℕ) (hN:2*(K+1)≤N) :
    uniformProb (LiftSample N) (fun σ=>¬LocallySparse σ K)≤localConstant K/(N:ℝ) := by
  classical
  calc
    _ ≤ uniformProb (LiftSample N) (fun σ=>∃ v:Fin (K+1),∃p:LocalPattern N v.val,patternBad p σ) :=
      uniformProb_mono _ _ (fun _ h=>not_sparse_pattern h)
    _ ≤ ∑ v:Fin (K+1),uniformProb (LiftSample N) (fun σ=>∃p:LocalPattern N v.val,patternBad p σ) :=
      uniformProb_union _
    _ ≤ ∑ v:Fin (K+1),(Fintype.card (LocalPattern N v.val):ℝ)*(2/(N:ℝ))^(v.val+1) := by
      apply Finset.sum_le_sum
      intro v _
      apply (uniformProb_union _).trans
      calc
        _ ≤ ∑ _p:LocalPattern N v.val,(2/(N:ℝ))^(v.val+1) :=
          Finset.sum_le_sum (fun p _=>patternBad_prob p (by omega) (by omega))
        _ = _ := by simp
    _ = _ := by
      simp_rw [local_pattern_bound N _ (by omega : 0<N),localConstant,div_eq_mul_inv]
      rw [Finset.sum_mul]

#print axioms local_sparsity_prob
end
end JiangPolyanskii
