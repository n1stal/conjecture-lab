module
public import ESWeakP7SparsePrune
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

/-- Sample precisely the vertices of the chosen ground colored zero. -/
def sampled {α:Type*} [DecidableEq α] {K:ℕ} (S:Finset α) (z:Fin K) (c:α→Fin K) : Finset α :=
  S.filter (fun v=>c v=z)

lemma sampled_subset {α:Type*} [DecidableEq α] {K:ℕ} (S:Finset α) (z:Fin K) (c:α→Fin K) :
    sampled S z c⊆S:=filter_subset _ _

/-- Exactly K^(n−|T|) colorings force the prescribed set T into the sample.
The finite uniform count is an explicit equivalence on its actual complement. -/
lemma sample_contains_count {α:Type*} [Fintype α] [DecidableEq α] {K:ℕ}
    (z:Fin K) {S T:Finset α} (hT:T⊆S):
    (((univ:Finset (α→Fin K)).filter (fun c=>T⊆sampled S z c))).card=K^(Fintype.card α-T.card):=by
  classical
  let U:Finset (α→Fin K):=univ.filter (fun c=>T⊆sampled S z c)
  have hmem (c:α→Fin K):c∈U↔∀x∈T,c x=z:=by
    change c∈(univ:Finset (α→Fin K)).filter _↔_
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h x hx;exact (mem_filter.mp (h hx)).2
    · intro h x hx;exact mem_filter.mpr ⟨hT hx,h x hx⟩
  let e:U≃({v:α // v∉T}→Fin K):={
    toFun:=fun c x=>c.val x.val
    invFun:=fun f=>⟨fun x=>if hx:x∈T then z else f ⟨x,hx⟩,(hmem _).mpr (by intro x hx;simp [hx])⟩
    left_inv:=by
      intro c
      apply Subtype.ext
      funext x
      by_cases hx:x∈T
      · simp [hx,(hmem c.val).mp c.prop x hx]
      · simp [hx]
    right_inv:=by
      intro f;funext x;simp [x.prop] }
  have hc:=Fintype.card_congr e
  rw [Fintype.card_coe U,Fintype.card_fun,Fintype.card_fin] at hc
  have he:Fintype.card {v:α // v∉T}=Fintype.card α-T.card:=by simp
  rw [he] at hc
  exact hc

/-- Native finite double-counting of sampled members of a uniform family. -/
lemma sample_sum {α:Type*} [Fintype α] [DecidableEq α] {K r:ℕ} (z:Fin K)
    (S:Finset α) (B:Finset (Finset α)) (hU:Uniform r B) (hS:∀T∈B,T⊆S):
    (∑c:α→Fin K,(B.filter (·⊆sampled S z c)).card)=B.card*K^(Fintype.card α-r):=by
  classical
  calc
    _=∑ T∈B,((univ:Finset (α→Fin K)).filter (fun c=>T⊆sampled S z c)).card:=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=(univ:Finset (α→Fin K))) (t:=B) (fun c T=>T⊆sampled S z c)
    _=∑ T∈B,K^(Fintype.card α-r):=by
      apply sum_congr rfl
      intro T ht
      rw [sample_contains_count z (hS T ht),hU T ht]
    _=_:=by simp

lemma sampled_card_sum {α:Type*} [Fintype α] [DecidableEq α] {K:ℕ} (z:Fin K) (S:Finset α):
    (∑ c:α→Fin K,(sampled S z c).card)=S.card*K^(Fintype.card α-1):=by
  classical
  let B:=S.powersetCard 1
  have hU:Uniform 1 B:=fun T hT=>(mem_powersetCard.mp hT).2
  have hS:∀ T∈B,T⊆S:=fun T hT=>(mem_powersetCard.mp hT).1
  have h:=sample_sum z S B hU hS
  have he (c:α→Fin K):B.filter (·⊆sampled S z c)=(sampled S z c).powersetCard 1:=by
    ext T
    simp only [B,mem_filter,mem_powersetCard]
    constructor
    · exact fun h=>⟨h.2,h.1.2⟩
    · exact fun h=>⟨⟨h.1.trans (sampled_subset S z c),h.2⟩,h.1⟩
  simp only [he,card_powersetCard,Nat.choose_one_right,B] at h
  exact h

lemma sampled_edge_sum {α:Type*} [Fintype α] [DecidableEq α] {G:Finset (Finset α)}
    (hU:Uniform 2 G) {K:ℕ} (z:Fin K) (S:Finset α):
    (∑ c:α→Fin K,edgeCount G (sampled S z c))=edgeCount G S*K^(Fintype.card α-2):=by
  classical
  have h:=sample_sum z S (restrictGraph G S) (restrict_uniform hU S) (fun T ht=>(mem_filter.mp ht).2)
  have he (c:α→Fin K):(restrictGraph G S).filter (·⊆sampled S z c)=restrictGraph G (sampled S z c):=by
    ext T
    simp only [restrictGraph,mem_filter]
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · exact fun h=>⟨⟨h.1,h.2.trans (sampled_subset S z c)⟩,h.2⟩
  calc
    _=∑ c:α→Fin K,((restrictGraph G S).filter (·⊆sampled S z c)).card:=by
      apply sum_congr rfl
      intro c _
      rw [he c]
      rfl
    _=_:=h

lemma sampled_triangle_sum {α:Type*} [Fintype α] [DecidableEq α] {K:ℕ} (z:Fin K)
    (G:Finset (Finset α)) (S:Finset α):
    (∑ c:α→Fin K,triangleCount G (sampled S z c))=triangleCount G S*K^(Fintype.card α-3):=by
  classical
  have h:=sample_sum z S (triangles G S) (fun T ht=>(mem_triangles.mp ht).2.1) (fun T ht=>(mem_triangles.mp ht).1)
  have he (c:α→Fin K):(triangles G S).filter (·⊆sampled S z c)=triangles G (sampled S z c):=by
    ext T
    simp only [mem_filter,mem_triangles]
    constructor
    · exact fun h=>⟨h.2,h.1.2⟩
    · exact fun h=>⟨⟨h.1.trans (sampled_subset S z c),h.2⟩,h.1⟩
  simpa only [he,triangles_card] using h

/-- A finite sparse-neighborhood sample followed by triangle/degree
pruning. The assumptions are exact natural inequalities. -/
theorem sample_triangle_free {α:Type*} [Fintype α] [DecidableEq α]
    {G:Finset (Finset α)} (hU:Uniform 2 G) (S:Finset α) (D K d:ℕ)
    (hdeg:∀v∈S,(neighbors G S v).card≤D)
    (htri:4*triangleCount G S≤S.card*K^2) (hDK:4*D≤d*K) (hK:0<K) (hd:0<d):
    ∃ J⊆S,triangleCount G J=0∧(∀v∈J,(neighbors G J v).card≤d)∧S.card≤2*K*J.card:=by
  classical
  by_cases hS:3≤S.card
  · let n:=Fintype.card α
    let z:Fin K:=⟨0,hK⟩
    have hn:3≤n:=hS.trans (card_le_univ S)
    have hEdge:2*edgeCount G S≤S.card*D:=by
      rw [←neighbor_sum hU S]
      calc
        _≤∑ v∈S,D:=sum_le_sum hdeg
        _=_:=by simp
    let r (c:α→Fin K):=sampled S z c
    have hgood:∃ c:α→Fin K,d*S.card+2*K*(d*triangleCount G (r c)+2*edgeCount G (r c))≤2*K*d*(r c).card:=by
      by_contra! hc
      let C:Finset (α→Fin K):=univ
      have hN:C.Nonempty:=⟨fun _=>z,mem_univ _⟩
      have hh:(∑ c∈C,2*K*d*(r c).card)<(∑ c∈C,(d*S.card+2*K*(d*triangleCount G (r c)+2*edgeCount G (r c)))):=sum_lt_sum_of_nonempty hN (fun c _=>hc c)
      simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,C,card_univ,Fintype.card_fun,Fintype.card_fin] at hh
      rw [show (∑ c:α→Fin K,(r c).card)=S.card*K^(n-1) from sampled_card_sum z S] at hh
      rw [show (∑ c:α→Fin K,triangleCount G (r c))=triangleCount G S*K^(n-3) from sampled_triangle_sum z G S] at hh
      rw [show (∑ c:α→Fin K,edgeCount G (r c))=edgeCount G S*K^(n-2) from sampled_edge_sum hU z S] at hh
      let P:=K^(n-3)
      have hp0:K^n=K^3*P:=by rw [←pow_add,show 3+(n-3)=n by omega]
      have hp1:K^(n-1)=K^2*P:=by rw [←pow_add,show 2+(n-3)=n-1 by omega]
      have hp2:K^(n-2)=K*P:=by
        rw [show n-2=(n-3)+1 by omega,pow_succ]
        exact Nat.mul_comm _ _
      change 2*K*d*(S.card*K^(n-1))<d*(K^n*S.card)+2*K*(d*(triangleCount G S*K^(n-3))+2*(edgeCount G S*K^(n-2))) at hh
      rw [hp0,hp1,hp2] at hh
      change 2*K*d*(S.card*(K^2*P))<d*(K^3*P*S.card)+2*K*(d*(triangleCount G S*P)+2*(edgeCount G S*(K*P))) at hh
      have ht':4*K*d*triangleCount G S≤d*S.card*K^3:=by
        calc
          _=(K*d)*(4*triangleCount G S):=by ring
          _≤(K*d)*(S.card*K^2):=Nat.mul_le_mul_left _ htri
          _=_:=by ring
      have he':8*K^2*edgeCount G S≤d*S.card*K^3:=by
        calc
          _=(4*K^2)*(2*edgeCount G S):=by ring
          _≤(4*K^2)*(S.card*D):=Nat.mul_le_mul_left _ hEdge
          _=(K^2*S.card)*(4*D):=by ring
          _≤(K^2*S.card)*(d*K):=Nat.mul_le_mul_left _ hDK
          _=_:=by ring
      have hbudget:d*S.card*K^3+2*K*d*triangleCount G S+4*K^2*edgeCount G S≤2*d*S.card*K^3:=by nlinarith [ht',he']
      have hbudgetP:=Nat.mul_le_mul_right P hbudget
      have hL:2*K*d*(S.card*(K^2*P))=2*d*S.card*K^3*P:=by ring
      have hR:d*(K^3*P*S.card)+2*K*(d*(triangleCount G S*P)+2*(edgeCount G S*(K*P)))=(d*S.card*K^3+2*K*d*triangleCount G S+4*K^2*edgeCount G S)*P:=by ring
      rw [hL,hR] at hh
      exact (not_lt_of_ge hbudgetP) hh
    obtain ⟨c,hc⟩:=hgood
    obtain ⟨J,hJ,ht,hjd,hpay⟩:=prune_triangle_degree hU (r c) d
    refine ⟨J,hJ.trans (sampled_subset S z c),ht,hjd,?_⟩
    have hp:=Nat.mul_le_mul_left (2*K) hpay
    have hBound:d*S.card≤d*(2*K*J.card):=by nlinarith [hp,hc]
    exact (Nat.le_of_mul_le_mul_left hBound hd)
  · by_cases hN:S.Nonempty
    · obtain ⟨v,hv⟩:=hN
      refine ⟨{v},singleton_subset_iff.mpr hv,?_,?_,?_⟩
      · unfold triangleCount
        have he:(({v}:Finset α).powersetCard 3)=∅:=by
          apply card_eq_zero.mp; rw [card_powersetCard,card_singleton];decide
        simp [he]
      · intro x hx
        have h:x=v:=mem_singleton.mp hx
        subst x
        have hempty:neighbors G ({v}:Finset α) v=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          exact (neighbors_mem.mp ha).2.1 (mem_singleton.mp (neighbors_mem.mp ha).1)
        simp [hempty]
      · simp only [card_singleton,mul_one]
        omega
    · have hs:S=∅:=not_nonempty_iff_eq_empty.mp hN
      subst S
      exact ⟨∅,empty_subset _,by simp [triangleCount],by simp,by simp⟩

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.sample_triangle_free
