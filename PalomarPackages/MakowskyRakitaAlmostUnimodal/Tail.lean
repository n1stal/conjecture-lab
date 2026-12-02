module
public import Overlap
@[expose] public section
namespace RandomIndependent
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def between (A B : Finset V) : Finset (Sym2 V) :=
  (A×ˢB).image Sym2.mk.uncurry

omit [Fintype V] in
theorem between_mem (A B : Finset V) (x y : V) :
    s(x,y) ∈ between A B ↔ (x∈A∧y∈B)∨(y∈A∧x∈B) := by
  simp only [between,mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩
    have hh : a∈A∧b∈B:=mem_product.mp hab
    rcases Sym2.eq_iff.mp h with h'|h' <;> obtain ⟨rfl,rfl⟩ := h' <;> tauto
  · rintro (⟨hx,hy⟩|⟨hy,hx⟩)
    · exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    · exact ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩

omit [Fintype V] in
theorem between_card (A B : Finset V) (h : Disjoint A B) :
    (between A B).card=A.card*B.card := by
  unfold between
  rw [card_image_of_injOn,card_product]
  intro a ha b hb he
  have ha' : a.1∈A∧a.2∈B:=mem_product.mp ha
  have hb' : b.1∈A∧b.2∈B:=mem_product.mp hb
  rcases Sym2.mk_eq_mk_iff.mp he with h'|h'
  · exact h'
  · exfalso
    exact disjoint_left.mp h ha'.1 (by simpa [h'] using hb'.2)

omit [Fintype V] in
theorem between_disjoint_within (A B : Finset V) (h : Disjoint A B) :
    Disjoint (within A) (between A B) := by
  apply disjoint_left.mpr
  intro z hz hw
  induction z using Sym2.ind with
  | h x y =>
    obtain ⟨hx,hy,_⟩:x∈A∧y∈A∧x≠y := (mem_within A x y).mp hz
    rcases (between_mem A B x y).mp hw with ⟨_,hy'⟩|⟨_,hx'⟩
    · exact disjoint_left.mp h hy hy'
    · exact disjoint_left.mp h hx hx'

theorem between_subset_all (A B : Finset V) (h : Disjoint A B) :
    between A B⊆allEdges V := by
  intro z hz
  induction z using Sym2.ind with
  | h x y =>
    have hne : x≠y := by
      intro he; subst y
      rcases (between_mem A B x x).mp hz with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
        exact disjoint_left.mp h h1 h2
    exact (mem_within _ _ _).mpr ⟨mem_univ _,mem_univ _,hne⟩

theorem between_absent (a : Sample V) (A B : Finset V) (h:Disjoint A B) :
    (∀ x∈A, ∀ y∈B,¬(graphOf a).Adj x y) ↔ Disjoint a.val (between A B) := by
  constructor
  · intro hh
    apply disjoint_left.mpr
    intro z hz hw
    induction z using Sym2.ind with
    | h x y =>
      rcases (between_mem A B x y).mp hw with ⟨hx,hy⟩|⟨hy,hx⟩
      · have hne : x≠y := fun he=>disjoint_left.mp h hx (he.symm ▸ hy)
        exact hh x hx y hy ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hz,hne⟩)
      · have hne : x≠y := fun he=>disjoint_left.mp h hy (he ▸ hx)
        exact hh y hy x hx ((graphOf a).adj_symm ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hz,hne⟩))
  · intro hh x hx y hy hyx
    exact disjoint_left.mp hh ((SimpleGraph.fromEdgeSet_adj _).mp hyx).1
      ((between_mem A B x y).mpr (Or.inl ⟨hx,hy⟩))

def BadTail (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∃ A B : Finset V, A.card=K∧B.card=K+1∧Disjoint A B ∧ G.IsIndepSet (A:Set V) ∧
    ∀x∈A,∀y∈B,¬G.Adj x y

theorem tail_pair_prob (A : KSets V K) (B : KSets V (K+1)) :
    prob (Sample V) (fun a=>Disjoint A.val B.val ∧ (graphOf a).IsIndepSet (A.val:Set V) ∧
      ∀x∈A.val,∀y∈B.val,¬(graphOf a).Adj x y)  ≤
      1/(2:ℝ)^(K.choose 2+K*(K+1)) := by
  classical
  by_cases hd:Disjoint A.val B.val
  · have he : (fun a:Sample V=>Disjoint A.val B.val ∧ (graphOf a).IsIndepSet (A.val:Set V) ∧
      ∀x∈A.val,∀y∈B.val,¬(graphOf a).Adj x y)=
      (fun a=>Disjoint a.val (within A.val∪between A.val B.val)) := by
        funext a
        simp only [hd,true_and,indep_iff_absent,between_absent a _ _ hd,disjoint_union_right]
    rw [he,absent_prob _ (union_subset (within_mono (subset_univ _)) (between_subset_all _ _ hd))]
    rw [card_union_of_disjoint (between_disjoint_within _ _ hd),within_card,between_card _ _ hd,
      ksets_val_card,ksets_val_card]
  · have he : (fun a:Sample V=>Disjoint A.val B.val ∧ (graphOf a).IsIndepSet (A.val:Set V) ∧
      ∀x∈A.val,∀y∈B.val,¬(graphOf a).Adj x y)=(fun _=>False) := by
        funext a; simp [hd]
    rw [he]
    have hzero : prob (Sample V) (fun _=>False)=0 := by rw [←avg_indicator]; simp [avg,indicator]
    rw [hzero]
    positivity

theorem bad_tail_prob (K:ℕ) :
    prob (Sample V) (fun a=>BadTail (graphOf a) K)  ≤
      (Fintype.card V:ℝ)^(2*K+1)/(2:ℝ)^(K.choose 2+K*(K+1)) := by
  classical
  let I := KSets V K × KSets V (K+1)
  let P : I→Sample V→Prop := fun p a=>Disjoint p.1.val p.2.val ∧
    (graphOf a).IsIndepSet (p.1.val:Set V) ∧ ∀x∈p.1.val,∀y∈p.2.val,¬(graphOf a).Adj x y
  have hm:∀a:Sample V,BadTail (graphOf a) K→∃i:I,P i a := by
    rintro a ⟨A,B,hA,hB,hd,hi,hx⟩
    exact ⟨(⟨A,mem_powersetCard.mpr ⟨subset_univ _,hA⟩⟩,
       ⟨B,mem_powersetCard.mpr ⟨subset_univ _,hB⟩⟩),hd,hi,hx⟩
  calc
    _  ≤  prob (Sample V) (fun a=>∃i:I,P i a) := prob_mono _ _ hm
    _  ≤  ∑i:I,prob (Sample V) (P i) := prob_union _
    _  ≤  ∑_i:I,1/(2:ℝ)^(K.choose 2+K*(K+1)) := sum_le_sum (fun i _=>tail_pair_prob i.1 i.2)
    _  ≤  _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      dsimp [I]
      rw [Fintype.card_prod,ksets_card,ksets_card,Nat.cast_mul]
      rw [show 2*K+1=K+(K+1) by omega,pow_add (Fintype.card V:ℝ) K (K+1)]
      simp only [div_eq_mul_inv,one_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul (by exact_mod_cast Nat.choose_le_pow (Fintype.card V) K)
        (by exact_mod_cast Nat.choose_le_pow (Fintype.card V) (K+1)) (by positivity) (by positivity)

def extensions (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact univ.filter (fun v=>v∉S∧∀u∈S,¬G.Adj u v)

theorem mem_extensions (G : SimpleGraph V) (S : Finset V) (v:V) :
    v∈extensions G S ↔ v∉S∧∀u∈S,¬G.Adj u v := by
  classical
  simp [extensions]

theorem extensions_card_le (G : SimpleGraph V) (K:ℕ) (h:¬BadTail G K)
    (S : Finset V) (hi:G.IsIndepSet (S:Set V)) (hS:K ≤ S.card) :
    (extensions G S).card ≤ K := by
  by_contra hh
  have hcard:K+1 ≤ (extensions G S).card:=by omega
  obtain ⟨A,hA,ha⟩:=exists_subset_card_eq hS
  obtain ⟨B,hB,hb⟩:=exists_subset_card_eq hcard
  apply h
  refine ⟨A,B,ha,hb,disjoint_left.mpr ?_,?_,?_⟩
  · intro x hx hy
    exact ((mem_extensions G S x).mp (hB hy)).1 (hA hx)
  · rw [SimpleGraph.isIndepSet_iff] at hi ⊢
    exact hi.mono hA
  · intro x hx y hy
    exact ((mem_extensions G S y).mp (hB hy)).2 x (hA hx)

theorem tail_decreasing (G : SimpleGraph V) (K:ℕ) (h:¬BadTail G K)
    (k:ℕ) (hk:K ≤ k) : indepCount G (k+1) ≤ indepCount G k := by
  classical
  let Q := Σ T:↥(G.indepSetFinset (k+1)),↥T.val
  let P := Σ S:↥(G.indepSetFinset k),↥(extensions G S.val)
  have qInd (q:Q) : G.IsNIndepSet (k+1) q.1.val :=
    SimpleGraph.mem_indepSetFinset_iff.mp q.1.property
  have pInd (q:Q) : G.IsNIndepSet k (q.1.val.erase q.2.val) := by
    refine ⟨?_,?_⟩
    · rw [SimpleGraph.isIndepSet_iff]
      exact ((SimpleGraph.isIndepSet_iff _).mp (qInd q).isIndepSet).mono (erase_subset _ _)
    · rw [card_erase_of_mem q.2.property,(qInd q).card_eq]; omega
  let f : Q→P := fun q=>⟨⟨q.1.val.erase q.2.val,
    SimpleGraph.mem_indepSetFinset_iff.mpr (pInd q)⟩,
    ⟨q.2.val,(mem_extensions _ _ _).mpr ⟨notMem_erase _ _,fun u hu=>
      ((SimpleGraph.isIndepSet_iff _).mp (qInd q).isIndepSet)
        (mem_of_mem_erase hu) q.2.property (ne_of_mem_erase hu)⟩⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hv : a.2.val=b.2.val:=congrArg (fun z:P=>z.2.val) hab
    have hS : a.1.val.erase a.2.val=b.1.val.erase b.2.val:=congrArg (fun z:P=>z.1.val) hab
    have ht : a.1.val=b.1.val := by
      calc
        _ = insert a.2.val (a.1.val.erase a.2.val) := (insert_erase a.2.property).symm
        _ = insert b.2.val (b.1.val.erase b.2.val) := congrArg₂ insert hv hS
        _ = _ := insert_erase b.2.property
    have ht' : a.1=b.1 := Subtype.ext ht
    apply Sigma.ext ht'
    rcases a with ⟨a,u⟩
    rcases b with ⟨b,v⟩
    dsimp at ht' hv ⊢
    subst b
    exact heq_of_eq (Subtype.ext hv)
  have hc := Fintype.card_le_of_injective f hf
  have hQ : Fintype.card Q=(k+1)*indepCount G (k+1) := by
    unfold Q
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _T:↥(G.indepSetFinset (k+1)),(k+1) := by
        apply sum_congr rfl
        intro T _
        rw [Fintype.card_coe,(SimpleGraph.mem_indepSetFinset_iff.mp T.property).card_eq]
      _ = _ := by simp [indepCount,Nat.mul_comm]
  have hP : Fintype.card P ≤ K*indepCount G k := by
    unfold P
    rw [Fintype.card_sigma]
    calc
      _  ≤  ∑ _S:↥(G.indepSetFinset k),K := by
        apply sum_le_sum
        intro S _
        rw [Fintype.card_coe]
        have hi:=SimpleGraph.mem_indepSetFinset_iff.mp S.property
        exact extensions_card_le G K h S.val hi.isIndepSet (hk.trans hi.card_eq.ge)
      _ = _ := by simp [indepCount,Nat.mul_comm]
  rw [hQ] at hc
  have ht := hc.trans hP
  have hle : K*indepCount G k ≤ (k+1)*indepCount G k :=
    Nat.mul_le_mul_right _ (hk.trans (Nat.le_succ _))
  exact Nat.le_of_mul_le_mul_left (ht.trans hle) (by omega)

end
end RandomIndependent
