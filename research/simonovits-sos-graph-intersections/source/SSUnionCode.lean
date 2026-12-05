module
public import SSUnionCodeDensity
public import SSUnionTemplateBase
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

noncomputable def literal {p : ℕ} [Fact (Nat.Prime p)] (T : Finset (Fin (CodeN p)))
    (b : Fin (CodeN p)→Bool) : Finset (Fin (CodeS p)) :=
  sampleEvent (fun i : T=>i.val) (fun f => f = fun i=>b i.val)

lemma mem_literal {p : ℕ} [Fact (Nat.Prime p)] (T : Finset (Fin (CodeN p)))
    (b : Fin (CodeN p)→Bool) (u : Fin (CodeS p)) :
    u∈literal T b ↔ ∀ i∈T,sampleBit i u = b i := by
  classical
  simp [literal,sampleEvent,funext_iff]

private lemma singleton_wtCard {ι : Type*} [Fintype ι] (b : ι→Bool) :
    wtCard (fun f=>f=b) = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨b,?_⟩
  ext f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]

lemma literal_bounds {p : ℕ} [Fact (Nat.Prime p)] (T : Finset (Fin (CodeN p)))
    (hT : T.card≤16) (b : Fin (CodeN p)→Bool) :
    1000 * 2^T.card * (literal T b).card ≤ (1000+3*2^T.card)*CodeS p ∧
    1000 * CodeS p ≤ 1000*2^T.card*(literal T b).card+3*2^T.card*CodeS p := by
  classical
  have h := sample_event_bounds (fun i : T=>i.val) Subtype.coe_injective
    (by simpa using hT) (fun f=>f=fun i=>b i.val)
  simpa only [literal,singleton_wtCard,Fintype.card_coe,Nat.mul_one] using h

abbrev PairAllowed := {b:Bool→Bool // ¬(b false = true ∧ b true = true)}

def blocksGood {κ : Type*} (f : κ×Bool→Bool) : Prop :=
  ∀ e, ¬(f (e,false)=true ∧ f (e,true)=true)

private def blockEquiv (κ : Type*) : {f : κ×Bool→Bool // blocksGood f} ≃ (κ→PairAllowed) where
  toFun f e := ⟨fun b=>f.val (e,b),f.property e⟩
  invFun f := ⟨fun x=>(f x.1).val x.2,fun e=>(f e).property⟩
  left_inv f := by apply Subtype.ext; funext z; cases z; rfl
  right_inv f := by funext e; apply Subtype.ext; rfl

lemma blocksGood_count (κ : Type*) [Fintype κ] : wtCard (@blocksGood κ) = 3^Fintype.card κ := by
  classical
  have hc : wtCard (@blocksGood κ) = Fintype.card {f : κ×Bool→Bool // blocksGood f} := by
    symm
    apply Fintype.card_of_subtype
    intro f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hc,Fintype.card_congr (blockEquiv κ),Fintype.card_fun]
  have h : Fintype.card PairAllowed = 3 := by decide
  rw [h]

def codeEnd {N} (e : Edge N) (b : Bool) : Fin N :=
  if b then e.2 else e.1

lemma match_end_inj {N} (W : Finset (Edge N)) (hw : Matching8 W) :
    Function.Injective (fun t : W×Bool=>codeEnd t.1.val t.2) := by
  rcases hw with ⟨hv,_,hd⟩
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  have hmem (e:Edge N) (a:Bool) : codeEnd e a ∈ edgeEnds e := by
    cases a <;> simp [edgeEnds,codeEnd]
  have hef : e=f := by
    apply Subtype.ext
    by_contra hn
    apply (Finset.disjoint_left.mp (hd e e.property f f.property hn)) (hmem e b)
    change codeEnd e.val b = codeEnd f.val c at h
    rw [h]
    exact hmem f c
  subst f
  have hne := (hv e e.property).ne
  cases b <;> cases c <;> simp_all [codeEnd]

private lemma code_row {p : ℕ} [Fact (Nat.Prime p)] (i:Fin (CodeN p)) :
    49*CodeS p≤100*(codeA i).card ∧ 100*(codeA i).card≤51*CodeS p := by
  have he : literal {i} (fun _=>true) = codeA i := by
    ext x
    simp [mem_literal,codeA]
  have h := literal_bounds (p:=p) {i} (by simp) (fun _=>true)
  rw [he] at h
  norm_num at h
  omega

private lemma literal_pair {p : ℕ} [Fact (Nat.Prime p)] (i j:Fin (CodeN p)) :
    literal {i,j} (fun _=>true) = label codeA i j := by
  ext x
  simp [mem_literal,codeA,label]

private lemma code_pair {p : ℕ} [Fact (Nat.Prime p)] (i j:Fin (CodeN p)) (hij:i≠j) :
    24*CodeS p≤100*(label codeA i j).card ∧ 100*(label codeA i j).card≤26*CodeS p := by
  have h := literal_bounds (p:=p) {i,j} (by simp [hij]) (fun _=>true)
  rw [literal_pair] at h
  norm_num [hij] at h
  omega

private lemma three_bound {p : ℕ} [Fact (Nat.Prime p)] (i j k:Fin (CodeN p))
    (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    100*((label codeA i j)∩codeA k).card ≤ 14*CodeS p := by
  have he : literal {i,j,k} (fun _=>true) = label codeA i j ∩ codeA k := by
    ext x
    simp [mem_literal,codeA,label,and_assoc]
  have h := (literal_bounds (p:=p) {i,j,k} (by simp [hij,hik,hjk]) (fun _=>true)).1
  rw [he] at h
  norm_num [hij,hik,hjk] at h
  omega

private lemma code_overlap {p : ℕ} [Fact (Nat.Prime p)] (i j u v : Fin (CodeN p))
    (hij:i≠j) (huv:u≠v) (hneq:edge i j ≠ edge u v) :
    100*((label codeA i j)∩(label codeA u v)).card ≤ 14*CodeS p := by
  by_cases h : i=u ∨ j=u
  · have hi : i≠v := by rintro rfl; rcases h with rfl|rfl <;> simp_all [edge_comm]
    have hj : j≠v := by rintro rfl; rcases h with rfl|rfl <;> simp_all [edge_comm]
    apply le_trans _ (three_bound i j v hij hi hj)
    exact Nat.mul_le_mul_left _ (Finset.card_mono (Finset.inter_subset_inter_left (Finset.inter_subset_right)))
  · push_neg at h
    apply le_trans _ (three_bound i j u hij h.1 h.2)
    exact Nat.mul_le_mul_left _ (Finset.card_mono (Finset.inter_subset_inter_left (Finset.inter_subset_left)))

private lemma code_star {p : ℕ} [Fact (Nat.Prime p)] (i : Fin (CodeN p))
    (T : Finset (Fin (CodeN p))) (hcard : T.card=8) (hi:i∉T) :
    100*((codeA i)\(T.biUnion (label codeA i))).card≤CodeS p := by
  classical
  let b (x:Fin (CodeN p)) : Bool := decide (x=i)
  have he : literal (insert i T) b = (codeA i)\(T.biUnion (label codeA i)) := by
    ext z
    simp only [mem_literal,mem_sdiff,mem_biUnion,mem_inter,mem_insert,codeA,mem_filter,mem_univ,true_and,label]
    constructor
    · intro h
      have hii := h i (Or.inl rfl)
      have hb : sampleBit i z=true := by simpa [b] using hii
      refine ⟨hb,?_⟩
      rintro ⟨u,hu,_,hut⟩
      have hne : u≠i := by rintro rfl; exact hi hu
      have huf := h u (Or.inr hu)
      simp [b,hne,hut] at huf
    · rintro ⟨hz,hn⟩ u (rfl|hu)
      · simpa [b] using hz
      · have hne : u≠i := by rintro rfl; exact hi hu
        have hf : sampleBit u z≠true := fun h => hn ⟨u,hu,hz,h⟩
        simpa [b,hne] using Bool.eq_false_iff.mpr hf
  have hd : (insert i T).card=9 := by simp [hi,hcard]
  have h := (literal_bounds (p:=p) (insert i T) (by omega) b).1
  rw [he,hd] at h
  norm_num at h
  omega

private lemma code_spread {p : ℕ} [Fact (Nat.Prime p)] (W : Finset (Edge (CodeN p)))
    (hw:Matching8 W) : 85*CodeS p ≤ 100*(W.biUnion (labelEdge codeA)).card := by
  classical
  let sel (t:W×Bool) := codeEnd t.1.val t.2
  have hcard : Fintype.card (W×Bool)=16 := by simp [Fintype.card_prod,hw.2.1]
  have he : sampleEvent sel blocksGood = (W.biUnion (labelEdge codeA))ᶜ := by
    ext u
    simp only [sampleEvent,mem_filter,mem_univ,true_and,blocksGood,mem_compl,mem_biUnion,
      labelEdge,label,mem_inter,codeA,not_exists,not_and]
    constructor
    · intro h e he he₁ he₂
      exact h ⟨e,he⟩ (by simpa [sel,codeEnd] using he₁) (by simpa [sel,codeEnd] using he₂)
    · intro h e he₁ he₂
      exact h e.val e.property (by simpa [sel,codeEnd] using he₁) (by simpa [sel,codeEnd] using he₂)
  have h := (sample_event_bounds sel (match_end_inj W hw) (by omega) blocksGood).1
  rw [he,blocksGood_count] at h
  simp only [Fintype.card_coe,hw.2.1,hcard] at h
  norm_num at h
  have hle := Finset.card_le_univ (W.biUnion (labelEdge codeA))
  rw [Finset.card_compl] at h
  simp only [Fintype.card_fin] at h hle
  omega

/-- Deterministic, superpolynomially large Reed--Solomon template. -/
theorem code_template {p : ℕ} (hp : Nat.Prime p) (_hlarge : 100000 ≤ p) :
    ∃ A : Fin (p^(p/100000+1)) → Finset (Fin (p*2^p)),
      DensityTemplate (p^(p/100000+1)) (p*2^p) A := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  exact ⟨codeA,⟨code_row,code_pair,code_overlap,code_spread,code_star⟩⟩

end SSGraphIntersections.UnionCounterexample
