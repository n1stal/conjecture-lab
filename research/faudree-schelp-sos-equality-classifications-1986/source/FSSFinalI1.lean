module
public import FSSMiddleConverse
public import FSSGlobalSelector
public import FSSFourCycle
public import FSSEdgeClass
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical BigOperators

def FourShapeAt {q:ℕ} {V:Fin q→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (F:Finset (Word V)) : Prop :=
  ∃ a b c d:Fin q,a.val=0∧b.val=1∧c.val=2∧d.val=3∧
    ∃H:Finset (V a⊕V c→Bool),∃G:Finset (V b⊕V d→Bool),
      ComplementSelector H∧ComplementSelector G∧
      ∀w,w∈F↔pairWord a c w∈H∧pairWord b d w∈G

theorem four_shape_at_iff {V:Fin 4→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] {F:Finset (Word V)} : FourShapeAt F↔FourShape F := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,H,G,hH,hG,hMem⟩
    have ha':a=0:=Fin.ext ha
    have hb':b=1:=Fin.ext hb
    have hc':c=2:=Fin.ext hc
    have hd':d=3:=Fin.ext hd
    subst a; subst b; subst c; subst d
    exact ⟨H,G,hH,hG,hMem⟩
  · rintro ⟨H,G,hH,hG,hMem⟩
    exact ⟨0,1,2,3,rfl,rfl,rfl,rfl,H,G,hH,hG,hMem⟩

/-- Sharp original bound on actual functions, with literal block agreement. -/
theorem cyclic_upper {q k:ℕ} {V:Fin q→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head:∀i,V i) (hk:0<k) (hkl:k≤q)
    {F:Finset (Word V)} (hF:CyclicAgree k F) :
    F.card*2^k≤Fintype.card (Word V) := by
  classical
  have hB : ∀x:Input V head,(slice head F x).card≤2^(q-k) :=
    fun x=>singleton_bound hk hkl _ (slice_cubeAgree head hF x)
  have hs:F.card≤Fintype.card (Input V head)*2^(q-k) := by
    rw [card_slices head]
    simpa [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=univ) (fun x _=>hB x))
  calc
    F.card*2^k≤(Fintype.card (Input V head)*2^(q-k))*2^k :=
      Nat.mul_le_mul_right _ hs
    _ = Fintype.card (Word V) := by
      rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hkl,word_card_eq head]

/-- Complete answer to the first half of the final Problems question in
Faudree–Schelp–Sós, Combinatorica 1986, p332: all equality families in
their Theorem 1, every nonempty-block partition and 1≤k≤q.
Each disjunct is a constructive shape, not an unrestricted pair test. -/
theorem fss1986_cyclic_classification {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:0<k) (hkl:k≤q) (F:Finset (Word V)) :
    CyclicMax k F↔
      (k=1∧GlobalSelectorShape F) ∨
      (k=q∧FullProductShape F) ∨
      (2≤k∧k+1=q∧EdgeFieldShape head F) ∨
      (q=4∧k=2∧FourShapeAt F) ∨
      (5≤q∧2≤k∧k+2≤q∧MiddleShape k F) := by
  classical
  constructor
  · intro hF
    by_cases h1:k=1
    · subst k
      exact Or.inl ⟨rfl,(cyclic_one_iff_selector head (by omega)).mp hF⟩
    by_cases hq:k=q
    · subst k
      exact Or.inr (Or.inl ⟨rfl,(full_product_iff_all_max head (by omega)).mp hF⟩)
    by_cases hn:k+1=q
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,hn,
        edge_field_of_cyclic_max head (by omega) hn hF⟩))
    by_cases h4:q=4
    · have h2:k=2:=by omega
      subst q
      subst k
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,
        four_shape_at_iff.mpr (four_of_cyclic_max head hF)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,
        middle_of_cyclic_max head (by omega) (by omega) (by omega) hF⟩)))
  · rintro (⟨h1,hS⟩|⟨hq,hS⟩|⟨hk2,hn,hS⟩|⟨h4,h2,hS⟩|⟨hq,hk2,hn,hS⟩)
    · subst k
      exact (cyclic_one_iff_selector head (by omega)).mpr hS
    · subst k
      exact (full_product_iff_all_max head (by omega)).mpr hS
    · exact edge_field_cyclic_max head hn hS
    · subst q
      subst k
      exact cyclic_max_of_four (four_shape_at_iff.mp hS)
    · exact middle_cyclic_max (by omega) (by omega) hS

#print axioms fss1986_cyclic_classification
#print axioms cyclic_upper

end FSS1986
