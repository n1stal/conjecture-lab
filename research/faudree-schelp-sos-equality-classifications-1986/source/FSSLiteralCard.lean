module
public import FSSI2Final
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

/-- The actual partition ground is the disjoint sum of its block coordinate
types. These cardinal identities explicitly match the printed powers of two. -/
theorem word_card_ground {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] :
    Fintype.card (Word V)=2^Fintype.card (Sigma V) := by
  rw [Fintype.card_congr (flattenWord (V:=V)),Fintype.card_fun,Fintype.card_bool]

theorem ground_card_ge_blocks {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] (head:∀i,V i) :
    q≤Fintype.card (Sigma V) := by
  have hinj:Function.Injective (fun i:Fin q=>(⟨i,head i⟩:Sigma V)) := by
    intro i j h
    exact congrArg Sigma.fst h
  simpa using Fintype.card_le_of_injective _ hinj

theorem input_card_ground {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i) :
    Fintype.card (Input V head)=2^(Fintype.card (Sigma V)-q) := by
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^q)
  rw [←word_card_eq head,word_card_ground,←pow_add,
    Nat.sub_add_cancel (ground_card_ge_blocks head)]

theorem cyclic_max_literal {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hkl:k≤q) {F:Finset (Word V)} :
    CyclicMax k F↔CyclicAgree k F∧F.card=2^(Fintype.card (Sigma V)-k) := by
  have hkn : k≤Fintype.card (Sigma V):=hkl.trans (ground_card_ge_blocks head)
  have hp:2^Fintype.card (Sigma V)=2^(Fintype.card (Sigma V)-k)*2^k := by
    rw [←pow_add,Nat.sub_add_cancel hkn]
  constructor
  · rintro ⟨hF,hC⟩
    refine ⟨hF,?_⟩
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^k)
    rw [hC,word_card_ground,hp]
  · rintro ⟨hF,hC⟩
    exact ⟨hF,by rw [hC,word_card_ground,hp]⟩

theorem cyclic_upper_literal {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:0<k) (hkl:k≤q) {F:Finset (Word V)} (hF:CyclicAgree k F) :
    F.card≤2^(Fintype.card (Sigma V)-k) := by
  have hh:=cyclic_upper head hk hkl hF
  rw [word_card_ground,show Fintype.card (Sigma V)=
      (Fintype.card (Sigma V)-k)+k by
        exact (Nat.sub_add_cancel (hkl.trans (ground_card_ge_blocks head))).symm,
      pow_add] at hh
  exact Nat.le_of_mul_le_mul_right hh (by positivity : 0<2^k)

theorem arbitrary_max_literal {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:0<k) (hkl:k≤q) {F:Finset (Word V)} :
    ArbitraryMax head k F↔ArbitraryAgree k F∧
      ((k=1∧F.card=2^(Fintype.card (Sigma V)-1))∨
       (2≤k∧∃r:ℕ,k+2*r=q∧F.card=2^(Fintype.card (Sigma V)-q)*diamBallCard q r)∨
       (2≤k∧∃r:ℕ,k+2*r+1=q∧F.card=
         2^(Fintype.card (Sigma V)-q)*(2*diamBallCard (q-1) r))) := by
  have hn:0<Fintype.card (Sigma V):=hk.trans_le (hkl.trans (ground_card_ge_blocks head))
  have hp:2^Fintype.card (Sigma V)=2^(Fintype.card (Sigma V)-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤Fintype.card (Sigma V))]
  have hc:F.card*2=Fintype.card (Word V)↔F.card=2^(Fintype.card (Sigma V)-1) := by
    rw [word_card_ground,hp]
    constructor
    · exact Nat.eq_of_mul_eq_mul_right (by decide : 0<(2:ℕ))
    · intro h; rw [h]
  simp only [ArbitraryMax,input_card_ground head,hc]

/-- Complete binary equality-family classification with the printed exact
cardinality, for every literal partition. -/
theorem fss1986_cyclic_literal {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:0<k) (hkl:k≤q) (F:Finset (Word V)) :
    (CyclicAgree k F∧F.card=2^(Fintype.card (Sigma V)-k))↔
      (k=1∧GlobalSelectorShape F)∨
      (k=q∧FullProductShape F)∨
      (2≤k∧k+1=q∧EdgeFieldShape head F)∨
      (q=4∧k=2∧FourShapeAt F)∨
      (5≤q∧2≤k∧k+2≤q∧MiddleShape k F) :=
  (cyclic_max_literal head hkl).symm.trans (fss1986_cyclic_classification head hk hkl F)

theorem fss1986_arbitrary_literal {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:0<k) (hkl:k≤q) (F:Finset (Word V)) :
    (ArbitraryAgree k F∧
      ((k=1∧F.card=2^(Fintype.card (Sigma V)-1))∨
       (2≤k∧∃r:ℕ,k+2*r=q∧F.card=2^(Fintype.card (Sigma V)-q)*diamBallCard q r)∨
       (2≤k∧∃r:ℕ,k+2*r+1=q∧F.card=
         2^(Fintype.card (Sigma V)-q)*(2*diamBallCard (q-1) r))))↔
      (k=1∧GlobalSelectorShape F)∨
      (2≤k∧∃r:ℕ,k+2*r=q∧EvenShape r F)∨
      (2≤k∧∃r:ℕ,k+2*r+1=q∧OddShape head r F) :=
  (arbitrary_max_literal head hk hkl).symm.trans
    (fss1986_arbitrary_classification head hk hkl F)

#print axioms fss1986_cyclic_literal
#print axioms fss1986_arbitrary_literal
#print axioms cyclic_upper_literal
#print axioms input_card_ground

end FSS1986
