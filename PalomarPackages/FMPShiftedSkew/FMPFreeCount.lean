module
public import FMPFreeConv

@[expose] public section
open Finset FMP
namespace FMPInverse
noncomputable section
open scoped Classical

def uL (L:ℕ→ℕ)(k:ℕ):ℕ:=L (k+1)
def mM (M:ℕ→ℕ)(r k:ℕ):ℕ:=if k<r then M k else 1

abbrev SurvivorSet (u m:ℕ→ℕ)(lo N K:ℕ) :=
  {P:DescSet u m 0 N K // lo≤u 0 ∧ ∀v∈P.val,v < lo}

noncomputable instance (u m:ℕ→ℕ)(lo N K:ℕ):Fintype (SurvivorSet u m lo N K):=Fintype.ofFinite _

def survivorSetEquiv (u m:ℕ→ℕ)(lo N K:ℕ):SurvivorDesc u m lo N K ≃ SurvivorSet u m lo N K where
  toFun x:=by
    refine ⟨descSetOfSeq x.val,x.property.1,?_⟩
    intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact x.property.2 i
  invFun P:=by
    refine ⟨descSeqOfSet P.val,P.property.1,?_⟩
    intro i
    exact P.property.2 _ (orderEmbOfFin_mem _ _ _)
  left_inv x:=Subtype.ext ((descEquiv (u:=u) (m:=m) (off:=0) (N:=N) (K:=K)).left_inv x.val)
  right_inv P:=Subtype.ext ((descEquiv (u:=u) (m:=m) (off:=0) (N:=N) (K:=K)).right_inv P.val)

abbrev TailFiber (L:ℕ→ℕ)(r n j len:ℕ):Type :=
  {P:↥(tailFam L r n j) // P.val.card=len}

noncomputable instance (L:ℕ→ℕ)(r n j len:ℕ):Fintype (TailFiber L r n j len):=Fintype.ofFinite _

theorem tailFam_mem (L:ℕ→ℕ)(r n j:ℕ)(P:Finset ℕ):
    P∈tailFam L r n j ↔
      P⊆Ioo 0 j ∧ P.card≤n-(r+2) ∧ ∀v∈P,v≤L (r+2+rankGT P v) := by
  classical
  unfold tailFam
  rw [mem_filter,mem_powerset]

def survivorTailEquiv (L M:ℕ→ℕ)(r n j len:ℕ)(hL:Antitone L)
    (_hj:0<j)(hjL:j≤L (r+1))(hlen:len≤n-(r+2)):
    SurvivorSet (fun i=>uL L (r+i)) (fun i=>mM M r (r+i)) j len (L 0+1) ≃
      TailFiber L r n j len where
  toFun P := by
    refine ⟨⟨P.val.val,(tailFam_mem L r n j _).mpr ?_⟩,P.val.property.2.1⟩
    refine ⟨?_,P.val.property.2.1.symm ▸ hlen,?_⟩
    · intro v hv
      have hb:=P.val.property.2.2 v hv
      have hp:=P.property.2 v hv
      apply mem_Ioo.mpr
      have hh : mM M r (r+(0+rankGT P.val.val v)) ≤ v := hb.1
      rw [mM,ite_eq_right (by omega)] at hh
      exact ⟨by omega,hp⟩
    · intro v hv
      have hb: v≤uL L (r+(0+rankGT P.val.val v+1)) := (P.val.property.2.2 v hv).2
      unfold uL at hb
      rwa [show r+(0+rankGT P.val.val v+1)+1=r+2+rankGT P.val.val v by omega] at hb
  invFun P:=by
    have hp: P.val.val∈tailFam L r n j := P.val.property
    obtain ⟨hB,hC,hU⟩:=(tailFam_mem L r n j _).mp hp
    refine ⟨⟨P.val.val,?_,P.property,?_⟩,hjL,?_⟩
    · intro v hv
      have hlt := (mem_Ioo.mp (hB hv)).2
      exact mem_range.mpr (by have :=hL (show 0≤r+1 by omega); omega)
    · intro v hv
      have h1:1≤v:=by have :=(mem_Ioo.mp (hB hv)).1;omega
      have h2:=hU v hv
      change mM M r (r+(0+rankGT P.val.val v)) ≤ v ∧
        v≤uL L (r+(0+rankGT P.val.val v+1))
      rw [mM,ite_eq_right (by omega)]
      refine ⟨h1,?_⟩
      unfold uL
      rwa [show r+(0+rankGT P.val.val v+1)+1=r+2+rankGT P.val.val v by omega]
    · intro v hv
      exact (mem_Ioo.mp (hB hv)).2
  left_inv P:=Subtype.ext (Subtype.ext rfl)
  right_inv P:=Subtype.ext (Subtype.ext rfl)

theorem survivorTail_card (L M:ℕ→ℕ)(r n j len:ℕ)(hL:Antitone L)
    (hj:0<j)(hjL:j≤L (r+1))(hlen:len≤n-(r+2)):
    Fintype.card (Survivor (fun i=>uL L (r+i)) (fun i=>mM M r (r+i)) j len (L 0+1)) =
      Fintype.card (TailFiber L r n j len) := by
  rw [Fintype.card_congr (survivorDescEquiv _ _ _ _ _),Fintype.card_congr (survivorSetEquiv _ _ _ _ _),
    Fintype.card_congr (survivorTailEquiv L M r n j len hL hj hjL hlen)]

theorem survivorTooLarge_card (L M:ℕ→ℕ)(r j len:ℕ)(hj: L (r+1)<j):
    Fintype.card (Survivor (fun i=>uL L (r+i)) (fun i=>mM M r (r+i)) j len (L 0+1)) = 0 := by
  have : IsEmpty (Survivor (fun i=>uL L (r+i)) (fun i=>mM M r (r+i)) j len (L 0+1)) :=
    ⟨fun P=> by have h : j≤L (r+1):=P.property.1.2.1; omega⟩
  exact Fintype.card_of_isEmpty

theorem tailFiber_sum (L:ℕ→ℕ)(r n j:ℕ):
    (∑ len∈range (n-(r+2)+1),Fintype.card (TailFiber L r n j len)) =
    (tailFam L r n j).card := by
  classical
  have he: ∀len, Fintype.card (TailFiber L r n j len)=
      ((tailFam L r n j).filter (fun P=>P.card=len)).card := by
    intro len
    rw [←Fintype.card_coe]
    apply Fintype.card_congr
    exact {
      toFun:=fun P=>⟨P.val.val,mem_filter.mpr ⟨P.val.property,P.property⟩⟩
      invFun:=fun P=>⟨⟨P.val,(mem_filter.mp P.property).1⟩,(mem_filter.mp P.property).2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter (tailFam L r n j) (range (n-(r+2)+1)) Finset.card]
  refine congrArg card ?_
  ext P
  rw [mem_filter]
  constructor
  · exact fun h=>h.1
  · intro h
    have hp: P.card≤n-(r+2):=((tailFam_mem L r n j _).mp h).2.1
    exact ⟨h,mem_range.mpr (by omega)⟩

#print axioms survivorTail_card
#print axioms tailFiber_sum
end
end FMPInverse
