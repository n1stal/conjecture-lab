module
public import ESWeakWheelMinimum
public import Mathlib.Data.Finset.Interval
@[expose] public section
namespace ErdosSos1986
open Finset
abbrev CritWord:=Fin 4→Bool
def CritAgree (p q:CritWord) : Prop := ∃ i j:Fin 4,i≠j ∧ p i=q i ∧ p j=q j
instance (p q:CritWord) : Decidable (CritAgree p q) := by unfold CritAgree;infer_instance
def critXor (s t:CritWord) : CritWord := fun i=>Bool.xor (s i) (t i)
private def critBall : Finset CritWord:=univ.filter (fun z=>CritAgree (fun _=>false) z)
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private def cId (x:CritWord):ℕ:=
  (x 0).toNat+2*(x 1).toNat+4*(x 2).toNat+8*(x 3).toNat
private def cNear (x y:ℕ):Bool:=
  ([0,1,2,4,8,3,5,9,6,10,12]:List ℕ).contains (x^^^y)
private def cSingle (x:ℕ):Bool:=([1,2,4,8]:List ℕ).contains x
private theorem cId_lt :∀x:CritWord,cId x<16:=by decide
private theorem cId_eq :∀x y:CritWord,cId x=cId y→x=y:=by decide
private theorem cNear_valid :∀x y:CritWord,CritAgree x y→cNear (cId x) (cId y)=true :=by decide
private def cBin (r x:ℕ):ℕ:= ([[0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 1, 2, 4, 3, 2, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0], [0, 2, 1, 4, 3, 0, 2, 0, 4, 0, 3, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 2, 3, 0, 1, 4, 2, 0, 4, 0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 2, 3, 0, 4, 0, 0, 0, 1, 4, 2, 0, 3, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 2, 3, 0, 0, 3, 2, 0, 1, 0, 0, 0]]:List (List ℕ)).getD r [] |>.getD x 0
private lemma cBin_lt :∀r x:Fin 16,cBin r x<5:=by decide
private lemma cBin_one (r:Fin 16) (hr:cSingle r=true) :∀x y:Fin 16,
    cNear 0 x=true→cNear 0 y=true→cNear r x=true→cNear r y=true→
    cNear x y=true→cBin r x=cBin r y→x=y := by
  exact (by decide : ∀r:Fin 16,cSingle r=true→∀x y:Fin 16,
    cNear 0 x=true→cNear 0 y=true→cNear r x=true→cNear r y=true→
    cNear x y=true→cBin r x=cBin r y→x=y) r hr
private lemma cBin_none :∀x y:Fin 16,cNear 0 x=true→cNear 0 y=true→
    cSingle x=false→cSingle y=false→cNear x y=true→cBin 0 x=cBin 0 y→x=y:=by decide

private lemma xor_left_cancel_bool (x y z:Bool) (h:Bool.xor x y=Bool.xor x z):y=z := by
  cases x <;> cases y <;> cases z <;> simp_all [Bool.xor]
private lemma critXor_inj (x:CritWord):Function.Injective (critXor x) := by
  intro y z h; funext i; exact xor_left_cancel_bool _ _ _ (congrFun h i)

lemma crit4_anticode (C:Finset CritWord) (hC:∀a∈C,∀b∈C,CritAgree a b) : C.card≤5 := by
  classical
  by_contra hl
  have hn: C.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩:=hn
  let T:=C.image (critXor x)
  have hc:T.card=C.card:=card_image_of_injective C (critXor_inj x)
  have hsub:T⊆critBall := by
    intro w hw
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hw
    obtain ⟨i,j,hij,hi,hj⟩:=hC x hx y hy
    refine mem_filter.mpr ⟨mem_univ _,i,j,hij,?_,?_⟩
    · simp [critXor,hi]
    · simp [critXor,hj]
  have close {a b:CritWord} (ha:a∈T) (hb:b∈T):cNear (cId a) (cId b)=true :=by
    obtain ⟨a',ha',he⟩:=mem_image.mp ha
    obtain ⟨b',hb',hf⟩:=mem_image.mp hb
    obtain ⟨i,j,hij,hi,hj⟩:=hC a' ha' b' hb'
    apply cNear_valid
    rw [←he,←hf]
    exact ⟨i,j,hij,congrArg (Bool.xor (x i)) hi,congrArg (Bool.xor (x j)) hj⟩
  let ix (a:CritWord):Fin 16:=⟨cId a,cId_lt a⟩
  have cz {a:CritWord} (ha:a∈T):cNear 0 (ix a)=true:=
    cNear_valid _ _ (mem_filter.mp (hsub ha)).2
  have bound (r:Fin 16) (hbin:∀a∈T,∀b∈T,cBin r (ix a)=cBin r (ix b)→ix a=ix b) :
      T.card≤5 := by
    let j:T→Fin 5:=fun a=>⟨cBin r (ix a),cBin_lt r (ix a)⟩
    have hj:Function.Injective j :=by
      intro a b he
      apply Subtype.ext
      apply cId_eq
      exact congrArg Fin.val (hbin _ a.property _ b.property (congrArg Fin.val he))
    simpa using Fintype.card_le_of_injective j hj
  by_cases hh:∃a∈T,cSingle (ix a)=true
  · obtain ⟨a,ha,hh⟩:=hh
    have hle:=bound (ix a) (fun u hu v hv he=>cBin_one _ hh _ _ (cz hu) (cz hv)
      (close ha hu) (close ha hv) (close hu hv) he)
    omega
  · have no {a:CritWord} (ha:a∈T):cSingle (ix a)=false:=by
      cases h:cSingle (ix a)
      · rfl
      · exact (hh ⟨a,ha,h⟩).elim
    have hle:=bound 0 (fun u hu v hv he=>cBin_none _ _ (cz hu) (cz hv) (no hu) (no hv) (close hu hv) he)
    omega
end ErdosSos1986
#print axioms ErdosSos1986.crit4_anticode
