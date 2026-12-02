module
public import NetworkRoute
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Data.Finset.Sort
@[expose] public section
namespace MassProduction
open RevBitGates
noncomputable section

abbrev DSize (m:ℕ):=2^m
abbrev RSize (m:ℕ):=2*DSize m
abbrev DataWire (m:ℕ):=Fin (DSize m) × Fin m

def dataWire (m:ℕ) : DataWire m ↪ BatchWire (RSize m) where
  toFun p := .reg false (rightIndex (DSize m) p.1) (p.2.val+1)
  inj' := by
    intro p q h
    obtain ⟨p1,p2⟩:=p
    obtain ⟨q1,q2⟩:=q
    simp only [BatchWire.reg.injEq,true_and] at h
    have h2:=h.2
    change p2.val+1=q2.val+1 at h2
    exact Prod.ext ((right_inj _) h.1) (Fin.ext (show p2.val=q2.val by omega))

abbrev AncillaWire (m:ℕ):= {w:BatchWire (RSize m)//w∉Set.range (dataWire m)}

def dataAncillaEquiv (m:ℕ) : DataWire m ⊕ AncillaWire m ≃ BatchWire (RSize m) := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective (dataWire m) (dataWire m).injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range (dataWire m)))

@[simp] theorem dataAncillaEquiv_inl (m:ℕ) (p:DataWire m):
    dataAncillaEquiv m (Sum.inl p)=dataWire m p := rfl
@[simp] theorem dataAncillaEquiv_inr (m:ℕ) (p:AncillaWire m):
    dataAncillaEquiv m (Sum.inr p)=p.val := rfl

def inputWord {m:ℕ} (x:DataWire m→Bool) (i:Fin (DSize m)):Fin m→Bool := fun j=>x (i,j)
def inputValues {m:ℕ} (x:DataWire m→Bool):Fin (DSize m)→Fin (DSize m) :=
  fun i=>wordValue (inputWord x i)

def initConst (m:ℕ):BState (RSize m) :=
  batchState (keys (fun _ : Fin (DSize m)=>⟨0,Nat.two_pow_pos _⟩)) (fun i=>i.val) (fun _=>false)

def initSet (m:ℕ):Finset (BatchWire (RSize m)) :=
  (Finset.univ.image (fun p:Bool × Fin (RSize m) × Fin (m+1)=>BatchWire.reg p.1 p.2.1 p.2.2.val)).filter
    (fun w=>initConst m w=true)

theorem keys_bound {m:ℕ} (x:Fin (DSize m)→Fin (DSize m)) (i:Fin (RSize m)):
    keys x i<2^(m+1) := by
  obtain ⟨j,rfl⟩:=(halfEquiv (DSize m)).surjective i
  rw [pow_succ]
  cases j with
  | inl j =>
    rw [halfEquiv_left,keys_left]
    have hj:j.val<2^m:=j.isLt
    omega
  | inr j =>
    rw [halfEquiv_right,keys_right]
    have hj:(x j).val<2^m:=(x j).isLt
    omega

theorem initSet_iff (m:ℕ) (w:BatchWire (RSize m)):
    w∈initSet m ↔ initConst m w=true := by
  rw [initSet,Finset.mem_filter]
  refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
  cases w with
  | flag i => simp [initConst,batchState] at h
  | carry i => simp [initConst,batchState] at h
  | reg b i j =>
    have hj:j<m+1 := by
      by_contra hn
      have hp:2^(m+1)≤2^j:=Nat.pow_le_pow_right (by decide) (by omega)
      cases b
      · have hlt:=keys_bound (fun _ : Fin (DSize m)=>⟨0,Nat.two_pow_pos _⟩) i
        have hz:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hp)
        exact Bool.false_ne_true (hz.symm.trans h)
      · have hlt:i.val<2^(m+1):=by rw [pow_succ,mul_comm];exact i.isLt
        have hz:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hp)
        exact Bool.false_ne_true (hz.symm.trans h)
    exact Finset.mem_image.mpr ⟨(b,i,⟨j,hj⟩),Finset.mem_univ _,rfl⟩

def initFlip (m:ℕ):List (Gate (BatchWire (RSize m))) :=
  (initSet m).toList.map Gate.x

theorem flip_list_eval {W:Type} [DecidableEq W] (L:List W) (hn:L.Nodup) (s:W→Bool):
    run (L.map Gate.x) s = fun w=>s w ^^ decide (w∈L) := by
  induction L generalizing s with
  | nil=>funext w;simp
  | cons a L ih=>
    rw [List.nodup_cons] at hn
    rw [List.map_cons,RevBitGates.run_cons,ih hn.2]
    funext w
    by_cases hw:w=a
    · subst w;simp [Gate.eval,hn.1]
    · simp [Gate.eval,List.mem_cons,hw]

theorem initFlip_eval (m:ℕ) (s:BState (RSize m)):
    run (initFlip m) s=fun w=>s w ^^ initConst m w := by
  rw [initFlip,flip_list_eval _ (Finset.nodup_toList _)]
  funext w
  simp only [Finset.mem_toList,initSet_iff]
  cases initConst m w <;> simp

theorem initFlip_good (m:ℕ):∀ g∈initFlip m,g.good := by
  intro g hg
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hg
  trivial

theorem initFlip_cost (m:ℕ):cost (initFlip m)=0 := by
  simp [initFlip,cost,List.map_map,Function.comp_def,Gate.cost]

def cleanDataBits {m:ℕ} (x:DataWire m→Bool):BState (RSize m) :=
  Sum.elim x (fun _=>false) ∘ (dataAncillaEquiv m).symm

theorem cleanDataBits_data {m:ℕ} (x:DataWire m→Bool) (p:DataWire m):
    cleanDataBits x (dataWire m p)=x p := by
  change Sum.elim x (fun _=>false) ((dataAncillaEquiv m).symm (dataWire m p))=x p
  rw [← dataAncillaEquiv_inl m p,Equiv.symm_apply_apply]
  rfl

theorem cleanDataBits_other {m:ℕ} (x:DataWire m→Bool) (w:BatchWire (RSize m))
    (hw:w∉Set.range (dataWire m)):cleanDataBits x w=false := by
  let p:AncillaWire m:=⟨w,hw⟩
  change Sum.elim x (fun _=>false) ((dataAncillaEquiv m).symm w)=false
  change Sum.elim x (fun _=>false) ((dataAncillaEquiv m).symm p.val)=false
  rw [← dataAncillaEquiv_inr m p,Equiv.symm_apply_apply]
  rfl

theorem dataWire_range {m:ℕ} (b:Bool) (i:Fin (RSize m)) (j:ℕ):
    BatchWire.reg b i j∈Set.range (dataWire m) ↔
      b=false ∧ (∃ v:Fin (DSize m),i=rightIndex (DSize m) v) ∧ 0<j ∧ j≤m := by
  constructor
  · rintro ⟨⟨v,h⟩,he⟩
    change BatchWire.reg false (rightIndex (DSize m) v) (h.val+1)=BatchWire.reg b i j at he
    rw [BatchWire.reg.injEq] at he
    exact ⟨he.1.symm,⟨v,he.2.1.symm⟩,by omega,by have :=h.isLt;omega⟩
  · rintro ⟨rfl,⟨v,rfl⟩,hj,hj'⟩
    exact ⟨(v,⟨j-1,by omega⟩),by change BatchWire.reg false _ (j-1+1)=_;congr 1;omega⟩

theorem key_input_succ (m:ℕ) (x:DataWire m→Bool) (i:Fin (DSize m)) (j:Fin m):
    (2*(inputValues x i).val+1).testBit (j.val+1) = x (i,j) := by
  change (2^1*(inputValues x i).val+1).testBit (j.val+1)=_
  rw [Nat.testBit_two_pow_mul_add _ (b:=1) (i:=1) (by decide)]
  simp [inputValues,inputWord,extendBits_testBit]

theorem prepared_initial (m:ℕ) (x:DataWire m→Bool):
    run (initFlip m) (cleanDataBits x)=
      batchState (keys (inputValues x)) (fun i=>i.val) (fun _=>false) := by
  rw [initFlip_eval]
  funext w
  cases w with
  | flag j=>
    rw [cleanDataBits_other _ _ (by rintro ⟨⟨i,k⟩,h⟩;cases h)]
    rfl
  | carry j=>
    rw [cleanDataBits_other _ _ (by rintro ⟨⟨i,k⟩,h⟩;cases h)]
    rfl
  | reg b i j=>
    cases b
    · obtain ⟨z,rfl⟩:=(halfEquiv (DSize m)).surjective i
      cases z with
      | inl v=>
        rw [halfEquiv_left,cleanDataBits_other _ _]
        · simp [initConst,batchState,keys_left]
        · rw [dataWire_range];rintro ⟨_,⟨a,h⟩,_⟩
          exact left_not_right _ v ⟨a,h.symm⟩
      | inr v=>
        rw [halfEquiv_right]
        by_cases hj:j=0
        · subst j
          rw [cleanDataBits_other _ _ (by rw [dataWire_range];simp)]
          simp [initConst,batchState,keys_right,Nat.testBit_zero]
        · by_cases hjm:j≤m
          · let k:Fin m:=⟨j-1,by omega⟩
            have hjk:k.val+1=j:=by dsimp [k];omega
            have hw:BatchWire.reg false (rightIndex (DSize m) v) j=dataWire m (v,k):=by
              change BatchWire.reg false _ _=BatchWire.reg false _ (k.val+1);rw [hjk]
            rw [hw,cleanDataBits_data,← hw]
            simp only [initConst,batchState,keys_right]
            change (x (v,k) ^^ Nat.testBit 1 j) = _
            rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (hj)),Bool.xor_false]
            rw [← hjk]
            exact (key_input_succ m x v k).symm
          · rw [cleanDataBits_other _ _ (by rw [dataWire_range];simp [hjm])]
            have h1:1<2^j:=Nat.one_lt_two_pow (by omega)
            have h2:2*(inputValues x v).val+1<2^j:=by
              apply lt_of_lt_of_le (b:=2^(m+1))
              · rw [pow_succ];have h: (inputValues x v).val<2^m:=(inputValues x v).isLt;omega
              · exact Nat.pow_le_pow_right (by decide) (by omega)
            simp [initConst,batchState,keys_right,Nat.testBit_lt_two_pow h1,Nat.testBit_lt_two_pow h2]
    · rw [cleanDataBits_other _ _ (by rw [dataWire_range];simp)]
      simp [initConst,batchState]

#print axioms prepared_initial
end
end MassProduction
