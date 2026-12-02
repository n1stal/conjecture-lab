module
public import FamilyModel
@[expose] public section
namespace FractionalForest

def rootEmbed {b d:ℕ}(s:Bool):TreeVertex b (d+1) :=
  node 0 ⟨0,by change 0<b^0; simp⟩ s

def branchIndexEquiv (b j:ℕ):Fin b×Fin (b^j) ≃ Fin (b^(j+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' b j).symm)

theorem branchIndex_val {b j:ℕ}(k:Fin b)(i:Fin (b^j)):
    (branchIndexEquiv b j (k,i)).val=i.val+b^j*k.val := rfl

def branchEmbed {b d:ℕ}(k:Fin b)(v:TreeVertex b d):TreeVertex b (d+1) :=
  node v.1.1.succ (branchIndexEquiv b v.1.1.val (k,v.1.2)) v.2

def recEmbed {b d:ℕ}:Bool ⊕ (Fin b×TreeVertex b d)→TreeVertex b (d+1) :=
  Sum.elim rootEmbed (fun kv=>branchEmbed kv.1 kv.2)

theorem recEmbed_inj (b d:ℕ): Function.Injective (@recEmbed b d) := by
  intro x y h
  rcases x with s|⟨k,⟨⟨j,i⟩,s⟩⟩ <;> rcases y with t|⟨l,⟨⟨j',i'⟩,t⟩⟩
  · have H:=congrArg Prod.snd h
    exact congrArg Sum.inl H
  · have H:=congrArg (fun v:TreeVertex b (d+1)=>v.1.1.val) h
    change 0=j'.val+1 at H
    omega
  · have H:=congrArg (fun v:TreeVertex b (d+1)=>v.1.1.val) h
    change j.val+1=0 at H
    omega
  · have Hj:=congrArg (fun v:TreeVertex b (d+1)=>v.1.1.val) h
    change j.val+1=j'.val+1 at Hj
    have hje:j=j' := Fin.ext (by omega)
    subst j'
    have Hidx:=congrArg (fun v:TreeVertex b (d+1)=>v.1.2.val) h
    change (branchIndexEquiv b j.val (k,i)).val=(branchIndexEquiv b j.val (l,i')).val at Hidx
    have Hpair: (k,i)=(l,i') := (branchIndexEquiv b j.val).injective (Fin.ext Hidx)
    have hk:=congrArg Prod.fst Hpair
    have hi:=congrArg Prod.snd Hpair
    change k=l at hk
    change i=i' at hi
    have Hs:=congrArg Prod.snd h
    change s=t at Hs
    subst l
    subst i'
    subst t
    rfl

theorem recEmbed_surj (b d:ℕ): Function.Surjective (@recEmbed b d) := by
  rintro ⟨⟨j,i⟩,s⟩
  revert i
  refine Fin.cases ?_ ?_ j
  · intro i
    refine ⟨Sum.inl s,?_⟩
    have hi : i.val=0 := by
      have hil:=i.isLt
      change i.val<b^0 at hil
      simp at hil
      omega
    have h' : i=⟨0,by change 0<b^0; simp⟩ := Fin.ext hi
    subst i
    rfl
  · intro j i
    let ki := (branchIndexEquiv b j.val).symm i
    refine ⟨Sum.inr (ki.1,node j ki.2 s),?_⟩
    change node j.succ (branchIndexEquiv b j.val (ki.1,ki.2)) s=node j.succ i s
    congr 1
    exact (branchIndexEquiv b j.val).apply_symm_apply i

noncomputable def recEquiv (b d:ℕ):Bool ⊕ (Fin b×TreeVertex b d) ≃ TreeVertex b (d+1) :=
  Equiv.ofBijective recEmbed ⟨recEmbed_inj b d,recEmbed_surj b d⟩

theorem recEquiv_root {b d:ℕ}(s:Bool):
    recEquiv b d (Sum.inl s)=rootEmbed s := rfl

theorem recEquiv_branch {b d:ℕ}(k:Fin b)(v:TreeVertex b d):
    recEquiv b d (Sum.inr (k,v))=branchEmbed k v := rfl


theorem root_root_not_adj (b d:ℕ)(s t:Bool):
    ¬(treeGraph b (d+1)).Adj (rootEmbed s) (rootEmbed t) := by
  intro h
  rcases h with h|h <;> have H:=h.1 <;> change (0:ℕ)=1 at H <;> omega

theorem root_branch_adj {b d:ℕ}(_hb:0<b)(s:Bool)(k:Fin b)(v:TreeVertex b d):
    (treeGraph b (d+1)).Adj (rootEmbed s) (branchEmbed k v) ↔ v.1.1.val=0 := by
  change (((v.1.1.val+1=0+1) ∧ (branchIndexEquiv b v.1.1.val (k,v.1.2)).val/b=0) ∨
    (0=v.1.1.val+1+1 ∧ 0/b=(branchIndexEquiv b v.1.1.val (k,v.1.2)).val)) ↔ v.1.1.val=0
  rw [branchIndex_val]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> omega
  · intro h
    left
    constructor
    · omega
    · have hpow:b^v.1.1.val=1 := by rw [h,pow_zero]
      have hi:v.1.2.val<1 := v.1.2.isLt.trans_le hpow.le
      have hiv:v.1.2.val=0 := by omega
      rw [hiv,hpow,one_mul,zero_add,Nat.div_eq_of_lt k.isLt]

theorem branch_parent_iff {b d:ℕ}(hb:0<b)(k l:Fin b)(v w:TreeVertex b d):
    parentRel (branchEmbed k v).1 (branchEmbed l w).1 ↔ k=l ∧ parentRel v.1 w.1 := by
  change (w.1.1.val+1=v.1.1.val+1+1 ∧
    (branchIndexEquiv b w.1.1.val (l,w.1.2)).val/b=(branchIndexEquiv b v.1.1.val (k,v.1.2)).val) ↔
    k=l ∧ (w.1.1.val=v.1.1.val+1 ∧ w.1.2.val/b=v.1.2.val)
  rw [branchIndex_val,branchIndex_val]
  by_cases h:w.1.1.val=v.1.1.val+1
  · simp only [h,true_and]
    have hp : b^w.1.1.val=b*b^v.1.1.val := by rw [h,pow_succ']
    have hw:w.1.2.val<b^v.1.1.val*b := w.1.2.isLt.trans_le (by rw [hp,Nat.mul_comm])
    have hwdiv:w.1.2.val/b<b^v.1.1.val := (Nat.div_lt_iff_lt_mul hb).mpr hw
    have hpos:0<b^v.1.1.val := Nat.pow_pos hb
    have hdiv:(w.1.2.val+b^(v.1.1.val+1)*l.val)/b=w.1.2.val/b+b^v.1.1.val*l.val := by
      rw [pow_succ',Nat.mul_assoc,Nat.add_mul_div_left _ _ hb]
    rw [hdiv]
    constructor
    · intro H
      have Hq:=congrArg (fun n:ℕ=>n/(b^v.1.1.val)) H
      rw [Nat.add_mul_div_left _ _ hpos,Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt hwdiv,Nat.div_eq_of_lt v.1.2.isLt,zero_add,zero_add] at Hq
      have hk:k=l := Fin.ext Hq.symm
      refine ⟨hk,?_⟩
      rw [hk] at H
      omega
    · rintro ⟨rfl,H⟩
      rw [H]
  · simp [h]

theorem branch_branch_adj {b d:ℕ}(hb:0<b)(k l:Fin b)(v w:TreeVertex b d):
    (treeGraph b (d+1)).Adj (branchEmbed k v) (branchEmbed l w) ↔
      k=l ∧ (treeGraph b d).Adj v w := by
  change (parentRel (branchEmbed k v).1 (branchEmbed l w).1 ∨
    parentRel (branchEmbed l w).1 (branchEmbed k v).1) ↔
      k=l ∧ (parentRel v.1 w.1 ∨ parentRel w.1 v.1)
  rw [branch_parent_iff hb,branch_parent_iff hb]
  constructor
  · rintro (⟨h,H⟩|⟨h,H⟩)
    · exact ⟨h,Or.inl H⟩
    · exact ⟨h.symm,Or.inr H⟩
  · rintro ⟨h,H|H⟩
    · exact Or.inl ⟨h,H⟩
    · exact Or.inr ⟨h.symm,H⟩

end FractionalForest
