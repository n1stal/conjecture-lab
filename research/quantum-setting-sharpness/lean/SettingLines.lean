module
public import SettingCell
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
namespace SettingSharp.Lines
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
abbrev X (n:ℕ):=Fin (n+3)
abbrev A (a:ℕ):=Fin (a+2)

def pred {n:ℕ}(i:X n):X n:=⟨if i.val=0 then n+2 else i.val-1,by split<;>omega⟩

theorem pred_ne {n:ℕ}(i:X n):pred i≠i:=by
  intro h
  have e:=congrArg Fin.val h
  change (if i.val=0 then n+2 else i.val-1)=i.val at e
  have hi:=i.isLt
  split_ifs at e <;>omega

theorem pred_twice_ne {n:ℕ}(i:X n):pred (pred i)≠i:=by
  intro h
  have e:=congrArg Fin.val h
  change (if (pred i).val=0 then n+2 else (pred i).val-1)=i.val at e
  have hp:(pred i).val=(if i.val=0 then n+2 else i.val-1):=rfl
  rw[hp] at e
  have hi:=i.isLt
  split_ifs at e <;>omega

theorem pred_inj {n:ℕ}:Function.Injective (@pred n):=by
  intro i j h
  have e:=congrArg Fin.val h
  change (if i.val=0 then n+2 else i.val-1)=(if j.val=0 then n+2 else j.val-1) at e
  have hi:=i.isLt
  have hj:=j.isLt
  apply Fin.ext
  split_ifs at e <;>omega

def lineCell (n a:ℕ)(i:X n):Cell (X n) (A a) where
  fixed:=Finset.univ.erase i
  target:=fun x=>if x=pred i then 1 else 0

theorem line_patch (n a:ℕ)(i:X n)(v:A a):
    (lineCell n a i).Contains (patch (lineCell n a i).target i v):=by
  intro x hx
  exact patch_ne _ _ (Finset.mem_erase.mp hx).1

theorem line_disjoint (n a:ℕ)(i j:X n)(ne:i≠j)(w:X n→A a)
    (hi:(lineCell n a i).Contains w)(hj:(lineCell n a j).Contains w):False:=by
  classical
  by_cases E:j=pred i
  · have z:pred j≠i:=by rw[E];exact pred_twice_ne _
    have p:=hi (pred j) (by simp[lineCell,z])
    have q:=hj (pred j) (by simp[lineCell,pred_ne])
    have e:pred j≠pred i:=fun h=>ne ((pred_inj h).symm)
    simp[lineCell,e] at p
    simp[lineCell] at q
    have impossible:(0:A a)=1:=p.symm.trans q
    exact (by simp : (0:A a)≠1) impossible
  · have z:pred i≠j:=Ne.symm E
    have p:=hi (pred i) (by simp[lineCell,pred_ne])
    have q:=hj (pred i) (by simp[lineCell,z])
    have e:pred i≠pred j:=fun h=>ne (pred_inj h)
    simp[lineCell] at p
    simp[lineCell,e] at q
    have impossible:(0:A a)=1:=q.symm.trans p
    exact (by simp : (0:A a)≠1) impossible

abbrev Rem (n a:ℕ):={w:X n→A a // ∀i:X n,¬(lineCell n a i).Contains w}
instance remFinite (n a:ℕ):Fintype (Rem n a):=by classical infer_instance
abbrev Y (n a:ℕ):=Sum (X n) (Rem n a)

variable {I C:Type} [Fintype I]
def single (w:I→C) : Cell I C where
  fixed:=Finset.univ
  target:=w
theorem single_mem (w v:I→C): (single w).Contains v↔v=w:=by
  constructor
  · intro h;funext x;exact h x (Finset.mem_univ x)
  · rintro rfl;exact Cell.target_mem _

def cells (n a:ℕ):Y n a→Cell (X n) (A a)
  | .inl i =>lineCell n a i
  | .inr w=>single w.val

theorem partition (n a:ℕ)(w:X n→A a):
    ∃y:Y n a,(cells n a y).Contains w∧∀z:Y n a,(cells n a z).Contains w→z=y:=by
  classical
  by_cases h:∃i:X n,(lineCell n a i).Contains w
  · obtain ⟨i,hi⟩:=h
    refine ⟨.inl i,hi,?_⟩
    intro z hz
    cases z with
    | inl j =>
      have e:j=i:=by
        by_contra ne
        exact line_disjoint n a j i ne w hz hi
      simp[e]
    | inr v =>
      have e:w=v.val:=(single_mem _ _).mp hz
      exact (v.property i (e▸hi)).elim
  · have hw:∀i:X n,¬(lineCell n a i).Contains w:=fun i hi=>h ⟨i,hi⟩
    refine ⟨.inr ⟨w,hw⟩,Cell.target_mem _,?_⟩
    intro z hz
    cases z with
    | inl i =>exact (hw i hz).elim
    | inr v =>
      have e:w=v.val:=(single_mem _ _).mp hz
      congr 1
      exact Subtype.ext e.symm

def encode (n a:ℕ):Sum (X n×A a) (Rem n a)→(X n→A a)
  | .inl (i,v)=>patch (lineCell n a i).target i v
  | .inr w=>w.val

theorem encode_inj (n a:ℕ):Function.Injective (encode n a):=by
  intro u v e
  cases u with
  | inl u =>
    rcases u with ⟨i,c⟩
    cases v with
    | inl v =>
      rcases v with ⟨j,d⟩
      have hi:=line_patch n a i c
      have hj:=line_patch n a j d
      have h:=show i=j by
        by_contra ne
        exact line_disjoint n a i j ne (encode n a (.inl (i,c))) hi (e.symm▸hj)
      subst j
      have z:=congrFun e i
      change patch (lineCell n a i).target i c i=patch (lineCell n a i).target i d i at z
      simp at z
      subst d
      rfl
    | inr w =>
      change patch (lineCell n a i).target i c=w.val at e
      exact (w.property i (e▸line_patch n a i c)).elim
  | inr w =>
    cases v with
    | inl v =>
      rcases v with ⟨j,d⟩
      change w.val=patch (lineCell n a j).target j d at e
      exact (w.property j (e.symm▸line_patch n a j d)).elim
    | inr w' =>
      congr 1
      exact Subtype.ext e

theorem encode_surj (n a:ℕ):Function.Surjective (encode n a):=by
  intro w
  classical
  by_cases h:∃i:X n,(lineCell n a i).Contains w
  · obtain ⟨i,hi⟩:=h
    refine ⟨.inl (i,w i),?_⟩
    funext x
    change patch (lineCell n a i).target i (w i) x=w x
    by_cases e:x=i
    · subst x;simp
    · rw[patch_ne _ _ e]
      exact (hi x (by simp[lineCell,e])).symm
  · exact ⟨.inr ⟨w,fun i hi=>h ⟨i,hi⟩⟩,rfl⟩

theorem exact_count (n a:ℕ):
    Fintype.card (Y n a)=(a+2)^(n+3)-(n+3)*(a+1):=by
  classical
  have e:=Fintype.card_congr (Equiv.ofBijective (encode n a) ⟨encode_inj n a,encode_surj n a⟩)
  simp only[Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun] at e ⊢
  have d:(n+3)*(a+2)=(n+3)*(a+1)+(n+3):=by ring
  rw[d] at e
  omega

theorem other (n a:ℕ)(y:Y n a):Nonempty {z:Y n a // z≠y}:=by
  classical
  by_cases h:y=Sum.inl 0
  · refine ⟨⟨Sum.inl 1,?_⟩⟩
    rw[h]
    simp
  · exact ⟨⟨Sum.inl 0,Ne.symm h⟩⟩

theorem alternate (a:ℕ)(u:A a):∃v:A a,v≠u:=by
  by_cases h:u=0
  · exact ⟨1,by rw[h];simp⟩
  · exact ⟨0,Ne.symm h⟩

theorem laws (n a:ℕ):NormalLaws (cellForm (cells n a)):=by
  classical
  refine cell_laws _ (partition n a) ?_ ?_ (alternate a)
  · intro y
    cases y with
    | inl i =>exact ⟨pred i,by simp[cells,lineCell,pred_ne]⟩
    | inr w=>exact ⟨0,by simp[cells,single]⟩
  · intro x
    exact ⟨.inl x,line_patch n a x⟩

def double (n a:ℕ):DoubleTie (cellForm (cells n a)):=by
  classical
  let i:X n:=0
  let j:=pred i
  let k:=pred j
  have jmem:j∈(cells n a (.inl i)).fixed:=by simp[cells,lineCell,j,pred_ne]
  have kmem:k∈(cells n a (.inl i)).fixed:=by simp[cells,lineCell,k,j,pred_twice_ne]
  have ne:j≠k:=Ne.symm (pred_ne j)
  let u:=Classical.choose (alternate a ((cells n a (.inl i)).target j))
  have hu:=Classical.choose_spec (alternate a ((cells n a (.inl i)).target j))
  let v:=Classical.choose (alternate a ((cells n a (.inl i)).target k))
  have hv:=Classical.choose_spec (alternate a ((cells n a (.inl i)).target k))
  exact cell_double _ (laws n a) (.inl i) j k jmem kmem ne u v hu hv
end
end SettingSharp.Lines
