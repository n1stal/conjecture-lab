module
public import GenusModel
@[expose] public section
namespace GenusTutteStep
open Classical
noncomputable section

def flipBit {k:ℕ} (i:Fin k) (x:Fin k→Bool) : Fin k→Bool :=
  Function.update x i (!x i)

@[simp] theorem flipBit_same {k:ℕ} (i:Fin k) (x:Fin k→Bool) : flipBit i x i=(!x i) := by
  simp [flipBit]
theorem flipBit_other {k:ℕ} {i j:Fin k} (h:j≠i) (x:Fin k→Bool) : flipBit i x j=x j := by
  simp [flipBit,Function.update_of_ne h]

theorem flipBit_involutive {k:ℕ} (i:Fin k) : Function.Involutive (flipBit i) := by
  intro x
  funext j
  by_cases h:j=i
  · subst j
    simp
  · rw [flipBit_other h,flipBit_other h]

def flipEquiv {k:ℕ} (i:Fin k) : (Fin k→Bool)≃(Fin k→Bool) :=
  ⟨flipBit i,flipBit i,flipBit_involutive i,flipBit_involutive i⟩

def boolOutputs {k h:ℕ} (T:Fin h→Test k) (x:Fin k→Bool) : Fin h→Bool :=
  fun j=>testBool x (T j)

theorem output_balanced {k:ℕ} (T:Fin k→Test k) (hSurj:Function.Surjective (boolOutputs T)) (i:Fin k) :
    Fintype.card {x:Fin k→Bool // testBool x (T i)=true}
      =Fintype.card {x:Fin k→Bool // testBool x (T i)=false} := by
  have hBij:Function.Bijective (boolOutputs T):=⟨Finite.injective_iff_surjective.mpr hSurj,hSurj⟩
  let e:=Equiv.ofBijective (boolOutputs T) hBij
  let p:=e.trans ((flipEquiv i).trans e.symm)
  apply Fintype.card_congr (p.subtypeEquiv ?_)
  intro x
  have he (z:Fin k→Bool): boolOutputs T (p z)=flipBit i (boolOutputs T z) := by
    change e (e.symm (flipBit i (e z)))=flipBit i (e z)
    simp
  have hi:=congrFun (he x) i
  change testBool (p x) (T i)=flipBit i (boolOutputs T x) i at hi
  rw [flipBit_same] at hi
  change testBool (p x) (T i)=(!testBool x (T i)) at hi
  rw [hi]
  cases testBool x (T i) <;> simp

theorem and_unbalanced {k:ℕ} (p:Pair k) :
    Fintype.card {x:Fin k→Bool // testBool x (Sum.inr (p,false))=true} <
    Fintype.card {x:Fin k→Bool // testBool x (Sum.inr (p,false))=false} := by
  let a:=p.val.1
  let b:=p.val.2
  have hab:a≠b:=ne_of_lt p.property
  have hvals (x:{x:Fin k→Bool // testBool x (Sum.inr (p,false))=true}):x.val a=true∧x.val b=true:=by
    simpa [testBool,a,b] using x.property
  let f : {x:Fin k→Bool // testBool x (Sum.inr (p,false))=true} →
      {x:Fin k→Bool // testBool x (Sum.inr (p,false))=false} :=
    fun x=>⟨flipBit a x.val,by
      have hx:=hvals x
      change (flipBit a x.val a && flipBit a x.val b)=false
      rw [flipBit_same,hx.1]
      rfl⟩
  apply Fintype.card_lt_of_injective_not_surjective f
  · intro x y hxy
    apply Subtype.ext
    exact (flipBit_involutive a).injective (congrArg Subtype.val hxy)
  · intro hs
    let z : {x:Fin k→Bool // testBool x (Sum.inr (p,false))=false}:=⟨fun _=>false,rfl⟩
    obtain ⟨x,hx⟩:=hs z
    have he:=congrFun (congrArg Subtype.val hx) b
    change flipBit a x.val b=false at he
    rw [flipBit_other hab.symm,(hvals x).2] at he
    contradiction

theorem or_unbalanced {k:ℕ} (p:Pair k) :
    Fintype.card {x:Fin k→Bool // testBool x (Sum.inr (p,true))=false} <
    Fintype.card {x:Fin k→Bool // testBool x (Sum.inr (p,true))=true} := by
  let a:=p.val.1
  let b:=p.val.2
  have hab:a≠b:=ne_of_lt p.property
  have hvals (x:{x:Fin k→Bool // testBool x (Sum.inr (p,true))=false}):x.val a=false∧x.val b=false:=by
    simpa [testBool,a,b] using x.property
  let f : {x:Fin k→Bool // testBool x (Sum.inr (p,true))=false} →
      {x:Fin k→Bool // testBool x (Sum.inr (p,true))=true} :=
    fun x=>⟨flipBit a x.val,by
      have hx:=hvals x
      change (flipBit a x.val a || flipBit a x.val b)=true
      rw [flipBit_same,hx.1]
      rfl⟩
  apply Fintype.card_lt_of_injective_not_surjective f
  · intro x y hxy
    apply Subtype.ext
    exact (flipBit_involutive a).injective (congrArg Subtype.val hxy)
  · intro hs
    let z : {x:Fin k→Bool // testBool x (Sum.inr (p,true))=true}:=⟨fun _=>true,rfl⟩
    obtain ⟨x,hx⟩:=hs z
    have he:=congrFun (congrArg Subtype.val hx) b
    change flipBit a x.val b=true at he
    rw [flipBit_other hab.symm,(hvals x).2] at he
    contradiction

theorem surj_tests_identity {k:ℕ} (T:Fin k→Test k) (hSurj:Function.Surjective (boolOutputs T)) :
    ∃ e:Equiv.Perm (Fin k),∀i,T i=Sum.inl (e i) := by
  have hi(i:Fin k):∃ j,T i=Sum.inl j:=by
    rcases h:T i with j|⟨p,b⟩
    · exact ⟨j,rfl⟩
    · have hbal:=output_balanced T hSurj i
      rw [h] at hbal
      cases b
      · exact False.elim ((ne_of_lt (and_unbalanced p)) hbal)
      · exact False.elim ((ne_of_lt (or_unbalanced p)) hbal.symm)
  let f:Fin k→Fin k:=fun i=>Classical.choose (hi i)
  have hf(i:Fin k):T i=Sum.inl (f i):=Classical.choose_spec (hi i)
  have hinj:Function.Injective f:=by
    intro i j hij
    by_contra hne
    obtain ⟨x,hx⟩:=hSurj (fun l=>decide (l=i))
    have hxi:=congrFun hx i
    have hxj:=congrFun hx j
    change testBool x (T i)=decide (i=i) at hxi
    change testBool x (T j)=decide (j=i) at hxj
    simp [hf,testBool,hij] at hxi
    simp [hf,testBool,Ne.symm hne] at hxj
    rw [hxi] at hxj
    contradiction
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf⟩

end
end GenusTutteStep
