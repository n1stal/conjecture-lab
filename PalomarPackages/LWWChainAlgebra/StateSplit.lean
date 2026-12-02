module
public import StateModel
@[expose] public section
namespace LWWAlgebra
open Finset Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

def prefixRaw {m:ℕ}(a:RawState E (m+1)):RawState E m :=
  (fun i=>a.1 i.castSucc,fun i=>a.2.1 i.castSucc,a.2.2)

def lastFlat {m:ℕ}(a:RawState E (m+1)):Finset E:=a.1 (Fin.last m).castSucc
def lastDecor {m:ℕ}(a:RawState E (m+1)):Finset E:=a.2.1 (Fin.last m)

theorem prefix_valid (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a:State M U (m+1) odd):
    Valid M (lastFlat a.val) m odd (prefixRaw a.val) := by
  refine ⟨fun i=>valid_flat M a.property i.castSucc,fun i j h=>valid_mono M a.property (by simpa using h),rfl,?_,?_⟩
  · intro i
    change good M (a.val.1 i.castSucc.castSucc) (a.val.1 i.succ.castSucc) (a.val.2.1 i.castSucc)
    have h:=valid_decor M a.property i.castSucc
    rwa [show i.castSucc.succ=i.succ.castSucc from Fin.ext rfl] at h
  · cases odd
    · change a.val.2.2=∅
      exact valid_even M a.property
    · change good M ∅ (a.val.1 0) a.val.2.2
      exact valid_odd M a.property

theorem lastFlat_mem (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a:State M U (m+1) odd):
    lastFlat a.val∈flatChoices M U :=
  mem_filter.mpr ⟨mem_powerset.mpr (valid_within M a.property _),valid_flat M a.property _⟩

theorem lastDecor_mem (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a:State M U (m+1) odd):
    lastDecor a.val∈goodChoices M (lastFlat a.val) U := by
  have h:=valid_decor M a.property (Fin.last m)
  rw [show (Fin.last m).succ=Fin.last (m+1) from Fin.ext rfl,valid_top M a.property] at h
  exact mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩

def splitState (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a:State M U (m+1) odd):
    Σ F:↥(flatChoices M U),State M F.val m odd × ↥(goodChoices M F.val U) :=
  ⟨⟨lastFlat a.val,lastFlat_mem M U m odd a⟩,
    ⟨⟨prefixRaw a.val,prefix_valid M U m odd a⟩,⟨lastDecor a.val,lastDecor_mem M U m odd a⟩⟩⟩

def appendFn {α:Type*}{n:ℕ}(f:Fin n→α)(x:α):Fin (n+1)→α := @Fin.snoc n (fun _=>α) f x

@[simp] theorem appendFn_last {α:Type*}{n:ℕ}(f:Fin n→α)(x:α):appendFn f x (Fin.last n)=x:=Fin.snoc_last _ _
@[simp] theorem appendFn_castSucc {α:Type*}{n:ℕ}(f:Fin n→α)(x:α)(i:Fin n):appendFn f x i.castSucc=f i:=Fin.snoc_castSucc _ _ _
theorem appendFn_init {α:Type*}{n:ℕ}(f:Fin (n+1)→α):appendFn (fun i=>f i.castSucc) (f (Fin.last n))=f:=Fin.snoc_init_self _

def appendRaw (U:Finset E){m:ℕ}(a:RawState E m)(S:Finset E):RawState E (m+1) :=
  (appendFn a.1 U,appendFn a.2.1 S,a.2.2)

theorem append_valid (M:Matroid E)(U:Finset E)(hU:flat M U)(m:ℕ)(odd:Bool)
    (F:↥(flatChoices M U))(a:State M F.val m odd)(S:↥(goodChoices M F.val U)):
    Valid M U (m+1) odd (appendRaw U a.val S.val) := by
  have hFU:F.val⊆U:=mem_powerset.mp (mem_filter.mp F.property).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    change flat M (appendFn a.val.1 U i)
    induction i using Fin.lastCases with
    | last => simpa using hU
    | cast i => simpa using valid_flat M a.property i
  · intro i j hij
    change appendFn a.val.1 U i⊆appendFn a.val.1 U j
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => rfl
      | cast i => simpa using (valid_within M a.property i).trans hFU
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim ((not_le_of_gt (Fin.castSucc_lt_last j)) hij)
      | cast i => simpa using valid_mono M a.property (show i≤j by simpa using hij)
  · exact appendFn_last _ _
  · intro i
    induction i using Fin.lastCases with
    | last =>
      change good M (appendFn a.val.1 U (Fin.last m).castSucc) (appendFn a.val.1 U (Fin.last m).succ) (appendFn a.val.2.1 S.val (Fin.last m))
      rw [show (Fin.last m).succ=Fin.last (m+1) from Fin.ext rfl,appendFn_castSucc,appendFn_last,appendFn_last,valid_top M a.property]
      exact (mem_filter.mp S.property).2
    | cast i =>
      change good M (appendFn a.val.1 U i.castSucc.castSucc) (appendFn a.val.1 U i.castSucc.succ) (appendFn a.val.2.1 S.val i.castSucc)
      rw [show i.castSucc.succ=i.succ.castSucc from Fin.ext rfl,appendFn_castSucc,appendFn_castSucc,appendFn_castSucc]
      exact valid_decor M a.property i
  · cases odd
    · change a.val.2.2=∅
      exact valid_even M a.property
    · change good M ∅ (appendFn a.val.1 U (0:Fin (m+2))) a.val.2.2
      rw [show (0:Fin (m+2))=(0:Fin (m+1)).castSucc from rfl,appendFn_castSucc]
      exact valid_odd M a.property

def appendState (M:Matroid E)(U:Finset E)(hU:flat M U)(m:ℕ)(odd:Bool)
    (p:Σ F:↥(flatChoices M U),State M F.val m odd × ↥(goodChoices M F.val U)):State M U (m+1) odd :=
  ⟨appendRaw U p.2.1.val p.2.2.val,append_valid M U hU m odd p.1 p.2.1 p.2.2⟩

universe u v
theorem prod_mk_heq {α α':Type u}{β β':Type v}{a:α}{a':α'}{b:β}{b':β'}
    (ha:HEq a a')(hb:HEq b b'):HEq (a,b) (a',b') := by
  cases ha; cases hb; rfl

def splitEquiv (M:Matroid E)(U:Finset E)(hU:flat M U)(m:ℕ)(odd:Bool):
    State M U (m+1) odd ≃ Σ F:↥(flatChoices M U),State M F.val m odd × ↥(goodChoices M F.val U) where
  toFun:=splitState M U m odd
  invFun:=appendState M U hU m odd
  left_inv a:=by
    apply Subtype.ext
    apply Prod.ext
    · change appendFn (fun i=>a.val.1 i.castSucc) U = a.val.1
      calc
        _ = appendFn (fun i=>a.val.1 i.castSucc) (a.val.1 (Fin.last (m+1))) := congrArg _ (valid_top M a.property).symm
        _ = _ := appendFn_init _
    · apply Prod.ext
      · change appendFn (fun i=>a.val.2.1 i.castSucc) (a.val.2.1 (Fin.last m))=a.val.2.1
        exact appendFn_init _
      · rfl
  right_inv p:=by
    rcases p with ⟨F,a,S⟩
    have hF : (splitState M U m odd (appendState M U hU m odd ⟨F,a,S⟩)).1=F := by
      apply Subtype.ext
      change appendFn a.val.1 U (Fin.last m).castSucc=F.val
      rw [appendFn_castSucc,valid_top M a.property]
    have hFval : lastFlat (appendState M U hU m odd ⟨F,a,S⟩).val=F.val := congrArg Subtype.val hF
    apply Sigma.ext hF
    apply prod_mk_heq
    · apply (Subtype.heq_iff_coe_eq (by
        intro x
        change Valid M (lastFlat (appendState M U hU m odd ⟨F,a,S⟩).val) m odd x ↔ Valid M F.val m odd x
        rw [hFval])).2
      apply Prod.ext
      · funext i
        change appendFn a.val.1 U i.castSucc=a.val.1 i
        exact appendFn_castSucc _ _ _
      · apply Prod.ext
        · funext i
          change appendFn a.val.2.1 S.val i.castSucc=a.val.2.1 i
          exact appendFn_castSucc _ _ _
        · rfl
    · apply (Subtype.heq_iff_coe_eq (by
        intro x
        change x∈goodChoices M (lastFlat (appendState M U hU m odd ⟨F,a,S⟩).val) U ↔ x∈goodChoices M F.val U
        rw [hFval])).2
      change appendFn a.val.2.1 S.val (Fin.last m)=S.val
      exact appendFn_last _ _

end
end LWWAlgebra
