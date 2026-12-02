module
public import GerlingInsert
@[expose] public section
namespace Gerling
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n:ℕ}(G:Graph n)(y:ℕ)

local instance specialFintype (S:Finset (Fin n)):Fintype (Special G S y) := by
  unfold Special
  infer_instance

local instance availableFinite (T:Finset (Fin n))(v:Fin n)(f:Special G T y):
    Finite (Available G y T v f) := by
  unfold Available
  infer_instance

theorem special_insert_count (T:Finset (Fin n))(v:Fin n)
    (hs:∀i j,G i j=G j i)(hl:G v v=false)(hc:EarlierClique G)(hm:∀i∈T,i<v):
    specialCount G (insert v T) y = specialCount G T y * (y-(T.filter (fun i=>G v i=true)).card) := by
  have hv:v∉T:=fun h=>(lt_irrefl v) (hm v h)
  unfold specialCount
  rw [Nat.card_congr (insertSpecialEquiv G y T v hs hl hv),Nat.card_sigma]
  simp only [available_card G y T v _ hc hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  norm_cast

theorem special_empty : specialCount G ∅ y=1 := by
  unfold specialCount
  let f:(↥(∅:Finset (Fin n)))→Fin y:=fun i=>False.elim (notMem_empty _ i.property)
  let c:Special G ∅ y:=⟨f,by intro i;exact False.elim (notMem_empty _ i.property)⟩
  let e:Special G ∅ y≃Unit:={
    toFun:=fun _=>()
    invFun:=fun _=>c
    left_inv:=by intro x;apply Subtype.ext;funext i;exact False.elim (notMem_empty _ i.property)
    right_inv:=by intro x;cases x;rfl
  }
  rw [Nat.card_congr e]
  simp

theorem special_count_product (hs:∀i j,G i j=G j i)(hc:EarlierClique G)
    (S:Finset (Fin n))(hl:LoopfreeOn G S):
    specialCount G S y=∏v∈S,(y - earlierCount G S v) := by
  induction S using Finset.induction_on_max with
  | empty => simp [special_empty G y]
  | insert v T hm ih =>
    have hv:v∉T:=fun h=>(lt_irrefl v) (hm v h)
    have hloop:G v v=false:=hl _ (mem_insert_self _ _)
    have hlt:LoopfreeOn G T:=fun i hi=>hl i (mem_insert_of_mem hi)
    rw [special_insert_count G y T v hs hloop hc hm,ih hlt,Finset.prod_insert hv]
    have he:earlierCount G (insert v T) v=(T.filter (fun i=>G v i=true)).card := by
      unfold earlierCount
      congr 1
      apply Finset.ext
      intro i
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hi,hil,hig⟩
        exact ⟨hi.resolve_left (ne_of_lt hil),hig⟩
      · rintro ⟨hi,hig⟩
        exact ⟨Or.inr hi,hm _ hi,hig⟩
    rw [he,mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro u hu
    congr 1
    unfold earlierCount
    congr 1
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨hi,hil,hig⟩
      exact ⟨Or.inr hi,hil,hig⟩
    · rintro ⟨hi,hil,hig⟩
      refine ⟨hi.resolve_left (fun h=> ?_),hil,hig⟩
      exact (not_lt_of_ge (le_of_lt (hm _ hu))) (h ▸ hil)

def predictedCount (S:Finset (Fin n)):ℕ :=
  if LoopfreeOn G S then ∏v∈S,(y-earlierCount G S v) else 0

theorem specialCount_eq_predicted (hs:∀i j,G i j=G j i)(hc:EarlierClique G)
    (S:Finset (Fin n)):specialCount G S y=predictedCount G y S := by
  unfold predictedCount
  split
  · exact special_count_product G y hs hc S ‹_›
  · exact specialCount_zero_of_loop G y ‹_›

theorem colourCount_eq_predicted (hs:∀i j,G i j=G j i)(hc:EarlierClique G)(z:ℕ):
    colourCount G y z=∑S:Finset (Fin n),predictedCount G y S*z^(n-S.card) := by
  rw [colourCount_eq_sum]
  exact Finset.sum_congr rfl (fun S _=>by rw [specialCount_eq_predicted G y hs hc])

end
end Gerling
