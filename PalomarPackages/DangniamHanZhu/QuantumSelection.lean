module
public import QuantumGood
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {M : Type*} [AddCommGroup M] [Module K M]

def pickFamily (f g:V→M) (b:V→Bool) (v:V):M := if b v then g v else f v

-- Maximize the number of independent representatives chosen at distinct sites.
theorem maximal_partial_choice (f g:V→M):
    ∃ (B:Finset V) (b:V→Bool), LinearIndepOn K (pickFamily f g b) (B:Set V) ∧
      ∀ v∉B, f v∈Submodule.span K (pickFamily f g b '' (B:Set V)) ∧
        g v∈Submodule.span K (pickFamily f g b '' (B:Set V)) := by
  classical
  let U := (univ:Finset (Finset V × (V→Bool))).filter
    (fun p=>LinearIndepOn K (pickFamily f g p.2) (p.1:Set V))
  have hU:U.Nonempty:=by
    refine ⟨(∅,fun _=>false),?_⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simpa only [coe_empty] using linearIndepOn_empty K (pickFamily f g (fun _=>false))
  obtain ⟨⟨B,b⟩,hb,hmax⟩:=Finset.exists_max_image U (fun p=>p.1.card) hU
  have hind:LinearIndepOn K (pickFamily f g b) (B:Set V):=(mem_filter.mp hb).2
  refine ⟨B,b,hind,?_⟩
  intro v hv
  have hchoose : ∀ q:Bool,pickFamily f g (Function.update b v q) v∈
      Submodule.span K (pickFamily f g b '' (B:Set V)) := by
    intro q
    by_contra hn
    let b':=Function.update b v q
    have he : Set.EqOn (pickFamily f g b) (pickFamily f g b') (B:Set V) := by
      intro w hw
      have hne:w≠v := fun he=>hv (he ▸ hw)
      simp [pickFamily,b',Function.update_of_ne hne]
    have hEq : pickFamily f g b '' (B:Set V)=pickFamily f g b' '' (B:Set V) :=
      he.image_eq
    have h' : LinearIndepOn K (pickFamily f g b') (insert v (B:Set V)) :=
      (hind.congr he).insert (by rw [←hEq];exact hn)
    have hp:(insert v B,b')∈U:=by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa only [coe_insert] using h'
    have hle:=hmax (insert v B,b') hp
    simp only [card_insert_of_notMem hv] at hle
    omega
  exact ⟨by simpa [pickFamily] using hchoose false,by simpa [pickFamily] using hchoose true⟩

abbrev EndVec (V:Type u) := Vec V→ₗ[K] Vec V
abbrev RowVec (V:Type*) := Vec V→ₗ[K] K

def rows (X:EndVec V) (v:V):RowVec V := (LinearMap.proj v).comp X

def localPick (X Z:EndVec V) (b:V→Bool):EndVec V where
  toFun x v:=if b v then Z x v else X x v
  map_add' x y:=by ext v; cases hb:b v <;> simp [hb,Pi.add_apply]
  map_smul' a x:=by ext v; cases hb:b v <;> simp [hb,Pi.smul_apply]

@[simp] theorem localPick_apply (X Z:EndVec V) (b:V→Bool) (x:Vec V) (v:V):
    localPick X Z b x v=if b v then Z x v else X x v := rfl

theorem pick_rows_apply (X Z:EndVec V) (b:V→Bool) (x:Vec V) (v:V):
    pickFamily (rows X) (rows Z) b v x=localPick X Z b x v := by
  cases hb:b v <;> simp [pickFamily,rows,hb]

def isotropicPair (X Z:EndVec V):Prop :=
  ∀x y,dotForm (X x) (Z y)+dotForm (Z x) (X y)=0

theorem isotope_swap (X Z:EndVec V) (b:V→Bool) (h:isotropicPair X Z):
    isotropicPair (localPick X Z b) (localPick Z X b) := by
  intro x y
  simp only [dot_apply,←sum_add_distrib,localPick_apply]
  have hi:=h x y
  simp only [dot_apply,←sum_add_distrib] at hi
  rw [←hi]
  apply sum_congr rfl
  intro v _
  cases b v <;> simp [add_comm]

theorem span_vanish (f:V→RowVec V) (B:Finset V) (x:Vec V)
    (hx:∀v∈B,f v x=0) (r:RowVec V) (hr:r∈Submodule.span K (f '' (B:Set V))) : r x=0 := by
  exact Submodule.span_induction (p:=fun r _=>r x=0)
    (fun r hr=>by obtain ⟨v,hv,rfl⟩:=hr;exact hx v hv)
    (by simp) (by intro a b _ _ ha hb;simp [ha,hb])
    (by intro a b _ hb;simp [hb]) hr

-- An injective isotropic pair admits independent first coordinates after local swaps.
theorem exists_injective_localPick (X Z:EndVec V)
    (hjoint:∀x,X x=0→Z x=0→x=0) (hiso:isotropicPair X Z):
    ∃ b:V→Bool,Function.Injective (localPick X Z b) := by
  classical
  obtain ⟨B,b,hind,hmax⟩:=maximal_partial_choice (rows X) (rows Z)
  refine ⟨b,?_⟩
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hfirst : localPick X Z b x=0:=LinearMap.mem_ker.mp hx
  have hrow : ∀v,pickFamily (rows X) (rows Z) b v x=0 := by
    intro v;rw [pick_rows_apply,hfirst];rfl
  have hout : ∀v∉B,X x v=0 ∧ Z x v=0 := by
    intro v hv
    exact ⟨span_vanish _ _ x (fun v _=>hrow v) _ (hmax v hv).1,
      span_vanish _ _ x (fun v _=>hrow v) _ (hmax v hv).2⟩
  have hotherout : ∀v∉B,localPick Z X b x v=0:=by
    intro v hv
    obtain ⟨hX,hZ⟩:=hout v hv
    simp [localPick_apply,hX,hZ]
  have hsum : ∑ v∈B,(localPick Z X b x v) • pickFamily (rows X) (rows Z) b v=0 := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply,pick_rows_apply]
    have hi:=isotope_swap X Z b hiso x y
    rw [hfirst] at hi
    simp only [map_zero,LinearMap.zero_apply,zero_add,dot_apply] at hi
    rw [←hi]
    apply sum_subset (subset_univ _)
    intro v _ hv
    rw [hotherout v hv,zero_mul]
  have hotherin : ∀ v∈B,localPick Z X b x v=0 :=
    (linearIndepOn_iff'.mp hind) B (localPick Z X b x) (by intro _ h;exact h) hsum
  have hall : localPick Z X b x=0 := by
    ext v
    by_cases hv:v∈B
    · exact hotherin v hv
    · exact hotherout v hv
  apply hjoint x
  · ext v
    have h1:=congrFun hfirst v
    have h2:=congrFun hall v
    cases hb:b v <;> simp [localPick_apply,hb] at h1 h2
    · exact h1
    · exact h2
  · ext v
    have h1:=congrFun hfirst v
    have h2:=congrFun hall v
    cases hb:b v <;> simp [localPick_apply,hb] at h1 h2
    · exact h2
    · exact h1

#print axioms exists_injective_localPick
end
end QuantumCover
