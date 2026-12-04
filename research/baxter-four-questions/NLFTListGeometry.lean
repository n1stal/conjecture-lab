module
public import BaxterPacketSym
public import Mathlib.Data.List.Sort

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Finite native potentials are listed in strictly increasing integer
order. Inserting any omitted zero index is the physical identity. -/
def OrderedL (L:List (ℤ × ℂ)):Prop:=L.Pairwise (fun x y=>x.1<y.1)
def listMass (L:List (ℤ × ℂ)):ℝ:=(L.map fun x=>‖x.2‖).sum

lemma listMass_nonneg (L:List (ℤ × ℂ)):0≤listMass L := by
  induction L with
  | nil => simp [listMass]
  | cons x L ih => simpa [listMass] using add_nonneg (norm_nonneg x.2) ih

@[simp] lemma listMass_append (L R:List (ℤ × ℂ)):
    listMass (L++R)=listMass L+listMass R:=by simp [listMass]

lemma listMass_interval (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    listMass (intervalList F lo n)=blockMass F lo n := by
  induction n with
  | zero => simp [listMass]
  | succ n ih => rw [intervalList_succ,listMass_append,ih,blockMass_succ];simp [listMass]

lemma ordered_interval (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):OrderedL (intervalList F lo n):=by
  unfold OrderedL intervalList
  rw [List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro a b hab
  change lo+(a:ℤ)<lo+(b:ℤ)
  omega

lemma mem_interval (F:ℤ→ℂ)(lo:ℤ)(n:ℕ)(x:ℤ × ℂ)(hx:x∈intervalList F lo n):
    lo≤x.1 ∧ x.1<lo+(n:ℤ) ∧ x.2=F x.1 := by
  unfold intervalList at hx
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
  have hh:=List.mem_range.mp hi
  exact ⟨by simp,by omega,rfl⟩

lemma ordered_append (L R:List (ℤ × ℂ))(hL:OrderedL L)(hR:OrderedL R)
    (h:∀x∈L,∀y∈R,x.1<y.1):OrderedL (L++R) := by
  unfold OrderedL at *
  exact List.pairwise_append.mpr ⟨hL,hR,h⟩

def shiftPair (t:ℤ)(p:LoopPair):LoopPair:=⟨p.a,shift t p.b⟩
def shiftList (t:ℤ)(L:List (ℤ × ℂ)):List (ℤ × ℂ):=L.map fun x=>(x.1+t,x.2)

@[simp] lemma shiftPair_one (t:ℤ):shiftPair t pairOne=pairOne:=by
  apply loop_ext <;> simp [shiftPair,pairOne,shift]

lemma shiftPair_mul (s:Mode)(t:ℤ)(p q:LoopPair):
    shiftPair t (pairMul s p q)=pairMul s (shiftPair t p) (shiftPair t q) := by
  apply loop_ext
  · change p.a*q.a+signL s*p.b*reflect q.b=
      p.a*q.a+signL s*shift t p.b*reflect (shift t q.b)
    rw [reflect_shift]
    have he:signL s*shift t p.b*shift (-t) (reflect q.b)=signL s*(shift t p.b*shift (-t) (reflect q.b)):=by ring
    rw [he,shift_mul,add_neg_cancel,shift_zero]
    ring
  · change shift t (p.a*q.b+p.b*reflect q.a)=p.a*shift t q.b+shift t p.b*reflect q.a
    unfold shift
    ring

lemma shiftPair_transfer (s:Mode)(t k:ℤ)(c:ℂ):
    shiftPair t (transfer s k c)=transfer s (k+t) c := by
  apply loop_ext
  · rfl
  · simp [shiftPair,transfer,shift,mono_mul_mono,add_comm t k]

theorem shifted_product (s:Mode)(t:ℤ)(L:List (ℤ × ℂ)):
    finiteProduct s (shiftList t L)=shiftPair t (finiteProduct s L) := by
  induction L with
  | nil => simp [shiftList]
  | cons x L ih =>
    obtain ⟨k,c⟩:=x
    change pairMul s (transfer s (k+t) c) (finiteProduct s (shiftList t L))=_
    rw [ih,finiteProduct_cons,shiftPair_mul,shiftPair_transfer]

lemma shiftList_mass (t:ℤ)(L:List (ℤ × ℂ)):
    listMass (shiftList t L)=listMass L:=by
  simp [shiftList,listMass,List.map_map,Function.comp_def]

lemma shiftList_order (t:ℤ)(L:List (ℤ × ℂ))(hL:OrderedL L):OrderedL (shiftList t L):=by
  unfold OrderedL shiftList
  rw [List.pairwise_map]
  apply hL.imp
  intro x y h
  change x.1+t<y.1+t
  omega

lemma mem_shiftList (t:ℤ)(L:List (ℤ × ℂ))(x:ℤ × ℂ)(hx:x∈shiftList t L):
    ∃y∈L,x.1=y.1+t ∧ x.2=y.2 := by
  obtain ⟨y,hy,he⟩:=List.mem_map.mp hx
  exact ⟨y,hy,by rw [←he],by rw [←he]⟩

/-- Reversing the physical order and simultaneously sending
(k,F_k) to (-k,-conj F_k) yields the exact mirror (a,-b*).
No illegal reordering of the original potential is performed. -/
def mirrorPair (p:LoopPair):LoopPair:=⟨p.a,-reflect p.b⟩
def mirrorEntry (x:ℤ × ℂ):ℤ × ℂ:=(-x.1,-star x.2)
def mirrorList (L:List (ℤ × ℂ)):List (ℤ × ℂ):=L.reverse.map mirrorEntry

lemma mirrorPair_one:mirrorPair pairOne=pairOne:=by apply loop_ext <;> simp [mirrorPair,pairOne]

lemma mirrorPair_mul (s:Mode)(p q:LoopPair):
    mirrorPair (pairMul s p q)=pairMul s (mirrorPair q) (mirrorPair p) := by
  apply loop_ext <;> simp [mirrorPair,pairMul] <;> ring

lemma mirrorPair_transfer (s:Mode)(k:ℤ)(c:ℂ):
    mirrorPair (transfer s k c)=transfer s (-k) (-star c) := by
  have hn:normalizer s (-star c)=normalizer s c:=by simp [normalizer,norm_neg,norm_star]
  apply loop_ext
  · change scalar (normalizer s c:ℂ)=scalar (normalizer s (-star c):ℂ)
    rw [hn]
  · rw [show (mirrorPair (transfer s k c)).b=
      -(reflect (mono k ((normalizer s c:ℂ)*c))) from rfl]
    rw [reflect_mono,star_mul,show star (normalizer s c:ℂ)=(normalizer s c:ℂ) by simp]
    change -mono (-k) (star c*(normalizer s c:ℂ))=mono (-k) ((normalizer s (-star c):ℂ)*(-star c))
    rw [hn,mul_neg,mul_comm (star c)]
    apply laurent_ext
    intro j
    by_cases h:(-k)=j <;> simp [h]

theorem mirrored_product (s:Mode)(L:List (ℤ × ℂ)):
    finiteProduct s (mirrorList L)=mirrorPair (finiteProduct s L) := by
  induction L with
  | nil => simp [mirrorList,mirrorPair_one]
  | cons x L ih =>
    obtain ⟨k,c⟩:=x
    unfold mirrorList
    rw [List.reverse_cons,List.map_append,finiteProduct_append]
    change pairMul s (finiteProduct s (mirrorList L)) (finiteProduct s [mirrorEntry (k,c)])=_
    rw [ih,finiteProduct_single,finiteProduct_cons,mirrorPair_mul]
    simp [mirrorEntry,mirrorPair_transfer]

lemma mirrorList_mass (L:List (ℤ × ℂ)):listMass (mirrorList L)=listMass L := by
  unfold mirrorList listMass
  simp [List.map_map,Function.comp_def,mirrorEntry,norm_neg,norm_star]

lemma mirrorList_order (L:List (ℤ × ℂ))(hL:OrderedL L):OrderedL (mirrorList L) := by
  unfold OrderedL mirrorList
  rw [List.pairwise_map,List.pairwise_reverse]
  apply hL.imp
  intro x y h
  change -y.1< -x.1
  omega

lemma mem_mirrorList (L:List (ℤ × ℂ))(x:ℤ × ℂ)(hx:x∈mirrorList L):
    ∃y∈L,x.1= -y.1 ∧ x.2= -star y.2 := by
  obtain ⟨y,hy,he⟩:=List.mem_map.mp hx
  exact ⟨y,List.mem_reverse.mp hy,by rw [←he];rfl,by rw [←he];rfl⟩

/-- Exact diagonal support for an ordered increasing list. -/
theorem finiteProduct_support (s:Mode)(L:List (ℤ × ℂ))(hL:OrderedL L):
    HasSupport (finiteProduct s L).a (fun j=>j≤0) ∧
      (∀ k:ℤ,(∀x∈L,k≤x.1)→HasSupport (finiteProduct s L).b (fun j=>k≤j)) := by
  induction L with
  | nil =>
    rw [finiteProduct_nil]
    exact ⟨support_one _ (by norm_num),fun k hk=>support_zero _⟩
  | cons x L ih =>
    obtain ⟨k,c⟩:=x
    have hm:=List.pairwise_cons.mp hL
    have ⟨ha,hb⟩:=ih hm.2
    have hb':HasSupport (finiteProduct s L).b (fun j=>k≤j):=
      hb k (fun y hy=>le_of_lt (hm.1 y hy))
    let p:=finiteProduct s L
    let z:ℂ:=normalizer s c
    have h₁:HasSupport (scalar z*p.a) (fun j=>j≤0):=support_scalar_mul ha _
    have h₂:HasSupport (mono k (z*c)*reflect p.b) (fun j=>j≤0):=
      support_mul (support_mono _ _ (fun j=>j=k) rfl) (support_reflect hb') (fun i j hi hj=>by omega)
    have h₃:HasSupport (signL s*(mono k (z*c)*reflect p.b)) (fun j=>j≤0):=support_sign_mul h₂ _
    constructor
    · rw [finiteProduct_cons]
      change HasSupport (scalar z*p.a+signL s*mono k (z*c)*reflect p.b) _
      rw [mul_assoc]
      exact support_add h₁ h₃
    · intro j hj
      have hk:j≤k:=hj (k,c) (by simp)
      have htail:HasSupport p.b (fun t=>j≤t):=hb j (fun y hy=>hj y (by simp [hy]))
      have h₄:HasSupport (scalar z*p.b) (fun t=>j≤t):=support_scalar_mul htail _
      have h₅:HasSupport (mono k (z*c)*reflect p.a) (fun t=>j≤t):=
        support_mul (support_mono _ _ (fun j=>j=k) rfl) (support_reflect ha) (fun i t hi ht=>by omega)
      rw [finiteProduct_cons]
      exact support_add h₄ h₅

def listNormalizer (s:Mode)(L:List (ℤ × ℂ)):ℝ :=
  (L.map fun x=>normalizer s x.2).prod

theorem finiteProduct_a0 (s:Mode)(L:List (ℤ × ℂ))(hL:OrderedL L):
    coef (finiteProduct s L).a 0=(listNormalizer s L:ℂ) := by
  induction L with
  | nil => simp [pairOne,listNormalizer]
  | cons x L ih =>
    obtain ⟨k,c⟩:=x
    have hm:=List.pairwise_cons.mp hL
    have hh:=finiteProduct_support s L hm.2
    have ht:HasSupport (finiteProduct s L).b (fun j=>k+1≤j):=
      hh.2 (k+1) (fun y hy=>by have :=hm.1 y hy;omega)
    have hz:coef (finiteProduct s L).b k=0:=coef_zero_of_support ht (by omega)
    rw [finiteProduct_cons]
    change coef (scalar (normalizer s c:ℂ)*(finiteProduct s L).a+
      signL s*mono k ((normalizer s c:ℂ)*c)*reflect (finiteProduct s L).b) 0=_
    rw [mul_assoc,coef_add,coef_scalar_mul,ih hm.2]
    unfold signL
    rw [coef_scalar_mul,coef_mono_mul,coef_reflect,show -(0-k)=k by omega,hz,star_zero,mul_zero,mul_zero,add_zero]
    simp [listNormalizer,Complex.ofReal_mul]

lemma listNormalizer_pos (s:Mode)(L:List (ℤ × ℂ))(h:∀x∈L,Admissible s x.2):
    0<listNormalizer s L := by
  induction L with
  | nil => simp [listNormalizer]
  | cons x L ih =>
    change 0<normalizer s x.2*listNormalizer s L
    exact mul_pos (normalizer_pos _ _ (h x (by simp))) (ih (fun y hy=>h y (by simp [hy])))

#print axioms finiteProduct_a0
#print axioms shifted_product
#print axioms mirrored_product
#print axioms ordered_append
#print axioms finiteProduct_support
end BaxterNLFT
end
