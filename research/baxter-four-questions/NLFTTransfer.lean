module

public import NLFTLaurent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Range
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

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

/-- Compact means SU(2), split means SU(1,1), in the exact convention
of Alexis--Mnatsakanyan--Oganesyan, arXiv:2610.01711 Eq.(1.1). -/
inductive Mode where
  | compact
  | split
  deriving DecidableEq

def signR : Mode→ℝ
  | .compact => -1
  | .split => 1

def signL (s:Mode):Laurent := scalar (signR s:ℂ)

@[simp] lemma signR_compact:signR .compact= -1:=rfl
@[simp] lemma signR_split:signR .split=1:=rfl
@[simp] lemma signL_compact:signL .compact= -1:=by simp [signL,signR]
@[simp] lemma signL_split:signL .split=1:=by simp [signL,signR]
@[simp] lemma reflect_signL (s:Mode):reflect (signL s)=signL s := by cases s <;> simp
@[simp] lemma signL_sq (s:Mode):signL s*signL s=1 := by cases s <;> simp
@[simp] lemma Wnorm_signL (s:Mode):Wnorm (signL s)=1 := by
  cases s <;> simp [Wnorm_neg]

/-- Actual Fourier coefficients of the first row of a structured
2-by-2 transfer matrix. The second row is determined by the sign and
holomorphic reflection. -/
structure LoopPair where
  a : Laurent
  b : Laurent

@[ext] lemma loop_ext {p q:LoopPair}(ha:p.a=q.a)(hb:p.b=q.b):p=q := by
  cases p
  cases q
  simp_all

def pairOne:LoopPair := ⟨1,0⟩

def pairMul (s:Mode)(p q:LoopPair):LoopPair :=
  ⟨p.a*q.a + signL s*p.b*reflect q.b,
    p.a*q.b+p.b*reflect q.a⟩

def pairInv (p:LoopPair):LoopPair := ⟨reflect p.a,-p.b⟩

def pairDet (s:Mode)(p:LoopPair):Laurent :=
  p.a*reflect p.a-signL s*p.b*reflect p.b

def pairNorm (p:LoopPair):ℝ := Wnorm p.a+Wnorm p.b

lemma pairNorm_nonneg (p:LoopPair):0≤pairNorm p :=
  add_nonneg (Wnorm_nonneg _) (Wnorm_nonneg _)

@[simp] lemma pairNorm_one:pairNorm pairOne=1 := by simp [pairNorm,pairOne]

@[simp] lemma pairMul_one (s:Mode)(p:LoopPair):pairMul s p pairOne=p := by
  apply loop_ext <;> simp [pairMul,pairOne]
@[simp] lemma one_pairMul (s:Mode)(p:LoopPair):pairMul s pairOne p=p := by
  apply loop_ext <;> simp [pairMul,pairOne]

lemma pairMul_assoc (s:Mode)(p q r:LoopPair):
    pairMul s (pairMul s p q) r=pairMul s p (pairMul s q r) := by
  cases s <;> apply loop_ext <;> simp [pairMul] <;> ring

@[simp] lemma pairDet_one (s:Mode):pairDet s pairOne=1 := by simp [pairDet,pairOne]

lemma pairDet_mul (s:Mode)(p q:LoopPair):
    pairDet s (pairMul s p q)=pairDet s p*pairDet s q := by
  cases s <;> simp [pairDet,pairMul] <;> ring

lemma pairInv_right (s:Mode)(p:LoopPair)(h:pairDet s p=1):
    pairMul s p (pairInv p)=pairOne := by
  apply loop_ext
  · change p.a*reflect p.a+signL s*p.b*reflect (-p.b)=1
    rw [reflect_neg]
    have he:p.a*reflect p.a+signL s*p.b*(-reflect p.b)=pairDet s p:=by unfold pairDet;ring
    rw [he,h]
  · simp [pairMul,pairInv,pairOne]
    ring

lemma pairInv_left (s:Mode)(p:LoopPair)(h:pairDet s p=1):
    pairMul s (pairInv p) p=pairOne := by
  apply loop_ext
  · change reflect p.a*p.a+signL s*(-p.b)*reflect p.b=1
    have he:reflect p.a*p.a+signL s*(-p.b)*reflect p.b=pairDet s p:=by unfold pairDet;ring
    rw [he,h]
  · simp [pairMul,pairInv,pairOne]
    ring

lemma pairNorm_mul_le (s:Mode)(p q:LoopPair):
    pairNorm (pairMul s p q)≤pairNorm p*pairNorm q := by
  have hbb : Wnorm (signL s*p.b*reflect q.b)≤Wnorm p.b*Wnorm q.b := by
    calc
      _ ≤ Wnorm (signL s*p.b)*Wnorm (reflect q.b):=Wnorm_mul _ _
      _ ≤ (Wnorm (signL s)*Wnorm p.b)*Wnorm (reflect q.b):=
        mul_le_mul_of_nonneg_right (Wnorm_mul _ _) (Wnorm_nonneg _)
      _ = _ := by rw [Wnorm_signL,Wnorm_reflect,one_mul]
  have ha: Wnorm (p.a*q.a+signL s*p.b*reflect q.b)≤
      Wnorm p.a*Wnorm q.a+Wnorm p.b*Wnorm q.b :=
    (Wnorm_add _ _).trans (add_le_add (Wnorm_mul _ _) hbb)
  have hb':Wnorm (p.b*reflect q.a)≤Wnorm p.b*Wnorm q.a:=by
    simpa [Wnorm_reflect] using Wnorm_mul p.b (reflect q.a)
  have hb:Wnorm (p.a*q.b+p.b*reflect q.a)≤
      Wnorm p.a*Wnorm q.b+Wnorm p.b*Wnorm q.a :=
    (Wnorm_add _ _).trans (add_le_add (Wnorm_mul _ _) hb')
  unfold pairNorm
  change Wnorm (p.a*q.a+signL s*p.b*reflect q.b)+
      Wnorm (p.a*q.b+p.b*reflect q.a)≤_
  calc
    _ ≤ (Wnorm p.a*Wnorm q.a+Wnorm p.b*Wnorm q.b)+
      (Wnorm p.a*Wnorm q.b+Wnorm p.b*Wnorm q.a):=add_le_add ha hb
    _ = _ := by ring

/-- The exact physical amplitude admissibility condition. -/
def Admissible (s:Mode)(c:ℂ):Prop := 0<1-signR s*‖c‖^2

lemma admissible_compact (c:ℂ):Admissible .compact c := by
  unfold Admissible
  simp only [signR_compact]
  nlinarith [sq_nonneg ‖c‖]

lemma admissible_split_iff (c:ℂ):Admissible .split c↔‖c‖<1 := by
  unfold Admissible
  simp only [signR_split,one_mul]
  constructor <;> intro h
  · nlinarith [norm_nonneg c]
  · nlinarith [norm_nonneg c,mul_pos (sub_pos.mpr h) (show 0<1+‖c‖ by positivity)]

def normalizer (s:Mode)(c:ℂ):ℝ :=
  (Real.sqrt (1-signR s*‖c‖^2))⁻¹

lemma normalizer_pos (s:Mode)(c:ℂ)(h:Admissible s c):0<normalizer s c := by
  unfold normalizer
  exact inv_pos.mpr (Real.sqrt_pos.mpr h)

lemma normalizer_sq (s:Mode)(c:ℂ)(h:Admissible s c):
    normalizer s c^2*(1-signR s*‖c‖^2)=1 := by
  unfold normalizer
  rw [inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

lemma normalizer_compact_le_one (c:ℂ):normalizer .compact c≤1 := by
  have hp:=normalizer_pos .compact c (admissible_compact c)
  have hs:=normalizer_sq .compact c (admissible_compact c)
  simp only [signR_compact] at hs
  have hn:0≤normalizer .compact c^2*‖c‖^2:=by positivity
  nlinarith

lemma normalizer_split_ge_one (c:ℂ)(h:Admissible .split c):1≤normalizer .split c := by
  have hp:=normalizer_pos .split c h
  have hs:=normalizer_sq .split c h
  simp only [signR_split,one_mul] at hs
  have hn:0≤normalizer .split c^2*‖c‖^2:=by positivity
  nlinarith

@[simp] lemma normalizer_zero (s:Mode):normalizer s 0=1 := by simp [normalizer]

/-- Literal ordered transfer: the upper-right Laurent term is
lambda*F*z^k, with the source's square-root normalization. -/
def transfer (s:Mode)(k:ℤ)(c:ℂ):LoopPair :=
  ⟨scalar (normalizer s c:ℂ),mono k ((normalizer s c:ℂ)*c)⟩

lemma transfer_det (s:Mode)(k:ℤ)(c:ℂ)(h:Admissible s c):
    pairDet s (transfer s k c)=1 := by
  let z:ℂ:=(normalizer s c:ℂ)
  have hz:star z=z:=by simp [z]
  have hc:c*star c=((‖c‖^2:ℝ):ℂ):=by
    rw [Complex.ofReal_pow]
    exact Complex.mul_conj' c
  have hσ : z^2*(1-(signR s:ℂ)*((‖c‖^2:ℝ):ℂ))=1 := by
    dsimp [z]
    exact_mod_cast normalizer_sq s c h
  have he:mono k (z*c)*reflect (mono k (z*c))=
      scalar (z^2*((‖c‖^2:ℝ):ℂ)) := by
    rw [reflect_mono,mono_mul_mono,show k+(-k)=0 by omega]
    unfold scalar
    congr 1
    rw [star_mul,hz]
    calc
      z*c*(star c*z)=z^2*(c*star c):=by ring
      _=_:=by rw [hc]
  change scalar z*reflect (scalar z)-signL s*mono k (z*c)*reflect (mono k (z*c))=1
  rw [mul_assoc (signL s),he,reflect_scalar,hz,scalar_mul_scalar]
  unfold signL
  rw [scalar_mul_scalar,←scalar_sub,←scalar_one]
  congr 1
  calc
    z*z-(signR s:ℂ)*(z^2*((‖c‖^2:ℝ):ℂ))=
      z^2*(1-(signR s:ℂ)*((‖c‖^2:ℝ):ℂ)):=by ring
    _=1:=hσ

@[simp] lemma transfer_zero (s:Mode)(k:ℤ):transfer s k 0=pairOne := by
  apply loop_ext <;> simp [transfer,pairOne]

lemma pairNorm_transfer (s:Mode)(k:ℤ)(c:ℂ)(h:Admissible s c):
    pairNorm (transfer s k c)=normalizer s c*(1+‖c‖) := by
  have hp:=normalizer_pos s c h
  unfold pairNorm transfer
  simp only [Wnorm_scalar,Wnorm_mono,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  ring

/-- The actual finite product, with successive list entries multiplied
from left to right. Ordered intervals below use increasing integer indices. -/
def finiteProduct (s:Mode):List (ℤ × ℂ)→LoopPair
  | [] => pairOne
  | (k,c)::tail => pairMul s (transfer s k c) (finiteProduct s tail)

@[simp] lemma finiteProduct_nil (s:Mode):finiteProduct s []=pairOne:=rfl
@[simp] lemma finiteProduct_cons (s:Mode)(k:ℤ)(c:ℂ)(L:List (ℤ × ℂ)):
    finiteProduct s ((k,c)::L)=pairMul s (transfer s k c) (finiteProduct s L):=rfl
@[simp] lemma finiteProduct_single (s:Mode)(k:ℤ)(c:ℂ):
    finiteProduct s [(k,c)]=transfer s k c := by simp

lemma finiteProduct_append (s:Mode)(L R:List (ℤ × ℂ)):
    finiteProduct s (L++R)=pairMul s (finiteProduct s L) (finiteProduct s R) := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨k,c⟩:=z
    simp only [List.cons_append,finiteProduct_cons,ih,pairMul_assoc]

lemma finiteProduct_det (s:Mode)(L:List (ℤ × ℂ))
    (h:∀ x∈L,Admissible s x.2):pairDet s (finiteProduct s L)=1 := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨k,c⟩:=z
    rw [finiteProduct_cons,pairDet_mul,transfer_det s k c (h (k,c) (by simp)),
      ih (fun x hx=>h _ (by simp [hx])),one_mul]

def productBound (s:Mode)(L:List (ℤ × ℂ)):ℝ :=
  (L.map (fun x=>normalizer s x.2*(1+‖x.2‖))).prod

lemma productBound_nonneg (s:Mode)(L:List (ℤ × ℂ)):
    0≤productBound s L := by
  unfold productBound
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)) ih

lemma finiteProduct_norm_le (s:Mode)(L:List (ℤ × ℂ))
    (h:∀ x∈L,Admissible s x.2):pairNorm (finiteProduct s L)≤productBound s L := by
  induction L with
  | nil => simp [productBound]
  | cons z L ih =>
    obtain ⟨k,c⟩:=z
    rw [finiteProduct_cons]
    change _ ≤ (normalizer s c*(1+‖c‖))*productBound s L
    calc
      _ ≤ pairNorm (transfer s k c)*pairNorm (finiteProduct s L):=pairNorm_mul_le _ _ _
      _ ≤ pairNorm (transfer s k c)*productBound s L:=
        mul_le_mul_of_nonneg_left (ih (fun x hx=>h _ (by simp [hx]))) (pairNorm_nonneg _)
      _ = _ := by rw [pairNorm_transfer s k c (h (k,c) (by simp))]

/-- Integer interval [lo,lo+len), including all zero-amplitude
positions if present. No sorting or reordering of physical factors. -/
def intervalList (F:ℤ→ℂ)(lo:ℤ)(len:ℕ):List (ℤ × ℂ) :=
  (List.range len).map fun i:ℕ=>(lo+(i:ℤ),F (lo+(i:ℤ)))

def block (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(len:ℕ):LoopPair :=
  finiteProduct s (intervalList F lo len)

@[simp] lemma intervalList_zero (F:ℤ→ℂ)(lo:ℤ):intervalList F lo 0=[]:=by simp [intervalList]
lemma intervalList_succ (F:ℤ→ℂ)(lo:ℤ)(len:ℕ):
    intervalList F lo (len+1)=intervalList F lo len++[(lo+(len:ℤ),F (lo+(len:ℤ)))] := by
  simp [intervalList,List.range_succ]

@[simp] lemma block_zero (s:Mode)(F:ℤ→ℂ)(lo:ℤ):block s F lo 0=pairOne:=by simp [block]
lemma block_succ (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(len:ℕ):
    block s F lo (len+1)=pairMul s (block s F lo len)
      (transfer s (lo+(len:ℤ)) (F (lo+(len:ℤ)))) := by
  unfold block
  rw [intervalList_succ,finiteProduct_append,finiteProduct_single]

lemma block_det (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(len:ℕ)
    (h:∀ k,Admissible s (F k)):pairDet s (block s F lo len)=1 := by
  unfold block
  exact finiteProduct_det s _ (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k,hk,rfl⟩
    apply h)

#print axioms pairMul_assoc
#print axioms pairDet_mul
#print axioms transfer_det
#print axioms finiteProduct_det
#print axioms finiteProduct_norm_le
#print axioms block_succ
end BaxterNLFT
end

