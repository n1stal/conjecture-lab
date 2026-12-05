module
public import FixedChebKernelBase
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set Finset
open scoped BigOperators ENNReal Classical

abbrev Code := ℕ → Bool
abbrev CellIndex := ℕ × ℕ
def bitIndex (x : Code) : ℕ → ℕ
  | 0 => 0
  | d+1 => 2 * bitIndex x d + (if x d then 1 else 0)

theorem bitIndex_lt (x : Code) (d : ℕ) : bitIndex x d < 2^d := by
  induction d with
  | zero => simp [bitIndex]
  | succ d ih => rw [bitIndex,pow_succ]; cases x d <;> simp <;> omega

theorem bitIndex_prefix {x y : Code} {d : ℕ}
    (h : ∀ i<d, x i = y i) : bitIndex x d = bitIndex y d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [bitIndex,bitIndex,ih (fun i hi => h i (by omega)),h d (by omega)]

theorem bitIndex_parent (x : Code) (d : ℕ) :
    bitIndex x (d+1)/2 = bitIndex x d := by
  rw [bitIndex]; cases x d <;> simp <;> omega

theorem bitIndex_ancestor (x : Code) (d l : ℕ) :
    bitIndex x (d+l)/2^l = bitIndex x d := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ, pow_succ', ←Nat.div_div_eq_div_mul, bitIndex_parent, ih]

theorem bitIndex_surj (d i : ℕ) (hi : i<2^d) : ∃ x : Code, bitIndex x d=i := by
  induction d generalizing i with
  | zero =>
    have hiz : i=0 := by simpa using hi
    subst i; exact ⟨fun _ => false,rfl⟩
  | succ d ih =>
    have hq : i/2 < 2^d := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2
      (by simpa [pow_succ] using hi)
    obtain ⟨x,hx⟩ := ih (i/2) hq
    let y : Code := Function.update x d (decide (i%2=1))
    have hy : bitIndex y d = bitIndex x d :=
      bitIndex_prefix fun j hj => by simp [y,Function.update_of_ne (by omega : j≠d)]
    refine ⟨y, ?_⟩
    rw [bitIndex,hy,hx]
    by_cases h : i%2=1 <;> simp [y,h] <;> omega

theorem continuous_bitIndex (d : ℕ) : Continuous (fun x : Code => bitIndex x d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih =>
    have hc : Continuous (fun x : Code => if x d then (1:ℕ) else 0) :=
      (continuous_of_discreteTopology (f:=fun a : Bool => if a then (1:ℕ) else 0)).comp
        (continuous_apply d)
    exact (continuous_const.mul ih).add hc

def cyl (v : CellIndex) : Set Code := {x | bitIndex x v.1 = v.2}
theorem cyl_open (v : CellIndex) : IsOpen (cyl v) :=
  (isOpen_discrete ({v.2}:Set ℕ)).preimage (continuous_bitIndex v.1)

def noHit (M : CellIndex → Prop) : Set Code :=
  {x | ∀ d, ¬M (d,bitIndex x d)}

theorem noHit_compact (M : CellIndex → Prop) : IsCompact (noHit M) := by
  have he : noHit M = ⋂ d : ℕ, (fun x : Code => bitIndex x d) ⁻¹' {i | ¬M (d,i)} := by
    ext x; simp [noHit]
  rw [he]
  exact (isClosed_iInter fun d => (isClosed_discrete _).preimage (continuous_bitIndex d)).isCompact

/-- Finite-height conclusion of compactness for forbidden prefixes. -/
theorem hit_uniform {M : CellIndex → Prop} (h : ∀x : Code,∃d, M (d,bitIndex x d)) :
    ∃ H, ∀x : Code, ∃ d≤H, M (d,bitIndex x d) := by
  let U : ℕ → Set Code := fun d => {x | M (d,bitIndex x d)}
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun d => (isOpen_discrete {i | M (d,i)}).preimage (continuous_bitIndex d))
    (by intro x _; simpa [U] using h x)
  refine ⟨t.sup id, fun x => ?_⟩
  obtain ⟨d,hd,hx⟩ : ∃d∈t, M (d,bitIndex x d) := by simpa [U] using ht (Set.mem_univ x)
  exact ⟨d,Finset.le_sup (f:=id) hd,hx⟩

def anc (v : CellIndex) (d : ℕ) : CellIndex := (d,v.2/2^(v.1-d))
def kid (b : Bool) (v : CellIndex) : CellIndex := (v.1+1, 2*v.2+(if b then 1 else 0))
@[simp] theorem anc_self (v : CellIndex) : anc v v.1=v := by cases v; simp [anc]
theorem anc_kid {v : CellIndex} {e : ℕ} (h : e≤v.1) (b : Bool) :
    anc (kid b v) e = anc v e := by
  dsimp [anc,kid]
  rw [show v.1+1-e=(v.1-e)+1 by omega, pow_succ', ←Nat.div_div_eq_div_mul]
  have hw : (2*v.2+(if b then 1 else 0))/2=v.2 := by cases b <;> simp <;> omega
  rw [hw]

theorem anc_trans {v : CellIndex} {d e : ℕ} (hd : d≤v.1) (he : e≤d) :
    anc (anc v d) e = anc v e := by
  dsimp [anc]; rw [Nat.div_div_eq_div_mul,←pow_add,show v.1-d+(d-e)=v.1-e by omega]

theorem anc_valid {v : CellIndex} (hv : v.2<2^v.1) {d : ℕ} (hd : d≤v.1) :
    (anc v d).2<2^d := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^(v.1-d))).2
  rwa [←pow_add, Nat.add_sub_of_le hd]

theorem kid_inj (b : Bool) : Function.Injective (kid b) := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [kid] at h₁ h₂
  exact Prod.ext h₁ (by omega)

theorem kid_valid {v : CellIndex} (h : v.2<2^v.1) (b : Bool) :
    (kid b v).2<2^(kid b v).1 := by
  dsimp [kid]; rw [pow_succ]; cases b <;> simp <;> omega

def alive (M : CellIndex → Prop) (v : CellIndex) : Prop :=
  ∀d≤v.1, ¬M (anc v d)

theorem alive_anc {M : CellIndex→Prop} {v : CellIndex} (h : alive M v)
    {d : ℕ} (hd : d≤v.1) : alive M (anc v d) := by
  intro e he; change e≤d at he
  rw [anc_trans hd he]; exact h e (he.trans hd)

theorem alive_kid {M : CellIndex→Prop} {v : CellIndex} (h : alive M v)
    {b : Bool} (hg : ¬M (kid b v)) : alive M (kid b v) := by
  intro d hd; change d≤v.1+1 at hd
  rcases Nat.eq_or_lt_of_le hd with h'|h'
  · subst d; change ¬M (anc (kid b v) (kid b v).1); rwa [anc_self]
  · rw [anc_kid (by omega : d≤v.1)]; exact h d (by omega)

def nodesTo (H : ℕ) : Finset CellIndex :=
  (range (H+1)).biUnion fun d => (range (2^d)).image fun i => (d,i)
@[simp] theorem mem_nodesTo {H : ℕ} {v : CellIndex} :
    v∈nodesTo H ↔ v.1≤H ∧ v.2<2^v.1 := by
  rcases v with ⟨d,i⟩; simp [nodesTo, Nat.lt_succ_iff]
  <;> grind

def liveNodes (M : CellIndex→Prop) (H : ℕ) : Finset CellIndex := by
  classical exact (nodesTo H).filter (alive M)
@[simp] theorem mem_liveNodes {M : CellIndex→Prop} {H : ℕ} {v : CellIndex} :
    v∈liveNodes M H ↔ (v.1≤H ∧ v.2<2^v.1) ∧ alive M v := by
  classical simp [liveNodes]

theorem live_depth_lt {M : CellIndex→Prop} {H : ℕ}
    (hh : ∀x : Code,∃d≤H,M (d,bitIndex x d)) {v : CellIndex}
    (hl : v∈liveNodes M H) : v.1<H := by
  rcases mem_liveNodes.mp hl with ⟨⟨hle,hv⟩,ha⟩
  by_contra hn
  have he : v.1=H := by omega
  obtain ⟨x,hx⟩ := bitIndex_surj v.1 v.2 hv
  obtain ⟨d,hd,hm⟩ := hh x
  have h₁ : d≤v.1 := by omega
  have hp := bitIndex_ancestor x d (v.1-d)
  rw [Nat.add_sub_of_le h₁,hx] at hp
  exact ha d h₁ (by simpa [anc,hp] using hm)

def CylinderFloor (S : Set Code) (q : ℝ) : Prop :=
  ∀ {ι : Type} [Countable ι] (v : ι → CellIndex),
    (∀x∈S,∃i, bitIndex x (v i).1 = (v i).2) →
    (1:ℝ≥0∞) ≤ ∑' i, ENNReal.ofReal (q ^ (v i).1)

theorem cylinderFloor_indexed {S : Set Code} {q : ℝ} (h : CylinderFloor S q)
    {ι : Type} [Countable ι] (v : ι → CellIndex)
    (hc : ∀x∈S,∃i, bitIndex x (v i).1 = (v i).2) :
    (1:ℝ≥0∞) ≤ ∑' i, ENNReal.ofReal (q ^ (v i).1) := h v hc
end Erdos1991Cesaro.FixedCheb

