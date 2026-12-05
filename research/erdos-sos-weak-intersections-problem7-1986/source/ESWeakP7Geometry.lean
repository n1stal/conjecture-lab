module
public import ESWeakP7Base
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-- Disjoint exponential intervals encode actual vertices by integers. -/
def vertexCode {m:ℕ} (v:Vertex m) : ℕ :=
  2^(16*level v)+v.2.val

lemma vertexCode_bounds {m:ℕ} (v:Vertex m) :
    2^(16*level v)≤vertexCode v ∧ vertexCode v<2*2^(16*level v) := by
  have hv:v.2.val<2^(16*level v):=v.2.isLt
  unfold vertexCode
  omega

lemma vertexCode_injective {m:ℕ} : Function.Injective (@vertexCode m) := by
  intro u v h
  have hu:=vertexCode_bounds u
  have hv:=vertexCode_bounds v
  have hlevel:level u=level v := by
    by_contra hn
    have hsep (i j:ℕ)(hij:i<j):2*2^(16*i)≤2^(16*j) := by
      calc
        _=2^(16*i+1):=by rw [pow_add];norm_num;ring
        _≤_:=Nat.pow_le_pow_right (by decide) (by omega)
    rcases lt_or_gt_of_ne hn with hh|hh
    · have hs:=hsep _ _ hh
      omega
    · have hs:=hsep _ _ hh
      omega
  have hfst:u.1=v.1:=Fin.ext (by simp only [level] at hlevel;omega)
  cases u with
  | mk a u =>
    cases v with
    | mk b v =>
      change a=b at hfst
      subst b
      have he:u.val=v.val:=by simpa [vertexCode,level] using h
      cases Fin.ext he
      rfl

/-- At most the prescribed exponential population in each slab. -/
lemma slab_card_upper (m L:ℕ) : (slab m L).card≤2^(32*L) := by
  classical
  let f : slab m L → Fin (2^(32*L)) := fun v=>⟨vertexCode v.val,by
    have hv:level v.val<2*L:=(mem_slab.mp v.property).2
    have hcode:vertexCode v.val<2*2^(16*level v.val):=(vertexCode_bounds _).2
    apply hcode.trans_le
    calc
      _=2^(16*level v.val+1):=by rw [pow_add];norm_num;ring
      _≤_:=Nat.pow_le_pow_right (by decide) (by omega)⟩
  have hf:Function.Injective f:=by
    intro u v h
    exact Subtype.ext (vertexCode_injective (congrArg Fin.val h))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

def lowLevels (m J:ℕ) : Finset (Vertex m) :=
  univ.filter (fun v=>level v<J)

lemma mem_prefix {m J:ℕ}{v:Vertex m}:v∈lowLevels m J↔level v<J := by simp [lowLevels]

lemma prefix_card3 (m J:ℕ) (hJ:0<J) : 3*(lowLevels m J).card≤2^(16*J) := by
  classical
  let f : lowLevels m J → Fin (2^(16*(J-1)+1)) := fun v=>⟨vertexCode v.val,by
    have hv:level v.val<J:=mem_prefix.mp v.property
    have hcode:vertexCode v.val<2*2^(16*level v.val):=(vertexCode_bounds _).2
    apply hcode.trans_le
    calc
      _=2^(16*level v.val+1):=by rw [pow_add];norm_num;ring
      _≤_:=Nat.pow_le_pow_right (by decide) (by omega)⟩
  have hf:Function.Injective f:=by
    intro u v h
    exact Subtype.ext (vertexCode_injective (congrArg Fin.val h))
  have hcard:(lowLevels m J).card≤2^(16*(J-1)+1):=by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have he:16*J=16*(J-1)+1+15:=by omega
  rw [he,pow_add]
  have hh:3≤2^15:=by decide
  exact (Nat.mul_le_mul_left 3 hcard).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2^(16*(J-1)+1)) hh)

/-- Exact level population, including all dependent finite indices. -/
lemma levelPart_card {m i : ℕ} (hi : firstLevel ≤ i) (hj : i < firstLevel + m) :
    (levelPart m i).card=2^(16*i) := by
  classical
  let a:Fin m:=⟨i-firstLevel,by omega⟩
  have ha:firstLevel+a.val=i:=by dsimp [a];omega
  let e : levelPart m i ≃ Fin (2^(16*i)) := {
    toFun v:=⟨v.val.2.val,by
      have hv:v.val.2.val<2^(16*level v.val):=v.val.2.isLt
      rw [mem_levelPart.mp v.property] at hv
      exact hv⟩
    invFun z:=⟨⟨a,⟨z.val,by rw [ha];exact z.isLt⟩⟩,mem_levelPart.mpr ha⟩
    left_inv v:=by
      apply Subtype.ext
      have hfst:v.val.1=a:=Fin.ext (by
        have h:=mem_levelPart.mp v.property
        simp only [level] at h
        dsimp [a]
        omega)
      cases v with
      | mk v hv =>
        cases v with
        | mk b z =>
          change b=a at hfst
          subst b
          simp
    right_inv z:=Fin.ext rfl }
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

/-- A convenient explicit domination of all small polynomial losses.
Only integer powers are used in the later probability estimates. -/
lemma fifth_le_pow {L:ℕ} (hL:firstLevel≤L) : L^5≤2^L := by
  unfold firstLevel at hL
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hL
  subst L
  clear hL
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp:8*(128+j+1)≤9*(128+j):=by omega
    have hh:=Nat.pow_le_pow_left hp 5
    rw [mul_pow,mul_pow] at hh
    have hn:9^5≤2*8^5:=by decide
    have hstep:(128+j+1)^5≤2*(128+j)^5 := by
      have ht:=hh.trans (Nat.mul_le_mul_right ((128+j)^5) hn)
      rw [show (2*8^5)*(128+j)^5=8^5*(2*(128+j)^5) by ring] at ht
      exact Nat.le_of_mul_le_mul_left ht (by decide)
    rw [show 128+(j+1)=128+j+1 by omega,show 2^(128+j+1)=2^(128+j)*2 by rw [pow_succ]]
    exact hstep.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

lemma slabProb_pos {L:ℕ} (hL:firstLevel≤L) : 0<slabProb L := by
  unfold slabProb
  have h:0<L:=by unfold firstLevel at hL;omega
  positivity

lemma slabProb_le_one {L:ℕ} (hL:firstLevel≤L) : slabProb L≤1 := by
  unfold slabProb
  apply (div_le_iff₀ (by positivity)).mpr
  have h1:L≤L^5 := by
    have h:1≤L:=by unfold firstLevel at hL;omega
    calc
      L=L^1:=by simp
      _≤_:=Nat.pow_le_pow_right h (by decide)
  have hp:2^L≤2^(8*L):=Nat.pow_le_pow_right (by decide) (by omega)
  have h2:L≤2^(8*L):=h1.trans ((fifth_le_pow hL).trans hp)
  simp only [one_mul]
  exact_mod_cast h2

lemma dyadicBand {J x:ℕ} (hJ:0<J) (hx:J≤x) :
    let t:=(x/J).log2
    2^t*J≤x ∧ x<2*(2^t*J) := by
  dsimp
  have hp:0<x/J:=Nat.div_pos hx hJ
  have h1:=Nat.pow_log_le_self 2 hp.ne'
  have h2:=Nat.lt_pow_succ_log_self (b:=2) (by decide) (x/J)
  rw [←Nat.log2_eq_log_two] at h1 h2
  constructor
  · exact (Nat.le_div_iff_mul_le hJ).mp h1
  · rw [Nat.succ_eq_add_one,pow_succ] at h2
    have hn: x < (2^((x/J).log2)*2)*J := (Nat.div_lt_iff_lt_mul hJ).mp h2
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hn

end ErdosSos1986.P7
