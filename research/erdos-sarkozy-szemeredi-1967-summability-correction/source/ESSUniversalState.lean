module
public import ESSUniversalStageBase

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

structure UniversalHyp (x:ℕ→ℝ) : Prop where
  hx : ∀i,100<x i
  unbounded : UniversalCutoffUnbounded x

def universalOffset (b:ℕ):ℕ := 2^(b+12)

lemma universalOffset_ge (b:ℕ):4≤universalOffset b := by
  unfold universalOffset
  have h:2^2≤2^(b+12):=Nat.pow_le_pow_right (by decide : 1≤2) (by omega)
  norm_num at h ⊢
  exact h

lemma universalOffset_pos (b:ℕ):0<universalOffset b:=lt_of_lt_of_le (by decide:0<4) (universalOffset_ge b)

lemma universalOffset_mono : Monotone universalOffset := by
  intro a b hab
  unfold universalOffset
  exact Nat.pow_le_pow_right (by decide : 1≤2) (by omega)

lemma universalOffset_succ (b:ℕ):universalOffset (b+1)=2*universalOffset b := by
  unfold universalOffset
  rw [show b+1+12=b+12+1 by omega,pow_succ,mul_comm]

lemma universalOffset_zero : universalOffset 0=4096 := by decide

structure UniversalState where
  N : ℕ
  oldY : ℕ
  oldK : ℕ
  b : ℕ
  oldY_ge : 100≤oldY
  a : ℝ
  a_nonneg : 0≤a
  a_lt : a<1

def universalInitialState : UniversalState :=
  ⟨0,100,0,0,by norm_num,0,by norm_num,by norm_num⟩

def universalStateStage {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState):UniversalStage x :=
  Classical.choose (universal_stage_exists h.hx h.unbounded (universalOffset s.b) s.N s.oldY s.oldK
    (universalOffset_ge s.b) s.oldY_ge)

lemma universalStateStage_spec {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState) :
    (universalStateStage h s).r=universalOffset s.b ∧
    s.N≤(universalStateStage h s).idx ∧
    s.oldY<(universalStateStage h s).D.y ∧
    s.oldK<(universalStateStage h s).k ∧
    UniversalPrefixReady (universalStateStage h s).P (primeWindow 100 s.oldY) (universalStateStage h s).k :=
  Classical.choose_spec (universal_stage_exists h.hx h.unbounded (universalOffset s.b) s.N s.oldY s.oldK
    (universalOffset_ge s.b) s.oldY_ge)

def universalNext {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState):UniversalState := by
  let S:=universalStateStage h s
  have hy:100≤S.D.y:=S.D.above.le
  by_cases hdone:1≤s.a+S.q
  · exact ⟨S.idx+1,S.D.y,S.k,s.b+1,hy,0,by norm_num,by norm_num⟩
  · exact ⟨S.idx+1,S.D.y,S.k,s.b,hy,s.a+S.q,
      add_nonneg s.a_nonneg (universalStage_q_pos S).le,lt_of_not_ge hdone⟩

lemma universalNext_N {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState) :
    (universalNext h s).N=(universalStateStage h s).idx+1 := by
  by_cases hd : 1≤s.a+(universalStateStage h s).q <;>
    simp [universalNext,hd]

lemma universalNext_y {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState) :
    (universalNext h s).oldY=(universalStateStage h s).D.y := by
  by_cases hd : 1≤s.a+(universalStateStage h s).q <;>
    simp [universalNext,hd]

lemma universalNext_k {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState) :
    (universalNext h s).oldK=(universalStateStage h s).k := by
  by_cases hd : 1≤s.a+(universalStateStage h s).q <;>
    simp [universalNext,hd]

lemma universalNext_done {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState)
    (hdone:1≤s.a+(universalStateStage h s).q) :
    (universalNext h s).b=s.b+1 ∧ (universalNext h s).a=0 := by
  unfold universalNext
  simp [hdone]

lemma universalNext_continue {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState)
    (hdone:¬1≤s.a+(universalStateStage h s).q) :
    (universalNext h s).b=s.b ∧ (universalNext h s).a=s.a+(universalStateStage h s).q := by
  unfold universalNext
  simp [hdone]

def universalStateSeq {x:ℕ→ℝ}(h:UniversalHyp x):ℕ→UniversalState
  | 0=>universalInitialState
  | n+1=>universalNext h (universalStateSeq h n)

abbrev universalSelected {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):UniversalStage x :=
  universalStateStage h (universalStateSeq h n)

lemma universalSelected_idx_strict {x:ℕ→ℝ}(h:UniversalHyp x):
    StrictMono (fun n=>(universalSelected h n).idx) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hm: (universalStateSeq h (n+1)).N≤(universalSelected h (n+1)).idx:=
    (universalStateStage_spec h (universalStateSeq h (n+1))).2.1
  rw [universalStateSeq,universalNext_N] at hm
  change (universalSelected h n).idx+1≤(universalSelected h (n+1)).idx at hm
  exact (Nat.lt_succ_self _).trans_le hm

lemma universalSelected_y_strict {x:ℕ→ℝ}(h:UniversalHyp x):
    StrictMono (fun n=>(universalSelected h n).D.y) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hm: (universalStateSeq h (n+1)).oldY<(universalSelected h (n+1)).D.y:=
    (universalStateStage_spec h (universalStateSeq h (n+1))).2.2.1
  rw [universalStateSeq,universalNext_y] at hm
  exact hm

lemma universalSelected_k_strict {x:ℕ→ℝ}(h:UniversalHyp x):
    StrictMono (fun n=>(universalSelected h n).k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hm: (universalStateSeq h (n+1)).oldK<(universalSelected h (n+1)).k:=
    (universalStateStage_spec h (universalStateSeq h (n+1))).2.2.2.1
  rw [universalStateSeq,universalNext_k] at hm
  exact hm

lemma universalSelected_prefix_ready {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    UniversalPrefixReady (universalSelected h (n+1)).P (universalSelected h n).P
      (universalSelected h (n+1)).k := by
  have hm:UniversalPrefixReady (universalSelected h (n+1)).P
      (primeWindow 100 (universalStateSeq h (n+1)).oldY)
      (universalSelected h (n+1)).k:=
    (universalStateStage_spec h (universalStateSeq h (n+1))).2.2.2.2
  rw [universalStateSeq,universalNext_y] at hm
  exact hm

/-- Finite state potential: completed block budgets plus the partial block.
The fixed global bound is 9/2048. -/
def universalTailPotential (s:UniversalState):ℝ :=
  9/2048-18/(universalOffset s.b:ℝ)+3*s.a/(universalOffset s.b:ℝ)

lemma universalTailPotential_initial : universalTailPotential universalInitialState=0 := by
  norm_num [universalTailPotential,universalInitialState,universalOffset]

lemma universalTailPotential_le (s:UniversalState):universalTailPotential s≤9/2048 := by
  have hr:(0:ℝ)<universalOffset s.b:=by exact_mod_cast universalOffset_pos s.b
  unfold universalTailPotential
  have h:(3*s.a-18)/(universalOffset s.b:ℝ)≤0:=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [s.a_lt]) hr.le
  rw [sub_div] at h
  linarith only [h]

lemma universalNext_tail_increase {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState):
    universalTailPotential s+(universalStateStage h s).tail≤universalTailPotential (universalNext h s) := by
  let S:=universalStateStage h s
  let r:ℝ:=(universalOffset s.b:ℝ)
  have hr:0<r:=by dsimp [r];exact_mod_cast universalOffset_pos s.b
  have hSr:S.r=universalOffset s.b:=(universalStateStage_spec h s).1
  have htail:S.tail≤3*S.q/r:=by
    calc
      _≤3*S.q/(S.r:ℝ):=(universalStage_hyp S).2.2.2.2
      _=3*S.q/r:=by
        congr 1
        change (S.r:ℝ)=(universalOffset s.b:ℝ)
        exact_mod_cast hSr
  change universalTailPotential s+S.tail≤_
  by_cases hd:1≤s.a+S.q
  · obtain ⟨hb,ha⟩:=universalNext_done h s hd
    unfold universalTailPotential
    rw [hb,ha,universalOffset_succ,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat,zero_mul,zero_div,add_zero]
    change 9/2048-18/r+3*s.a/r+S.tail≤9/2048-18/(2*r)
    have hq:S.q≤2:=(universalStage_hyp S).2.2.2.1
    have hab:s.a+S.q≤3:=by linarith only [s.a_lt,hq]
    have hh:3*s.a/r+3*S.q/r≤9/r:=by
      apply (le_div_iff₀ hr).2
      calc
        _=3*(s.a+S.q):=by field_simp [hr.ne'] <;> ring
        _≤9:=by linarith only [hab]
    have he:18/(2*r)=9/r:=by field_simp [hr.ne'] <;> ring
    rw [he]
    have htwice:18/r=2*(9/r):=by ring
    rw [htwice]
    linarith only [htail,hh]
  · obtain ⟨hb,ha⟩:=universalNext_continue h s hd
    unfold universalTailPotential
    rw [hb,ha]
    change 9/2048-18/r+3*s.a/r+S.tail≤9/2048-18/r+3*(s.a+S.q)/r
    rw [mul_add,add_div]
    linarith only [htail]

lemma universalNext_mass_lower {x:ℕ→ℝ}(h:UniversalHyp x)(s:UniversalState):
    ((universalNext h s).b:ℝ)+(universalNext h s).a≤(s.b:ℝ)+s.a+(universalStateStage h s).q := by
  by_cases hd:1≤s.a+(universalStateStage h s).q
  · obtain ⟨hb,ha⟩:=universalNext_done h s hd
    rw [hb,ha,Nat.cast_add,Nat.cast_one]
    linarith only [hd]
  · obtain ⟨hb,ha⟩:=universalNext_continue h s hd
    rw [hb,ha]
    ring_nf
    exact le_rfl

lemma universalTail_sum_le {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    ∑i∈range n,(universalSelected h i).tail≤universalTailPotential (universalStateSeq h n) := by
  induction n with
  | zero =>
    rw [universalStateSeq,universalTailPotential_initial]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ,universalStateSeq]
    exact (add_le_add ih le_rfl).trans (universalNext_tail_increase h _)

theorem universalTail_uniform {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    ∑i∈range n,(universalSelected h i).tail≤9/2048 :=
  (universalTail_sum_le h n).trans (universalTailPotential_le _)

lemma universalMass_sum_lower {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    ((universalStateSeq h n).b:ℝ)+(universalStateSeq h n).a≤
       ∑i∈range n,(universalSelected h i).q := by
  induction n with
  | zero=>simp [universalStateSeq,universalInitialState]
  | succ n ih=>
    rw [Finset.sum_range_succ,universalStateSeq]
    exact (universalNext_mass_lower h _).trans (add_le_add ih le_rfl)

lemma universalLocalConstant_mono_offset {a b:ℕ}(hab:a≤b):
    universalLocalConstant b≤universalLocalConstant a := by
  exact universalLocalConstant_antitone hab

/-- The selected actual normalized exact-hit probabilities have
unbounded finite partial sums. -/
theorem universalPoint_sum_unbounded {x:ℕ→ℝ}(h:UniversalHyp x)(C:ℝ):
    ∃n,C<∑i∈range n,(universalSelected h i).q := by
  by_contra! hn
  obtain ⟨B,hB⟩:=exists_nat_gt (max C 0)
  let c:=universalLocalConstant (universalOffset B)
  have hc:0<c:=by dsimp [c,universalLocalConstant];positivity
  have hall (i:ℕ):c≤(universalSelected h i).q := by
    have hb1:=universalMass_sum_lower h i
    have ha:0≤(universalStateSeq h i).a:=(universalStateSeq h i).a_nonneg
    have hb2:((universalStateSeq h i).b:ℝ)≤C:=by linarith only [hn i,hb1,ha]
    have hbR:((universalStateSeq h i).b:ℝ)≤B:=hb2.trans ((le_max_left _ _).trans hB.le)
    have hbNat:(universalStateSeq h i).b≤B:=by exact_mod_cast hbR
    have hr:=universalOffset_mono hbNat
    have h1:=universalLocalConstant_mono_offset hr
    have hrEq:(universalSelected h i).r=universalOffset (universalStateSeq h i).b:=
      (universalStateStage_spec h _).1
    have h2:universalLocalConstant (universalSelected h i).r≤(universalSelected h i).q:=
      (universalStage_hyp _).2.2.1
    have h3:c≤universalLocalConstant (universalSelected h i).r:=by
      rw [hrEq]
      exact h1
    exact h3.trans h2
  obtain ⟨N,hN⟩:=exists_nat_gt (C/c)
  have hlarge:C<(N:ℝ)*c:=(div_lt_iff₀ hc).1 hN
  have hsum :(N:ℝ)*c≤∑i∈range N,(universalSelected h i).q:=by
    calc
      _=∑i∈range N,c:=by simp
      _≤_:=Finset.sum_le_sum (fun i _=>hall i)
  linarith only [hlarge,hsum,hn N]

end
end ESS1967
