module
public import Walsh
public import QuantumCompile
public import QuantumPhase
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
namespace NoAncilla
noncomputable section
open QuantumGate

def cxControls {W : Type} (t : W) (L : List W) : List (RevBitGates.Gate W) :=
  L.map (fun c => .cx c t)

theorem cxControls_good {W : Type} (t : W) (L : List W) (ht : t∉L) :
    ∀ g ∈ cxControls t L, g.good := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  exact fun h => ht (h ▸ hc)

theorem cxControls_other {W : Type} [DecidableEq W] (t : W) (L : List W) (x : W→Bool)
    (j : W) (h : j≠t) : RevBitGates.run (cxControls t L) x j = x j := by
  induction L generalizing x with
  | nil => rfl
  | cons c L ih =>
    change RevBitGates.run (cxControls t L) (Function.update x t (x t ^^ x c)) j = x j
    rw [ih]
    simp [Function.update_of_ne h]

theorem cxControls_sign {W : Type} [DecidableEq W] (t : W) (L : List W) (x : W→Bool)
    (ht : t∉L) : bitSign (RevBitGates.run (cxControls t L) x t) =
      bitSign (x t) * (L.map (fun c => bitSign (x c))).prod := by
  induction L generalizing x with
  | nil => simp [cxControls]
  | cons c L ih =>
    have htc : c≠t := by intro h; exact ht (by simp [h])
    have htL : t∉L := fun h => ht (by simp [h])
    rw [cxControls,List.map_cons,RevBitGates.run_cons]
    change bitSign (RevBitGates.run (cxControls t L) (Function.update x t (x t ^^ x c)) t) = _
    rw [ih _ htL,Function.update_self,bitSign_xor]
    have hmap : L.map (fun j => bitSign (Function.update x t (x t ^^ x c) j)) = L.map (fun j => bitSign (x j)) := by
      apply List.map_congr_left
      intro j hj
      have hjt : j≠t := fun h => htL (h ▸ hj)
      simp [Function.update_of_ne hjt]
    rw [hmap,List.map_cons,List.prod_cons,mul_assoc]

def expPhase (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)

theorem expPhase_normSq (θ : ℝ) : Complex.normSq (expPhase θ)=1 := by
  rw [Complex.normSq_eq_norm_sq,expPhase,Complex.norm_exp_ofReal_mul_I]
  norm_num

def signedDiag (θ : ℝ) (a b : Bool) : ℂ :=
  if a=b then expPhase (θ * bitSign a) else 0

theorem signedDiag_valid (θ : ℝ) :
    ∀ a b : Bool, (∑ c : Bool, star (signedDiag θ c a) * signedDiag θ c b) = if a=b then 1 else 0 := by
  have h (s : Bool) : (starRingEnd ℂ) (expPhase (θ * bitSign s)) * expPhase (θ * bitSign s) = 1 := by
    rw [mul_comm,Complex.mul_conj,expPhase_normSq]
    norm_num
  intro a b
  cases a <;> cases b <;> simp [signedDiag,h]

theorem signedDiag_eval {W : Type} [DecidableEq W] (t : W) (θ : ℝ) (p : State W) :
    Gate.eval (.one t (signedDiag θ)) p = fun x => expPhase (θ * bitSign (x t)) * p x := by
  funext x
  cases e : x t
  · have hu : Function.update x t false = x := by rw [← e,Function.update_eq_self]
    simp [Gate.eval,signedDiag,e,hu]
  · have hu : Function.update x t true = x := by rw [← e,Function.update_eq_self]
    simp [Gate.eval,signedDiag,e,hu]

theorem walsh_phase_circuit (n : ℕ) (hn : 0<n) (q : StateFactor.Bits n) (θ : ℝ) :
    ∃ gs : List (Gate (Fin n)), (∀ g ∈ gs,g.valid) ∧ ∀ p : State (Fin n),
      eval gs p = fun x => expPhase (θ * walsh q x)*p x := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => q i)
  have hW (x : StateFactor.Bits n) : walsh q x = ∏ i∈S,bitSign (x i) := by
    rw [walsh,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    cases hq:q i <;> simp [hq,bitSign]
  by_cases hS : S.Nonempty
  · obtain ⟨t,ht⟩ := hS
    let L := (S.erase t).toList
    have htL : t∉L := by simp [L]
    let rev := cxControls t L
    have hg : ∀ g∈rev,g.good := cxControls_good t L htL
    have hgr : ∀ g∈rev.reverse,g.good := fun g h => hg g (List.mem_reverse.mp h)
    refine ⟨QuantumPrimitive.compile rev ++ [.one t (signedDiag θ)] ++ QuantumPrimitive.compile rev.reverse,?_,?_⟩
    · intro g hg'
      rcases List.mem_append.mp hg' with hh|hh
      · rcases List.mem_append.mp hh with hh|hh
        · exact QuantumPrimitive.compile_valid rev hg g hh
        · have := List.mem_singleton.mp hh
          subst g
          exact signedDiag_valid θ
      · exact QuantumPrimitive.compile_valid rev.reverse hgr g hh
    · intro p
      funext x
      rw [eval_append,QuantumPrimitive.compile_eval _ hgr,List.reverse_reverse,eval_append]
      change Gate.eval (.one t (signedDiag θ)) (eval (QuantumPrimitive.compile rev) p) (RevBitGates.run rev x) = _
      rw [signedDiag_eval]
      change expPhase (θ * bitSign (RevBitGates.run rev x t)) * eval (QuantumPrimitive.compile rev) p (RevBitGates.run rev x) = _
      rw [QuantumPrimitive.compile_eval _ hg,RevBitGates.reverse_run rev hg]
      have hh : bitSign (RevBitGates.run rev x t) = walsh q x := by
        rw [cxControls_sign _ _ _ htL,hW,← Finset.mul_prod_erase _ _ ht]
        congr 1
        simp [L]
      rw [hh]
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    let t : Fin n := ⟨0,hn⟩
    refine ⟨[.one t (scalarMat (expPhase θ))],?_,?_⟩
    · intro g hg
      have := List.mem_singleton.mp hg
      subst g
      exact scalarMat_valid _ (expPhase_normSq θ)
    · intro p
      simp only [eval]
      rw [scalar_gate_eval]
      funext x
      rw [hW,he,Finset.prod_empty,mul_one]

#print axioms walsh_phase_circuit
end
end NoAncilla
