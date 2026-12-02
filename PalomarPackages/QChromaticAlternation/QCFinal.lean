module
public import QCMarkedSum
public import QCSource
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Prod
@[expose] public section
open Finset Function Polynomial
namespace QC
set_option linter.unusedSectionVars false
variable {V:Type*} [hF : Fintype V] [hD : DecidableEq V]

theorem qInt_strictMono (q:ℝ) (hq:0<q) : StrictMono (qInt q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold qInt
  rw [sum_range_succ]
  exact lt_add_of_pos_right _ (pow_pos hq _)

theorem qChi_unique (q:ℝ) (hq:0<q) (es:List (Edge V)) (P:ℝ[X])
    (h : ∀ t:ℕ,P.eval (qInt q t) = (qChi q es).eval (qInt q t)) :
    P=qChi q es := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (qInt_strictMono q hq).injective).mono
  intro x hx
  obtain ⟨t,rfl⟩:=hx
  exact h t

noncomputable def coeffCert (es:List (Edge V)) (j:ℕ) : ℕ[X] := by
  classical
  exact X^Fintype.card V * ∑ W:Finset V with W.card=j,markedCert W es

theorem markedTerm_as_qcTerm (q:ℝ) (es:List (Edge V)) (W:Finset V) (A:Finset (Edge V)) :
    markedSignedTerm q W es A = (-1:ℝ)^(Fintype.card V-W.card) * (-1:ℝ)^A.card *
      qcTerm q (finalClass id es A) W := by
  classical
  unfold markedSignedTerm qcTerm
  by_cases h:MarkCover W (finalClass id es A)
  · simp only [h,ite_true]
    ring
  · simp [h]

theorem coeffCert_eval (q:ℝ) (hq:0<q) (hql:q<1) (es:List (Edge V)) (hn:es.Nodup) (j:ℕ) :
    (coeffCert es j).eval₂ (Nat.castRingHom ℝ) q =
      (-1:ℝ)^(Fintype.card V-j) * qFactorial q (Fintype.card V) * (qChi q es).coeff j := by
  classical
  unfold coeffCert
  simp only [eval₂_mul,eval₂_X_pow,eval₂_finsetSum,markedCert_eval q hq hql _ _ hn]
  simp_rw [markedTerm_as_qcTerm]
  rw [qChi_coeff,←Finset.sum_filter]
  have hs : ∀ W∈(univ.filter (fun W:Finset V=>W.card=j)), W.card=j := fun W hw=>(mem_filter.mp hw).2
  calc
    _ = q^Fintype.card V * ∑ W ∈ univ.filter (fun W:Finset V=>W.card=j),
        qFactorial q (Fintype.card V) *
          ((-1:ℝ)^(Fintype.card V-j) * ∑ A∈es.toFinset.powerset,(-1:ℝ)^A.card*
            qcTerm q (finalClass id es A) W) := by
      congr 1
      apply sum_congr rfl
      intro W hW
      rw [hs W hW,mul_sum]
      simp_rw [mul_assoc,←mul_sum]
    _ = _ := by
      simp_rw [←mul_sum]
      ring

theorem strong_alternating_list (es:List (Edge V)) (hn:es.Nodup) (j:ℕ) :
    ∃ p:ℤ[X],(∀ k:ℕ,0≤p.coeff k) ∧
      ∀ q:ℝ,0<q→q<1→p.eval₂ (Int.castRingHom ℝ) q =
        (-1:ℝ)^(Fintype.card V-j) * qFactorial q (Fintype.card V) * (qChi q es).coeff j := by
  refine ⟨(coeffCert es j).map (Nat.castRingHom ℤ),?_,?_⟩
  · intro k
    rw [coeff_map]
    exact Int.natCast_nonneg _
  · intro q hq hql
    rw [eval₂_map]
    convert coeffCert_eval q hq hql es hn j using 1

noncomputable def graphEdges (G:SimpleGraph V) : List (Edge V) := by
  classical
  exact ((univ : Finset (Edge V)).filter (fun e=>G.Adj e.1 e.2)).toList

theorem graphEdges_nodup (G:SimpleGraph V) : (graphEdges G).Nodup :=
  Finset.nodup_toList _

noncomputable def graphQChi (q:ℝ) (G:SimpleGraph V) : ℝ[X] := qChi q (graphEdges G)

theorem graphProper_iff (G:SimpleGraph V) {D:Type*} (f:V→D) :
    Proper id (graphEdges G).toFinset f ↔ ∀ a b,G.Adj a b→f a≠f b := by
  classical
  unfold Proper graphEdges
  rw [Finset.toList_toFinset]
  simp only [mem_filter,mem_univ,true_and,id_eq]
  constructor
  · intro h a b hab
    exact h (a,b) hab
  · intro h e he
    exact h e.1 e.2 he

noncomputable def properColorWeight (q:ℝ) (G:SimpleGraph V) (t:ℕ) : ℝ := by
  classical
  exact ∑ f:V→Fin t, if ∀a b,G.Adj a b→f a≠f b
    then q^(∑ v:V,((f v).val+1)) else 0

theorem graphQChi_eval (q:ℝ) (hq:0<q) (hql:q<1) (G:SimpleGraph V) (t:ℕ) :
    (graphQChi q G).eval (qInt q t) = properColorWeight q G t := by
  classical
  unfold graphQChi properColorWeight
  rw [qChi_eval q hq hql]
  apply sum_congr rfl
  intro f _
  by_cases h:Proper id (graphEdges G).toFinset f
  · rw [ite_eq_left h,ite_eq_left ((graphProper_iff G f).mp h)]
  · have hh : ¬∀ a b,G.Adj a b→ f a ≠ f b := fun hp=>h ((graphProper_iff G f).mpr hp)
    rw [ite_eq_right h,ite_eq_right hh]

/-- Bajo–Beck–Vindas-Meléndez, §6 Question 3 (strong q-coefficient alternation).
The q-chromatic polynomial is uniquely characterized by its actual evaluations
on all positive integer palettes at the corresponding q-integers. -/
theorem strong_alternating (G:SimpleGraph V) (j:ℕ) :
    ∃ p:ℤ[X], (∀ k:ℕ,0≤p.coeff k) ∧
      ∀ q:ℝ,0<q→q<1→∀ P:ℝ[X],
        (∀ t:ℕ,P.eval (qInt q t)=properColorWeight q G t) →
          p.eval₂ (Int.castRingHom ℝ) q =
            (-1:ℝ)^(Fintype.card V-j)*qFactorial q (Fintype.card V)*P.coeff j := by
  obtain ⟨p,hp,he⟩:=strong_alternating_list (graphEdges G) (graphEdges_nodup G) j
  refine ⟨p,hp,?_⟩
  intro q hq hql P hP
  have h : P=graphQChi q G := qChi_unique q hq _ P (fun t => (hP t).trans (graphQChi_eval q hq hql G t).symm)
  rw [h]
  exact he q hq hql

/-- Exact statement of source Question 3, including existence and uniqueness
of the q-chromatic polynomial at each real q in (0,1). -/
theorem strong_alternating_exists (G:SimpleGraph V) (j:ℕ) :
    ∃ p:ℤ[X], (∀ k:ℕ,0≤p.coeff k) ∧
      ∀ q:ℝ,0<q→q<1→∃ P:ℝ[X],
        (∀ t:ℕ,P.eval (qInt q t)=properColorWeight q G t) ∧
        (∀ P':ℝ[X],(∀ t:ℕ,P'.eval (qInt q t)=properColorWeight q G t)→P'=P) ∧
        p.eval₂ (Int.castRingHom ℝ) q =
          (-1:ℝ)^(Fintype.card V-j)*qFactorial q (Fintype.card V)*P.coeff j := by
  obtain ⟨p,hp,he⟩:=strong_alternating G j
  refine ⟨p,hp,?_⟩
  intro q hq hql
  refine ⟨graphQChi q G,graphQChi_eval q hq hql G,?_,he q hq hql _ (graphQChi_eval q hq hql G)⟩
  intro P hP
  exact qChi_unique q hq _ P (fun t => (hP t).trans (graphQChi_eval q hq hql G t).symm)

#print axioms strong_alternating_exists
end QC
