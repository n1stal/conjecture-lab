module
public import ClarisseBudgetPointwise

@[expose] public section
open Finset Matrix
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 800000
variable {I:Type*}[Fintype I][DecidableEq I]

def alphaF (a:ℝ)(x:I→ℝ):ℝ:=∑i,a*x i/(1+2*a*x i)

theorem penalty_nonneg {a x:ℝ}(ha:1<a)(hx:0≤x):
    0≤penalty a x:=by
  have ap:0<a:=by linarith
  have hp:0<a-1:=by linarith
  unfold penalty
  positivity
theorem penalty_sum {a:ℝ}{x:I→ℝ}(ha:1<a)(hx:∀i,0≤x i)
    (hm:∑i,x i=1)(hf:alphaF a x=1):∑i,penalty a (x i)=1:=by
  have ap:0<a:=by linarith
  have h1:0<a-1:=by linarith
  have he (i:I):penalty a (x i)=(a*x i-a*x i/(1+2*a*x i))/(a-1):=by
    have hxi:=hx i
    have hp:0<1+2*a*x i:=by positivity
    unfold penalty
    field_simp [ne_of_gt hp,ne_of_gt h1]
    ring
  simp_rw [he]
  rw [←sum_div,sum_sub_distrib,←mul_sum,hm,mul_one,show (∑i,a*x i/(1+2*a*x i))=1 from hf]
  exact div_self (ne_of_gt h1)

theorem alpha_split {x:I→ℝ}(hx:∀i,0<x i)(hm:∑i,x i=1):
    (alphaF 14 x≤1)∨∃a:ℝ,1<a∧a<14∧alphaF a x=1:=by
  by_cases h14:alphaF 14 x≤1
  · exact Or.inl h14
  right
  have hn:Nonempty I:=by
    by_contra h
    letI : IsEmpty I := not_nonempty_iff.mp h
    simpa using hm
  letI:=hn
  have h1:alphaF 1 x<1:=by
    calc
      _<∑i,x i:=by
        unfold alphaF
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro i _
        rw [one_mul,show (2:ℝ)*1=2 by norm_num]
        have hxi:=hx i
        exact (div_lt_iff₀ (by positivity :0<1+2*x i)).2 (by nlinarith [sq_pos_of_pos (hx i)])
      _=1:=hm
  have hcont:ContinuousOn (fun a:ℝ=>alphaF a x) (Set.Icc 1 14):=by
    unfold alphaF
    apply continuousOn_finsetSum univ
    intro i _
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro a ha
    have ap:0<a:=by linarith [ha.1]
    have hxi:=hx i
    exact ne_of_gt (by positivity :0<1+2*a*x i)
  have hh:(1:ℝ)∈Set.Icc (alphaF 1 x) (alphaF 14 x):=⟨h1.le,le_of_lt (lt_of_not_ge h14)⟩
  obtain ⟨a,ha,he⟩:=intermediate_value_Icc (by norm_num : (1:ℝ)≤14) hcont hh
  have ha1:1<a:=by
    apply lt_of_le_of_ne ha.1
    intro e;rw [←e] at he
    linarith
  have ha14:a<14:=by
    apply lt_of_le_of_ne ha.2
    intro e;rw [e] at he
    exact h14 he.le
  exact ⟨a,ha1,ha14,he⟩

theorem capBudget_filter {q c:ℝ}{x:I→ℝ}(hq:0<q)(hc:0<c)(hx:∀i,0<x i):
    (∑i,capBudget q c (x i))=∑i∈univ.filter (fun i=>q/c<x i),capBudget q c (x i):=by
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi:q/c<x i
  · simp [hi]
  · rw [ite_eq_right hi,capBudget_zero hq hc (hx i) (le_of_not_gt hi)]

theorem capBudget_high_exists {q:ℝ}{x:I→ℝ}(hq:1/6≤q)(hx:∀i,0<x i)
    (hm:∑i,x i≤1):
    ∃c:ℝ,(c=3/2∨c=2)∧∑i,capBudget q c (x i)≤1:=by
  classical
  have qp:0<q:=by linarith
  let A:Finset I:=univ.filter (fun i=>q/(3/2)<x i)
  let B:Finset I:=univ.filter (fun i=>q/2<x i)
  have aMem(i:I):i∈A↔q/(3/2)<x i:=by simp [A]
  have bMem(i:I):i∈B↔q/2<x i:=by simp [B]
  have hAB:A⊆B:=by
    intro i hi
    exact (bMem i).2 (by have h: q/(3/2)<x i:=(aMem i).1 hi;linarith)
  have sumA:(∑i∈A,x i)≤1:=(sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _=>(hx i).le)).trans hm
  have sumB:(∑i∈B,x i)≤1:=(sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun i _ _=>(hx i).le)).trans hm
  by_cases hB:B.card≤3
  · refine ⟨2,Or.inr rfl,?_⟩
    rw [capBudget_filter qp (by norm_num) hx]
    change (∑i∈B,capBudget q 2 (x i))≤1
    calc
      _≤∑i∈B,((2/3)*x i+1/9):=sum_le_sum fun i hi=>capBudget_B_high hq (hx i) ((bMem i).1 hi)
      _=(2/3)*(∑i∈B,x i)+(B.card:ℝ)/9:=by rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul];ring
      _≤1:=by
        have hh:(B.card:ℝ)≤3:=by exact_mod_cast hB
        linarith
  refine ⟨3/2,Or.inl rfl,?_⟩
  rw [capBudget_filter qp (by norm_num) hx]
  change (∑i∈A,capBudget q (3/2) (x i))≤1
  calc
    _≤∑i∈A,((3/2)*x i-1/8):=sum_le_sum fun i hi=>capBudget_A_high hq (hx i) ((aMem i).1 hi)
    _=(3/2)*(∑i∈A,x i)-(A.card:ℝ)/8:=by rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul];ring
    _≤1:=by
      by_cases hA:4≤A.card
      · have hA':(4:ℝ)≤(A.card:ℝ):=by exact_mod_cast hA
        linarith
      have hh:(B.card:ℝ)≥4:=by exact_mod_cast (show 4≤B.card by omega)
      have hc:(↑(B\A).card:ℝ)+(A.card:ℝ)=(B.card:ℝ):=by
        exact_mod_cast card_sdiff_add_card_eq_card hAB
      have hs:(∑i∈B\A,x i)+(∑i∈A,x i)=∑i∈B,x i:=sum_sdiff hAB
      have ht:(↑(B\A).card:ℝ)/12≤∑i∈B\A,x i:=by
        calc
          _=∑_i∈B\A,(1/12:ℝ):=by rw [sum_const,nsmul_eq_mul];ring
          _≤_:=sum_le_sum fun i hi=>by have he: q/2<x i:=(bMem i).1 (mem_sdiff.mp hi).1;linarith
      linarith

theorem capBudget_exists {a:ℝ}{x:I→ℝ}(ha:1<a)(ha14:a<14)
    (hx:∀i,0<x i)(hm:∑i,x i≤1)(hg:∑i,penalty a (x i)≤1):
    ∃c:ℝ,(c=3/2∨c=2)∧∑i,capBudget (2/(14-a)) c (x i)≤1:=by
  by_cases h:a≤2
  · exact ⟨3/2,Or.inl rfl,(sum_le_sum fun i _=>capBudget_A_low ha h (hx i)).trans hg⟩
  have hp:0<14-a:=by linarith
  have hq:(1/6:ℝ)≤2/(14-a):=(le_div_iff₀ hp).2 (by linarith)
  exact capBudget_high_exists hq hx hm

#print axioms alpha_split
#print axioms capBudget_exists
end
end ClarisseK2

