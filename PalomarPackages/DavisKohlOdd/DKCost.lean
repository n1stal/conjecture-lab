module
public import DKModel
@[expose] public section
namespace DK
open Finset BigOperators
lemma cyclic_nonneg {n:ℕ} {x d:Fin n→ℝ} (hd:cyclic x d) (i:Fin n) : 0≤d i := by
  rw [hd i];exact le_max_left _ _
lemma cyclic_le {n:ℕ} {x d:Fin n→ℝ} (hx:∀ i,0≤x i) (hd:cyclic x d) (i:Fin n) : d i≤x i := by
  rw [hd i];exact max_le (hx i) (sub_le_self _ (cyclic_nonneg hd _))
lemma cyclic_linear {n:ℕ} {x d:Fin n→ℝ} (hd:cyclic x d) {i:Fin n} (hi:0<d i) :
    x i=d i+d (prv i) := by
  have h:=hd i
  have hh:0<x i-d (prv i):=by by_contra! h';rw [max_eq_left h'] at h;linarith
  rw [max_eq_right hh.le] at h
  linarith
lemma sum_nxt {n:ℕ} {A:Type*} [AddCommMonoid A] (f:Fin n→A) :
    (∑ i,f (nxt i))=∑ i,f i := (nxt (n:=n)).sum_comp f
lemma sum_prv {n:ℕ} {A:Type*} [AddCommMonoid A] (f:Fin n→A) :
    (∑ i,f (prv i))=∑ i,f i := (prv (n:=n)).sum_comp f
lemma sum_prv_mul {n:ℕ} (f g:Fin n→ℝ) :
    (∑ i,f i*g (prv i))=∑ i,f (nxt i)*g i := by
  have h:=sum_nxt (fun i=>f i*g (prv i))
  simpa only [prv_nxt] using h.symm
lemma cyc_feasible {n:ℕ} {x d:Fin n→ℝ} (hx:∀ i,0≤x i) (hd:cyclic x d)
    {t:ℝ} (ht:(∑ i,d i)≤t) : feasible t x := by
  let a:=fun i=>x (nxt i)-d (nxt i)
  let b:=fun i=>d i-a i
  refine ⟨a,b,?_,?_,?_⟩
  · intro i
    have ha:0≤a i:=sub_nonneg.mpr (cyclic_le hx hd _)
    have hh:=le_max_right 0 (x (nxt i)-d (prv (nxt i)))
    rw [←hd (nxt i),prv_nxt] at hh
    exact ⟨ha,by dsimp [b,a];linarith⟩
  · intro i
    dsimp [a,b]
    rw [nxt_prv]
    ring
  · have he:∀ i,a i+b i=d i:=by intro i;dsimp [b];ring
    simpa only [he] using ht
lemma reverse_exists {n:ℕ} (x:Fin (n+1)→ℝ) (hx:∀ i,0≤x i) :
    ∃ m:Fin (n+1)→ℝ,∀ i,m i=max 0 (x i-m (nxt i)) := by
  obtain ⟨u,hu⟩:=cyclic_exists (fun i=>x (-i)) (fun i=>hx _)
  refine ⟨fun i=>u (-i),?_⟩
  intro i
  have hh:=hu (-i)
  have he:prv (-i)= -(nxt i):=by
    simp only [prv,nxt,finRotate_symm_apply,finRotate_apply]
    abel
  simpa only [neg_neg,he] using hh
lemma marks_exist {n:ℕ} {d:Fin (n+1)→ℝ} (hd:∀ i,0≤d i) (hz:∃ i,d i=0) :
    ∃ m:Fin (n+1)→ℝ,
      (∀ i,0≤m i ∧ m i≤1) ∧
      (∀ i,m i+m (nxt i)≤1) ∧
      (∀ i,d i=0→m i=0) ∧
      (∀ i,0<d i→m i+m (nxt i)=1) := by
  let x:=fun i=> if 0<d i then (1:ℝ) else 0
  have hx:∀ i,0≤x i:=by intro i;dsimp [x];split <;> norm_num
  obtain ⟨m,hm⟩:=reverse_exists x hx
  have hm0:∀ i,0≤m i:=by intro i;rw [hm i];exact le_max_left _ _
  have hm1:∀ i,m i≤1:=by
    intro i
    rw [hm i]
    apply max_le (by norm_num)
    have h:x i≤1:=by dsimp [x];split <;> norm_num
    linarith [hm0 (nxt i)]
  have hzero:∀ i,d i=0→m i=0:=by
    intro i hi
    rw [hm i]
    have he:x i=0:=by simp [x,hi]
    rw [he,max_eq_left (by linarith [hm0 (nxt i)])]
  have hpositive:∀ i,0<d i→m i+m (nxt i)=1:=by
    intro i hi
    have h:=hm i
    have he:x i=1:=by simp [x,hi]
    rw [he,max_eq_right (by linarith [hm1 (nxt i)])] at h
    linarith
  have hsum:∀ i,m i+m (nxt i)≤1:=by
    intro i
    rcases eq_or_lt_of_le (hd i) with he|he
    · rw [hzero i he.symm,zero_add];exact hm1 _
    · exact (hpositive i he).le
  -- The zero hypothesis is only needed for integral marks; fractional marks
  -- are sufficient for the lower bound and the equations already hold.
  obtain ⟨i,hi⟩:=hz
  have _ := hzero i hi
  exact ⟨m,fun i=>⟨hm0 i,hm1 i⟩,hsum,hzero,hpositive⟩
lemma cost_le_of_feasible {n:ℕ} {x d:Fin (n+1)→ℝ} (hd:cyclic x d)
    {t:ℝ} (hf:feasible t x) : (∑ i,d i)≤t := by
  obtain ⟨a,b,hab,hx,ht⟩:=hf
  by_cases hz:∃ i,d i=0
  · obtain ⟨m,hm0,hms,hzero,hpos⟩:=marks_exist (cyclic_nonneg hd) hz
    have he:∀ i,m i*x i=m i*(d i+d (prv i)):=by
      intro i
      rcases eq_or_lt_of_le (cyclic_nonneg hd i) with h|h
      · rw [hzero i h.symm];simp
      · rw [cyclic_linear hd h]
    have hdm:(∑ i,m i*x i)=∑ i,d i:=by
      calc
        (∑ i,m i*x i) = (∑ i,(m i*d i+m i*d (prv i))):=by
          apply sum_congr rfl;intro i _;rw [he,mul_add]
        _ = (∑ i,m i*d i)+(∑ i,m (nxt i)*d i):=by rw [sum_add_distrib,sum_prv_mul]
        _ = ∑ i,(m i+m (nxt i))*d i:=by
          rw [←sum_add_distrib];apply sum_congr rfl;intro i _;ring
        _ = ∑ i,d i:=by
          apply sum_congr rfl
          intro i _
          rcases eq_or_lt_of_le (cyclic_nonneg hd i) with h|h
          · rw [←h];simp
          · rw [hpos i h,one_mul]
    have hma:(∑ i,m i*x i)≤(∑ i,(a i+b i)):=by
      calc
        (∑ i,m i*x i) = (∑ i,(m i*a (prv i)+m i*a i+m i*b i)):=by
          apply sum_congr rfl;intro i _;rw [hx];ring
        _ = (∑ i,m (nxt i)*a i)+(∑ i,m i*a i)+(∑ i,m i*b i):=by
          rw [sum_add_distrib,sum_add_distrib,sum_prv_mul]
        _ = (∑ i,((m (nxt i)+m i)*a i+m i*b i)):=by
          rw [←sum_add_distrib,←sum_add_distrib]
          apply sum_congr rfl;intro i _;ring
        _ ≤ (∑ i,(a i+b i)):=by
          apply sum_le_sum
          intro i _
          have h1:=mul_le_mul_of_nonneg_right (hms i) (hab i).1
          have h2:=mul_le_mul_of_nonneg_right (hm0 i).2 (hab i).2
          linarith
    rw [hdm] at hma
    exact hma.trans ht
  · have hpos:∀ i,0<d i:=fun i=>lt_of_le_of_ne (cyclic_nonneg hd i) (fun h=>hz ⟨i,h.symm⟩)
    have h1:(∑ i,x i)=2*(∑ i,d i):=by
      calc
        (∑ i,x i) = (∑ i,(d i+d (prv i))):=sum_congr rfl (fun i _=>cyclic_linear hd (hpos i))
        _ = 2*(∑ i,d i):=by rw [sum_add_distrib,sum_prv];ring
    have h2:(∑ i,x i)=2*(∑ i,a i)+(∑ i,b i):=by
      calc
        (∑ i,x i)=(∑ i,(a (prv i)+a i+b i)):=sum_congr rfl (fun i _=>hx i)
        _ = 2*(∑ i,a i)+(∑ i,b i):=by rw [sum_add_distrib,sum_add_distrib,sum_prv];ring
    have hb:0≤∑ i,b i:=sum_nonneg (fun i _=>(hab i).2)
    rw [sum_add_distrib] at ht
    linarith
theorem feasible_iff_cyclic_cost {n:ℕ} {x d:Fin (n+1)→ℝ} (hx:∀ i,0≤x i) (hd:cyclic x d)
    {t:ℝ} : feasible t x ↔ (∑ i,d i)≤t :=
  ⟨cost_le_of_feasible hd,cyc_feasible hx hd⟩
#print axioms feasible_iff_cyclic_cost
end DK
