module
public import Matroid
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Finset
namespace FSPrefix
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}

noncomputable def classSum (x:Ground a→ℝ) (i:κ) : ℝ :=
  ∑ j:Fin (a i),x ⟨i,j⟩

def Q (a:κ→ℕ) : Set (Ground a→ℝ) :=
  {x | (∀ e,0≤x e) ∧ (∀i,classSum x i≤1) ∧
    (∑ i,classSum x i)=(Fintype.card κ:ℝ)-1}

omit [Fintype κ] [DecidableEq κ] in
theorem classSum_nonneg {x:Ground a→ℝ} (hx:∀ e,0≤x e) (i:κ) :
    0≤classSum x i:=sum_nonneg (fun j _=>hx ⟨i,j⟩)

omit [Fintype κ] [DecidableEq κ] in
theorem classSum_smul_add (x z:Ground a→ℝ) (u v:ℝ) (i:κ) :
    classSum (u•x+v•z) i=u*classSum x i+v*classSum z i := by
  unfold classSum
  change (∑ j:Fin (a i), (u*x ⟨i,j⟩+v*z ⟨i,j⟩))=_
  rw [sum_add_distrib,←mul_sum,←mul_sum]

omit [DecidableEq κ] in
theorem Q_convex : Convex ℝ (Q a) := by
  intro x hx z hz u v hu hv huv
  refine ⟨fun e=>?_,fun i=>?_,?_⟩
  · change 0≤u*x e+v*z e
    exact add_nonneg (mul_nonneg hu (hx.1 e)) (mul_nonneg hv (hz.1 e))
  · rw [classSum_smul_add]
    have h1:=mul_le_mul_of_nonneg_left (hx.2.1 i) hu
    have h2:=mul_le_mul_of_nonneg_left (hz.2.1 i) hv
    linarith
  · simp_rw [classSum_smul_add,sum_add_distrib,←mul_sum,hx.2.2,hz.2.2]
    nlinarith

theorem indicator_choice (o:κ) (f:∀i:κ,Fin (a i)) (e:Ground a) :
    indicator (choiceSet o f) e=if e.1=o then 0 else if e=⟨e.1,f e.1⟩ then 1 else 0 := by
  classical
  by_cases h:e.1=o
  · have hn:e∉choiceSet o f:=fun he=>((mem_choice o f e).mp he).choose h
    simp [indicator,h,hn]
  · by_cases he:e=⟨e.1,f e.1⟩
    · have hm:= (mem_choice o f e).mpr ⟨h,he⟩
      unfold indicator; rw [ite_eq_left hm,ite_eq_right h,ite_eq_left he]
    · have hn:e∉choiceSet o f:=fun hm=>he ((mem_choice o f e).mp hm).choose_spec
      unfold indicator; rw [ite_eq_right hn,ite_eq_right h,ite_eq_right he]

theorem classSum_choice (o i:κ) (f:∀i:κ,Fin (a i)) :
    classSum (indicator (choiceSet o f)) i=if i=o then 0 else 1 := by
  classical
  unfold classSum
  simp_rw [indicator_choice]
  by_cases h:i=o
  · simp [h]
  · simp only [h,ite_eq_right,not_false_eq_true]
    rw [sum_eq_single (f i)]
    · simp
    · intro j hj hne; simp [hne]
    · intro hno; exact (hno (mem_univ _)).elim

theorem choice_in_Q (hs:0<Fintype.card κ) (o:κ) (f:∀i:κ,Fin (a i)) :
    indicator (choiceSet o f)∈Q a := by
  refine ⟨?_,?_,?_⟩
  · intro e; unfold indicator; split_ifs <;> norm_num
  · intro i; rw [classSum_choice]; split_ifs <;> norm_num
  · simp_rw [classSum_choice]
    rw [←sum_erase_add _ _ (mem_univ o)]
    have he : (∑ i∈univ.erase o, (if i=o then (0:ℝ) else 1))=
        ((univ.erase o).card:ℝ) :=by
      calc
        _ = ∑ _i∈univ.erase o,(1:ℝ) := by
          apply sum_congr rfl
          intro i hi; simp [(mem_erase.mp hi).1]
        _ = _ := by simp
    rw [he,ite_eq_left rfl,add_zero,card_erase_of_mem (mem_univ o),card_univ,Nat.cast_sub (by omega)]
    norm_num

theorem vertex_in_Q {M:Matroid (Ground a)} (hM:IsTruncPartition M)
    (ha:∀i,0<a i) (hx:0<Fintype.card κ) :
    BaseVertices M⊆Q a := by
  intro x h
  obtain ⟨B,hB,rfl⟩:=h
  obtain ⟨o,f,rfl⟩:=base_choice hM ha hB
  exact choice_in_Q hx o f

noncomputable def prob (ha:∀i,0<a i) (x:Ground a→ℝ) (i:κ) (j:Fin (a i)) : ℝ :=
  if classSum x i=0 then (if j=⟨0,ha i⟩ then 1 else 0) else x ⟨i,j⟩/classSum x i

omit [DecidableEq κ] in
theorem prob_nonneg (ha:∀i,0<a i) {x:Ground a→ℝ} (hx:x∈Q a)
    (i:κ) (j:Fin (a i)) : 0≤prob ha x i j := by
  unfold prob
  split_ifs <;> first | positivity | exact div_nonneg (hx.1 _) (classSum_nonneg hx.1 _)

omit [Fintype κ] [DecidableEq κ] in
theorem prob_sum (ha:∀i,0<a i) (x:Ground a→ℝ) (i:κ) :
    ∑ j:Fin (a i),prob ha x i j=1 := by
  unfold prob
  by_cases h:classSum x i=0
  · simp only [h]
    rw [sum_eq_single ⟨0,ha i⟩]
    · simp
    · intro j hj hne; simp [hne]
    · intro hno; exact (hno (mem_univ _)).elim
  · simp only [h,ite_eq_right,not_false_eq_true,div_eq_mul_inv,←sum_mul]
    change classSum x i*(classSum x i)⁻¹=1
    exact mul_inv_cancel₀ h

omit [DecidableEq κ] in
theorem class_prob (ha:∀i,0<a i) {x:Ground a→ℝ} (hx:x∈Q a)
    (i:κ) (j:Fin (a i)) : classSum x i*prob ha x i j=x ⟨i,j⟩ := by
  unfold prob
  by_cases h:classSum x i=0
  · simp [h]
    have hn:x ⟨i,j⟩≤classSum x i :=single_le_sum (fun k _=>hx.1 ⟨i,k⟩) (mem_univ j)
    linarith [hx.1 ⟨i,j⟩]
  · simp only [h,ite_eq_right,not_false_eq_true]
    field_simp

theorem prod_prob_sum (ha:∀i,0<a i) (x:Ground a→ℝ) :
    (∑ f:∀i:κ,Fin (a i),∏ i,prob ha x i (f i))=1 := by
  rw [←Fintype.prod_sum]
  simp [prob_sum]

theorem marginal (ha:∀i,0<a i) (x:Ground a→ℝ) (e:Ground a) :
    (∑ f:∀i:κ,Fin (a i),if e=⟨e.1,f e.1⟩ then (∏ i,prob ha x i (f i)) else 0)
      =prob ha x e.1 e.2 := by
  classical
  let q (i:κ) (j:Fin (a i)) := if i=e.1 then
    if e=(⟨i,j⟩:Ground a) then prob ha x i j else 0
    else prob ha x i j
  have hprod (f:∀i:κ,Fin (a i)) :
      (∏ i,q i (f i))=if e=⟨e.1,f e.1⟩ then (∏ i,prob ha x i (f i)) else 0 := by
    by_cases h:e=⟨e.1,f e.1⟩
    · rw [ite_eq_left h]
      apply prod_congr rfl
      intro i hi; by_cases he:i=e.1
      · subst i; simp only [q,ite_eq_left rfl,ite_eq_left h]
      · simp [q,he]
    · rw [ite_eq_right h]
      apply prod_eq_zero (mem_univ e.1)
      simp [q,h]
  simp_rw [←hprod]
  rw [←Fintype.prod_sum]
  have hq (i:κ) : (∑ j,q i j)=if i=e.1 then prob ha x e.1 e.2 else 1 := by
    by_cases h:i=e.1
    · subst i
      simp only [q,ite_eq_left rfl]
      rw [sum_eq_single e.2]
      · simp
      · intro j hj hne
        have he:e≠⟨e.1,j⟩ :=by
          intro hh; cases e; simp_all
        simp [he]
      · intro hno; exact (hno (mem_univ _)).elim
    · simp [q,h,prob_sum]
  simp_rw [hq]
  rw [←prod_erase_mul _ _ (mem_univ e.1)]
  have h1:(∏ i∈univ.erase e.1,(if i=e.1 then prob ha x e.1 e.2 else 1))=1 :=
    prod_eq_one (fun i hi=>ite_eq_right (mem_erase.mp hi).1)
  rw [h1,ite_eq_left rfl,one_mul]

omit [DecidableEq κ] in
theorem deficit_sum (x:Ground a→ℝ) (hx:x∈Q a) :
    ∑ i:κ,(1-classSum x i)=1 := by
  rw [sum_sub_distrib,hx.2.2]
  simp


theorem marginal_weight (ha:∀i,0<a i) (x:Ground a→ℝ) (e:Ground a) (o:κ) :
    (∑ f:∀i:κ,Fin (a i),
      (1-classSum x o)*(∏ i,prob ha x i (f i))*indicator (choiceSet o f) e)
    = if o=e.1 then 0 else (1-classSum x o)*prob ha x e.1 e.2 := by
  classical
  by_cases h:o=e.1
  · subst o; simp [indicator_choice]
  · rw [ite_eq_right h]
    simp only [indicator_choice,Ne.symm h,ite_eq_right,not_false_eq_true]
    simp_rw [mul_assoc]
    rw [←mul_sum]
    congr 1
    rw [←marginal ha x e]
    apply sum_congr rfl
    intro f _
    split_ifs <;> ring

theorem Q_subset_hull {M:Matroid (Ground a)} (hM:IsTruncPartition M)
    (ha:∀i,0<a i) : Q a⊆BasePolytope M := by
  classical
  intro x hx
  let ι:=κ×(∀i:κ,Fin (a i))
  let w : ι→ℝ:=fun q=>(1-classSum x q.1)*∏ i,prob ha x i (q.2 i)
  let v : ι→(Ground a→ℝ):=fun q=>indicator (choiceSet q.1 q.2)
  have hw0 (q:ι) :0≤w q:=mul_nonneg (sub_nonneg.mpr (hx.2.1 q.1))
      (prod_nonneg fun i _=>prob_nonneg ha hx i (q.2 i))
  have hwsum : ∑ q,w q=1 := by
    rw [Fintype.sum_prod_type]
    dsimp [w,ι]
    simp_rw [←mul_sum,prod_prob_sum, mul_one]
    exact deficit_sum x hx
  have hv (q:ι) :v q∈BaseVertices M:=⟨choiceSet q.1 q.2,choice_isBase hM q.1 q.2,rfl⟩
  have hmem : (∑ q,w q•v q)∈BasePolytope M := by
    apply (convex_convexHull ℝ (BaseVertices M)).sum_mem
    · intro q _; exact hw0 q
    · exact hwsum
    · intro q _; exact subset_convexHull ℝ _ (hv q)
  have heq : (∑ q,w q•v q)=x := by
    funext e
    rw [Finset.sum_apply]
    change (∑ q:ι,(1-classSum x q.1)*(∏ i,prob ha x i (q.2 i))*
      indicator (choiceSet q.1 q.2) e)=x e
    rw [Fintype.sum_prod_type]
    simp_rw [marginal_weight ha x e]
    rw [←sum_erase_add _ _ (mem_univ e.1)]
    have hs : (∑ o∈univ.erase e.1,
        if o=e.1 then 0 else (1-classSum x o)*prob ha x e.1 e.2) =
        (∑ o∈univ.erase e.1,(1-classSum x o))*prob ha x e.1 e.2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro o ho; simp [(mem_erase.mp ho).1]
    rw [hs,ite_eq_left rfl,add_zero]
    have hsum:=deficit_sum x hx
    rw [←sum_erase_add _ _ (mem_univ e.1)] at hsum
    have hs2 : (∑ o∈univ.erase e.1,(1-classSum x o))=classSum x e.1 := by linarith
    rw [hs2,class_prob ha hx]
  rwa [heq] at hmem

theorem Q_eq_basePolytope {M:Matroid (Ground a)} (hM:IsTruncPartition M)
    (ha:∀i,0<a i) (hs:0<Fintype.card κ) :
    BasePolytope M=Q a := by
  exact Set.Subset.antisymm (convexHull_min (vertex_in_Q hM ha hs) Q_convex)
    (Q_subset_hull hM ha)

end FSPrefix
