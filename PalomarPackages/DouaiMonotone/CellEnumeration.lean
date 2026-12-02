module
public import ReflexivePresentation

@[expose] public section
namespace DouaiCanonical
open Finset
variable {A:Type*} {m r:ℕ}

def CellType (P:Presentation A m r) := {p:Fin r×Exp m // Cell P p.1 p.2}

theorem cell_finite (P:Presentation A m r) : {p:Fin r×Exp m|Cell P p.1 p.2}.Finite := by
  classical
  let M:=∑ b:Fin r,∑ i:Fin m,cap P b i
  let f:Fin r×(Fin m→Fin (M+1))→Fin r×Exp m :=
    fun p=>(p.1,fun i=>(p.2 i:ℕ))
  apply (Set.finite_range f).subset
  rintro ⟨b,e⟩ he
  have hb:(∑ i:Fin m,cap P b i)≤M:=
    single_le_sum (f:=fun b:Fin r=>∑ i:Fin m,cap P b i) (fun _ _=>Nat.zero_le _) (mem_univ b)
  have hbe(i:Fin m):e i≤M :=
    (he.1 i).trans ((single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)).trans hb)
  exact ⟨(b,fun i=>⟨e i,by have h:=hbe i;omega⟩),rfl⟩

noncomputable instance cellFintype (P:Presentation A m r) : Fintype (CellType P) :=
  (cell_finite P).fintype

noncomputable def CellFree (P:Presentation A m r) (c:CellType P) : Finset (Fin m) :=
  free P c.val.1 c.val.2

noncomputable def cellGrade (P:Presentation A m r) (c:CellType P) : ℕ :=
  P.residualGrade c.val.1+∑ i,c.val.2 i

abbrev Assignment (P:Presentation A m r) (N:ℕ) :=
  Σ c:CellType P, ↥(CellFree P c)→Fin (N+1)

noncomputable def assignEval (P:Presentation A m r) {N:ℕ} (a:Assignment P N) : A :=
  P.eval a.1.val.1 (extend a.1.val.2 (CellFree P a.1) (fun i=>(a.2 i:ℕ)))

theorem assign_grade (P:Presentation A m r) {N:ℕ} (a:Assignment P N) :
    P.grade (assignEval P a)=cellGrade P a.1+∑ i,(a.2 i:ℕ) := by
  unfold assignEval cellGrade
  rw [P.grade_eval,sum_extend,add_assoc]

theorem assign_injective (P:Presentation A m r) (N:ℕ) :
    Function.Injective (assignEval P (N:=N)) := by
  classical
  rintro ⟨⟨⟨b,e⟩,hc⟩,g⟩ ⟨⟨⟨b',e'⟩,hc'⟩,g'⟩ h
  have hg:=extend_good P b e hc (fun i=>(g i:ℕ))
  have hg':=extend_good P b' e' hc' (fun i=>(g' i:ℕ))
  have hval : P.eval b (extend e (free P b e) (fun i=>(g i:ℕ))) =
      P.eval b' (extend e' (free P b' e') (fun i=>(g' i:ℕ))) := h
  obtain ⟨hb,hex⟩:=good_unique P hg hg' hval
  subst b'
  have he:e=e' := by
    have hcl:=congrArg (clamp (cap P b)) hex
    rw [clamp_extend P b e hc,clamp_extend P b e' hc'] at hcl
    exact hcl
  subst e'
  have hgg : (fun i=>(g i:ℕ))=(fun i=>(g' i:ℕ)) := extend_inj e (free P b e) hex
  have hh:g=g' := by
    funext i
    apply Fin.ext
    exact congrFun hgg i
  subst g'
  rfl

theorem assign_surjective_of_le (P:Presentation A m r) (N:ℕ) (x:A)
    (hx:∃ b e,P.eval b e=x) (hgrade:P.grade x≤N) :
    ∃ a:Assignment P N,assignEval P a=x := by
  classical
  obtain ⟨b,e,hgood,he⟩:=exists_good P x hx
  let f:=clamp (cap P b) e
  have hf:Cell P b f := ⟨clamp_le_cap _ _,(clamp_good_iff P b e).mpr hgood⟩
  let c:CellType P:=⟨(b,f),hf⟩
  have hbound(i:Fin m):e i≤N := by
    have hh:e i≤∑ j,e j:=single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)
    rw [←he,P.grade_eval] at hgrade
    omega
  let g:↥(CellFree P c)→Fin (N+1) :=fun i=>⟨e i.val-f i.val,by
    have h:=hbound i.val;omega⟩
  have hext:extend f (free P b f) (fun i=>(g i:ℕ))=e := by
    ext i
    unfold extend
    by_cases hi:i∈free P b f
    · rw [dite_eq_left hi]
      have hh:f i≤e i:=clamp_le _ _ i
      change f i+(e i-f i)=e i
      omega
    · rw [dite_eq_right hi,add_zero]
      have hh:f i≠cap P b i:=by
        intro h
        exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      dsimp [f,clamp] at hh ⊢
      by_cases he:cap P b i≤e i
      · rw [min_eq_left he] at hh
        exact (hh rfl).elim
      · exact min_eq_right (by omega)
  refine ⟨⟨c,g⟩,?_⟩
  change P.eval b (extend f (free P b f) (fun i=>(g i:ℕ)))=x
  rw [hext,he]

#print axioms assign_injective
#print axioms assign_surjective_of_le
end DouaiCanonical

