module
public import CanonicalCells

@[expose] public section
namespace DouaiCanonical
open Finset
open DouaiBarycentric
variable {D:Type*} [Fintype D] [DecidableEq D]
variable {m r:ℕ}

/-- Standard graded lattice presentation by degree-one vertex vectors. -/
def latticePresentation (v:Fin m→LV D) (res:Fin r→LV D×ℕ) :
    Presentation (LV D×ℕ) m r where
  eval b e := ((res b).1 + ∑ i,(e i:ℤ) • v i, (res b).2 + ∑ i,e i)
  grade := Prod.snd
  residualGrade b := (res b).2
  grade_eval _ _ := rfl
  translation b c e f h g := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change ((res b).1+∑ i,(e i:ℤ) • v i)=((res c).1+∑ i,(f i:ℤ) • v i) at h1
    change ((res b).2+∑ i,e i)=((res c).2+∑ i,f i) at h2
    apply Prod.ext
    · change (res b).1+∑ i,((e i+g i:ℕ):ℤ) • v i=(res c).1+∑ i,((f i+g i:ℕ):ℤ) • v i
      simp only [Nat.cast_add,add_smul,sum_add_distrib]
      rw [←add_assoc,←add_assoc,h1]
    · change (res b).2+∑ i,(e i+g i)=(res c).2+∑ i,(f i+g i)
      simp only [sum_add_distrib]
      rw [←add_assoc,←add_assoc,h2]

theorem sum_extend_smul {M:Type*} [AddCommMonoid M] (v:Fin m→M) (e:Exp m)
    (F:Finset (Fin m)) (g:↥F→ℕ) :
    (∑ i,extend e F g i • v i)=(∑ i,e i • v i)+∑ j:↥F,g j • v j.val := by
  classical
  simp only [extend,add_nsmul,sum_add_distrib]
  congr 1
  rw [Finset.univ_eq_attach]
  rw [sum_attach_eq_sum_dite]
  apply sum_congr rfl
  intro i _
  by_cases hi:i∈F <;> simp [hi]

theorem sum_extend (e:Exp m) (F:Finset (Fin m)) (g:↥F→ℕ) :
    (∑ i,extend e F g i)=(∑ i,e i)+∑ j:↥F,g j := by
  simpa using (sum_extend_smul (fun _=>(1:ℕ)) e F g)

omit [Fintype D] [DecidableEq D] in theorem sum_extend_cast_smul (v:Fin m→LV D) (e:Exp m)
    (F:Finset (Fin m)) (g:↥F→ℕ) :
    (∑ i,(extend e F g i:ℤ) • v i) =
      (∑ i,(e i:ℤ) • v i)+∑ j:↥F,(g j:ℤ) • v j.val := by
  simpa using (sum_extend_smul v e F g)

noncomputable def genAug (v:Fin m→LV D) (i:Fin m) : (D⊕Unit)→ℤ :=
  Sum.elim (v i) (fun _=>1)

omit [DecidableEq D] in theorem cell_free_card_le (v:Fin m→LV D) (res:Fin r→LV D×ℕ)
    (b:Fin r) (e:Exp m) (hc:Cell (latticePresentation v res) b e) :
    (free (latticePresentation v res) b e).card≤Fintype.card D+1 := by
  classical
  let P:=latticePresentation v res
  let F:=free P b e
  have hli : LinearIndependent ℤ (fun i:↥F=>genAug v i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro z hz i
    let p:↥F→ℕ:=fun j=>(z j).toNat
    let n:↥F→ℕ:=fun j=>(-z j).toNat
    have hcoeff (j:↥F) : ((p j:ℕ):ℤ)-(n j:ℤ)=z j := Int.toNat_sub_toNat_neg _
    have heq :
        (∑ j:↥F,(p j:ℤ) • genAug v j.val)=(∑ j:↥F,(n j:ℤ) • genAug v j.val) := by
      apply sub_eq_zero.mp
      rw [←sum_sub_distrib]
      simpa only [←sub_smul,hcoeff] using hz
    have hv :
        (∑ j:↥F,(p j:ℤ) • v j.val)=(∑ j:↥F,(n j:ℤ) • v j.val) := by
      ext d
      have hh:=congrFun heq (Sum.inl d)
      simpa only [Fintype.sum_apply,genAug,Sum.elim_inl,Pi.smul_apply] using hh
    have hn : (∑ j:↥F,p j)=∑ j:↥F,n j := by
      have hh:=congrFun heq (Sum.inr ())
      have h' : (∑ j:↥F,(p j:ℤ))=∑ j:↥F,(n j:ℤ) := by
        simpa only [Fintype.sum_apply,genAug,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,mul_one] using hh
      exact_mod_cast h'
    have hEval:P.eval b (extend e F p)=P.eval b (extend e F n) := by
      apply Prod.ext
      · change (res b).1+∑ i,(extend e F p i:ℤ) • v i =
          (res b).1+∑ i,(extend e F n i:ℤ) • v i
        rw [sum_extend_cast_smul,sum_extend_cast_smul,hv]
      · change (res b).2+∑ i,extend e F p i =
          (res b).2+∑ i,extend e F n i
        rw [sum_extend,sum_extend,hn]
    have he := (good_unique P
      (extend_good P b e hc p) (extend_good P b e hc n) hEval).2
    have hpn:=congrFun (extend_inj e F he) i
    rw [←hcoeff i,hpn,sub_self]
  have hc':Fintype.card ↥F≤Module.finrank ℤ ((D⊕Unit)→ℤ):=hli.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_unit,Fintype.card_coe] at hc'
  exact hc'

#print axioms cell_free_card_le
end DouaiCanonical

