module
public import SettingMix
public import Mathlib.Data.Fintype.Card
@[expose] public section
namespace SettingSharp
open scoped BigOperators Pointwise
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {I J I' J' A B : Type}

theorem local_reindex (p:Beh I J A B)(hp:Local p)(f:I'→I)(g:J'→J):
    Local (fun x y a b=>p (f x) (g y) a b):=by
  obtain ⟨D,fin,w,a,b,hw,hs,hp⟩:=hp
  letI := fin
  refine ⟨D,fin,w,fun d=>a d∘f,fun d=>b d∘g,hw,hs,?_⟩
  funext x y u v
  have h:=congrFun (congrFun (congrFun (congrFun hp (f x)) (g y)) u) v
  simpa [det,Function.comp_def,Finset.sum_apply] using h

theorem reindex_sharp (e:J'≃J)(p:Beh I J A B)
    (hq:RealQuantum p)(hn:¬Local p)(hd:∀y:J,Local (restrict y p)):
    ∃ q:Beh I J' A B,RealQuantum q∧¬Local q∧∀y:J',Local (restrict y q):=by
  let q:Beh I J' A B:=fun x y a b=>p x (e y) a b
  have qq:RealQuantum q:=quantum_reindex p hq id e
  have qn:¬Local q:=by
    intro h
    have z:=local_reindex q h (id:I→I) e.symm
    apply hn
    simpa [q] using z
  refine ⟨q,qq,qn,?_⟩
  intro y
  let f:Delete y→Delete (e y):=fun z=>⟨e z.val,fun E=>z.property (e.injective E)⟩
  have E:=local_reindex (restrict (e y) p) (hd (e y)) (id:I→I) f
  exact E

def boolLabel (c:ℕ)(b:Bool):Fin (c+2):=if b then 1 else 0
def toBit {c:ℕ}(v:Fin (c+2)):Bool:=decide (v≠0)

@[simp] theorem boolLabel_zero (c:ℕ):boolLabel c false=0:=rfl
@[simp] theorem boolLabel_one (c:ℕ):boolLabel c true=1:=rfl
@[simp] theorem toBit_zero (c:ℕ):toBit (0:Fin (c+2))=false:=by simp[toBit]
@[simp] theorem toBit_one (c:ℕ):toBit (1:Fin (c+2))=true:=by simp[toBit]

def inflate (c:ℕ)(p:Beh I J A Bool):Beh I J A (Fin (c+2)):=
  fun x y a v=>if v=0 then p x y a false else if v=1 then p x y a true else 0

theorem inflate_quantum (c:ℕ)(p:Beh I J A Bool)(hp:RealQuantum p):
    RealQuantum (inflate c p):=by
  obtain ⟨D,fin,M,rfl⟩:=hp
  letI := fin
  refine ⟨D,fin,relabelBModel M (boolLabel c),?_⟩
  classical
  funext x y a v
  by_cases h:v=0
  · subst v
    simp only[inflate,ite_eq_left rfl,RealModel.born,relabelBModel,RealModel.amp]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rcases Bool.eq_false_or_eq_true (M.labelB y j) with E|E <;>simp[E,boolLabel]
  · by_cases k:v=1
    · subst v
      simp only[inflate,h,ite_false,ite_eq_left rfl,RealModel.born,relabelBModel,RealModel.amp]
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      rcases Bool.eq_false_or_eq_true (M.labelB y j) with E|E <;>simp[E,boolLabel]
    · simp only[inflate,h,k,ite_false,RealModel.born,relabelBModel,RealModel.amp]
      apply Finset.sum_eq_zero;intro i _
      apply Finset.sum_eq_zero;intro j _
      rcases Bool.eq_false_or_eq_true (M.labelB y j) with E|E <;>simp[E,boolLabel,h,k]

theorem inflate_local (c:ℕ)(p:Beh I J A Bool)(hp:Local p):
    Local (inflate c p):=by
  obtain ⟨D,fin,w,a,b,hw,hs,hp⟩:=hp
  letI := fin
  refine ⟨D,fin,w,a,fun d y=>boolLabel c (b d y),hw,hs,?_⟩
  classical
  funext x y u v
  by_cases h:v=0
  · subst v
    rw[show inflate c p x y u 0=p x y u false by simp[inflate]]
    rw[hp]
    simp only[Finset.sum_apply]
    apply Finset.sum_congr rfl;intro d _
    cases E:b d y <;>simp[det,E,boolLabel]
  · by_cases k:v=1
    · subst v
      rw[show inflate c p x y u 1=p x y u true by simp[inflate]]
      rw[hp]
      simp only[Finset.sum_apply]
      apply Finset.sum_congr rfl;intro d _
      cases E:b d y <;>simp[det,E,boolLabel]
    · simp only[inflate,h,k,ite_false,Finset.sum_apply]
      symm
      apply Finset.sum_eq_zero;intro d _
      cases E:b d y <;>simp[det,E,boolLabel,h,k]

def coarse {c:ℕ}(p:Beh I J A (Fin (c+2))):Beh I J A Bool:=
  fun x y a b=>∑v:Fin (c+2),if toBit v=b then p x y a v else 0

theorem coarse_det {c:ℕ}(a:I→A)(b:J→Fin (c+2)):
    coarse (det a b)=det a (fun y=>toBit (b y)):=by
  classical
  funext x y u v
  unfold coarse
  rw[Finset.sum_eq_single (b y)]
  · by_cases E:v=toBit (b y)
    · subst v
      by_cases H:u=a x <;>simp[det,H]
    · have e:=Ne.symm E
      by_cases H:u=a x <;>simp[det,H,E,e]
  · intro j _ ne
    simp[det,ne]
  · simp

theorem coarse_local {c:ℕ}(p:Beh I J A (Fin (c+2)))(hp:Local p):Local (coarse p):=by
  obtain ⟨D,fin,w,a,b,hw,hs,rfl⟩:=hp
  letI := fin
  refine ⟨D,fin,w,a,fun d y=>toBit (b d y),hw,hs,?_⟩
  classical
  funext x y u v
  unfold coarse
  simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have e(j:Fin (c+2)):
      (if toBit j=v then (∑d:D,w d*det (a d) (b d) x y u j) else 0)=
      ∑d:D,w d*(if toBit j=v then det (a d) (b d) x y u j else 0):=by
    by_cases h:toBit j=v <;>simp[h]
  simp_rw[e]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw[←Finset.mul_sum]
  change w d*coarse (det (a d) (b d)) x y u v=_
  rw[coarse_det]

theorem coarse_inflate (c:ℕ)(p:Beh I J A Bool):coarse (inflate c p)=p:=by
  classical
  funext x y a v
  cases v
  · unfold coarse
    rw[Finset.sum_eq_single 0]
    · simp[inflate]
    · intro j _ ne
      simp[toBit,ne]
    · simp
  · unfold coarse
    rw[Finset.sum_eq_single 1]
    · simp[inflate,toBit]
    · intro j _ ne
      by_cases h:j=0 <;>simp[h,toBit,inflate,ne]
    · simp

theorem inflate_sharp (c:ℕ)(p:Beh I J A Bool)(hq:RealQuantum p)(hn:¬Local p)
    (hd:∀y:J,Local (restrict y p)):
    ∃ q:Beh I J A (Fin (c+2)),RealQuantum q∧¬Local q∧∀y:J,Local (restrict y q):=by
  refine ⟨inflate c p,inflate_quantum c p hq,?_,?_⟩
  · intro h
    have e:=coarse_local (inflate c p) h
    rw[coarse_inflate] at e
    exact hn e
  · intro y
    exact inflate_local c (restrict y p) (hd y)
end
end SettingSharp
