module
public import SettingCore
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace SettingSharp.Pairs
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
abbrev A (a:ℕ):=Fin (a+2)
abbrev Ret (a:ℕ):={v:A a // v≠0}
instance retFinite (a:ℕ):Fintype (Ret a):=by classical infer_instance
abbrev Y (a:ℕ):=Option (Ret a×Ret a)

theorem ret_count (a:ℕ):Fintype.card (Ret a)=a+1:=by
  classical simp[Ret]

def word {a:ℕ}(u v:A a):Fin 2→A a:=fun x=>if x=0 then u else v
@[simp] theorem word_zero {a:ℕ}(u v:A a):word u v 0=u:=by simp[word]
@[simp] theorem word_one {a:ℕ}(u v:A a):word u v 1=v:=by simp[word]
theorem word_every {a:ℕ}(w:Fin 2→A a):word (w 0) (w 1)=w:=by
  funext x;fin_cases x <;>simp

def nz {a:ℕ}(v:A a):ℝ:=if v=0 then 0 else 1
def ind {a:ℕ}(i:Ret a)(v:A a):ℝ:=if v=i.val then 1 else 0
@[simp] theorem nz_zero (a:ℕ):nz (0:A a)=0:=by simp[nz]
@[simp] theorem ind_zero {a:ℕ}(i:Ret a):ind i 0=0:=by simp[ind,Ne.symm i.property]
@[simp] theorem ind_self {a:ℕ}(i:Ret a):ind i i.val=1:=by simp[ind]
theorem nz_ret {a:ℕ}(i:Ret a):nz i.val=1:=by simp[nz,i.property]
theorem ind_ret {a:ℕ}(i j:Ret a):ind j i.val=(if i=j then 1 else 0):=by
  have eq:i.val=j.val↔i=j:=Subtype.ext_iff.symm
  simp[ind,eq]

theorem sum_ind {a:ℕ}(v:A a):(∑i:Ret a,ind i v)=nz v:=by
  classical
  by_cases h:v=0
  · subst v;simp
  · rw[Finset.sum_eq_single (⟨v,h⟩:Ret a)]
    · simp[nz,h,ind]
    · intro i _ ne
      have e:v≠i.val:=fun E=>ne (Subtype.ext E.symm)
      simp[ind,e]
    · simp

def star (a:ℕ):AddForm (Fin 2) (A a):=⟨-1,fun _ v=>nz v⟩
def pair {a:ℕ}(i j:Ret a):AddForm (Fin 2) (A a):=
  ⟨0,fun x v=>if x=0 then -ind i v else ind j v⟩
def base (a:ℕ):AddForm (Fin 2) (A a):=
  ⟨1,fun x v=>if x=0 then (a:ℝ)*nz v else -nz v⟩
def form (a:ℕ):BellForm (Fin 2) (Y a) (A a) where
  h:=base a
  ell y:=match y with | none=>star a | some (i,j)=>pair i j

theorem eval_two {a:ℕ}(H:AddForm (Fin 2) (A a))(w:Fin 2→A a):
    H.eval w=H.c+H.u 0 (w 0)+H.u 1 (w 1):=by
  unfold AddForm.eval
  rw[Fin.sum_univ_two]
  ring

theorem eval_word {a:ℕ}(H:AddForm (Fin 2) (A a))(u v:A a):
    H.eval (word u v)=H.c+H.u 0 u+H.u 1 v:=by rw[eval_two];simp

theorem star_eval {a:ℕ}(w:Fin 2→A a):(star a).eval w= -1+nz (w 0)+nz (w 1):=by
  rw[eval_two];rfl
theorem pair_eval {a:ℕ}(i j:Ret a)(w:Fin 2→A a):(pair i j).eval w= -ind i (w 0)+ind j (w 1):=by
  rw[eval_two]
  simp[pair]
theorem base_eval {a:ℕ}(w:Fin 2→A a):(base a).eval w=1+(a:ℝ)*nz (w 0)-nz (w 1):=by
  rw[eval_two]
  simp[base,sub_eq_add_neg]

theorem min_star {a:ℕ}(w:Fin 2→A a):
    (form a).minPart none w= -1+nz (w 0)+nz (w 1)-nz (w 0)*nz (w 1):=by
  change min 0 ((star a).eval w)=_
  rw[star_eval]
  by_cases h:w 0=0 <;>by_cases k:w 1=0 <;>simp[nz,h,k] <;>norm_num

theorem min_pair {a:ℕ}(i j:Ret a)(w:Fin 2→A a):
    (form a).minPart (some (i,j)) w= -ind i (w 0)+ind i (w 0)*ind j (w 1):=by
  change min 0 ((pair i j).eval w)=_
  rw[pair_eval]
  by_cases h:w 0=i.val <;>by_cases k:w 1=j.val <;>simp[ind,h,k] <;>norm_num

theorem pair_min_sum {a:ℕ}(w:Fin 2→A a):
    (∑i:Ret a,∑j:Ret a,(form a).minPart (some (i,j)) w)=
      -(a+1:ℝ)*nz (w 0)+nz (w 0)*nz (w 1):=by
  classical
  have one (i:Ret a):
      (∑j:Ret a,(form a).minPart (some (i,j)) w)=
      -(a+1:ℝ)*ind i (w 0)+ind i (w 0)*nz (w 1):=by
    simp only[min_pair,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw[←Finset.mul_sum,sum_ind,ret_count]
    push_cast
    ring
  simp only[one,Finset.sum_add_distrib]
  rw[←Finset.mul_sum,←Finset.sum_mul,sum_ind]

theorem cancel {a:ℕ}(w:Fin 2→A a):
    (form a).h.eval w= -∑y:Y a,(form a).minPart y w:=by
  change (base a).eval w=_
  rw[base_eval,Fintype.sum_option,Fintype.sum_prod_type,pair_min_sum,min_star]
  ring

/-- Normalize any additive form around the zero word. -/
theorem normalized_eval {a:ℕ}(H:AddForm (Fin 2) (A a))(u v:A a):
    H.eval (word u v)=H.eval (word 0 0)+
      (H.u 0 u-H.u 0 0)+(H.u 1 v-H.u 1 0):=by
  simp only[eval_word]
  ring

theorem star_tie_normal {a:ℕ}(H:AddForm (Fin 2) (A a))
    (h:∀w:Fin 2→A a,(star a).eval w=0→H.eval w=0):
    ∃k:ℝ,∀w:Fin 2→A a,H.eval w=k*(star a).eval w:=by
  let k:ℝ:= -H.eval (word 0 0)
  have hA(u:A a):H.u 0 u-H.u 0 0=k*nz u:=by
    by_cases z:u=0
    · simp[z]
    · have e:=h (word u 0) (by rw[star_eval];simp[nz,z])
      rw[normalized_eval] at e
      simp[nz,z,k]
      linarith
  have hB(v:A a):H.u 1 v-H.u 1 0=k*nz v:=by
    by_cases z:v=0
    · simp[z]
    · have e:=h (word 0 v) (by rw[star_eval];simp[nz,z])
      rw[normalized_eval] at e
      simp[nz,z,k]
      linarith
  refine ⟨k,?_⟩
  intro w
  rw[←word_every w,normalized_eval,hA,hB,star_eval]
  simp only[word_zero,word_one]
  unfold k
  ring

theorem pair_tie_normal {a:ℕ}(i j:Ret a)(H:AddForm (Fin 2) (A a))
    (h:∀w:Fin 2→A a,(pair i j).eval w=0→H.eval w=0):
    ∃k:ℝ,∀w:Fin 2→A a,H.eval w=k*(pair i j).eval w:=by
  have z:=h (word 0 0) (by rw[pair_eval];simp)
  have e:=h (word i.val j.val) (by rw[pair_eval];simp)
  rw[normalized_eval,z,zero_add] at e
  let k:ℝ:=H.u 1 j.val-H.u 1 0
  have hA(u:A a):H.u 0 u-H.u 0 0= -k*ind i u:=by
    by_cases hu:u=i.val
    · simp[hu,k]
      linarith
    · have p:=h (word u 0) (by rw[pair_eval];simp[ind,hu,Ne.symm j.property])
      rw[normalized_eval,z] at p
      simp[ind,hu]
      linarith
  have hB(v:A a):H.u 1 v-H.u 1 0=k*ind j v:=by
    by_cases hv:v=j.val
    · simp[hv,k]
    · have p:=h (word 0 v) (by rw[pair_eval];simp[ind,hv,Ne.symm i.property])
      rw[normalized_eval,z] at p
      simp[ind,hv]
      linarith
  refine ⟨k,?_⟩
  intro w
  rw[←word_every w,normalized_eval,z,hA,hB,pair_eval]
  simp
  ring

def cross {a:ℕ}(f:(Fin 2→A a)→ℝ)(i j:Ret a):ℝ:=
  f (word i.val j.val)-f (word i.val 0)-f (word 0 j.val)+f (word 0 0)

theorem cross_additive {a:ℕ}(H:AddForm (Fin 2) (A a))(i j:Ret a):
    cross H.eval i j=0:=by simp[cross,eval_word];ring

theorem cross_star {a:ℕ}(i j:Ret a):
    cross ((form a).minPart none) i j= -1:=by
  unfold cross
  simp[min_star,nz_ret]

theorem cross_pair {a:ℕ}(i j k l:Ret a):
    cross ((form a).minPart (some (k,l))) i j=if (i,j)=(k,l) then 1 else 0:=by
  classical
  unfold cross
  simp only[min_pair,word_zero,word_one,ind_zero,mul_zero,zero_mul,neg_zero,zero_add,add_zero,
    sub_zero,ind_ret]
  by_cases e:i=k <;>by_cases f:j=l <;>simp[e,f]

theorem common_scale {a:ℕ}(k:Y a→ℝ)(H:AddForm (Fin 2) (A a))
    (hh:∀w:Fin 2→A a,H.eval w=∑y:Y a,k y*(form a).minPart y w):
    ∀y z:Y a,k y=k z:=by
  classical
  have equal(i j:Ret a):k (some (i,j))=k none:=by
    have q : (∑y:Y a,k y*cross ((form a).minPart y) i j)=0:=by
      calc
        _=cross H.eval i j:=by
          unfold cross
          simp only[hh,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
        _=0:=cross_additive H i j
    rw[Fintype.sum_option,cross_star] at q
    have E:(∑y:Ret a×Ret a,k (some y)*cross ((form a).minPart (some y)) i j)=
        k (some (i,j)):=by
      rw[Finset.sum_eq_single (i,j)]
      · simp[cross_pair]
      · intro y _ ne
        rcases y with ⟨u,v⟩
        rw[cross_pair,ite_eq_right (Ne.symm ne),mul_zero]
      · simp
    rw[E] at q
    linarith
  have all(y:Y a):k y=k none:=by
    cases y with
    | none=>rfl
    | some y=>exact equal y.1 y.2
  intro y z
  exact (all y).trans (all z).symm

theorem laws (a:ℕ):NormalLaws (form a):=by
  constructor
  · exact cancel
  · intro y H h
    cases y with
    | none=>exact star_tie_normal H h
    | some y=>exact pair_tie_normal y.1 y.2 H h
  · exact common_scale
  · intro y
    cases y with
    | none=>
      refine ⟨word 0 0,?_⟩
      change (star a).eval (word 0 0)≠0
      rw[star_eval]
      simp
    | some y =>
      refine ⟨word y.1.val 0,?_⟩
      change (pair y.1 y.2).eval (word y.1.val 0)≠0
      rw[pair_eval]
      simp

def double (a:ℕ):DoubleTie (form a):=by
  refine buildDoubleTie _ (laws a) (word 1 0) (word 0 1) 0 none ?_ ?_ ?_
  · change (star a).eval (word 1 0)=0
    rw[star_eval]
    simp[nz]
  · change (star a).eval (word 0 1)=0
    rw[star_eval]
    simp[nz]
  · change nz (word (a:=a) 1 0 0)≠nz (word (a:=a) 0 1 0)
    simp[nz]

theorem exact_count (a:ℕ):Fintype.card (Y a)=(a+2)^2-2*(a+1):=by
  simp only[Fintype.card_option,Fintype.card_prod,ret_count]
  have h:(a+2)^2=(a+1)*(a+1)+1+2*(a+1):=by ring
  omega

theorem other (a:ℕ)(y:Y a):Nonempty {z:Y a//z≠y}:=by
  classical
  cases y with
  | none =>
    let i:Ret a:=⟨1,by simp⟩
    exact ⟨⟨some (i,i),by simp⟩⟩
  | some y=>exact ⟨⟨none,by simp⟩⟩
end
end SettingSharp.Pairs
