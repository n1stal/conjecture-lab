module
public import InfiniteNormal
public import FacetData
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
abbrev I:=Fin 10
abbrev O:=Fin 4
abbrev V:=Fin 14
def baseW:Table I I:=fun p=>if p∈HLSmells.pos then 1 else if p∈HLSmells.neg then -1 else 0
def va:I→V:=![1,2,3,5,6,7,8,9,11,13]
def vb:I→V:=![0,1,2,3,4,7,10,11,12,13]
def ma:I→Bool:=![true,false,false,true,true,false,true,true,false,true]
def mb:I→Bool:=![true,false,true,true,true,true,true,true,true,false]
def baseShape:Shape I I V where
  w:=baseW
  va:=va
  vb:=vb
  ma:=ma
  mb:=mb
  ai:=by decide +kernel
  bi:=by decide +kernel
  signs:=by unfold signed;decide +kernel
  pos:=by decide +kernel
  cov:=by decide +kernel
  ex:=by decide +kernel
instance passDec {X Y C:Type}[DecidableEq C](w:Table X Y)(a:X→C)(b:Y→C)(p:X×Y):
    Decidable (pass w a b p):=by unfold pass;infer_instance
def dropVA:V→I→O:=![![0,0,1,0,0,1,2,1,1,3],
  ![0,1,0,1,1,0,2,0,2,3],
  ![0,0,1,1,0,1,2,0,2,3],
  ![0,1,0,1,1,0,2,0,2,3],
  ![0,1,1,2,0,2,2,2,1,3],
  ![0,1,1,0,0,2,2,0,1,3],
  ![0,1,1,1,0,0,2,0,2,3],
  ![0,1,1,1,0,0,2,0,2,3],
  ![0,1,2,1,1,0,0,2,2,3],
  ![0,1,1,2,0,2,2,0,1,3],
  ![0,1,1,2,0,2,2,0,1,3],
  ![0,1,1,1,2,0,2,0,0,3],
  ![0,1,1,1,0,2,2,0,2,3],
  ![0,1,1,1,0,2,2,0,2,0]]
def dropVB:V→I→O:=![![0,0,0,1,2,1,2,1,2,3],
  ![0,0,1,0,1,0,2,2,2,3],
  ![0,0,0,1,1,1,2,2,2,3],
  ![0,0,1,0,1,0,2,2,2,3],
  ![0,0,1,1,0,2,0,1,1,3],
  ![0,0,1,1,2,2,2,1,1,3],
  ![0,0,1,1,1,0,2,2,2,3],
  ![0,0,1,1,1,0,2,2,2,3],
  ![0,0,1,2,1,0,0,2,2,3],
  ![0,0,1,1,2,2,0,1,1,3],
  ![0,0,1,1,2,2,0,1,1,3],
  ![0,0,1,1,1,0,2,0,2,3],
  ![0,0,1,1,1,2,2,2,0,3],
  ![0,0,1,1,1,2,2,2,3,0]]
def dropAA:I→I→O:=![![0,1,0,1,1,0,2,0,2,3],
  ![0,0,1,1,0,1,2,0,2,3],
  ![0,1,0,1,1,0,2,0,2,3],
  ![0,1,1,0,0,2,2,0,1,3],
  ![0,1,1,1,0,0,2,0,2,3],
  ![0,1,1,1,0,0,2,0,2,3],
  ![0,1,2,1,1,0,0,2,2,3],
  ![0,1,1,2,0,2,2,0,1,3],
  ![0,1,1,1,2,0,2,0,0,3],
  ![0,1,1,1,0,2,2,0,2,0]]
def dropAB:I→I→O:=![![0,3,1,0,1,0,2,2,2,3],
  ![0,0,3,1,1,1,2,2,2,3],
  ![0,0,1,3,1,0,2,2,2,3],
  ![0,0,1,1,2,2,2,1,1,3],
  ![0,0,1,1,1,0,2,2,2,3],
  ![0,0,1,1,1,3,2,2,2,3],
  ![0,0,1,2,1,0,0,2,2,3],
  ![0,0,1,1,2,2,0,1,1,3],
  ![0,0,1,1,1,0,2,3,2,3],
  ![0,0,1,1,1,2,2,2,3,3]]
def dropBA:I→I→O:=![![0,0,1,0,0,1,2,1,1,3],
  ![3,1,0,1,1,0,2,0,2,3],
  ![0,3,1,1,0,1,2,0,2,3],
  ![0,1,3,1,1,0,2,0,2,3],
  ![0,1,1,2,0,2,2,2,1,3],
  ![0,1,1,1,0,3,2,0,2,3],
  ![0,1,1,2,0,2,2,0,1,3],
  ![0,1,1,1,2,0,2,0,3,3],
  ![0,1,1,1,0,2,2,0,2,3],
  ![0,3,1,1,0,1,2,0,2,3]]
def dropBB:I→I→O:=![![0,0,0,1,2,1,2,1,2,3],
  ![0,0,1,0,1,0,2,2,2,3],
  ![0,0,0,1,1,1,2,2,2,3],
  ![0,0,1,0,1,0,2,2,2,3],
  ![0,0,1,1,0,2,0,1,1,3],
  ![0,0,1,1,1,0,2,2,2,3],
  ![0,0,1,1,2,2,0,1,1,3],
  ![0,0,1,1,1,0,2,0,2,3],
  ![0,0,1,1,1,2,2,2,0,3],
  ![0,0,3,1,1,1,2,2,2,3]]
def epA:I→Option O:=![some 0,some 0,some 1,some 0,some 0,some 1,some 2,some 1,some 1,none]
def epB:I→Option O:=![some 3,some 0,some 0,some 1,some 2,some 1,some 2,some 1,some 2,none]
theorem vCheck:∀v:V,∀x y:I,va x≠v→vb y≠v→pass baseW (dropVA v) (dropVB v) (x,y):=by decide +kernel
theorem aCheck:∀x:I,ma x=false→∀i y:I,i≠x→pass baseW (dropAA x) (dropAB x) (i,y):=by decide +kernel
theorem bCheck:∀y:I,mb y=false→∀x j:I,j≠y→pass baseW (dropBA y) (dropBB y) (x,j):=by decide +kernel
theorem epCheck:∀p:I×I,pass baseW epA epB p:=by decide +kernel
theorem epBCheck:∀y:I,mb y=true→epB y≠none:=by decide +kernel
theorem epACheck:∀x:I,ma x=true→epA x≠some 3:=by decide +kernel
theorem neg_disjoint:∀e:I×I,e∈HLSmells.neg→e∉HLSmells.pos:=by decide +kernel
theorem base_impossible:impossible baseShape O:=by
  intro a b p
  apply HLSmells.noPerfect a b
  · intro e he
    exact (p e).1 (by simp[baseShape,baseW,he])
  · intro e he
    exact (p e).2 (by simp[baseShape,baseW,he,neg_disjoint e he])
theorem baseSeeds:Seeds baseShape O where
  dv:=fun v=>⟨dropVA v,dropVB v,vCheck v⟩
  da:=fun x h=>⟨dropAA x,dropAB x,aCheck x h⟩
  db:=fun y h=>⟨dropBA y,dropBB y,bCheck y h⟩
  ep:=⟨epA,epB,none,some 3,by decide,epCheck,epBCheck,epACheck⟩
  bad:=base_impossible
theorem base_count:posCount baseW=6:=by decide +kernel
theorem base_w_loss (a b:I→O):lin (realW baseW) a b=HLSmells.score (HLSmells.det a b):=by
  classical
  let f:I×I→ℝ:=fun p=>HLSmells.det a b p.1 p.2
  have h (p:I×I):(if a p.1=b p.2 then realW baseW p else 0)=
      (if p∈HLSmells.pos then f p else 0)-(if p∈HLSmells.neg then f p else 0):=by
    by_cases pp:p∈HLSmells.pos <;>by_cases nn:p∈HLSmells.neg
    · exact (neg_disjoint p nn pp).elim
    · by_cases z:a p.1=b p.2 <;>simp[realW,baseW,pp,nn,z,f,HLSmells.det]
    · by_cases z:a p.1=b p.2 <;>simp[realW,baseW,pp,nn,z,f,HLSmells.det]
    · simp[realW,baseW,pp,nn]
  have pn:HLSmells.pos.Nodup:=by decide +kernel
  have nn:HLSmells.neg.Nodup:=by decide +kernel
  have listSum (l:List (I×I))(nd:l.Nodup):(∑p:I×I,if p∈l then f p else 0)=(l.map f).sum:=by
    rw[←Finset.sum_filter]
    have z:Finset.univ.filter (fun p:I×I=>p∈l)=l.toFinset:=by ext p;simp
    rw[z,List.sum_toFinset _ nd]
  unfold lin
  calc
    _ = ∑p:I×I,((if p∈HLSmells.pos then f p else 0)-(if p∈HLSmells.neg then f p else 0)):=by
      apply Finset.sum_congr rfl
      intro p _
      have hh:=h p
      by_cases e:a p.1=b p.2 <;>simp[e] at hh ⊢ <;>exact hh
    _ = _ :=by rw[Finset.sum_sub_distrib,listSum HLSmells.pos pn,listSum HLSmells.neg nn];rfl
theorem base_loss_eq (a b:I→O):loss baseW a b=HLSmells.loss a b:=by
  have h:=score_loss baseShape.signs a b
  change lin (realW baseW) a b=(posCount baseW:ℝ)-(loss baseW a b:ℝ) at h
  rw[base_count,base_w_loss,HLSmells.score_det] at h
  norm_num at h
  exact h.symm
theorem base_tight:∃a:I→O,∃b:I→O,loss baseW a b=1:=by
  refine ⟨HLSmells.col HLSmells.witness.a,HLSmells.col HLSmells.witness.b,?_⟩
  rw[base_loss_eq]
  exact HLSmells.witness_tight
theorem lin_word (f:Arr I I)(w:HLSmells.Word):
    lin f (HLSmells.col w.a) (HLSmells.col w.b)=HLSmells.linDet f w:=by
  classical
  unfold lin HLSmells.linDet
  apply Finset.sum_congr rfl
  intro p _
  by_cases z:HLSmells.col w.a p.1=HLSmells.col w.b p.2 <;>simp[HLSmells.hit,z]
theorem base_normal:normalProperty (C:=O) baseW:=by
  classical
  intro f c hf
  let t:=f (9,9)
  let g:Arr I I:=fun p=>f p-t*realW baseW p
  have zero:g (9,9)=0:=by norm_num[g,t,realW,baseW,HLSmells.pos]
  have h(w:HLSmells.Word)(tw:HLSmells.isTight w):HLSmells.linDet g w=c-t*5:=by
    rw[←lin_word,show g=(fun p=>f p-t*realW baseW p) from rfl,lin_submul,
      hf _ _ ((base_loss_eq _ _).trans tw),base_w_loss,HLSmells.score_det]
    rw[show HLSmells.loss (HLSmells.col w.a) (HLSmells.col w.b)=1 from tw]
    norm_num
  have hk:∀e∈HLSmells.K0,g e=0:=by
    intro e he;have eq:e=(9,9):=List.mem_singleton.mp he;rw[eq];exact zero
  have all:=HLSmells.complete g (c-t*5) h HLSmells.K0 HLSmells.S99 hk HLSmells.all_checked
  exact ⟨t,fun e=>sub_eq_zero.mp (all e)⟩
#print axioms baseSeeds
#print axioms base_normal
end
end InfiniteEquality
