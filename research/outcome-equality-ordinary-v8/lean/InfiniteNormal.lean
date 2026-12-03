module
public import InfiniteWitness
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
variable {X Y C V:Type} [Fintype X][Fintype Y]
/-- The full projected normal space remains one-dimensional after a
monitor apex is added. The proof eliminates every new coordinate using
actual tight deterministic words, not just the weighted support. -/
theorem lift_normal (D:Shape X Y V)(P:Seeds D C)
    (nonempty:∃a:X→C,∃b:Y→C,loss D.w a b=1)
    (N:normalProperty (C:=C) D.w):
    normalProperty (C:=Option C) (liftW D):=by
  classical
  intro f c con
  let old:Arr X Y:=fun p=>f (some p.1,some p.2)
  have h(a:X→C)(b:Y→C)(t:loss D.w a b=1):lin old a b=c-f (none,none):=by
    have z:=con (reserve a) (reserve b) ((reserve_loss D a b).trans t)
    rw[reserve_lin] at z
    change f (none,none)+lin old a b=c at z
    linarith
  obtain ⟨t,hh⟩:=N old _ h
  let g:Arr (Option X) (Option Y):=fun p=>f p-t*realW (liftW D) p
  let k:=c-t*((posCount (liftW D):ℝ)-1)
  have old0(x:X)(y:Y):g (some x,some y)=0:=by
    change f (some x,some y)-t*realW D.w (x,y)=0
    exact sub_eq_zero.mpr (hh (x,y))
  have gc(a:Option X→Option C)(b:Option Y→Option C)(ht:loss (liftW D) a b=1):lin g a b=k:=by
    have S:=score_loss (liftShape D).signs a b
    change lin (realW (liftW D)) a b=(posCount (liftW D):ℝ)-(loss (liftW D) a b:ℝ) at S
    rw[show g=(fun p=>f p-t*realW (liftW D) p) from rfl,lin_submul,con a b ht,S,ht]
    norm_num[k]
  obtain ⟨a0,b0,h0⟩:=nonempty
  have diag:g (none,none)=k:=by
    have z:=gc (reserve a0) (reserve b0) ((reserve_loss D a0 b0).trans h0)
    rw[reserve_lin] at z
    simpa[lin,old0] using z
  have ua(x:X)(hm:D.ma x=false):g (some x,none)=0:=by
    obtain ⟨a,b,t,e,A,B⟩:=unmonA_isolate D P.da x hm
    have h:=gc a b t
    rw[lin_new g a b old0,ite_eq_left e] at h
    simp_rw[A,ite_eq_right (B _),Finset.sum_const_zero,add_zero] at h
    rw[Finset.sum_eq_single x] at h
    · simp at h;linarith
    · intro z _ ne;simp[ne]
    · simp
  have ub(y:Y)(hm:D.mb y=false):g (none,some y)=0:=by
    obtain ⟨a,b,t,e,A,B⟩:=unmonB_isolate D P.db y hm
    have h:=gc a b t
    rw[lin_new g a b old0,ite_eq_left e] at h
    simp_rw[ite_eq_right (A _),B,Finset.sum_const_zero,add_zero] at h
    rw[Finset.sum_eq_single y] at h
    · simp at h;linarith
    · intro z _ ne;simp[ne]
    · simp
  have ma(x:X)(hm:D.ma x=true):g (some x,none)=0:=by
    obtain ⟨a,b,t,e,A,B⟩:=monA_isolate D P.dv x hm
    have h:=gc a b t
    rw[lin_new g a b old0,ite_eq_left e] at h
    simp_rw[A,B,D.ai.eq_iff] at h
    have z(y:Y):(if D.vb y=D.va x then g (none,some y) else 0)=0:=by
      by_cases q:D.vb y=D.va x
      · simp[q,ub y (D.otherMonA hm q)]
      · simp[q]
    simp_rw[z,Finset.sum_const_zero,add_zero] at h
    rw[Finset.sum_eq_single x] at h
    · simp at h;linarith
    · intro z _ ne;simp[ne]
    · simp
  have mb(y:Y)(hm:D.mb y=true):g (none,some y)=0:=by
    obtain ⟨a,b,t,e,A,B⟩:=monB_isolate D P.dv y hm
    have h:=gc a b t
    rw[lin_new g a b old0,ite_eq_left e] at h
    simp_rw[A,B,D.bi.eq_iff] at h
    have z(x:X):(if D.va x=D.vb y then g (some x,none) else 0)=0:=by
      by_cases q:D.va x=D.vb y
      · simp[q,ua x (D.otherMonB hm q)]
      · simp[q]
    simp_rw[z,Finset.sum_const_zero,add_zero] at h
    rw[Finset.sum_eq_single y] at h
    · simp at h;linarith
    · intro z _ ne;simp[ne]
    · simp
  have row(x:X):g (some x,none)=0:=by cases h:D.ma x;exact ua x h;exact ma x h
  have col(y:Y):g (none,some y)=0:=by cases h:D.mb y;exact ub y h;exact mb y h
  obtain ⟨a,b,ht,e⟩:=diag_isolate D P.ep
  have z:=gc a b ht
  rw[lin_new g a b old0] at z
  have kk:k=0:=by simpa[e,row,col] using z.symm
  have dg:g (none,none)=0:=diag.trans kk
  refine ⟨t,?_⟩
  intro p
  have zero:g p=0:=by rcases p with ⟨x,y⟩;cases x<;>cases y;exact dg;exact col _;exact row _;exact old0 _ _
  exact sub_eq_zero.mp zero
#print axioms lift_normal
end
end InfiniteEquality
