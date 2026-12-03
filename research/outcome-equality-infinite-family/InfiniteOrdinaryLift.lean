module
public import InfiniteOrdinaryScore
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable {X Y C V:Type} [Fintype X][Fintype Y] [Fintype C]
def sliceForm (f:OrdForm (Option X) (Option Y) (Option C))(r:Option C):OrdForm X Y (Option C) where
  c:=f.c+f.A none r+f.B none r+f.F none none r r
  A:=fun x u=>f.A (some x) u+f.F (some x) none u r
  B:=fun y v=>f.B (some y) v+f.F none (some y) r v
  F:=fun x y u v=>f.F (some x) (some y) u v
omit [Fintype C] in
theorem slice_eval (f:OrdForm (Option X) (Option Y) (Option C))(r:Option C)(a:X→Option C)(b:Y→Option C):
    (sliceForm f r).eval a b=f.eval (attach a r) (attach b r):=by
  classical simp[sliceForm,OrdForm.eval,attach,Fintype.sum_option,Finset.sum_add_distrib]
  ring
omit [Fintype X][Fintype Y][Fintype C] in
theorem patch_avoid {T:Type}(a:T→Option C)(x:T)(u r:Option C)(h:∀i,a i≠r)(hu:u≠r):
    ∀i,patch a x u i≠r:=by
  classical intro i;by_cases e:i=x<;>simp[patch,e,h,hu]
omit [Fintype C] in
theorem contrast_restrict (D:Shape X Y V)(f:OrdForm (Option X) (Option Y) (Option C))
    (r:Option C)(t k:ℝ)
    (H:∀a:X→Option C,∀b:Y→Option C,(∀x,a x≠r)→(∀y,b y≠r)→
      f.eval (attach a r) (attach b r)=t*lin (realW D.w) a b+k)
    (x:X)(y:Y)(u u' v v':Option C)(hu:u≠r)(hu':u'≠r)(hv:v≠r)(hv':v'≠r):
    mix f (some x) (some y) u u' v v'=t*mix (eqForm (liftW D)) (some x) (some y) u u' v v':=by
  let a:X→Option C:=fun _=>u
  let b:Y→Option C:=fun _=>v
  have cA:∀i,a i≠r:=fun _=>hu
  have cB:∀j,b j≠r:=fun _=>hv
  have h (i j:Option C)(hi:i≠r)(hj:j≠r):
    (sliceForm f r).eval (patch a x i) (patch b y j)=
      t*(eqForm D.w).eval (patch a x i) (patch b y j)+k:=by
    rw[slice_eval,eqForm_eval]
    exact H _ _ (patch_avoid a x i r cA hi) (patch_avoid b y j r cB hj)
  have M:=eval_mix (sliceForm f r) a b x y u u' v v'
  rw[h u v hu hv,h u' v hu' hv,h u v' hu hv',h u' v' hu' hv'] at M
  have N:=eval_mix (eqForm (C:=Option C) D.w) a b x y u u' v v'
  change _=mix f (some x) (some y) u u' v v' at M
  have e:mix (eqForm D.w) x y u u' v v'=mix (eqForm (liftW D)) (some x) (some y) u u' v v':=rfl
  rw[←e,←N,←M];ring
omit [Fintype X][Fintype Y] in
theorem spare4 (sz:4≤Fintype.card C)(a b c d:Option C):
    ∃r:Option C,r≠a∧r≠b∧r≠c∧r≠d:=by
  classical
  let S:Finset (Option C):={a,b,c,d}
  have card:S.card≤4:=by
    have h1:=Finset.card_insert_le a ({b,c,d}:Finset (Option C))
    have h2:=Finset.card_insert_le b ({c,d}:Finset (Option C))
    have h3:=Finset.card_insert_le c ({d}:Finset (Option C))
    simp only[Finset.card_singleton] at h3
    change ({a,b,c,d}:Finset (Option C)).card≤4
    omega
  have lt:S.card<Fintype.card (Option C):=by rw[Fintype.card_option];omega
  have ex:∃r,r∉S:=by
    by_contra! e
    have h:S=Finset.univ:=Finset.eq_univ_of_forall e
    rw[h,Finset.card_univ] at lt
    exact (Nat.lt_irrefl _) lt
  obtain ⟨r,h⟩:=ex
  refine ⟨r,?_⟩
  simpa[S] using h
omit [Fintype X][Fintype Y][Fintype C] in
theorem additive_old (f:OrdForm (Option X) (Option Y) (Option C))
    (h:∀x:X,∀y:Y,∀u u' v v':Option C,mix f (some x) (some y) u u' v v'=0)
    (x:X)(y:Y)(u v:Option C):
    f.F (some x) (some y) u v=
      f.F (some x) (some y) u none+f.F (some x) (some y) none v-f.F (some x) (some y) none none:=by
  have z:=h x y u none v none
  unfold mix at z
  linarith
def newA (f:OrdForm (Option X) (Option Y) (Option C))(x:X)(u q:Option C):ℝ:=
  f.A (some x) u+f.F (some x) none u q+∑y,f.F (some x) (some y) u none
def newB (f:OrdForm (Option X) (Option Y) (Option C))(y:Y)(p v:Option C):ℝ:=
  f.B (some y) v+f.F none (some y) p v+∑x,(f.F (some x) (some y) none v-f.F (some x) (some y) none none)
def newD (f:OrdForm (Option X) (Option Y) (Option C))(p q:Option C):ℝ:=
  f.c+f.A none p+f.B none q+f.F none none p q
omit [Fintype C] in
theorem eval_decomp (f:OrdForm (Option X) (Option Y) (Option C))
    (h:∀x:X,∀y:Y,∀u u' v v':Option C,mix f (some x) (some y) u u' v v'=0)
    (a:Option X→Option C)(b:Option Y→Option C):
    f.eval a b=newD f (a none) (b none)+
      (∑x,newA f x (a (some x)) (b none))+∑y,newB f y (a none) (b (some y)):=by
  classical
  have old(x:X)(y:Y):f.F (some x) (some y) (a (some x)) (b (some y))=
   f.F (some x) (some y) (a (some x)) none+
   f.F (some x) (some y) none (b (some y))-f.F (some x) (some y) none none:=additive_old f h _ _ _ _
  unfold OrdForm.eval newA newB newD
  simp only[Fintype.sum_option,old,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw[Finset.sum_comm (f:=fun y x=>f.F (some x) (some y) none (b (some y))),
    Finset.sum_comm (f:=fun y x=>f.F (some x) (some y) none none)]
  ring
omit [Fintype C] in
theorem decomp_equal (f:OrdForm (Option X) (Option Y) (Option C))
    (h:∀x:X,∀y:Y,∀u u' v v':Option C,mix f (some x) (some y) u u' v v'=0)
    (r:Option C)(base:Option C)(br:base≠r)(c:ℝ)
    (H:∀a:X→Option C,∀b:Y→Option C,(∀i,a i≠r)→(∀j,b j≠r)→
       f.eval (attach a r) (attach b r)=c):
    (∀x:X,∀u:Option C,u≠r→newA f x u r=newA f x base r)∧
    (∀y:Y,∀v:Option C,v≠r→newB f y r v=newB f y r base):=by
  let a:X→Option C:=fun _=>base
  let b:Y→Option C:=fun _=>base
  have eq(a:X→Option C)(b:Y→Option C)(ha:∀i,a i≠r)(hb:∀j,b j≠r):
    newD f r r+(∑x,newA f x (a x) r)+(∑y,newB f y r (b y))=c:=by
    simpa only[eval_decomp f h,attach,Option.elim_none,Option.elim_some] using H a b ha hb
  constructor
  · intro x u hu
    have E:=eq (patch a x u) b (patch_avoid a x u r (fun _=>br) hu) (fun _=>br)
    have F:=eq (patch a x base) b (patch_avoid a x base r (fun _=>br) br) (fun _=>br)
    have H:=patch_sum (fun i z=>newA f i z r) a x u base
    linarith
  · intro y v hv
    have E:=eq a (patch b y v) (fun _=>br) (patch_avoid b y v r (fun _=>br) hv)
    have F:=eq a (patch b y base) (fun _=>br) (patch_avoid b y base r (fun _=>br) br)
    have H:=patch_sum (fun j z=>newB f j r z) b y v base
    linarith
def other (cc:C)(r:Option C):Option C:=avoid r cc
def alpha (f:OrdForm (Option X) (Option Y) (Option C))(cc:C)(x:X)(q:Option C):ℝ:=
  newA f x q q-newA f x (other cc q) q
def beta (f:OrdForm (Option X) (Option Y) (Option C))(cc:C)(y:Y)(p:Option C):ℝ:=
  newB f y p p-newB f y p (other cc p)
def delta (f:OrdForm (Option X) (Option Y) (Option C))(cc:C)(p q:Option C):ℝ:=
  newD f p q+(∑x,newA f x (other cc q) q)+∑y,newB f y p (other cc p)
omit [Fintype C] in
theorem eval_eq_cross [DecidableEq C] (f:OrdForm (Option X) (Option Y) (Option C))(cc:C)
    (h:∀x:X,∀y:Y,∀u u' v v':Option C,mix f (some x) (some y) u u' v v'=0)
    (c:ℝ)(H:∀r:Option C,∀a:X→Option C,∀b:Y→Option C,(∀i,a i≠r)→(∀j,b j≠r)→
        f.eval (attach a r) (attach b r)=c)
    (a:Option X→Option C)(b:Option Y→Option C):
    f.eval a b=delta f cc (a none) (b none)+
     (∑x,if a (some x)=b none then alpha f cc x (b none) else 0)+
      ∑y,if a none=b (some y) then beta f cc y (a none) else 0:=by
  classical
  have E(r:Option C):=(decomp_equal f h r (other cc r) (avoid_ne r cc) c (H r))
  have A(x:X):newA f x (a (some x)) (b none)=newA f x (other cc (b none)) (b none)+
       if a (some x)=b none then alpha f cc x (b none) else 0:=by
    by_cases z:a (some x)=b none
    · simp[z,alpha]
    · rw[(E (b none)).1 x _ z];simp[z]
  have B(y:Y):newB f y (a none) (b (some y))=newB f y (a none) (other cc (a none))+
       if a none=b (some y) then beta f cc y (a none) else 0:=by
    by_cases z:a none=b (some y)
    · simp[←z,beta]
    · rw[(E (a none)).2 y _ (Ne.symm z)];simp[z]
  rw[eval_decomp f h]
  simp_rw[A,B,Finset.sum_add_distrib]
  unfold delta;ring
omit [Fintype X][Fintype Y][Fintype C] in
theorem two_perm {P:Type}(u v a b:P)(uv:u≠v)(ab:a≠b):
    ∃π:Equiv.Perm P,π u=a∧π v=b:=by
  classical
  let p:Equiv.Perm P:=Equiv.swap u a
  have e:p u=a:=Equiv.swap_apply_left _ _
  have d:p v≠a:=fun h=>uv ((p.injective (h.trans e.symm)).symm)
  let q:Equiv.Perm P:=Equiv.swap (p v) b
  have f:q a=a:=Equiv.swap_apply_of_ne_of_ne d.symm ab
  exact ⟨p.trans q,by change q (p u)=a;rw[e,f],Equiv.swap_apply_left _ _⟩
/-- Inductive ordinary-probability normal criterion. This runs over all
colours; the overlap argument needs at least five letters in the
larger palette. -/
theorem lift_ordinary_normal (D:Shape X Y V)(P:Seeds D C)
    (T:∃a:X→C,∃b:Y→C,loss D.w a b=1)
    (N:ordinaryNormal (C:=C) D.w)(sz:4≤Fintype.card C)
    (nz:∃p:X×Y,D.w p≠0):
    ordinaryNormal (C:=Option C) (liftW D):=by
  classical
  intro f c con
  choose t k H using restrict_normal D N f c con
  have M(r:Option C)(x:X)(y:Y)(u u' v v':Option C):=contrast_restrict D f r (t r) (k r) (H r) x y u u' v v'
  obtain ⟨⟨x0,y0⟩,hn⟩:=nz
  have scalar(r s:Option C):t r=t s:=by
    obtain ⟨u,ur,us,_,_⟩:=spare4 sz r s r s
    obtain ⟨v,vr,vs,vu,_⟩:=spare4 sz r s u u
    have a:=M r x0 y0 u v u v ur vr ur vr
    have b:=M s x0 y0 u v u v us vs us vs
    rw[eq_mix _ _ _ _ _ vu.symm] at a b
    have ne:2*realW (liftW D) (some x0,some y0)≠0:=by
      apply mul_ne_zero (by norm_num)
      change (D.w (x0,y0):ℝ)≠0
      exact_mod_cast hn
    exact mul_right_cancel₀ ne (a.symm.trans b)
  let lam:=t none
  let g:=subtractForm f lam (liftW D)
  have h0(x:X)(y:Y)(u u' v v':Option C):mix g (some x) (some y) u u' v v'=0:=by
    obtain ⟨r,ru,ru',rv,rv'⟩:=spare4 sz u u' v v'
    have h:=M r x y u u' v v' ru.symm ru'.symm rv.symm rv'.symm
    change mix (subtractForm f lam (liftW D)) _ _ _ _ _ _=0
    rw[mix_subtract,h,scalar r none];simp[lam]
  let C0:=c-lam*((posCount (liftW D):ℝ)-1)
  have gc(a:Option X→Option C)(b:Option Y→Option C)(h:loss (liftW D) a b=1):g.eval a b=C0:=by
    have S:=score_loss (liftShape D).signs a b
    change lin (realW (liftW D)) a b=(posCount (liftW D):ℝ)-(loss (liftW D) a b:ℝ) at S
    change (subtractForm f lam (liftW D)).eval a b=C0
    rw[subtract_eval,con _ _ h,S,h];norm_num[C0]
  obtain ⟨a0,b0,t0⟩:=T
  have reservedConst(r:Option C)(a:X→Option C)(b:Y→Option C)
      (ha:∀i,a i≠r)(hb:∀j,b j≠r):
      g.eval (attach a r) (attach b r)=k r-lam:=by
    change (subtractForm f lam (liftW D)).eval _ _=_
    rw[subtract_eval,H r a b ha hb,reserved_score D r a b ha hb,scalar r none]
    unfold lam;ring
  have anchorK(r:Option C):k r-lam=C0:=by
    rw[←reservedConst r (avoid r∘a0) (avoid r∘b0) (fun i=>avoid_ne r (a0 i)) (fun j=>avoid_ne r (b0 j))]
    apply gc
    exact (reserved_loss D r (avoid r∘a0) (avoid r∘b0) (fun i=>avoid_ne r (a0 i)) (fun j=>avoid_ne r (b0 j))).trans ((loss_embed _ (avoid_inj r) D.w a0 b0).trans t0)
  have Hc(r:Option C)(a:X→Option C)(b:Y→Option C)(ha:∀i,a i≠r)(hb:∀j,b j≠r):
      g.eval (attach a r) (attach b r)=C0:=(reservedConst r a b ha hb).trans (anchorK r)
  let cc:C:=a0 x0
  have G:=eval_eq_cross g cc h0 C0 Hc
  have d(r:Option C):delta g cc r r=C0:=by
    have h:=Hc r (fun _=>other cc r) (fun _=>other cc r) (fun _=>avoid_ne r cc) (fun _=>avoid_ne r cc)
    rw[G] at h
    simpa[attach,other,avoid_ne r cc,(avoid_ne r cc).symm] using h
  have ga(a:Option X→Option C)(b:Option Y→Option C)(h:loss (liftW D) a b=1)
      (r:Option C)(e:a none=b none):
      (∑x,if a (some x)=b none then alpha g cc x r else 0)+
      (∑y,if a none=b (some y) then beta g cc y r else 0)=0:=by
    let π:Equiv.Perm (Option C):=Equiv.swap (a none) r
    have pn:π (a none)=r:=Equiv.swap_apply_left _ _
    have qn:π (b none)=r:=by rw[←e,pn]
    have z:=gc (π∘a) (π∘b) ((loss_embed π π.injective _ a b).trans h)
    rw[G] at z
    simp only[Function.comp_apply,pn,qn,d,π.injective.eq_iff] at z
    -- compare equalities before substituting the anchor letters
    have A(x:X):π (a (some x))=r↔a (some x)=b none:=by rw[←qn,π.injective.eq_iff]
    have B(y:Y):r=π (b (some y))↔a none=b (some y):=by rw[←pn,π.injective.eq_iff]
    simp_rw[A,B] at z
    linarith
  have ua(x:X)(hm:D.ma x=false)(r:Option C):alpha g cc x r=0:=by
    obtain ⟨a,b,h,e,A,B⟩:=unmonA_isolate D P.da x hm
    have z:=ga a b h r e
    simp_rw[A,ite_eq_right (B _),Finset.sum_const_zero,add_zero] at z
    rw[Finset.sum_eq_single x] at z
    · simpa using z
    · intro i _ ne;simp[ne]
    · simp
  have ub(y:Y)(hm:D.mb y=false)(r:Option C):beta g cc y r=0:=by
    obtain ⟨a,b,h,e,A,B⟩:=unmonB_isolate D P.db y hm
    have z:=ga a b h r e
    simp_rw[B,ite_eq_right (A _),Finset.sum_const_zero,zero_add] at z
    rw[Finset.sum_eq_single y] at z
    · simpa using z
    · intro j _ ne;simp[ne]
    · simp
  have ma(x:X)(hm:D.ma x=true)(r:Option C):alpha g cc x r=0:=by
    obtain ⟨a,b,h,e,A,B⟩:=monA_isolate D P.dv x hm
    have z:=ga a b h r e
    simp_rw[A,B,D.ai.eq_iff] at z
    have K(y:Y):(if D.vb y=D.va x then beta g cc y r else 0)=0:=by
      by_cases q:D.vb y=D.va x
      · simp[q,ub y (D.otherMonA hm q) r]
      · simp[q]
    simp_rw[K,Finset.sum_const_zero,add_zero] at z
    rw[Finset.sum_eq_single x] at z
    · simpa using z
    · intro i _ ne;simp[ne]
    · simp
  have mb(y:Y)(hm:D.mb y=true)(r:Option C):beta g cc y r=0:=by
    obtain ⟨a,b,h,e,A,B⟩:=monB_isolate D P.dv y hm
    have z:=ga a b h r e
    simp_rw[A,B,D.bi.eq_iff] at z
    have K(x:X):(if D.va x=D.vb y then alpha g cc x r else 0)=0:=by
      by_cases q:D.va x=D.vb y
      · simp[q,ua x (D.otherMonB hm q) r]
      · simp[q]
    simp_rw[K,Finset.sum_const_zero,zero_add] at z
    rw[Finset.sum_eq_single y] at z
    · simpa using z
    · intro j _ ne;simp[ne]
    · simp
  have A0(x:X)(r:Option C):alpha g cc x r=0:=by cases m:D.ma x;exact ua x m r;exact ma x m r
  have B0(y:Y)(r:Option C):beta g cc y r=0:=by cases m:D.mb y;exact ub y m r;exact mb y m r
  have G0(a:Option X→Option C)(b:Option Y→Option C):g.eval a b=delta g cc (a none) (b none):=by
    simpa[A0,B0] using G a b
  obtain ⟨a,b,h,e⟩:=diag_isolate D P.ep
  have alld(p q:Option C):delta g cc p q=C0:=by
    by_cases ep:p=q
    · subst q;exact d p
    · obtain ⟨π,pa,pb⟩:=two_perm (a none) (b none) p q e ep
      have z:=gc (π∘a) (π∘b) ((loss_embed π π.injective _ a b).trans h)
      rw[G0] at z
      simpa[Function.comp_apply,pa,pb] using z
  refine ⟨lam,C0,?_⟩
  intro a b
  have z:=(G0 a b).trans (alld _ _)
  change (subtractForm f lam (liftW D)).eval a b=C0 at z
  rw[subtract_eval] at z
  linarith
#print axioms lift_ordinary_normal
end
end InfiniteEquality

