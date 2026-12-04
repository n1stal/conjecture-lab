module
public import NegativeLift

/-! Exact Walsh and autocorrelation identities of the binary-coordinate lift. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

lemma char_cons {n}(b c:Bit)(h x:H n):
    char (Fin.cons b h) (Fin.cons c x)=bitChar (b*c)*char h x:=by
  unfold char dot
  rw[Fin.sum_univ_succ]
  simp only[Fin.cons_zero,Fin.cons_succ,bitChar_add]
lemma cons_add {n}(b c:Bit)(x y:H n):
    (Fin.cons b x:H (n+1))+Fin.cons c y=Fin.cons (b+c) (fun i:Fin n=>x i+y i):=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp[Pi.add_apply]
lemma sum_bitsCons {n}{R:Type*}[AddCommMonoid R](F:H (n+1)→R):
    (∑h:H (n+1),F h)=∑b:Bit,∑h:H n,F (Fin.cons b h):=by
  classical
  rw[←Equiv.sum_comp (bitsConsEquiv n),Fintype.sum_prod_type]
  rfl
lemma sum_bit_two {R:Type*}[AddCommMonoid R](F:Bit→R):(∑b:Bit,F b)=F 0+F 1:=by
  rw[bit_univ,Finset.sum_insert (by decide:(0:Bit)∉({1}:Finset Bit)),Finset.sum_singleton]

lemma walsh_lift {n}(u v:H n→ℝ)(b:Bit)(h:H n):
    vectorWalsh (liftWith u v) (Fin.cons b h)=
      if b=0 then 2*vectorWalsh u h else 2*vectorWalsh v h:=by
  classical
  unfold vectorWalsh
  rw[sum_bitsCons,sum_bit_two]
  simp_rw[liftWith_cons,char_cons]
  rw[←Finset.sum_add_distrib]
  rcases bit_cases b with rfl|rfl
  · rw[ite_eq_left rfl,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp;ring
  · rw[ite_eq_right (by decide:(1:Bit)≠0),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp;ring
lemma lift_sum {n}(u v:H n→ℝ):
    (∑x:H (n+1),liftWith u v x)=2*∑x:H n,u x:=by
  rw[sum_bitsCons,sum_bit_two,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp[liftWith_cons];ring

lemma lift_autocorr {n}(u v:H n→ℝ)(b:Bit)(a:H n):
    autoCorr (liftWith u v) (Fin.cons b a)=2*(autoCorr u a+bitChar b*autoCorr v a):=by
  classical
  unfold autoCorr
  rw[sum_bitsCons,sum_bit_two,←Finset.sum_add_distrib]
  simp_rw[cons_add,liftWith_cons,bitChar_add]
  rw[Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only[show (fun i:Fin n=>x i+a i)=x+a by rfl]
  simp;ring

/-- Character orthogonality in the x-coordinate rather than the label. -/
lemma char_symm {n}(a b:H n):char a b=char b a:=by
  unfold char dot
  congr 1
  apply Finset.sum_congr rfl;intro i _;ring
lemma char_sum_left {n}(h:H n):
    (∑x:H n,char h x)=if h=0 then (Fintype.card (H n):ℝ) else 0:=by
  simp_rw[char_symm h]
  exact char_orthog h
lemma vectorWalsh_shift {n}(g:H n→ℝ)(a h:H n):
    (∑x:H n,g (x+a)*char h x)=char h a*vectorWalsh g h:=by
  unfold vectorWalsh
  rw[←Equiv.sum_comp (Equiv.addRight a) (fun x=>g (x+a)*char h x)]
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change g ((x+a)+a)*char h (x+a)=_
  rw[h_add_flip,char_add_right]
  ring

def lead {n}(g:H n→ℝ)(a h:H n):ℝ:=(1+char h a)*vectorWalsh g h

/-- The exact polynomial in the perturbation parameter, including the
fully nonzero DC contribution. -/
lemma walsh_perturbed {n}(g:H n→ℝ)(t:ℝ)(a h:H n):
    walshAF (perturbed g t) a h=
      (if h=0 then (Fintype.card (H n):ℝ) else 0)+t*lead g a h+t^2*walshAF g a h:=by
  classical
  have he:(∑x:H n,(1+t*g x)*(1+t*g (x+a))*char h x)=
      (∑x:H n,char h x)+t*(∑x:H n,g x*char h x)+
        t*(∑x:H n,g (x+a)*char h x)+t^2*∑x:H n,g x*g (x+a)*char h x:=by
    simp_rw[Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _;ring
  change (∑x:H n,(1+t*g x)*(1+t*g (x+a))*char h x)=_
  rw[he,char_sum_left,vectorWalsh_shift,lead,vectorWalsh,walshAF]
  ring
lemma walsh_dc {n}(g:H n→ℝ)(t:ℝ)(a:H n):
    walshAF (perturbed g t) a 0=(Fintype.card (H n):ℝ)+2*t*(∑x:H n,g x)+t^2*autoCorr g a:=by
  rw[walsh_perturbed,ite_eq_left rfl]
  simp[lead,vectorWalsh,walshAF,autoCorr]
  ring

/-- Exact equality of the entire zero-character multisets (tested by an
arbitrary scalar function), whenever the autocorrelations only flip sign. -/
theorem dc_test_eq {n}(u v vp:H n→ℝ)(hv:∀a,autoCorr vp a=autoCorr v a∨autoCorr vp a=-autoCorr v a)
    (t:ℝ)(F:ℝ→ℝ):
    (∑a:H (n+1),F (walshAF (perturbed (liftWith u v) t) a 0))=
      ∑a:H (n+1),F (walshAF (perturbed (liftWith u vp) t) a 0):=by
  classical
  simp_rw[sum_bitsCons]
  rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  conv_rhs => rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw[sum_bit_two,walsh_dc,lift_sum,lift_autocorr]
  rcases hv a with he|he
  · rw[he]
  · rw[he]
    simp only[bitChar_zero,bitChar_one,one_mul,neg_one_mul,neg_neg]
    ac_rfl

/-- Averaging the leading term over all shifts uses exactly half of the
nontrivial character's positive signs. -/
lemma lead_shift_test {n}(g:H n→ℝ)(h:H n)(hh:h≠0)(F:ℝ→ℝ):
    (∑a:H n,F (lead g a h))=(Fintype.card (H n):ℝ)/2*(F (2*vectorWalsh g h)+F 0):=by
  classical
  let V:=vectorWalsh g h
  have he (a:H n):F (lead g a h)=
      (F (2*V)+F 0)/2+char h a*((F (2*V)-F 0)/2):=by
    unfold lead
    change F ((1+char h a)*V)=_
    rcases bit_cases (dot h a) with h0|h1
    · have hc:char h a=1:=by simp[char,h0]
      rw[hc];norm_num;ring
    · have hc:char h a=-1:=by simp[char,h1]
      rw[hc];norm_num;ring
  simp_rw[he,Finset.sum_add_distrib,←Finset.sum_mul,char_sum_left,ite_eq_right hh,zero_mul,add_zero]
  simp[Finset.sum_const,nsmul_eq_mul]
  ring

/-- Exact difference of all non-DC leading terms, for any continuous test
function (continuity is only needed later for the limit). -/
theorem lead_lift_difference {n}(u v vp:H n→ℝ)(F:ℝ→ℝ):
    (∑h:H (n+1),if h=0 then 0 else ∑a:H (n+1),F (lead (liftWith u v) a h))-
    (∑h:H (n+1),if h=0 then 0 else ∑a:H (n+1),F (lead (liftWith u vp) a h))=
    (Fintype.card (H (n+1)):ℝ)/2 *
      ((∑h:H n,F (4*vectorWalsh v h))-(∑h:H n,F (4*vectorWalsh vp h))):=by
  classical
  rw[←Finset.sum_sub_distrib,sum_bitsCons,sum_bit_two]
  have hzero (h:H n):
      (if (Fin.cons (0:Bit) h:H (n+1))=0 then 0 else ∑a:H (n+1),F (lead (liftWith u v) a (Fin.cons (0:Bit) h)))-
      (if (Fin.cons (0:Bit) h:H (n+1))=0 then 0 else ∑a:H (n+1),F (lead (liftWith u vp) a (Fin.cons (0:Bit) h)))=0:=by
    by_cases hh:(Fin.cons (0:Bit) h:H (n+1))=0
    · simp[hh]
    · rw[ite_eq_right hh,ite_eq_right hh]
      rw[lead_shift_test _ _ hh,lead_shift_test _ _ hh,walsh_lift,walsh_lift]
      simp
  simp_rw[hzero,Finset.sum_const_zero,zero_add]
  have hne (h:H n):(Fin.cons (1:Bit) h:H (n+1))≠0:=by
    intro he
    have h' : (Fin.cons (1:Bit) h:H (n+1)) 0 = (0:H (n+1)) 0 := congrFun he 0
    simp at h'
  simp_rw[ite_eq_right (hne _),lead_shift_test _ _ (hne _),walsh_lift]
  simp only[show ¬((1:Bit)=0) by decide,ite_false]
  rw[←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have he (ξ:ℝ):2*(2*ξ)=4*ξ:=by ring
  rw[he,he]
  ring

#print axioms walsh_lift
#print axioms lift_autocorr
#print axioms walsh_perturbed
#print axioms dc_test_eq
#print axioms lead_lift_difference
end E27
end
