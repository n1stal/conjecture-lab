module
public import PlatypusChannel
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
variable {I J R A B C D:Type}
variable [Fintype I][DecidableEq I][Fintype J][DecidableEq J]
variable [Fintype R][DecidableEq R][Fintype A][DecidableEq A]
variable [Fintype B][DecidableEq B][Fintype C][DecidableEq C][Fintype D][DecidableEq D]

def relabel(e:I≃J)(X:Op J):Op I:=X.submatrix e e
@[simp] theorem relabel_apply(e:I≃J)(X:Op J)(i j:I):relabel e X i j=X (e i) (e j):=rfl
@[simp] theorem relabel_add(e:I≃J)(X Y:Op J):relabel e (X+Y)=relabel e X+relabel e Y:=rfl
@[simp] theorem relabel_sub(e:I≃J)(X Y:Op J):relabel e (X-Y)=relabel e X-relabel e Y:=rfl
@[simp] theorem relabel_trace(e:I≃J)(X:Op J):(relabel e X).trace=X.trace:=by
  unfold Matrix.trace Matrix.diag
  exact Fintype.sum_equiv e (fun i=>X (e i) (e i)) (fun j=>X j j) (fun _=>rfl)
theorem relabel_psd(e:I≃J){X:Op J}(h:X.PosSemidef):(relabel e X).PosSemidef:=h.submatrix e

theorem relabel_budget(e:I≃J){X:Op J}{t:ℝ}(h:budget X t):budget (relabel e X) t:=by
  obtain ⟨P,Q,hP,hQ,rfl,hc⟩:=h
  exact ⟨relabel e P,relabel e Q,relabel_psd e hP,relabel_psd e hQ,rfl,by simpa[trR] using hc⟩

theorem amp_traceScale (L:QMap I J)(c:ℂ)(h:∀X:Op I,(L X).trace=c*X.trace)(X:Op (R×I)):
    (amp L X).trace=c*X.trace:=by
  simp only[Matrix.trace,Matrix.diag,Fintype.sum_prod_type,amp_apply]
  rw[Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  exact h (block X r r)

theorem amp_subMap (L M:QMap I J)(X:Op (R×I)):
    amp (L-M) X=amp L X-amp M X:=by ext ⟨r,a⟩ ⟨s,b⟩;rfl

theorem amp_transpose_budget{m:ℕ}(hm:0<m){X:Op (R×Label m)}{t:ℝ}(h:budget X t):
    budget (amp (transQ.comp (channel m)) X) (Cconst m*t):=by
  obtain ⟨P,Q,hP,hQ,rfl,hc⟩:=h
  rw[transpose_channel,amp_subMap,map_sub,map_sub]
  let ap:=amp (R:=R) (plusMap m)
  let am:=amp (R:=R) (minusMap m)
  have hp:∀Y:Op (R×Label m),Y.PosSemidef→(ap Y).PosSemidef:=fun _ h=>(plusMap_CP hm).amp_psd h
  have hn:∀Y:Op (R×Label m),Y.PosSemidef→(am Y).PosSemidef:=fun _ h=>(minusMap_CP hm).amp_psd h
  refine ⟨ap P+am Q,ap Q+am P,(hp P hP).add (hn Q hQ),(hp Q hQ).add (hn P hP),?_,?_⟩
  · change (ap P-ap Q)-(am P-am Q)=ap P+am Q-(ap Q+am P)
    abel
  · have hp':∀Y:Op (R×Label m),trR (ap Y)=(1+rconst m/2)*trR Y:=by
      intro Y
      unfold trR ap
      rw[amp_traceScale _ _ (plusMap_trace hm)]
      simp[Complex.mul_re]
    have hn':∀Y:Op (R×Label m),trR (am Y)=(rconst m/2)*trR Y:=by
      intro Y;unfold trR am;rw[amp_traceScale _ _ (minusMap_trace m)];simp[Complex.mul_re]
    rw[trR_add,trR_add,hp',hp',hn',hn']
    calc
      _=Cconst m*(trR P+trR Q):=by unfold Cconst;ring
      _≤_:=mul_le_mul_of_nonneg_left hc (Cconst_pos hm).le

def sendIn(m:ℕ):((R×B)×Label m)≃((R×Label m)×B) where
  toFun p:=((p.1.1,p.2),p.1.2)
  invFun p:=((p.1.1,p.2),p.1.2)
  left_inv:=by rintro ⟨⟨r,b⟩,i⟩;rfl
  right_inv:=by rintro ⟨⟨r,i⟩,b⟩;rfl

def sendOut(m:ℕ):(R×(Label m×B))≃((R×B)×Label m) where
  toFun p:=((p.1,p.2.2),p.2.1)
  invFun p:=(p.1.1,(p.2,p.1.2))
  left_inv:=by rintro ⟨r,i,b⟩;rfl
  right_inv:=by rintro ⟨⟨r,b⟩,i⟩;rfl

/-- Actual channel use on one previously-Alice factor, transferring its
output to Bob and retaining arbitrary old Alice/Bob reference registers. -/
def send(m:ℕ)(X:Op ((R×Label m)×B)):Op (R×(Label m×B)):=
  relabel (sendOut m) (amp (channel m) (relabel (sendIn m) X))

theorem send_density{m:ℕ}(hm:0<m){X:Op ((R×Label m)×B)}(h:density X):density (send m X):=by
  constructor
  · exact relabel_psd _ ((channel_CP m).amp_psd (relabel_psd _ h.1))
  · unfold send
    rw[relabel_trace,(channel_TP hm).amp,relabel_trace,h.2]

theorem pt_send_identity(m:ℕ)(X:Op ((R×Label m)×B)):
    pt (send m X)=relabel (sendOut m) (amp (transQ.comp (channel m)) (relabel (sendIn m) (pt X))) :=by
  ext ⟨r,i,b⟩ ⟨s,j,c⟩
  change channel m (block (relabel (sendIn m) X) (r,c) (s,b)) j i =
    channel m (block (relabel (sendIn m) (pt X)) (r,b) (s,c)) j i
  congr 2

theorem send_budget{m:ℕ}(hm:0<m){X:Op ((R×Label m)×B)}{t:ℝ}(h:budget (pt X) t):
    budget (pt (send m X)) (Cconst m*t):=by
  rw[pt_send_identity]
  exact relabel_budget _ (amp_transpose_budget hm (relabel_budget _ h))

theorem rewire_pt(e:A≃C)(f:B≃D)(X:Op (C×D)):
    pt (relabel (e.prodCongr f) X)=relabel (e.prodCongr f) (pt X):=by ext ⟨a,b⟩ ⟨c,d⟩;rfl

#print axioms send_density
#print axioms send_budget
#print axioms pt_send_identity
end
end PlatypusPPT
