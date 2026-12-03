module
public import PlatypusDistill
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
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

/-- Each wire may be an arbitrary finite-dimensional physical Hilbert space.
    Indices are honest orthonormal basis labels, not a spectral abstraction. -/
structure Wire where
  T : Type
  ft : Fintype T
  de : DecidableEq T

attribute [instance] Wire.ft Wire.de

abbrev Wire.mkType(T:Type)[Fintype T][DecidableEq T]:Wire:=⟨T,inferInstance,inferInstance⟩
abbrev Wire.prod(A B:Wire):Wire:=Wire.mkType (A.T×B.T)
abbrev oneWire:Wire:=Wire.mkType PUnit
abbrev labWire(m:ℕ):Wire:=Wire.mkType (Label m)
abbrev finWire(K:ℕ):Wire:=Wire.mkType (Fin K)
abbrev powWire(L:Wire)(r:ℕ):Wire:=Wire.mkType (Reg L.T r)

theorem powWire_zero(L:Wire):powWire L 0=oneWire:=rfl
theorem powWire_succ(L:Wire)(r:ℕ):powWire L (r+1)=Wire.prod L (powWire L r):=rfl

/-- The adaptive finite-use protocol model. The initial state is any PPT
state on arbitrary finite local spaces. Interleaving free operations are
arbitrary completely PPT-preserving CPTP maps. A send step transmits one
Alice subsystem through the physical channel (120) and transfers its output
to Bob. Rewiring is local basis relabeling; juxtaposition allows independent
parallel protocols. -/
inductive Reach(m:ℕ) : (A B:Wire)→ℕ→Op (A.T×B.T)→Prop
  | init {A B:Wire}{X:Op (A.T×B.T)} (hd:density X)(hp:(pt X).PosSemidef) :
      Reach m A B 0 X
  | step {A B C D:Wire}{r:ℕ}{X:Op (A.T×B.T)}(L:QMap (A.T×B.T) (C.T×D.T))
      (hp:PPTMap L)(h:Reach m A B r X):
      Reach m C D r (L X)
  | transmit {A B:Wire}{r:ℕ}{X:Op ((Wire.prod A (labWire m)).T×B.T)}
      (h:Reach m (Wire.prod A (labWire m)) B r X):
      Reach m A (Wire.prod (labWire m) B) (r+1) (send m X)
  | rewire {A B C D:Wire}{r:ℕ}{X:Op (A.T×B.T)} (e:C.T≃A.T)(f:D.T≃B.T)
      (h:Reach m A B r X):Reach m C D r (relabel (e.prodCongr f) X)
  | parallel {A B C D:Wire}{r s:ℕ}{X:Op (A.T×B.T)}{Y:Op (C.T×D.T)}
      (h:Reach m A B r X)(g:Reach m C D s Y):
      Reach m (Wire.prod A C) (Wire.prod B D) (r+s) (btensor X Y)

theorem Reach.density{m:ℕ}(hm:0<m){A B:Wire}{r:ℕ}{X:Op (A.T×B.T)}
    (h:Reach m A B r X):density X:=by
  induction h with
  | init hd hp=>exact hd
  | step L hL h ih=>exact hL.density ih
  | transmit h ih=>exact send_density hm ih
  | rewire e f h ih=>exact ⟨relabel_psd _ ih.1,by rw[relabel_trace,ih.2]⟩
  | parallel h g ih jh=>exact density_btensor ih jh

theorem Reach.budget{m:ℕ}(hm:0<m){A B:Wire}{r:ℕ}{X:Op (A.T×B.T)}
    (h:Reach m A B r X):budget (pt X) (Cconst m^r):=by
  induction h with
  | init hd hp =>
    apply psd_budget hp
    simp[trR,hd.2]
  | step L hL h ih=>exact hL.budget ih
  | transmit h ih=>rw[pow_succ'];exact send_budget hm ih
  | rewire e f h ih=>rw[rewire_pt];exact relabel_budget _ ih
  | parallel h g ih jh=>rw[btensor_pt,pow_add];exact budget_btensor ih jh

def dropUnit (I:Type):I×PUnit≃I where
  toFun p:=p.1
  invFun i:=(i,PUnit.unit)
  left_inv:=by rintro ⟨i,u⟩;cases u;rfl
  right_inv:=by intro i;rfl

theorem pt_trivial {I:Type}[Fintype I][DecidableEq I](X:Op (I×PUnit)):pt X=X:=by
  ext ⟨a,b⟩ ⟨c,d⟩;cases b;cases d;rfl

def localBalanced(m:ℕ):Op ((Label m×Label m)×PUnit):=
  relabel (dropUnit (Bip m)) (ketProj (balanced m))

theorem localBalanced_reachable{m:ℕ}(hm:0<m):
    Reach m (Wire.prod (labWire m) (labWire m)) oneWire 0 (localBalanced m):=by
  have hd:density (localBalanced m):=⟨relabel_psd _ (balanced_density hm).1,by unfold localBalanced;rw[relabel_trace,(balanced_density hm).2]⟩
  apply Reach.init hd
  rw[pt_trivial];exact hd.1

theorem send_localBalanced{m:ℕ}(hm:0<m):
    relabel ((Equiv.refl (Label m)).prodCongr (dropUnit (Label m)).symm) (send m (localBalanced m))=omegaState m:=by
  rw[←actual_omega_output hm]
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl

theorem omega_reachable{m:ℕ}(hm:0<m):Reach m (labWire m) (labWire m) 1 (omegaState m):=by
  have h:=Reach.transmit (localBalanced_reachable hm)
  have g:=@Reach.rewire m (labWire m) (Wire.prod (labWire m) oneWire) (labWire m) (labWire m)
    1 _ (Equiv.refl _) (dropUnit _).symm h
  rwa[send_localBalanced hm] at g

theorem omega_powers_reachable{m:ℕ}(hm:0<m)(r:ℕ):
    Reach m (powWire (labWire m) r) (powWire (labWire m) r) r (powBip (omegaState m) r):=by
  induction r with
  | zero =>
    change Reach m oneWire oneWire 0 (1:Op (PUnit×PUnit))
    apply Reach.init
    · exact ⟨Matrix.PosSemidef.one,by simp⟩
    · rw[pt_one];exact Matrix.PosSemidef.one
  | succ r ih =>
    change Reach m (Wire.prod (labWire m) (powWire (labWire m) r))
      (Wire.prod (labWire m) (powWire (labWire m) r)) (r+1) (btensor (omegaState m) (powBip (omegaState m) r))
    have h:=Reach.parallel (omega_reachable hm) ih
    simpa only[Nat.add_comm 1 r] using h

def eraseOne{A B:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]:
    QMap (A×B) (Target 1):=measurePrepare 1 (phi 1)

theorem phi_one:phi 1=(1:Op (Target 1)):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  have h1:a=b:=Subsingleton.elim _ _
  have h2:c=d:=Subsingleton.elim _ _
  have h3:a=c:=Subsingleton.elim _ _
  have h4:b=d:=Subsingleton.elim _ _
  simp[phi,eqKet,h1,h2,h3,h4,Matrix.one_apply]

theorem eraseOne_PT {A B:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]:
    PPTMap (eraseOne (A:=A) (B:=B)):=by
  change PPTMap (measurePrepare (1:Op (A×B)) (phi 1))
  refine ⟨measurePrepare_CP Matrix.PosSemidef.one (phi_psd 1),?_,?_⟩
  · intro X
    change ((1*X).trace • phi 1).trace=X.trace
    simp[(phi_density (K:=1) (by decide)).2]
  · have e:ptConj (measurePrepare (1:Op (A×B)) (phi 1))=measurePrepare (1:Op (A×B)) (phi 1):=by
      apply LinearMap.ext
      intro X
      change pt (((1*pt X).trace) • phi 1)=((1*X).trace • phi 1)
      rw[phi_one,pt_smul,pt_one,Matrix.one_mul,trace_pt,Matrix.one_mul]
    rw[e]
    exact measurePrepare_CP Matrix.PosSemidef.one (phi_psd 1)

theorem eraseOne_fidelity{A B:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]
    {X:Op (A×B)}(h:density X):pairing (phi 1) (eraseOne X)=1:=by
  unfold eraseOne pairing
  change (phi 1*((1*X).trace • phi 1)).trace.re=1
  simp[phi_one,h.2]

theorem fidelityOpt_one{m r:ℕ}(hm:0<m):fidelityOpt m r 1=1:=by
  unfold fidelityOpt
  rw[min_eq_left]
  have h:1≤Cconst m:=by unfold Cconst;linarith[rconst_pos hm]
  simpa using one_le_pow₀ h (n:=r)

/-- Exact finite-use optimum for the literal symmetric generalized platypus
channel with arbitrary completely PPT-preserving assistance. Both the upper
bound over all adaptive protocols and a physical achieving protocol are in
the same model, with all ambient dimensions arbitrary. -/
theorem platypus_exact_PPT_fidelity{m r K:ℕ}(hm:0<m)(hK:0<K):
    (∀X:Op (Target K),Reach m (finWire K) (finWire K) r X→pairing (phi K) X≤fidelityOpt m r K) ∧
    ∃X:Op (Target K),Reach m (finWire K) (finWire K) r X ∧ pairing (phi K) X=fidelityOpt m r K:=by
  constructor
  · intro X h
    exact upper_fidelity hm hK (h.density hm) (h.budget hm)
  · have h:=omega_powers_reachable hm r
    by_cases hk:K=1
    · subst K
      let L:QMap (Reg (Label m) r×Reg (Label m) r) (Target 1):=eraseOne
      refine ⟨L (powBip (omegaState m) r),?_,?_⟩
      · exact @Reach.step m (powWire (labWire m) r) (powWire (labWire m) r) (finWire 1) (finWire 1) r _ L eraseOne_PT h
      · rw[fidelityOpt_one hm]
        exact eraseOne_fidelity (powBip_density (omega_density hm) r)
    · have hgt:1<K:=by omega
      let Q:=multiTest m r K
      let L:=distill K Q
      refine ⟨L (powBip (omegaState m) r),?_,?_⟩
      · exact @Reach.step m (powWire (labWire m) r) (powWire (labWire m) r) (finWire K) (finWire K) r _ L (distill_PPT hgt (multiTest_effect hm) (multiTest_bound hm hK)) h
      · exact (distill_fidelity hgt Q _).trans (multiTest_pair hm)

#print axioms Reach.density
#print axioms Reach.budget
#print axioms omega_powers_reachable
#print axioms platypus_exact_PPT_fidelity
end
end PlatypusPPT
