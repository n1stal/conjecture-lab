module
public import RecordSend
public import PlatypusProtocol
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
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

/-- Explicit finite adaptive protocol data. The arbitrary free maps and
local wire shapes are fixed, but a channel may be substituted at every
actual transmission. This permits the coherent comparison of all tilts
without assuming measurement of intermediate channel histories. -/
inductive Protocol (m:ℕ) : (A B:Wire)→ℕ→Type 1
  | init {A B:Wire}(X:Op (A.T×B.T)) (hd:density X) (hp:(pt X).PosSemidef):Protocol m A B 0
  | step {A B C D:Wire}{r:ℕ}(p:Protocol m A B r) (L:QMap (A.T×B.T) (C.T×D.T)) (hp:PPTMap L):Protocol m C D r
  | send {A B:Wire}{r:ℕ}(p:Protocol m (Wire.prod A (labWire m)) B r):
      Protocol m A (Wire.prod (labWire m) B) (r+1)
  | rewire {A B C D:Wire}{r:ℕ}(p:Protocol m A B r) (e:C.T≃A.T) (f:D.T≃B.T):Protocol m C D r

variable {m N r:ℕ}{A B:Wire}

def run (L:QMap (Label m) (Label m)){A B:Wire}{r:ℕ}(p:Protocol m A B r):Op (A.T×B.T):=
  match p with
  | .init X _ _ => X
  | .step p L' _ => L' (run L p)
  | .send p => gSend L (run L p)
  | .rewire p e f => relabel (e.prodCongr f) (run L p)

def recordRun (N:ℕ) (L:QMap (Label m) (Label m)){A B:Wire}{r:ℕ}(p:Protocol m A B r):
    Op (Recorded A.T B.T m N):=
  match p with
  | .init X _ _ => initCnt X
  | .step p L' _ => cntAmp L' (recordRun N L p)
  | .send p => recordSend L (recordRun N L p)
  | .rewire p e f => liftRewire e f (recordRun N L p)

theorem run_density{L:QMap (Label m) (Label m)}(hL:CP L) (ht:TP L) (p:Protocol m A B r):
    density (run L p):=by
  induction p with
  | init X hd hp=>exact hd
  | step p L' hp ih=>exact hp.density ih
  | send p ih=>exact gSend_density hL ht ih
  | rewire p e f ih=>
    change density (relabel (e.prodCongr f) (run L p))
    exact ⟨relabel_psd _ ih.1,by rw[relabel_trace,ih.2]⟩

theorem recordRun_density (N:ℕ){L:QMap (Label m) (Label m)}(hL:CP L) (ht:TP L) (p:Protocol m A B r):
    density (recordRun N L p):=by
  induction p with
  | init X hd hp=>exact initCnt_density hd
  | step p L' hp ih=>exact cntAmp_density hp.1 hp.2.1 ih
  | send p ih=>exact recordSend_density hL ht ih
  | rewire p e f ih=>exact ⟨relabel_psd _ ih.1,by unfold recordRun liftRewire;rw[relabel_trace,ih.2]⟩

theorem recordRun_budget (N:ℕ) (a b:Coeff m) (cert:SplitCert a b) (p:Protocol m A B r):
    budget (pt (recordRun N (wc a b) p)) 1:=by
  induction p with
  | init X hd hp =>
    apply psd_budget (initCnt_pt hp)
    have h:=initCnt_density (m:=m) (N:=N) hd
    simp[trR,h.2]
  | step p L hL ih=>exact cntAmp_budget hL ih
  | send p ih=>exact recordSend_budget a b cert ih
  | rewire p e f ih=>
    change budget (pt (liftRewire e f (recordRun N (wc a b) p))) 1
    unfold liftRewire
    rw[rewire_pt]
    exact relabel_budget _ ih

theorem recordRun_sum (N:ℕ) (L:QMap (Label m) (Label m)) (p:Protocol m A B r):
    sumCnt (recordRun N L p)=run L p:=by
  induction p with
  | init X hd hp=>exact sumCnt_init X
  | step p L' hL ih=>change sumCnt (cntAmp L' (recordRun N L p))=L' (run L p);rw[sumCnt_cntAmp,ih]
  | send p ih=>change sumCnt (recordSend L (recordRun N L p))=gSend L (run L p);rw[sumCnt_recordSend,ih]
  | rewire p e f ih=>change sumCnt (liftRewire e f (recordRun N L p))=relabel (e.prodCongr f) (run L p);rw[sumCnt_rewire,ih]

theorem recordRun_supported (a b:Coeff m) (p:Protocol m A B r) (hr:r≤N):
    supported r (recordRun N (wc a b) p):=by
  induction p with
  | init X hd hp=>exact initCnt_supported X
  | step p L hL ih=>exact cntAmp_supported L (ih hr)
  | send p ih=>exact recordSend_supported a b (ih (by omega)) (by omega)
  | rewire p e f ih=>exact rewire_supported e f (ih hr)

/-- Exact simultaneous scaling with arbitrary per-label output and input
amplitude filters. All interleavings are the same physical maps. -/
theorem recordRun_scale (a b g f:Coeff m) (p:Protocol m A B r) (hr:r≤N):
    recordRun N (wc (fun i=>a i*f i) (fun i=>b i*g i)) p=
      scaleCnt g f (recordRun N (wc a b) p):=by
  induction p with
  | init X hd hp=>exact (initCnt_scale g f X).symm
  | step p L hL ih=>
    change cntAmp L (recordRun N (wc (fun i=>a i*f i) (fun i=>b i*g i)) p)=
      scaleCnt g f (cntAmp L (recordRun N (wc a b) p))
    rw[ih hr,cntAmp_scale]
  | send p ih=>
    change recordSend (wc (fun i=>a i*f i) (fun i=>b i*g i))
      (recordRun N (wc (fun i=>a i*f i) (fun i=>b i*g i)) p)=
      scaleCnt g f (recordSend (wc a b) (recordRun N (wc a b) p))
    rw[ih (by omega)]
    exact recordSend_scale a b g f (recordRun_supported a b p (by omega)) (by omega)
  | rewire p e f' ih=>
    change liftRewire e f' (recordRun N (wc (fun i=>a i*f i) (fun i=>b i*g i)) p)=
      scaleCnt g f (liftRewire e f' (recordRun N (wc a b) p))
    rw[ih hr,rewire_scale]

def conditional (N:ℕ) (q:Coeff m) (p:Protocol m A B r) (t:CT m N):Op (A.T×B.T):=
  getCnt (recordRun N (actual q) p) t

def mass (N:ℕ) (q:Coeff m) (p:Protocol m A B r) (t:CT m N):ℝ:=trR (conditional N q p t)

theorem conditional_psd{q:Coeff m}(hq:probability q) (p:Protocol m A B r) (t:CT m N):
    (conditional N q p t).PosSemidef:=getCnt_psd (recordRun_density N (actual_CP q) (actual_TP hq) p).1 t

theorem mass_nonneg{q:Coeff m}(hq:probability q) (p:Protocol m A B r) (t:CT m N):
    0≤mass N q p t:=psd_traceReal (conditional_psd hq p t)
theorem mass_sum{q:Coeff m}(hq:probability q) (p:Protocol m A B r):
    ∑t:CT m N,mass N q p t=1:=by
  unfold mass conditional
  rw[trace_getCntReal_sum]
  exact trR_density (recordRun_density N (actual_CP q) (actual_TP hq) p)

theorem conditional_zero{q:Coeff m}(p:Protocol m A B r) (hr:r≤N) (t:CT m N) (ht:pairTotal t≠r):
    conditional N q p t=0:=by
  unfold conditional actual getCnt
  exact recordRun_supported (flagAmplitude q) (labelAmplitude m) p hr t t (Or.inl ht)

theorem pairing_sum_right' {I:Type}[Fintype I][DecidableEq I]{S:Type}[Fintype S]
    (X:Op I) (Y:S→Op I):pairing X (∑s:S,Y s)=∑s:S,pairing X (Y s):=by
  unfold pairing;rw[Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

theorem postselect_overlap_bound{q:Coeff m}(hq:probability q) (K:ℕ) (p:Protocol m (finWire K) (finWire K) r):
    pairing (phi K) (run (actual q) p)≤
      (Fintype.card (CT m N):ℝ)*∑t:CT m N,pairing (phi K) (conditional N q p t):=by
  have hs:=sumCnt_pinching (recordRun_density N (actual_CP q) (actual_TP hq) p).1
  have h:=psd_pairing (phi_psd K) hs
  rw[pairing_sub_right,recordRun_sum] at h
  rw[←Complex.ofReal_natCast,pairing_smul_right,pairing_sum_right'] at h
  unfold conditional
  linarith

#print axioms run_density
#print axioms recordRun_sum
#print axioms recordRun_scale
#print axioms recordRun_budget
#print axioms postselect_overlap_bound
end
end General
end PlatypusPPT
