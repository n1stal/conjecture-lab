module
public import GeneralSend
public import PlatypusTensor
public import PlatypusVectors
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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

variable {m N r:ℕ}{A B C D:Type}
variable [Fintype A][DecidableEq A][Fintype B][DecidableEq B]
variable [Fintype C][DecidableEq C][Fintype D][DecidableEq D]

abbrev Count (m N:ℕ):Type:=Fin m→Fin (N+1)
abbrev CT (m N:ℕ):Type:=Count m N×Count m N
abbrev Recorded (A B:Type) (m N:ℕ):Type:=WithCnt A B (Count m N)

def bump (i:Fin m):Count m N≃Count m N:=
  Equiv.piCongrRight (fun j=>if j=i then Equiv.addRight (1:Fin (N+1)) else Equiv.refl _)

@[simp] theorem bump_same (i:Fin m) (k:Count m N):bump i k i=k i+1:=by simp[bump]
@[simp] theorem bump_other (i j:Fin m) (k:Count m N) (h:j≠i):bump i k j=k j:=by simp[bump,h]

def shift (i:Label m):Count m N≃Count m N:=
  match i with
  | none => Equiv.refl _
  | some j => bump j

def total (k:Count m N):ℕ:=∑i:Fin m,(k i).val
def pairTotal (t:CT m N):ℕ:=total t.1+total t.2

def countWeight (g:Coeff m) (k:Count m N):ℝ:=∏i:Fin m,g i^(k i).val
def pairWeight (g f:Coeff m) (t:CT m N):ℝ:=countWeight g t.1*countWeight f t.2

theorem coord_le_total (k:Count m N) (i:Fin m):(k i).val≤total k:=by
  unfold total;exact Finset.single_le_sum (f:=fun j:Fin m=>(k j).val) (fun _ _=>Nat.zero_le _) (mem_univ i)

theorem bump_val (i:Fin m) (k:Count m N) (h:(k i).val<N):
    ((bump i k) i).val=(k i).val+1:=by
  rw[bump_same]
  have hN:1<N+1:=by omega
  have h1:(1:Fin (N+1)).val=1:=by rw[Fin.val_one',Nat.mod_eq_of_lt hN]
  rw[Fin.val_add_eq_of_add_lt (by rw[h1];omega),h1]

theorem total_bump (i:Fin m) (k:Count m N) (h:(k i).val<N):
    total (bump i k)=total k+1:=by
  unfold total
  rw[←Finset.sum_erase_add univ (fun j:Fin m=>((bump i k) j).val) (mem_univ i),
    ←Finset.sum_erase_add univ (fun j:Fin m=>(k j).val) (mem_univ i),bump_val i k h]
  have he:(∑j∈(univ.erase i),((bump i k) j).val)=(∑j∈(univ.erase i),(k j).val):=by
    apply sum_congr rfl;intro j hj;rw[bump_other _ _ _ (ne_of_mem_erase hj)]
  rw[he];omega

theorem weight_bump (g:Coeff m) (i:Fin m) (k:Count m N) (h:(k i).val<N):
    countWeight g (bump i k)=g i*countWeight g k:=by
  unfold countWeight
  rw[←Finset.prod_erase_mul univ (fun j:Fin m=>g j^((bump i k) j).val) (mem_univ i),
    ←Finset.prod_erase_mul univ (fun j:Fin m=>g j^(k j).val) (mem_univ i),bump_val i k h,pow_succ]
  have he:(∏j∈(univ.erase i),g j^((bump i k) j).val)=(∏j∈(univ.erase i),g j^(k j).val):=by
    apply prod_congr rfl;intro j hj;rw[bump_other _ _ _ (ne_of_mem_erase hj)]
  rw[he];ring

/-- The branch label determines which local counter is incremented. -/
inductive Side | alice | bob deriving DecidableEq
def bumpPair (s:Side) (i:Fin m):CT m N≃CT m N:=
  match s with
  | .alice => (bump i).prodCongr (Equiv.refl _)
  | .bob => (Equiv.refl _).prodCongr (bump i)
def branchMult (g f:Coeff m) (s:Side) (i:Fin m):ℝ:=match s with
  | .alice => g i
  | .bob => f i

theorem pair_bump_total (s:Side) (i:Fin m) (t:CT m N) (ht:pairTotal t=r) (hr:r<N):
    pairTotal (bumpPair s i t)=r+1:=by
  cases s
  · have h:(t.1 i).val<N:=by have hh:=coord_le_total t.1 i;unfold pairTotal at ht;omega
    change total (bump i t.1)+total t.2=_
    rw[total_bump _ _ h];unfold pairTotal at ht;omega
  · have h:(t.2 i).val<N:=by have hh:=coord_le_total t.2 i;unfold pairTotal at ht;omega
    change total t.1+total (bump i t.2)=_
    rw[total_bump _ _ h];unfold pairTotal at ht;omega

theorem pair_bump_weight (g f:Coeff m) (s:Side) (i:Fin m) (t:CT m N) (ht:pairTotal t=r) (hr:r<N):
    pairWeight g f (bumpPair s i t)=branchMult g f s i*pairWeight g f t:=by
  cases s
  · have h:(t.1 i).val<N:=by have hh:=coord_le_total t.1 i;unfold pairTotal at ht;omega
    change countWeight g (bump i t.1)*countWeight f t.2=g i*(countWeight g t.1*countWeight f t.2)
    rw[weight_bump _ _ _ h];ring
  · have h:(t.2 i).val<N:=by have hh:=coord_le_total t.2 i;unfold pairTotal at ht;omega
    change countWeight g t.1*countWeight f (bump i t.2)=f i*(countWeight g t.1*countWeight f t.2)
    rw[weight_bump _ _ _ h];ring

def prev (s:Side) (i:Fin m) (t:CT m N):CT m N:=(bumpPair s i).symm t
theorem prev_total (s:Side) (i:Fin m) (t:CT m N) (ht:pairTotal (prev s i t)=r) (hr:r<N):
    pairTotal t=r+1:=by
  have h:=pair_bump_total s i (prev s i t) ht hr
  simpa[prev] using h
theorem prev_weight (g f:Coeff m) (s:Side) (i:Fin m) (t:CT m N) (ht:pairTotal (prev s i t)=r) (hr:r<N):
    pairWeight g f t=branchMult g f s i*pairWeight g f (prev s i t):=by
  have h:=pair_bump_weight g f s i (prev s i t) ht hr
  simpa[prev] using h

def supported (r:ℕ) (X:Op (Recorded A B m N)):Prop:=
  ∀s t:CT m N,(pairTotal s≠r ∨ pairTotal t≠r)→cntBlock X s t=0

def scaleCnt (g f:Coeff m) (X:Op (Recorded A B m N)):Op (Recorded A B m N):=
  fun p q=>(pairWeight g f (p.1.2,p.2.2):ℂ)*(pairWeight g f (q.1.2,q.2.2):ℂ)*X p q

theorem cntBlock_scale (g f:Coeff m) (X:Op (Recorded A B m N)) (s t:CT m N):
    cntBlock (scaleCnt g f X) s t=((pairWeight g f s*pairWeight g f t:ℝ):ℂ) • cntBlock X s t:=by
  ext p q
  change (pairWeight g f s:ℂ)*(pairWeight g f t:ℂ)*cntBlock X s t p q=
    ((pairWeight g f s*pairWeight g f t:ℝ):ℂ)*cntBlock X s t p q
  rw[Complex.ofReal_mul]

theorem getCnt_scale (g f:Coeff m) (X:Op (Recorded A B m N)) (s:CT m N):
    getCnt (scaleCnt g f X) s=((pairWeight g f s*pairWeight g f s:ℝ):ℂ) • getCnt X s:=
  cntBlock_scale _ _ _ _ _

theorem cntAmp_supported (L:QMap (A×B) (C×D)){X:Op (Recorded A B m N)}
    (h:supported r X):supported r (cntAmp L X):=by
  intro s t ht
  ext p q
  rw[cntAmp_entry,h s t ht,map_zero]

theorem cntAmp_scale (g f:Coeff m) (L:QMap (A×B) (C×D)) (X:Op (Recorded A B m N)):
    cntAmp L (scaleCnt g f X)=scaleCnt g f (cntAmp L X):=by
  ext ⟨⟨a,k⟩,b,l⟩ ⟨⟨c,k'⟩,d,l'⟩
  change cntBlock (cntAmp L (scaleCnt g f X)) (k,l) (k',l') (a,b) (c,d)=
    cntBlock (scaleCnt g f (cntAmp L X)) (k,l) (k',l') (a,b) (c,d)
  simp only[cntAmp_entry,cntBlock_scale,map_smul,Matrix.smul_apply]

def zeroCount:Count m N:=fun _=>0
def initCnt (X:Op (A×B)):Op (Recorded A B m N):=
  btensor X (ketProj (evec ((zeroCount:Count m N),(zeroCount:Count m N))))

theorem zeroCount_total:total (zeroCount:Count m N)=0:=by simp[total,zeroCount]
theorem zeroCount_weight (g:Coeff m):countWeight g (zeroCount:Count m N)=1:=by simp[countWeight,zeroCount]
theorem initCnt_density{X:Op (A×B)}(hX:density X):density (initCnt (m:=m) (N:=N) X):=by
  unfold initCnt;apply density_btensor hX
  refine ⟨ketProj_psd _,?_⟩
  rw[proj_outer,trace_outer,inner_evec];simp
theorem initCnt_pt{X:Op (A×B)}(hX:(pt X).PosSemidef):(pt (initCnt (m:=m) (N:=N) X)).PosSemidef:=by
  unfold initCnt
  rw[btensor_pt]
  have h:pt (ketProj (evec ((zeroCount:Count m N),(zeroCount:Count m N))))=
    ketProj (evec ((zeroCount:Count m N),(zeroCount:Count m N))):=by
    rw[proj_outer,outer_evec,pt_matrixUnit]
  rw[h];exact btensor_psd hX (ketProj_psd _)

theorem cntBlock_init (X:Op (A×B)) (s t:CT m N):
    cntBlock (initCnt X) s t=(if s=(zeroCount,zeroCount) ∧ t=(zeroCount,zeroCount) then X else 0):=by
  ext p q
  simp only[cntBlock,initCnt,btensor_apply,proj_outer,outer_evec,matrixUnit_apply]
  by_cases hs:s=(zeroCount,zeroCount)<;> by_cases ht:t=(zeroCount,zeroCount)<;> simp[hs,ht]

theorem initCnt_supported (X:Op (A×B)):supported 0 (initCnt (m:=m) (N:=N) X):=by
  intro s t ht
  rw[cntBlock_init]
  by_cases h:s=(zeroCount,zeroCount) ∧ t=(zeroCount,zeroCount)
  · rcases h with ⟨rfl,rfl⟩
    simp[pairTotal,zeroCount_total] at ht
  · simp[h]

theorem sumCnt_init (X:Op (A×B)):sumCnt (initCnt (m:=m) (N:=N) X)=X:=by
  unfold sumCnt
  simp only[cntBlock_init]
  simp[ite_and,Finset.sum_ite_eq']

theorem initCnt_scale (g f:Coeff m) (X:Op (A×B)):
    scaleCnt g f (initCnt (m:=m) (N:=N) X)=initCnt X:=by
  ext ⟨⟨a,k⟩,b,l⟩ ⟨⟨c,k'⟩,d,l'⟩
  change cntBlock (scaleCnt g f (initCnt X)) (k,l) (k',l') (a,b) (c,d)=
    cntBlock (initCnt X) (k,l) (k',l') (a,b) (c,d)
  rw[cntBlock_scale,cntBlock_init]
  by_cases h:((k,l):CT m N)=(zeroCount,zeroCount) ∧ ((k',l'):CT m N)=(zeroCount,zeroCount)
  · have hw1:pairWeight g f ((k,l):CT m N)=1:=by rw[h.1];simp[pairWeight,zeroCount_weight]
    have hw2:pairWeight g f ((k',l'):CT m N)=1:=by rw[h.2];simp[pairWeight,zeroCount_weight]
    rw[ite_eq_left h,hw1,hw2,one_mul,Complex.ofReal_one,one_smul]
  · rw[ite_eq_right h,smul_zero]

def liftRewire (e:C≃A) (f:D≃B) (X:Op (Recorded A B m N)):Op (Recorded C D m N):=
  relabel ((e.prodCongr (Equiv.refl _)).prodCongr (f.prodCongr (Equiv.refl _))) X

theorem cntBlock_rewire (e:C≃A) (f:D≃B) (X:Op (Recorded A B m N)) (s t:CT m N):
    cntBlock (liftRewire e f X) s t=relabel (e.prodCongr f) (cntBlock X s t):=rfl
theorem sumCnt_rewire (e:C≃A) (f:D≃B) (X:Op (Recorded A B m N)):
    sumCnt (liftRewire e f X)=relabel (e.prodCongr f) (sumCnt X):=by
  ext p q;simp[sumCnt,Matrix.sum_apply,cntBlock_rewire]
theorem rewire_supported (e:C≃A) (f:D≃B){X:Op (Recorded A B m N)}(h:supported r X):
    supported r (liftRewire e f X):=by
  intro s t ht;rw[cntBlock_rewire,h s t ht];rfl
theorem rewire_scale (g h:Coeff m) (e:C≃A) (f:D≃B) (X:Op (Recorded A B m N)):
    liftRewire e f (scaleCnt g h X)=scaleCnt g h (liftRewire e f X):=rfl

#print axioms pair_bump_total
#print axioms pair_bump_weight
#print axioms sumCnt_init
#print axioms initCnt_supported
end
end General
end PlatypusPPT
