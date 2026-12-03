module
public import CountSpace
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
variable {m N r:ℕ}{A B:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]

/-- These are genuine local basis permutations, including controlled
counter increments. Relabel maps the new basis to the old basis. -/
def preArrange : ((A×Count m N)×Label m)≃((A×Label m)×Count m N) where
  toFun p:=((p.1.1,p.2),(shift p.2).symm p.1.2)
  invFun p:=((p.1.1,shift p.1.2 p.2),p.1.2)
  left_inv:=by rintro ⟨⟨a,k⟩,i⟩;simp
  right_inv:=by rintro ⟨⟨a,i⟩,k⟩;simp

def postArrange : ((Label m×B)×Count m N)≃(Label m×(B×Count m N)) where
  toFun p:=(p.1.1,(p.1.2,(shift p.1.1).symm p.2))
  invFun p:=((p.1,p.2.1),shift p.1 p.2.2)
  left_inv:=by rintro ⟨⟨i,b⟩,l⟩;simp
  right_inv:=by rintro ⟨i,b,l⟩;simp

/-- One physical channel send with Alice's input-label and Bob's
output-label counters updated coherently as local basis permutations. -/
def recordSend (L:QMap (Label m) (Label m)) (X:Op (Recorded (A×Label m) B m N)):
    Op (Recorded A (Label m×B) m N):=
  relabel ((Equiv.refl (A×Count m N)).prodCongr postArrange)
    (gSend L (relabel (preArrange.prodCongr (Equiv.refl (B×Count m N))) X))

theorem recordSend_psd{L:QMap (Label m) (Label m)}(hL:CP L)
    {X:Op (Recorded (A×Label m) B m N)}(hX:X.PosSemidef):(recordSend L X).PosSemidef:=
  relabel_psd _ (gSend_psd hL (relabel_psd _ hX))
theorem recordSend_trace{L:QMap (Label m) (Label m)}(hL:TP L)
    (X:Op (Recorded (A×Label m) B m N)):(recordSend L X).trace=X.trace:=by
  unfold recordSend;rw[relabel_trace,gSend_trace hL,relabel_trace]
theorem recordSend_density{L:QMap (Label m) (Label m)}(hL:CP L) (ht:TP L)
    {X:Op (Recorded (A×Label m) B m N)}(hX:density X):density (recordSend L X):=
  ⟨recordSend_psd hL hX.1,(recordSend_trace ht X).trans hX.2⟩
theorem recordSend_budget (a b:Coeff m) (c:SplitCert a b)
    {X:Op (Recorded (A×Label m) B m N)}{t:ℝ}(hX:budget (pt X) t):
    budget (pt (recordSend (wc a b) X)) t:=by
  unfold recordSend
  rw[rewire_pt]
  apply relabel_budget
  apply gSend_split_budget a b c
  rw[rewire_pt]
  exact relabel_budget _ hX

def inBlock (X:Op (Recorded (A×Label m) B m N)) (s t:CT m N)
    (a a':A) (b b':B) (o o':Label m):Op (Label m):=
  fun i j=>cntBlock X ((shift i).symm s.1,(shift o).symm s.2)
    ((shift j).symm t.1,(shift o').symm t.2) ((a,i),b) ((a',j),b')

theorem recordSend_entry (L:QMap (Label m) (Label m)) (X:Op (Recorded (A×Label m) B m N))
    (s t:CT m N) (a a':A) (b b':B) (o o':Label m):
    cntBlock (recordSend L X) s t (a,(o,b)) (a',(o',b'))=L (inBlock X s t a a' b b' o o') o o':=rfl

theorem sumCnt_recordSend (L:QMap (Label m) (Label m)) (X:Op (Recorded (A×Label m) B m N)):
    sumCnt (recordSend L X)=gSend L (sumCnt X):=by
  ext ⟨a,o,b⟩ ⟨a',o',b'⟩
  simp only[sumCnt,Matrix.sum_apply,recordSend_entry]
  change (∑s:CT m N,∑t:CT m N,L (inBlock X s t a a' b b' o o') o o')=
    L (block (relabel (sendIn m) (∑s:CT m N,∑t:CT m N,cntBlock X s t)) (a,b) (a',b')) o o'
  have hblock:block (relabel (sendIn m) (∑s:CT m N,∑t:CT m N,cntBlock X s t)) (a,b) (a',b')=
    (fun i j=>∑s:CT m N,∑t:CT m N,cntBlock X s t ((a,i),b) ((a',j),b')):=by
    ext i j
    simp[block,sendIn,Matrix.sum_apply]
  rw[hblock]
  have h: (∑s:CT m N,∑t:CT m N,inBlock X s t a a' b b' o o')=
      (fun i j=>∑s:CT m N,∑t:CT m N,cntBlock X s t ((a,i),b) ((a',j),b')):=by
    ext i j
    simp only[Matrix.sum_apply,inBlock]
    apply Fintype.sum_equiv ((shift i).symm.prodCongr (shift o).symm)
    intro s
    apply Fintype.sum_equiv ((shift j).symm.prodCongr (shift o').symm)
    intro t;rfl
  rw[←h,map_sum]
  simp only[map_sum,Matrix.sum_apply]

def branchInput (s:Side) (i:Fin m):Label m:=match s with
  | .alice=>some i
  | .bob=>none
def oldEntry (X:Op (Recorded (A×Label m) B m N)) (s t:CT m N)
    (a a':A) (b b':B) (d e:Side) (i j:Fin m):ℂ:=
  cntBlock X (prev d i s) (prev e j t) ((a,branchInput d i),b) ((a',branchInput e j),b')

theorem rec_ff (a b:Coeff m) (X:Op (Recorded (A×Label m) B m N)) (s t:CT m N)
    (p p':A) (q q':B):
    cntBlock (recordSend (wc a b) X) s t (p,(none,q)) (p',(none,q'))=
       ∑i:Fin m,(b i:ℂ)*(b i:ℂ)*oldEntry X s t p p' q q' .alice .alice i i:=by
  rw[recordSend_entry,wc_ff]
  rfl

theorem rec_if (a b:Coeff m) (X:Op (Recorded (A×Label m) B m N)) (s t:CT m N)
    (p p':A) (q q':B) (i:Fin m):
    cntBlock (recordSend (wc a b) X) s t (p,(some i,q)) (p',(none,q'))=
      (a i:ℂ)*(b i:ℂ)*oldEntry X s t p p' q q' .bob .alice i i:=by
  rw[recordSend_entry,wc_if];rfl

theorem rec_fi (a b:Coeff m) (X:Op (Recorded (A×Label m) B m N)) (s t:CT m N)
    (p p':A) (q q':B) (i:Fin m):
    cntBlock (recordSend (wc a b) X) s t (p,(none,q)) (p',(some i,q'))=
      (b i:ℂ)*(a i:ℂ)*oldEntry X s t p p' q q' .alice .bob i i:=by
  rw[recordSend_entry,wc_fi];rfl

theorem rec_ij (a b:Coeff m) (X:Op (Recorded (A×Label m) B m N)) (s t:CT m N)
    (p p':A) (q q':B) (i j:Fin m):
    cntBlock (recordSend (wc a b) X) s t (p,(some i,q)) (p',(some j,q'))=
      if i=j then (a i:ℂ)*(a i:ℂ)*oldEntry X s t p p' q q' .bob .bob i j else 0:=by
  rw[recordSend_entry,wc_ij];rfl

theorem oldEntry_zero{X:Op (Recorded (A×Label m) B m N)}(hX:supported r X) (hr:r<N)
    (s t:CT m N) (ht:pairTotal s≠r+1 ∨ pairTotal t≠r+1)
    (p p':A) (q q':B) (d e:Side) (i j:Fin m):
    oldEntry X s t p p' q q' d e i j=0:=by
  unfold oldEntry
  have h:pairTotal (prev d i s)≠r ∨ pairTotal (prev e j t)≠r:=by
    rcases ht with hs|ht
    · exact Or.inl (fun he=>hs (prev_total _ _ _ he hr))
    · exact Or.inr (fun he=>ht (prev_total _ _ _ he hr))
  rw[hX _ _ h];rfl

theorem recordSend_supported (a b:Coeff m){X:Op (Recorded (A×Label m) B m N)}
    (hX:supported r X) (hr:r<N):supported (r+1) (recordSend (wc a b) X):=by
  intro s t ht
  ext ⟨p,o,q⟩ ⟨p',o',q'⟩
  have h (d e:Side) (i j:Fin m):oldEntry X s t p p' q q' d e i j=0:=
    oldEntry_zero hX hr s t ht p p' q q' d e i j
  cases o <;> cases o' <;> simp[rec_ff,rec_if,rec_fi,rec_ij,h]

theorem oldEntry_scale (g f:Coeff m){X:Op (Recorded (A×Label m) B m N)}(hX:supported r X) (hr:r<N)
    (s t:CT m N) (p p':A) (q q':B) (d e:Side) (i j:Fin m):
    (branchMult g f d i:ℂ)*(branchMult g f e j:ℂ)*
       oldEntry (scaleCnt g f X) s t p p' q q' d e i j=
    (pairWeight g f s:ℂ)*(pairWeight g f t:ℂ)*
       oldEntry X s t p p' q q' d e i j:=by
  unfold oldEntry
  rw[cntBlock_scale]
  by_cases hd:pairTotal (prev d i s)=r
  · by_cases he:pairTotal (prev e j t)=r
    · rw[prev_weight g f d i s hd hr,prev_weight g f e j t he hr]
      simp only[Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul];ring
    · rw[hX _ _ (Or.inr he)];simp
  · rw[hX _ _ (Or.inl hd)];simp

theorem weighted_term (g f:Coeff m){X:Op (Recorded (A×Label m) B m N)}(hX:supported r X) (hr:r<N)
    (s t:CT m N) (p p':A) (q q':B) (d e:Side) (i j:Fin m) (c c':ℝ):
    ((c*branchMult g f d i:ℝ):ℂ)*((c'*branchMult g f e j:ℝ):ℂ)*
       oldEntry (scaleCnt g f X) s t p p' q q' d e i j=
    (pairWeight g f s:ℂ)*(pairWeight g f t:ℂ)*(c:ℂ)*(c':ℂ)*
       oldEntry X s t p p' q q' d e i j:=by
  simp only[Complex.ofReal_mul]
  calc
    _=(c:ℂ)*(c':ℂ)*((branchMult g f d i:ℂ)*(branchMult g f e j:ℂ)*
       oldEntry (scaleCnt g f X) s t p p' q q' d e i j):=by ring
    _=_:=by rw[oldEntry_scale g f hX hr];ring

/-- Exact tilted map identity, at the literal coherent matrix level. -/
theorem recordSend_scale (a b g f:Coeff m){X:Op (Recorded (A×Label m) B m N)}
    (hX:supported r X) (hr:r<N):
    recordSend (wc (fun i=>a i*f i) (fun i=>b i*g i)) (scaleCnt g f X)=
      scaleCnt g f (recordSend (wc a b) X):=by
  ext ⟨⟨p,k⟩,⟨o,q⟩,l⟩ ⟨⟨p',k'⟩,⟨o',q'⟩,l'⟩
  change cntBlock (recordSend (wc (fun i=>a i*f i) (fun i=>b i*g i)) (scaleCnt g f X))
    (k,l) (k',l') (p,(o,q)) (p',(o',q'))=
    cntBlock (scaleCnt g f (recordSend (wc a b) X)) (k,l) (k',l') (p,(o,q)) (p',(o',q'))
  rw[cntBlock_scale]
  simp only[Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  have he (d e:Side) (i j:Fin m) (c c':ℝ):=
    weighted_term g f hX hr (k,l) (k',l') p p' q q' d e i j c c'
  cases o with
  | none =>
    cases o' with
    | none =>
      rw[rec_ff,rec_ff,Finset.mul_sum]
      apply sum_congr rfl;intro i _
      simpa[branchMult,mul_assoc] using he .alice .alice i i (b i) (b i)
    | some j =>
      rw[rec_fi,rec_fi]
      simpa[branchMult,mul_assoc] using he .alice .bob j j (b j) (a j)
  | some i =>
    cases o' with
    | none =>
      rw[rec_if,rec_if]
      simpa[branchMult,mul_assoc] using he .bob .alice i i (a i) (b i)
    | some j =>
      rw[rec_ij,rec_ij]
      by_cases h:i=j
      · subst j
        simp only[ite_true]
        simpa[branchMult,mul_assoc] using he .bob .bob i i (a i) (a i)
      · simp[h]

#print axioms sumCnt_recordSend
#print axioms recordSend_supported
#print axioms recordSend_scale
#print axioms recordSend_budget
end
end General
end PlatypusPPT
