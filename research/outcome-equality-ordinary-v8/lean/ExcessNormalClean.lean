module
public import ExcessClean
@[expose] public section
namespace ExcessSharp
open InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local instance] Classical.propDecidable
variable {n:ℕ}
def TightNormal (f:Arr (X n) (Y n))(H:ℝ):Prop:=
  ∀a:X n→C n,∀b:Y n→C n,loss (w n) a b=1→lin f a b=H
def changedBlk (e t:T)(p:P)(v:C n):T→C n:=Function.update (blk e p) t v
theorem changed_spec (e t:T)(p:P)(v:C n)(ne:t≠e)(h:Avoid e t v):
    changedBlk e t p v e=tag e p∧∀s,s≠e→Avoid e s (changedBlk e t p v s):=by
  classical
  constructor
  · simp[changedBlk,Ne.symm ne,blk_eq]
  · intro s hs
    by_cases he:s=t
    · subst s;simpa[changedBlk] using h
    · simpa[changedBlk,he] using blk_avoid (n:=n) e p s hs
theorem block_coeff (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(t:T)(p q:P):
    fAB f (tag t p) t=fAB f (tag t q) t:=by
  classical
  let e:T:=fun k=>t k+1
  have diff(k:P):e k≠t k:=by
    exact (show ∀h:D,h+1≠h by decide) (t k)
  have ne:t≠e:=fun hp=>diff 0 (congrFun hp 0).symm
  have A(r:P):Avoid e t (tag t r:C n):=by
    refine ⟨tag_mem t r,?_⟩
    intro k h
    rcases (tag_eq_iff e t k r).mp h with ⟨ek,val⟩
    subst k;exact diff r val
  let z1:=changedBlk e t 0 (tag (n:=n) t p)
  let z2:=changedBlk e t 0 (tag (n:=n) t q)
  have S1:=changed_spec e t 0 (tag (n:=n) t p) ne (A p)
  have S2:=changed_spec e t 0 (tag (n:=n) t q) ne (A q)
  have H1:=N _ _ (cleanTight e 0 z1 S1.1 S1.2)
  have H2:=N _ _ (cleanTight e 0 z2 S2.1 S2.2)
  rw[clean_score f e 0 z1 S1.1 S1.2] at H1
  rw[clean_score f e 0 z2 S2.1 S2.2] at H2
  have h:=sum_delta t (fun s=>fAB f (z1 s) s) (fun s=>fAB f (z2 s) s)
    (by intro s hs;simp[z1,z2,changedBlk,hs])
  simp[z1,z2,changedBlk] at h
  change (∑s,fAB f (z1 s) s)-(∑s,fAB f (z2 s) s)=_ at h
  linarith
def Bcoef (f:Arr (X n) (Y n))(t:T):ℝ:=fAB f (tag t 0) t
theorem Bcoef_eq (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(t:T)(i:C n)(h:inTag t i):
    fAB f i t=Bcoef f t:=by
  obtain ⟨p,rfl⟩:=h
  exact block_coeff f H N t p 0
def faultExtra (s:T)(p:P)(j:C n):P→C n:=Function.update (tag s) p j
def choiceBlk (p:P):T→C n:=fun t=>tag t p
theorem faultExtra_eb (s:T)(p:P)(j:C n)(forbid:¬allowed p j):EBok (faultExtra s p j) (choiceBlk p):=by
  classical
  intro q t
  by_cases h:q=p
  · subst q;intro e
    have v:j=tag (n:=n) t p:=by simpa[faultExtra,choiceBlk] using e
    exact forbid (v.symm ▸ tag_allowed t p)
  · simpa[faultExtra,choiceBlk,h] using tag_cross (n:=n) s t h
theorem faultExtra_tight (s:T)(p:P)(j:C n)(forbid:¬allowed p j):
    loss (w n) (aw id (faultExtra s p j)) (bw id (choiceBlk p))=1:=by
  classical
  apply tightEA _ _ _ _ p j ⟨forbid,by simp[faultExtra]⟩ ?_ idAA (idAB _ (fun t=>tag_mem t p)) (faultExtra_eb s p j forbid)
  intro q i ne h
  by_cases a:q=p
  · subst q
    have b:j=i:=by simpa[faultExtra] using h
    exact (ne (by subst i;rfl)).elim
  · have b:tag s q=i:=by simpa[faultExtra,a] using h
    exact b ▸ tag_allowed s q
theorem extra_fault_score (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(s:T)(p:P)(j:C n)(forbid:¬allowed p j):
    H=diag f+(∑q,fEA f q (faultExtra s p j q))+(∑t,Bcoef f t):=by
  have h:=N _ _ (faultExtra_tight s p j forbid)
  rw[lin_clean] at h
  have he(q:P)(t:T):faultExtra s p j q≠choiceBlk p t:=faultExtra_eb s p j forbid q t
  have hb(t:T):fAB f (choiceBlk p t) t=Bcoef f t:=Bcoef_eq f H N t _ (tag_mem t p)
  simpa[hb,he] using h.symm
def Acoef (f:Arr (X n) (Y n))(p:P):ℝ:=fEA f p (pal p 0)
theorem Acoef_eq (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(q:P)(i:C n)(h:allowed q i):
    fEA f q i=Acoef f q:=by
  classical
  obtain ⟨r,rfl⟩:=h
  let p:P:=if q=0 then 1 else 0
  have ne:q≠p:=by dsimp[p];split_ifs <;>simp_all
  obtain ⟨j,forbid⟩:=allowed_exists_other (n:=n) p
  let s:T:=fun _=>0
  let t:T:=Function.update s q r
  have H1:=extra_fault_score f H N s p j forbid
  have H2:=extra_fault_score f H N t p j forbid
  have eq:=sum_delta q (fun k=>fEA f k (faultExtra t p j k)) (fun k=>fEA f k (faultExtra s p j k))
    (by intro k hk;by_cases z:k=p <;>simp[faultExtra,z,t,hk,tag])
  simp[faultExtra,ne,t,s,tag,Acoef] at eq
  change (∑k,fEA f k (faultExtra t p j k))-(∑k,fEA f k (faultExtra s p j k))=fEA f q (pal q r)-Acoef f q at eq
  linarith
def Gamma (f:Arr (X n) (Y n))(H:ℝ):ℝ:=H-diag f-(∑t,Bcoef f t)-(∑p,Acoef f p)
theorem EB_coeff (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(p:P)(t:T):
    fEB f p t=Gamma f H:=by
  have h:=N _ _ (blk_tight (n:=n) t p)
  rw[clean_score f t p _ (blk_eq t p) (blk_avoid t p)] at h
  have A(q:P):fEA f q (tag t q)=Acoef f q:=Acoef_eq f H N q _ (tag_allowed t q)
  have B(s:T):fAB f (blk t p s) s=Bcoef f s:=by
    apply Bcoef_eq f H N
    by_cases ne:s=t
    · subst s;rw[blk_eq];exact tag_mem t p
    · exact (blk_avoid t p s ne).1
  simp only[A,B] at h
  unfold Gamma;linarith
theorem EA_coeff (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(p:P)(j:C n):
    fEA f p j=Acoef f p+(if allowed p j then 0 else Gamma f H):=by
  classical
  by_cases al:allowed p j
  · simp[al,Acoef_eq f H N p j al]
  · let t:T:=fun _=>0
    have h:=extra_fault_score f H N t p j al
    have delta:=sum_delta p (fun q=>fEA f q (faultExtra t p j q)) (Acoef f)
      (by intro q hq;exact Acoef_eq f H N q _ (by simpa[faultExtra,hq] using tag_allowed (n:=n) t q))
    simp[faultExtra] at delta
    change (∑q,fEA f q (faultExtra t p j q))-(∑q,Acoef f q)=_ at delta
    simp[al,Gamma]
    linarith
def faultBlock (t:T)(j:C n):T→C n:=Function.update (blk t 0) t j
theorem faultBlock_eb (t:T)(j:C n)(forbid:¬inTag t j):EBok (tag t) (faultBlock t j):=by
  classical
  intro p s
  by_cases e:s=t
  · subst s;intro h;apply forbid
    exact ⟨p,by simpa[faultBlock] using h⟩
  · simpa[faultBlock,e] using (blk_avoid (n:=n) t 0 s e).2 p
theorem faultBlock_tight (t:T)(j:C n)(forbid:¬inTag t j):
    loss (w n) (aw id (tag t)) (bw id (faultBlock t j))=1:=by
  classical
  apply tightAB _ _ _ _ j t ⟨forbid,by simp[faultBlock]⟩ ?_ idAA (idEA _ (tag_allowed t)) (faultBlock_eb t j forbid)
  intro i s ne h
  by_cases a:s=t
  · subst s
    have b:i=j:=by simpa[faultBlock] using h
    exact (ne (by subst i;rfl)).elim
  · have ht:i=blk t 0 s:=by simpa[faultBlock,a] using h
    exact ht.symm ▸ (blk_avoid t 0 s a).1
theorem AB_coeff (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(i:C n)(t:T):
    fAB f i t=Bcoef f t+(if inTag t i then 0 else Gamma f H):=by
  classical
  by_cases al:inTag t i
  · simp[al,Bcoef_eq f H N t i al]
  · have h:=N _ _ (faultBlock_tight t i al)
    rw[lin_clean] at h
    have A(q:P):fEA f q (tag t q)=Acoef f q:=Acoef_eq f H N q _ (tag_allowed t q)
    have E(p:P)(s:T):tag t p≠faultBlock t i s:=faultBlock_eb t i al p s
    simp only[A,E,ite_false,Finset.sum_const_zero,add_zero] at h
    have delta:=sum_delta t (fun s=>fAB f (faultBlock t i s) s) (Bcoef f)
      (by intro s ne;apply Bcoef_eq f H N;simpa[faultBlock,ne] using (blk_avoid (n:=n) t 0 s ne).1)
    simp[faultBlock] at delta
    change (∑s,fAB f (faultBlock t i s) s)-(∑s,Bcoef f s)=_ at delta
    simp[al,Gamma]
    linarith
def residual (f:Arr (X n) (Y n))(H:ℝ):Arr (X n) (Y n):=fun p=>f p-(-Gamma f H)*realW (w n) p
theorem residual_normal (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H):
    TightNormal (residual f H) (H+Gamma f H*((12+n:ℕ)-1:ℝ)):=by
  intro a b h
  change lin (fun p=>f p-(-Gamma f H)*realW (w n) p) a b=_
  rw[lin_submul,N a b h,score_loss (w_signed n),pos_count,h]
  push_cast;ring
theorem residual_EA (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(p:P)(j:C n):
    fEA (residual f H) p j=Acoef f p:=by
  unfold fEA residual realW
  change fEA f p j-(-Gamma f H)*(w n (Sum.inr p,Sum.inl j):ℝ)=_
  rw[EA_coeff f H N,w_ea]
  by_cases h:allowed p j <;>simp[h]
theorem residual_AB (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(i:C n)(t:T):
    fAB (residual f H) i t=Bcoef f t:=by
  unfold fAB residual realW
  change fAB f i t-(-Gamma f H)*(w n (Sum.inl i,Sum.inr t):ℝ)=_
  rw[AB_coeff f H N,w_ab]
  by_cases h:inTag t i <;>simp[h]
theorem residual_EB (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(p:P)(t:T):
    fEB (residual f H) p t=0:=by
  unfold fEB residual realW
  change fEB f p t-(-Gamma f H)*(w n (Sum.inr p,Sum.inr t):ℝ)=_
  rw[EB_coeff f H N,w_eb];norm_num
#print axioms residual_normal
#print axioms residual_EA
#print axioms residual_AB
#print axioms residual_EB
end
end ExcessSharp
