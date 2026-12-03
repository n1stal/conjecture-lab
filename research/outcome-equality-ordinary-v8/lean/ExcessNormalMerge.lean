module
public import ExcessNormalClean
public import ExcessMerge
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
structure MatchCoeffs (f:Arr (X n) (Y n))(α:P→ℝ)(β:T→ℝ):Prop where
  EA:∀p j,fEA f p j=α p
  AB:∀i t,fAB f i t=β t
  EB:∀p t,fEB f p t=0
theorem residual_match (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H):
    MatchCoeffs (residual f H) (Acoef f) (Bcoef f):=⟨residual_EA f H N,residual_AB f H N,residual_EB f H N⟩
theorem match_score (f:Arr (X n) (Y n))(α:P→ℝ)(β:T→ℝ)(M:MatchCoeffs f α β)
    (a b:C n→C n)(e:P→C n)(z:T→C n):
    lin f (aw a e) (bw b z)=corner f a b+(∑p,α p*hits b (e p))+(∑t,β t*hits a (z t)):=by
  classical
  rw[lin_blocks]
  simp only[M.EA,M.AB,M.EB,ite_self,Finset.sum_const_zero,add_zero]
  have A(p:P):(∑j,if e p=b j then α p else 0)=α p*hits b (e p):=by
    rw[hits,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    by_cases h:e p=b j
    · simp[h]
    · simp[h,Ne.symm h]
  have B(t:T):(∑i,if a i=z t then β t else 0)=β t*hits a (z t):=by
    rw[hits,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    by_cases h:a i=z t <;>simp[h]
  simp only[A,B]
theorem match_alpha_zero (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)
    (α:P→ℝ)(β:T→ℝ)(M:MatchCoeffs f α β)(p:P):α p=0:=by
  classical
  let i:C n:=pal 0 0
  let j:C n:=pal 0 1
  have ne:i≠j:=pal_ne (Or.inr (by decide))
  have ip:allowed 0 i:=⟨0,rfl⟩
  have jp:allowed 0 j:=⟨1,rfl⟩
  obtain ⟨q,qr,qp⟩:∃q:P,q≠0∧q≠p:=by fin_cases p <;>decide
  obtain ⟨r,hi,hj,_⟩:=pal_avoid (n:=n) p i j j
  let v:C n:=pal p r
  have vp:allowed p v:=⟨r,rfl⟩
  let e0:P→C n:=fun _=>i
  let e1:=Function.update e0 p v
  let z:T→C n:=fun t=>tag t q
  have h0:=N _ _ (merge_palette_spare i j 0 q ne ip jp qr)
  have h1:=N _ _ (merge_palette i j v 0 p q ne ip jp qr qp vp hj)
  rw[match_score f α β M] at h0 h1
  change corner f (merge i j) (merge i j)+(∑x,α x*hits (merge i j) (e0 x))+(∑t,β t*hits (merge i j) (z t))=H at h0
  change corner f (merge i j) (merge i j)+(∑x,α x*hits (merge i j) (e1 x))+(∑t,β t*hits (merge i j) (z t))=H at h1
  have h:=sum_delta p
    (fun q=>α q*hits (merge i j) (e1 q))
    (fun q=>α q*hits (merge i j) (e0 q))
    (by intro q hq;simp[e1,hq])
  have t1:α p*hits (merge i j) (e1 p)=α p:=by
    have vi:v≠i:=hi
    have vj:v≠j:=hj
    simp only[e1,Function.update_self,hits_other vi vj,mul_one]
  have t0:α p*hits (merge i j) (e0 p)=0:=by simp[e0,hits_drop ne]
  rw[t1,t0,sub_zero] at h
  linarith
theorem match_beta_zero (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)
    (α:P→ℝ)(β:T→ℝ)(M:MatchCoeffs f α β)(t:T):β t=0:=by
  classical
  let i:C n:=tag t 0
  let j:C n:=tag t 1
  let v:C n:=tag t 2
  have ne:i≠j:=tag_cross t t (by decide)
  have vi:v≠i:=tag_cross t t (by decide)
  have vj:v≠j:=tag_cross t t (by decide)
  have it:inTag t i:=tag_mem t 0
  have jt:inTag t j:=tag_mem t 1
  have vt:inTag t v:=tag_mem t 2
  let z0:=Function.update (mergeSafe i j) t j
  let z1:=Function.update (mergeSafe i j) t v
  have h0:=N _ _ (merge_block_variant i j j ne t it jt jt ne.symm (Or.inl rfl))
  have h1:=N _ _ (merge_block_variant i j v ne t it jt vt vi (Or.inr vj))
  rw[match_score f α β M] at h0 h1
  change corner f (merge i j) (merge i j)+(∑p,α p*hits (merge i j) i)+(∑s,β s*hits (merge i j) (z0 s))=H at h0
  change corner f (merge i j) (merge i j)+(∑p,α p*hits (merge i j) i)+(∑s,β s*hits (merge i j) (z1 s))=H at h1
  have h:=sum_delta t
    (fun s=>β s*hits (merge i j) (z0 s))
    (fun s=>β s*hits (merge i j) (z1 s))
    (by intro s hs;simp[z0,z1,hs])
  have t0:β t*hits (merge i j) (z0 t)=β t*2:=by simp[z0,hits_keep ne]
  have t1:β t*hits (merge i j) (z1 t)=β t:=by simp[z1,hits_other vi vj]
  rw[t0,t1] at h
  linarith
def AnchorOnly (f:Arr (X n) (Y n)):Prop:=MatchCoeffs f (fun _=>0) (fun _=>0)
theorem anchor_only (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(α:P→ℝ)(β:T→ℝ)(M:MatchCoeffs f α β):AnchorOnly f:=by
  refine ⟨?_,?_,M.EB⟩
  · intro p j;rw[M.EA,match_alpha_zero f H N α β M p]
  · intro i t;rw[M.AB,match_beta_zero f H N α β M t]
theorem anchor_score (f:Arr (X n) (Y n))(M:AnchorOnly f)(a b:C n→C n)(e:P→C n)(z:T→C n):
    lin f (aw a e) (bw b z)=corner f a b:=by
  rw[match_score f _ _ M];simp
theorem normal_diag (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(M:AnchorOnly f):diag f=H:=by
  have h:=N _ _ (blk_tight (n:=n) (fun _=>0) 0)
  rw[anchor_score f M,id_corner] at h
  exact h
#print axioms anchor_only
end
end ExcessSharp
