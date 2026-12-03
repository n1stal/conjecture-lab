import RecoveredActualMaskLower
open Real
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
namespace FranklRecovery.Features
open FranklEntropy
variable {V:Type}[Fintype V]

/-- Every coordinate of a occurs somewhere in b, as an actual row function.
Mutual coverage is enough; no need for a possibly fragile equality of
permutation representations. -/
def Covers {n r:ℕ}(a:V→Fin n→Bool)(b:V→Fin r→Bool):Prop:=
  ∀i,∃j,∀v,a v i=b v j

theorem covers_trans {n r s:ℕ}{a:V→Fin n→Bool}{b:V→Fin r→Bool}{c:V→Fin s→Bool}
    (h:Covers a b)(k:Covers b c):Covers a c:=by
  intro i
  obtain ⟨j,hj⟩:=h i
  obtain ⟨l,hl⟩:=k j
  exact ⟨l,fun v=>(hj v).trans (hl v)⟩

theorem covers_order {n r:ℕ}(a:V→Fin n→Bool)(b:V→Fin r→Bool)(σ τ:Equiv.Perm (Fin n)):
    Covers (fullOrder a b σ) (fullOrder a b τ):=by
  intro i
  refine Fin.addCases (m:=n) (n:=r)
    (motive:=fun i=>∃j,∀v,fullOrder a b σ v i=fullOrder a b τ v j) (fun j=>?_) (fun j=>?_) i
  · exact ⟨(τ.symm (σ j)).castAdd r,fun v=>by simp⟩
  · exact ⟨j.natAdd n,fun v=>by simp⟩

def allOthers {n:ℕ}(read:V→Fin n→Bool)(i:Fin n)(v:V)(j:Fin n):Bool:=
  if j=i then false else read v j

def appendRead {r:ℕ}(g:V→Fin r→Bool)(b:V→Bool)(v:V):Fin (r+1)→Bool:=Fin.snoc (g v) (b v)

@[simp] theorem appendRead_old {r:ℕ}(g:V→Fin r→Bool)(b:V→Bool)(v:V)(i:Fin r):
    appendRead g b v i.castSucc=g v i:=by simp [appendRead]
@[simp] theorem appendRead_last {r:ℕ}(g:V→Fin r→Bool)(b:V→Bool)(v:V):
    appendRead g b v (Fin.last r)=b v:=by simp [appendRead]

theorem fullOrder_append_old {n r:ℕ}(a:V→Fin n→Bool)(b:V→Fin r→Bool)(c:V→Bool)
    (σ:Equiv.Perm (Fin n))(v:V)(i:Fin (n+r)):
    fullOrder a (appendRead b c) σ v i.castSucc=fullOrder a b σ v i:=by
  refine Fin.addCases (m:=n) (n:=r) (motive:=fun i=>
    fullOrder a (appendRead b c) σ v i.castSucc=fullOrder a b σ v i) (fun j=>?_) (fun j=>?_) i
  · rw [show (j.castAdd r).castSucc=j.castAdd (r+1) from Fin.ext rfl]
    simp
  · rw [show (j.natAdd n).castSucc=j.castSucc.natAdd n from Fin.ext rfl]
    simp

theorem fullOrder_append_last {n r:ℕ}(a:V→Fin n→Bool)(b:V→Fin r→Bool)(c:V→Bool)
    (σ:Equiv.Perm (Fin n))(v:V):
    fullOrder a (appendRead b c) σ v (Fin.last (n+r))=c v:=by
  rw [show Fin.last (n+r)=(Fin.last r).natAdd n from Fin.ext rfl]
  rw [fullOrder_tail,appendRead_last]

theorem nativeH_as_cond {n:ℕ}(P:Law V)(read:V→Fin n→Bool)(i:Fin n):
    nativeH (push P read) i=condH P (bit read i) (history read i):=by
  change nativeFeatureMean (push P read) i binEntropy=_
  rw [nativeFeatureMean_as_moment,posteriorMoment_entropy]

theorem fullOrder_append_entropy {n r:ℕ}(P:Law V)(a:V→Fin n→Bool)(b:V→Fin r→Bool)(c:V→Bool)
    (σ:Equiv.Perm (Fin n))(i:Fin (n+r)):
    nativeH (push P (fullOrder a (appendRead b c) σ)) i.castSucc=
      nativeH (push P (fullOrder a b σ)) i:=by
  rw [nativeH_as_cond,nativeH_as_cond]
  have E:bit (fullOrder a (appendRead b c) σ) i.castSucc=bit (fullOrder a b σ) i:=
    funext (fun v=>fullOrder_append_old a b c σ v i)
  have F:history (fullOrder a (appendRead b c) σ) i.castSucc=history (fullOrder a b σ) i:=by
    funext v j
    unfold history
    rw [show j.castLT (lt_trans j.isLt i.castSucc.isLt)=
        (j.castLT (lt_trans j.isLt i.isLt)).castSucc from Fin.ext rfl]
    exact fullOrder_append_old a b c σ v _
  rw [E,F]

theorem upper_last_append {n r N:ℕ}(P:Law V)(a:V→Fin n→Bool)(b:V→Fin r→Bool)
    (read:V→Fin (N+1)→Bool)(low:Fin (N+1))(σ:Equiv.Perm (Fin n))
    (hc:∀j:Fin (N+1),j≠low→∃i:Fin (n+r),∀v,read v j=fullOrder a b σ v i):
    nativeH (push P (fullOrder a (appendRead b (bit read low)) σ)) (Fin.last (n+r))≤
      condH P (bit read low) (allOthers read low):=by
  classical
  rw [nativeH_as_cond]
  let g:=fullOrder a (appendRead b (bit read low)) σ
  have bitE:bit g (Fin.last (n+r))=bit read low:=
    funext (fun v=>fullOrder_append_last a b (bit read low) σ v)
  have histE:history g (Fin.last (n+r))=fullOrder a b σ:=by
    funext v i
    unfold history g
    rw [show i.castLT (by exact lt_trans i.isLt (Fin.last (n+r)).isLt)=i.castSucc from Fin.ext rfl]
    exact fullOrder_append_old a b (bit read low) σ v i
  let F(u:Fin (n+r)→Bool)(j:Fin (N+1)):Bool:=if h:j=low then false else u ((hc j h).choose)
  have he:allOthers read low=F∘fullOrder a b σ:=by
    funext v j
    unfold allOthers F Function.comp
    by_cases h:j=low
    · simp [h]
    · simp only [h,ite_false,dite_eq_right]
      exact (hc j h).choose_spec v
  rw [bitE,histE,he]
  exact condH_reduce P _ _ _

/-- Greedy entropy peeling. Every retained coordinate has entropy at least z
in every ordering of the retained core. Every removed coordinate is appended
in reverse removal order, with entropy at most z. The final read remains
coordinatewise equivalent to the original read, including arbitrary V. -/
theorem peel_exists (N:ℕ)(P:Law V)(read:V→Fin N→Bool)(z:ℝ):
    ∃n r:ℕ,∃a:V→Fin n→Bool,∃b:V→Fin r→Bool,
      Covers (fullOrder a b (Equiv.refl _)) read ∧
      Covers read (fullOrder a b (Equiv.refl _)) ∧
      (∀σ:Equiv.Perm (Fin n),∀j:Fin n,
        z≤nativeH (push P (fullOrder a b σ)) (j.castAdd r)) ∧
      (∀σ:Equiv.Perm (Fin n),∀j:Fin r,
        nativeH (push P (fullOrder a b σ)) (j.natAdd n)≤z):=by
  classical
  induction N with
  | zero =>
      exact ⟨0,0,read,read,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun σ i=>Fin.elim0 i,fun σ i=>Fin.elim0 i⟩
  | succ N ih=>
    by_cases hh:∀i:Fin (N+1),z≤condH P (bit read i) (allOthers read i)
    · let b:V→Fin 0→Bool:=fun v i=>Fin.elim0 i
      refine ⟨N+1,0,read,b,?_,?_,?_,fun σ j=>Fin.elim0 j⟩
      · intro i
        refine Fin.addCases (m:=N+1) (n:=0)
          (motive:=fun i=>∃j,∀v,fullOrder read b (Equiv.refl _) v i=read v j)
          (fun j=>?_) (fun j=>Fin.elim0 j) i
        exact ⟨j,fun v=>by rw [fullOrder_core];rfl⟩
      · intro j
        exact ⟨j.castAdd 0,fun v=>by rw [fullOrder_core];rfl⟩
      · intro σ j
        rw [nativeH_as_cond]
        let i:=j.castAdd 0
        let g:=fullOrder read b σ
        let f(u:Fin (N+1)→Bool)(k:Fin i.val):Bool:=u (σ (k.castLT (lt_trans k.isLt j.isLt)))
        have hb:bit g i=bit read (σ j):=funext (fun v=>by unfold g i bit;rw [fullOrder_core])
        have hu:history g i=f∘allOthers read (σ j):=by
          funext v k
          unfold g i history f allOthers Function.comp
          have ne:(k.castLT (lt_trans k.isLt j.isLt):Fin (N+1))≠j:=by
            intro h;exact (Nat.ne_of_lt k.isLt) (congrArg Fin.val h)
          have E:(k.castLT (lt_trans k.isLt (j.castAdd 0).isLt):Fin ((N+1)+0))=
            (k.castLT (lt_trans k.isLt j.isLt)).castAdd 0:=Fin.ext rfl
          rw [E,fullOrder_core]
          simp only [ite_eq_right (fun h=>ne (σ.injective h))]
        rw [hb,hu]
        exact (hh (σ j)).trans (condH_reduce P _ _ _)
    · push Not at hh
      obtain ⟨low,hLow⟩:=hh
      let σ0:Equiv.Perm (Fin (N+1)):=Equiv.swap (Fin.last N) low
      let pre:V→Fin N→Bool:=fun v i=>read v (σ0 i.castSucc)
      obtain ⟨n,r,a,b,hFor,hBack,hCore,hTail⟩:=ih pre
      let c:=bit read low
      let b' :=appendRead b c
      have other(j:Fin (N+1))(hj:j≠low):∃i:Fin N,∀v,read v j=pre v i:=by
        let p:=σ0.symm j
        have hn:p≠Fin.last N:=by
          intro h
          have E:=congrArg σ0 h
          apply hj
          simpa [p,σ0] using E
        have hlt:p.val<N:=by
          by_contra! H
          apply hn
          apply Fin.ext
          simp
          omega
        refine ⟨⟨p.val,hlt⟩,fun v=>?_⟩
        unfold pre
        rw [show (⟨p.val,hlt⟩:Fin N).castSucc=p from Fin.ext rfl,show σ0 p=j from σ0.apply_symm_apply j]
      refine ⟨n,r+1,a,b',?_,?_,?_,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j=>?_) i
        · exact ⟨low,fun v=>fullOrder_append_last a b c _ v⟩
        · obtain ⟨l,hl⟩:=hFor j
          exact ⟨σ0 l.castSucc,fun v=>(fullOrder_append_old a b c _ v j).trans (hl v)⟩
      · intro i
        by_cases h:i=low
        · subst i
          exact ⟨Fin.last (n+r),fun v=>(fullOrder_append_last a b c _ v).symm⟩
        · obtain ⟨j,hj⟩:=other i h
          obtain ⟨l,hl⟩:=hBack j
          exact ⟨l.castSucc,fun v=>(hj v).trans ((hl v).trans (fullOrder_append_old a b c _ v l).symm)⟩
      · intro σ j
        rw [show j.castAdd (r+1)=(j.castAdd r).castSucc from Fin.ext rfl,
          fullOrder_append_entropy]
        exact hCore σ j
      · intro σ j
        refine Fin.lastCases ?_ (fun k=>?_) j
        · rw [show (Fin.last r).natAdd n=Fin.last (n+r) from Fin.ext rfl]
          have hC:∀j:Fin (N+1),j≠low→∃i:Fin (n+r),∀v,read v j=fullOrder a b σ v i:=by
            intro j hj
            obtain ⟨l,hl⟩:=other j hj
            obtain ⟨i,hi⟩:=(covers_trans hBack (covers_order a b (Equiv.refl _) σ)) l
            exact ⟨i,fun v=>(hl v).trans (hi v)⟩
          exact (upper_last_append P a b read low σ hC).trans hLow.le
        · rw [show k.castSucc.natAdd n=(k.natAdd n).castSucc from Fin.ext rfl,fullOrder_append_entropy]
          exact hTail σ k

#print axioms peel_exists
end FranklRecovery.Features
