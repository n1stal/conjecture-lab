import RecoveredGlobalProfile
import RecoveredSelector
open Real Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2300000
namespace FranklRecovery.Features
open FranklEntropy RecoveredMask Rank Scalar
variable {V:Type}[Fintype V]

def fullOrder {n r:ℕ}(read:V→Fin n→Bool)(tail:V→Fin r→Bool)(σ:Equiv.Perm (Fin n))(v:V):Fin (n+r)→Bool:=
  fun i=>Fin.addCases (m:=n) (n:=r) (motive:=fun _=>Bool)
    (fun j=>read v (σ j)) (tail v) i

@[simp] theorem fullOrder_core {n r:ℕ}(read:V→Fin n→Bool)(tail:V→Fin r→Bool)(σ:Equiv.Perm (Fin n))
    (v:V)(j:Fin n):fullOrder read tail σ v (j.castAdd r)=read v (σ j):=by simp [fullOrder]
@[simp] theorem fullOrder_tail {n r:ℕ}(read:V→Fin n→Bool)(tail:V→Fin r→Bool)(σ:Equiv.Perm (Fin n))
    (v:V)(j:Fin r):fullOrder read tail σ v (j.natAdd n)=tail v j:=by simp [fullOrder]

theorem fullOrder_injective {n r:ℕ}(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (h:Function.Injective (fullOrder read tail (Equiv.refl _)))(σ:Equiv.Perm (Fin n)):
    Function.Injective (fullOrder read tail σ):=by
  intro a b hab
  apply h
  funext i
  refine Fin.addCases (m:=n) (n:=r)
    (motive:=fun i=>fullOrder read tail (Equiv.refl _) a i=fullOrder read tail (Equiv.refl _) b i)
    (fun j=>?_) (fun j=>?_) i
  · have E:=congrFun hab ((σ.symm j).castAdd r)
    simpa using E
  · have E:=congrFun hab (j.natAdd n)
    simpa using E

theorem fullOrder_join {n r:ℕ}(read:V→Fin n→Bool)(tail:V→Fin r→Bool)(join:V→V→V)
    (h1:∀u v i,read (join u v) i=(read u i||read v i))
    (h2:∀u v i,tail (join u v) i=(tail u i||tail v i))
    (σ:Equiv.Perm (Fin n))(u v:V)(i:Fin (n+r)):
    fullOrder read tail σ (join u v) i=(fullOrder read tail σ u i||fullOrder read tail σ v i):=by
  refine Fin.addCases (m:=n) (n:=r) (motive:=fun i=>
    fullOrder read tail σ (join u v) i=(fullOrder read tail σ u i||fullOrder read tail σ v i))
    (fun j=>?_) (fun j=>?_) i
  · simpa using h1 u v (σ j)
  · simpa using h2 u v j

def coreIndicator {n r:ℕ}(i:Fin (n+r)):Bool:=decide (i.val<n)
@[simp] theorem coreIndicator_core {n r:ℕ}(i:Fin n):coreIndicator (i.castAdd r)=true:=by simp [coreIndicator,i.isLt]
@[simp] theorem coreIndicator_tail {n r:ℕ}(i:Fin r):coreIndicator (i.natAdd n)=false:=by simp [coreIndicator]

theorem card_coreIndicator (n r:ℕ):
    (Finset.univ.filter (fun i:Fin (n+r)=>coreIndicator i=true)).card=n:=by
  have h:Finset.univ.filter (fun i:Fin (n+r)=>coreIndicator i=true)=
      (Finset.univ:Finset (Fin n)).image (fun i=>i.castAdd r):=by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,coreIndicator,decide_eq_true_eq,Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val,hi⟩,rfl⟩
    · rintro ⟨j,rfl⟩; exact j.isLt
  rw [h,Finset.card_image_of_injective _ (Fin.castAdd_injective n r)]
  simp

/-- The actual trace of the first k core positions is a function of
any later native prefix. No fictitious conditional profile. -/
def traceFromHistory {n r:ℕ}(k:ℕ)(σ:Equiv.Perm (Fin n))(i:Fin (n+r))(hki:k ≤ i.val)
    (u:Fin i.val→Bool)(j:Fin n):Bool:=
  if h:(σ.symm j).val<k then u ⟨(σ.symm j).val,lt_of_lt_of_le h hki⟩ else false

theorem trace_coarse {n r:ℕ}(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (σ:Equiv.Perm (Fin n))(k:ℕ)(i:Fin (n+r))(hki:k ≤ i.val):
    traceView read (maskAt n k σ)=traceFromHistory k σ i hki∘history (fullOrder read tail σ) i:=by
  funext v j
  unfold traceView traceFromHistory history maskAt Function.comp
  by_cases h:(σ.symm j).val<k
  · simp only [h,dite_eq_left,ite_true,Bool.false_eq_true]
    have E:((⟨(σ.symm j).val,lt_of_lt_of_le h hki⟩:Fin i.val).castLT
      (lt_trans (lt_of_lt_of_le h hki) i.isLt))=(σ.symm j).castAdd r:=Fin.ext rfl
    rw [E,fullOrder_core,Equiv.apply_symm_apply]
  · simp [h]

theorem trace_held_bit {n r:ℕ}(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (σ:Equiv.Perm (Fin n))(k:ℕ)(i:Fin n)(hi:i.val<k):
    bit (fullOrder read tail σ) (i.castAdd r)=(fun c:Fin n→Bool=>c (σ i))∘traceView read (maskAt n k σ):=by
  funext v
  simp [bit,traceView,maskAt,hi]

theorem core_native_profile_moment {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (σ:Equiv.Perm (Fin n))(j:Fin n)(f:ℝ→ℝ):
    nativeFeatureMean (push P (fullOrder read tail σ)) (j.castAdd r) f=
      permutationProfile P read σ j f:=by
  rw [nativeFeatureMean_as_moment]
  unfold permutationProfile
  have hb:bit (fullOrder read tail σ) (j.castAdd r)=bit (orderRead read σ) j:=by
    funext v
    simp [bit,orderRead]
  have hu:history (fullOrder read tail σ) (j.castAdd r)=history (orderRead read σ) j:=by
    funext v k
    unfold history orderRead
    have E:((k.castLT (lt_trans k.isLt (j.castAdd r).isLt)):Fin (n+r))=
       (k.castLT (lt_trans k.isLt j.isLt)).castAdd r:=Fin.ext rfl
    rw [E,fullOrder_core]
  rw [hb,hu]

theorem givenLaw_active_support {C:Type}[Fintype C](P:Law V)(f:V→C)(c:C)
    (hc:(push P f).mass c≠0)(v:V)(hv:(givenLaw P f c).mass v≠0):
    f v=c:=by
  by_contra h
  have H:=given_weighted_mass P f c v
  simp [h] at H
  rcases H with h | h
  · exact hc h
  · exact hv h

#print axioms fullOrder_join
#print axioms trace_coarse
#print axioms core_native_profile_moment
#print axioms givenLaw_active_support
end FranklRecovery.Features
