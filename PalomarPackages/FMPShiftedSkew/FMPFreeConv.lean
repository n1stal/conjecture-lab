module
public import FMPDescSet

@[expose] public section
open Finset Matrix
namespace FMPInverse
noncomputable section
open scoped Classical

def Ventry (u:ℕ→ℕ)(K r lo k:ℕ):ℚ :=
  if r≤k then (Fintype.card (WeakSeq lo (u k) (k-r) K):ℚ) else 0

theorem free_convolution (u m:ℕ→ℕ)(K r lo k:ℕ)
    (hU:Antitone u)(hM:∀i,r ≤ i → m i≤lo)(hrk:r≤k):
    (∑ h∈Icc r k,Ientry u m K k h*Ventry u K r lo h) =
      (-1:ℚ)^(k-r)*(Fintype.card (Survivor (fun i=>u (r+i)) (fun i=>m (r+i)) lo (k-r) K):ℚ) := by
  have hC := signed_cut_count (fun i=>u (r+i)) (fun i=>m (r+i)) lo (k-r) K
    (fun a b hab=>hU (by omega)) (fun i=>hM _ (by omega))
  have hQ:=congrArg (fun z:ℤ=>(z:ℚ)) hC
  push_cast at hQ
  simp_rw [desc_shift] at hQ
  have hRange : Icc r k = (range (k-r+1)).image (fun h=>r+h) := by
    ext h
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro hh; exact ⟨h-r,by omega,by omega⟩
    · rintro ⟨l,hl,rfl⟩; omega
  rw [hRange,sum_image (by intro a _ b _ h; dsimp at h;omega)]
  have hEq : ∀h∈range (k-r+1),
    Ientry u m K k (r+h)*Ventry u K r lo (r+h) =
    (-1:ℚ)^(k-r-h)*(Fintype.card (WeakSeq lo (u (r+h)) h K):ℚ)*
      (Fintype.card (DescSeq u m (r+h) (k-r-h) K):ℚ) := by
    intro h hh
    have hle:=mem_range.mp hh
    unfold Ientry Ventry
    rw [ite_eq_left (by omega),ite_eq_left (by omega),show k-(r+h)=k-r-h by omega,show r+h-r=h by omega]
    ring
  rw [sum_congr rfl hEq,hQ]

theorem free_matrix (u m:ℕ→ℕ)(K D r lo:ℕ)
    (hU:Antitone u)(hM:∀i,r ≤ i → m i≤lo)(k:Fin D):
    (Imatrix u m K D).mulVec (fun j=>Ventry u K r lo j.val) k =
      if r≤k.val then (-1:ℚ)^(k.val-r)*
        (Fintype.card (Survivor (fun i=>u (r+i)) (fun i=>m (r+i)) lo (k.val-r) K):ℚ) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  change (∑ j:Fin D,Ientry u m K k.val j.val*Ventry u K r lo j.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun h=>Ientry u m K k.val h*Ventry u K r lo h)]
  by_cases hrk:r≤k.val
  · rw [ite_eq_left hrk]
    have hsub:Icc r k.val⊆range D:=fun h hh=>mem_range.mpr ((mem_Icc.mp hh).2.trans_lt k.isLt)
    rw [←sum_subset hsub]
    · exact free_convolution u m K r lo k.val hU hM hrk
    · intro h hr hn
      by_cases hh:r≤h
      · have hk:¬h≤k.val:=fun hp=>hn (mem_Icc.mpr ⟨hh,hp⟩)
        simp [Ientry,hk]
      · simp [Ventry,hh]
  · rw [ite_eq_right hrk]
    apply sum_eq_zero
    intro h hh
    by_cases hk:h≤k.val
    · have hr:¬r≤h:=by omega
      simp [Ventry,hr]
    · simp [Ientry,hk]

theorem sign_square (n:ℕ):(-1:ℚ)^n*(-1:ℚ)^n=1 := by
  rw [←pow_add,show n+n=2*n by omega,pow_mul]
  norm_num

theorem free_R_sum (u m:ℕ→ℕ)(K D r lo:ℕ)
    (hU:Antitone u)(hM:∀i,r ≤ i → m i≤lo):
    ∑ i:Fin D,(Rvector u m K r D i)*Ventry u K r lo i.val =
      ∑k:Fin D, if r≤k.val then (Fintype.card (Survivor (fun i=>u (r+i))
          (fun i=>m (r+i)) lo (k.val-r) K):ℚ) else 0 := by
  change dotProduct (Rvector u m K r D) (fun i=>Ventry u K r lo i.val)=_
  rw [Rvector,← Matrix.dotProduct_mulVec]
  unfold dotProduct
  apply sum_congr rfl
  intro k hk
  rw [free_matrix u m K D r lo hU hM]
  unfold target
  by_cases h:r≤k.val
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,←mul_assoc,sign_square,one_mul]
  · simp [h]

#print axioms free_R_sum
end
end FMPInverse
