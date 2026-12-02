module
public import FMPFixedCount

@[expose] public section
open Finset Polynomial FMP FMPAlgebra
namespace FMPInverse
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

theorem fixedCount_sum (L M:ℕ→ℕ)(r n i:ℕ)(hi:i < r)(hn:r+2≤n)
    (hL:Antitone L)(hM:∀a < r,0<M a):
    fixedCount L M r n i =
      ∑j:Fin (L (r+1)),Fintype.card (PrefixFiber L M r (j.val+1) i)*
        (tailFam L r n (j.val+1)).card := by
  unfold fixedCount
  have he : ∀k∈Ico r (n-1),Fintype.card (FixedDesc L M r i k) =
      ∑j:Fin (L (r+1)),Fintype.card (PrefixFiber L M r (j.val+1) i)*
        Fintype.card (TailFiber L r n (j.val+1) (k-r)) := by
    intro k hk
    rw [Fintype.card_congr (fixedEquiv L M r n i k hi (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 hL hM),
      Fintype.card_sigma]
    simp only [Fintype.card_prod]
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [←mul_sum]
  congr 1
  have hRange:Ico r (n-1)=(range (n-(r+2)+1)).image (fun k=>r+k) := by
    ext k
    simp only [mem_Ico,mem_image,mem_range]
    constructor
    · intro hk
      exact ⟨k-r,by omega,by omega⟩
    · rintro ⟨l,hl,rfl⟩
      omega
  rw [hRange,sum_image (by intro a _ b _ h;dsimp at h;omega)]
  simp only [Nat.add_sub_cancel_left]
  exact tailFiber_sum L r n (j.val+1)

theorem prefixFiber_card (L M:ℕ→ℕ)(r j i:ℕ):
    Fintype.card (PrefixFiber L M r j i) =
      ((prefixFam L M r j).filter (fun p=>p.1-1=i)).card := by
  classical
  rw [←Fintype.card_coe]
  apply Fintype.card_congr
  exact {
    toFun:=fun A=>⟨(i+1,A.val),mem_filter.mpr ⟨A.property,by omega⟩⟩
    invFun:=fun p=>⟨p.val.2,by
      have hh:=mem_filter.mp p.property
      have hp:1≤p.val.1:=(prefix_bounds L M r j p.val hh.1).1
      have he:p.val.1=i+1:=by omega
      exact (show (i+1,p.val.2)=p.val by rw [←he]) ▸ hh.1⟩
    left_inv:=fun _=>rfl
    right_inv:=fun p=>Subtype.ext (by
      have hh:=mem_filter.mp p.property
      have hp:1≤p.val.1:=(prefix_bounds L M r j p.val hh.1).1
      have he:p.val.1=i+1:=by omega
      exact Prod.ext he.symm rfl) }

def fixedWeight (L:ℕ→ℕ)(r i:ℕ)(x:ℝ):ℝ :=
    x^(L (i+1)-1-(r-i-1))*(1-x)^(r-i-1)

theorem prefix_weight_sum (L M:ℕ→ℕ)(r j:ℕ)(x:ℝ):
    (∑ i∈range r,(Fintype.card (PrefixFiber L M r j i):ℝ)*fixedWeight L r i x) =
      ∑p∈prefixFam L M r j,x^(L p.1-(r-p.1)-1)*(1-x)^(r-p.1) := by
  simp_rw [prefixFiber_card]
  have hm : ∀p∈prefixFam L M r j,p.1-1∈range r := by
    intro p hp
    have hb:=prefix_bounds L M r j p hp
    exact mem_range.mpr (by omega)
  have hs := sum_fiberwise_of_maps_to hm (fun p=>x^(L p.1-(r-p.1)-1)*(1-x)^(r-p.1))
  rw [←hs]
  apply sum_congr rfl
  intro i hi
  have he: ∀p∈(prefixFam L M r j).filter (fun p=>p.1-1=i),
      x^(L p.1-(r-p.1)-1)*(1-x)^(r-p.1)=fixedWeight L r i x := by
    intro p hp
    have hh:=mem_filter.mp hp
    have hb:=prefix_bounds L M r j p hh.1
    have hP:p.1=i+1:=by omega
    unfold fixedWeight
    rw [hP,show r-(i+1)=r-i-1 by omega,show L (i+1)-(r-i-1)-1=L (i+1)-1-(r-i-1) by omega]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem realEval_neg (P:ℚ[X])(x:ℝ):realEval (-P) x=-realEval P x := by simp [realEval]

theorem fixedPolynomial_eval (L M:ℕ→ℕ)(r n:ℕ)(hL:Antitone L)(hn:r+2≤n)
    (hpos:∀a<n,0<L a)(hM:∀a < r,0<M a)(hsize:∀i < r,r-i-1≤L (i+1)-1)(x:ℝ):
    realEval (fixedPolynomial L M r n) x = -fixedTail L M r n x := by
  rw [fixedPolynomial_sum L M r n hpos hsize,realEval_neg,realEval_sum]
  congr 1
  have he:∀i:Fin (n-1),
      realEval (if i.val<r then C (fixedCount L M r n i.val:ℚ)*
        (X^(L (i.val+1)-1-(r-i.val-1))*(1-X:ℚ[X])^(r-i.val-1)) else 0) x =
      if i.val<r then (fixedCount L M r n i.val:ℝ)*fixedWeight L r i.val x else 0 := by
    intro i
    by_cases hi:i.val<r
    · rw [ite_eq_left hi,ite_eq_left hi]
      simp only [realEval_mul,realEval_C,realEval_pow,realEval_X,realEval_sub,realEval_one,
        Rat.cast_natCast,fixedWeight]
    · simp [hi,realEval]
  rw [sum_congr rfl (fun i _=>he i)]
  rw [Fin.sum_univ_eq_sum_range (fun i=> if i < r then (fixedCount L M r n i:ℝ)*fixedWeight L r i x else 0)]
  rw [←sum_subset (show range r⊆range (n-1) by intro i hi;exact mem_range.mpr (by have:=mem_range.mp hi;omega))]
  · have hh:∀i∈range r,(if i < r then (fixedCount L M r n i:ℝ)*fixedWeight L r i x else 0)=
      (∑j:Fin (L (r+1)),(Fintype.card (PrefixFiber L M r (j.val+1) i):ℝ)*
        ((tailFam L r n (j.val+1)).card:ℝ))*fixedWeight L r i x := by
      intro i hi
      rw [ite_eq_left (mem_range.mp hi),fixedCount_sum L M r n i (mem_range.mp hi) hn hL hM]
      push_cast
      rfl
    rw [sum_congr rfl hh]
    simp_rw [sum_mul]
    rw [sum_comm]
    unfold fixedTail
    rw [← Fin.sum_univ_eq_sum_range (fun j=>((tailFam L r n (j+1)).card:ℝ)*
      ∑p∈prefixFam L M r (j+1),x^(L p.1-(r-p.1)-1)*(1-x)^(r-p.1))]
    apply sum_congr rfl
    intro j hj
    rw [←prefix_weight_sum L M r (j.val+1) x,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  · intro i hi hn
    have hh : ¬i < r := fun h=>hn (mem_range.mpr h)
    simp [hh]

#print axioms fixedPolynomial_eval
end
end FMPInverse
