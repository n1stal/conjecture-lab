module
public import FMPFixedSplit
@[expose] public section
open Finset FMP
namespace FMPInverse
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

abbrev PrefixFiber (L M:ℕ→ℕ)(r j i:ℕ) :=
  {A:Finset ℕ // (i+1,A)∈prefixFam L M r j}

instance (L M:ℕ→ℕ)(r j i:ℕ):Finite (PrefixFiber L M r j i) := by
  apply Finite.of_injective (f:=fun A:PrefixFiber L M r j i=>
    (⟨(i+1,A.val),A.property⟩:↥(prefixFam L M r j)))
  intro A B h
  apply Subtype.ext
  exact congrArg (fun p:↥(prefixFam L M r j)=>p.val.2) h

noncomputable instance (L M:ℕ→ℕ)(r j i:ℕ):Fintype (PrefixFiber L M r j i) := Fintype.ofFinite _

theorem rankGT_lt_card (P:Finset ℕ)(v:ℕ)(hv:v∈P):rankGT P v < P.card := by
  unfold rankGT
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  refine ⟨filter_subset _ _,?_⟩
  intro he
  have hh:v∈P.filter (fun w=>v < w):=he.symm ▸ hv
  exact (lt_irrefl _) (mem_filter.mp hh).2

theorem prefixFam_mem_iff (L M:ℕ→ℕ)(r j i:ℕ)(A:Finset ℕ):
    (i+1,A)∈prefixFam L M r j ↔
      i < r ∧ M (r-1)≤j ∧ A⊆Ioc j (L 0) ∧ A.card=r-i-1 ∧
      ∀v∈A,M (i+rankGT A v)≤v ∧ v≤L (i+rankGT A v+2) := by
  classical
  unfold prefixFam
  simp only [mem_filter,mem_product,mem_Icc,mem_powerset]
  constructor
  · intro h
    refine ⟨by omega,h.2.1,h.1.2,by omega,?_⟩
    intro v hv
    have hh:=h.2.2.2 v hv
    rw [show i+1+rankGT A v-1=i+rankGT A v by omega,
      show i+1+rankGT A v+1=i+rankGT A v+2 by omega] at hh
    exact hh
  · intro h
    refine ⟨⟨⟨by omega,by omega⟩,h.2.2.1⟩,h.2.1,by omega,?_⟩
    intro v hv
    rw [show i+1+rankGT A v-1=i+rankGT A v by omega,
      show i+1+rankGT A v+1=i+rankGT A v+2 by omega]
    exact h.2.2.2.2 v hv

abbrev FixedDesc (L M:ℕ→ℕ)(r i k:ℕ) :=
  DescSet (uL L) (mM M r) i (k-i) (L 0+1)

def midVal {L M:ℕ→ℕ}{r i k:ℕ}(P:FixedDesc L M r i k)
    (hi:i < r)(hk:r≤k):ℕ :=
  (descValues P ⟨r-i-1,by omega⟩).val

theorem mid_mem {L M:ℕ→ℕ}{r i k:ℕ}(P:FixedDesc L M r i k)(hi:i < r)(hk:r≤k):
    midVal P hi hk∈P.val := orderEmbOfFin_mem _ _ _

theorem mid_rank {L M:ℕ→ℕ}{r i k:ℕ}(P:FixedDesc L M r i k)(hi:i < r)(hk:r≤k):
    rankGT P.val (midVal P hi hk)=r-i-1 := by
  have h:=rankGT_values (descValues P) (descValues_antitone P) ⟨r-i-1,by omega⟩
  rw [descValues_image] at h
  exact h

theorem mid_bounds {L M:ℕ→ℕ}{r i k:ℕ}(P:FixedDesc L M r i k)(hi:i < r)(hk:r≤k):
    M (r-1)≤midVal P hi hk ∧ midVal P hi hk≤L (r+1) := by
  have h:=P.property.2.2 _ (mid_mem P hi hk)
  rw [mid_rank P hi hk,show i+(r-i-1)=r-1 by omega] at h
  unfold mM uL at h
  rw [ite_eq_left (by omega),show r-1+1+1=r+1 by omega] at h
  exact h

def midIndex {L M:ℕ→ℕ}{r i k:ℕ}(P:FixedDesc L M r i k)(hi:i < r)(hk:r≤k)
    (hM:∀a < r,0<M a):Fin (L (r+1)) :=
  ⟨midVal P hi hk-1,by have h:=mid_bounds P hi hk; have hpos:=hM (r-1) (by omega);omega⟩

theorem midIndex_val {L M:ℕ→ℕ}{r i k:ℕ}(P:FixedDesc L M r i k)(hi:i < r)(hk:r≤k)
    (hM:∀a < r,0<M a):
    (midIndex P hi hk hM).val+1=midVal P hi hk := by
  change midVal P hi hk-1+1=midVal P hi hk
  have h:=mid_bounds P hi hk
  have hp:=hM (r-1) (by omega)
  omega

def highPart {L M:ℕ→ℕ}{r i k:ℕ}(P:FixedDesc L M r i k)(hi:i < r)(hk:r≤k)
    (hM:∀a < r,0<M a):PrefixFiber L M r ((midIndex P hi hk hM).val+1) i := by
  let j:=midVal P hi hk
  let A:=high P.val j
  have hidx: (midIndex P hi hk hM).val+1=j:=midIndex_val P hi hk hM
  refine ⟨A,(prefixFam_mem_iff L M r _ i A).mpr ?_⟩
  rw [hidx]
  have hcard:A.card=r-i-1:=mid_rank P hi hk
  refine ⟨hi,(mid_bounds P hi hk).1,?_,hcard,?_⟩
  · intro v hv
    have hh:=mem_filter.mp hv
    have hcap:=mem_range.mp (P.property.1 hh.1)
    exact mem_Ioc.mpr ⟨hh.2,by omega⟩
  · intro v hv
    have hh:=mem_filter.mp hv
    have hrank:=rankGT_high P.val j v hh.2
    have h:=P.property.2.2 v hh.1
    rw [hrank] at h
    have hlt:=rankGT_lt_card A v hv
    dsimp [A] at hlt hcard
    unfold mM uL at h
    rw [ite_eq_left (by omega)] at h
    exact h

def lowPart {L M:ℕ→ℕ}{r n i k:ℕ}(P:FixedDesc L M r i k)(hi:i < r)(hk:r≤k)
    (hkn:k < n-1)(hM:∀a < r,0<M a):
    TailFiber L r n ((midIndex P hi hk hM).val+1) (k-r) := by
  let j:=midVal P hi hk
  let B:=low P.val j
  have hidx: (midIndex P hi hk hM).val+1=j:=midIndex_val P hi hk hM
  have hmem:=mid_mem P hi hk
  have hhigh:(high P.val j).card=r-i-1:=mid_rank P hi hk
  have hlow:B.card=k-r:=by
    change (low P.val j).card=k-r
    have h:=low_card P.val j hmem
    rw [P.property.2.1,hhigh] at h
    omega
  refine ⟨⟨B,(tailFam_mem L r n _ _).mpr ?_⟩,hlow⟩
  rw [hidx]
  refine ⟨?_,by omega,?_⟩
  · intro v hv
    have hh:=mem_filter.mp hv
    have h:=P.property.2.2 v hh.1
    rw [rankGT_split_low _ _ _ hmem hv,hhigh] at h
    unfold mM at h
    rw [ite_eq_right (by omega)] at h
    exact mem_Ioo.mpr ⟨by omega,hh.2⟩
  · intro v hv
    have hh:=mem_filter.mp hv
    have h: v≤uL L (i+rankGT P.val v+1):=(P.property.2.2 v hh.1).2
    rw [rankGT_split_low _ _ _ hmem hv,hhigh] at h
    unfold uL at h
    rwa [show i+(r-i-1+1+rankGT B v)+1+1=r+2+rankGT B v by omega] at h

def splitFixed {L M:ℕ→ℕ}{r n i k:ℕ}(hi:i < r)(hk:r≤k)(hkn:k < n-1)
    (hM:∀a < r,0<M a)(P:FixedDesc L M r i k):
    Σ j:Fin (L (r+1)),PrefixFiber L M r (j.val+1) i × TailFiber L r n (j.val+1) (k-r) :=
  ⟨midIndex P hi hk hM,highPart P hi hk hM,lowPart P hi hk hkn hM⟩

def joinFixed {L M:ℕ→ℕ}{r n i k:ℕ}(hi:i < r)(hk:r≤k)
    (hL:Antitone L)(j:Fin (L (r+1)))(A:PrefixFiber L M r (j.val+1) i)
    (B:TailFiber L r n (j.val+1) (k-r)) : FixedDesc L M r i k := by
  let v:=j.val+1
  obtain ⟨_,hM,hA,hAc,hAp⟩:=(prefixFam_mem_iff L M r v i A.val).mp A.property
  obtain ⟨hB,hBc,hBp⟩:=(tailFam_mem L r n v B.val.val).mp B.val.property
  have hBcard:=B.property
  have hvL:v≤L (r+1):=by have:=j.isLt;omega
  have hvcap:v≤L 0:=hvL.trans (hL (by omega))
  have hAg:∀w∈A.val,v < w:=fun w hw=>(mem_Ioc.mp (hA hw)).1
  have hBl:∀w∈B.val.val,w < v:=fun w hw=>(mem_Ioo.mp (hB hw)).2
  refine ⟨merge v A.val B.val.val,?_,?_,?_⟩
  · intro w hw
    simp only [merge,mem_insert,mem_union] at hw
    apply mem_range.mpr
    rcases hw with rfl|hw|hw
    · omega
    · have hh:=(mem_Ioc.mp (hA hw)).2;omega
    · have hh:=hBl w hw;omega
  · rw [merge_card _ _ _ hAg hBl,hAc,hBcard]
    omega
  · intro w hw
    simp only [merge,mem_insert,mem_union] at hw
    rcases hw with rfl|hw|hw
    · rw [rankGT_merge_mid _ _ _ hAg hBl,hAc,show i+(r-i-1)=r-1 by omega]
      unfold mM uL
      rw [ite_eq_left (by omega),show r-1+1+1=r+1 by omega]
      exact ⟨hM,hvL⟩
    · rw [rankGT_merge_high _ _ _ _ hAg hBl hw]
      have hrank:=rankGT_lt_card A.val w hw
      unfold mM uL
      rw [ite_eq_left (by omega)]
      exact hAp w hw
    · rw [rankGT_merge_low _ _ _ _ hAg hBl hw,hAc]
      unfold mM uL
      rw [ite_eq_right (by omega)]
      refine ⟨by have hh:=(mem_Ioo.mp (hB hw)).1;omega,?_⟩
      rw [show i+(r-i-1+1+rankGT B.val.val w)+1+1=r+2+rankGT B.val.val w by omega]
      exact hBp w hw

theorem join_mid {L M:ℕ→ℕ}{r n i k:ℕ}(hi:i < r)(hk:r≤k)(hL:Antitone L)
    (j:Fin (L (r+1)))(A:PrefixFiber L M r (j.val+1) i)(B:TailFiber L r n (j.val+1) (k-r)):
    midVal (joinFixed hi hk hL j A B) hi hk=j.val+1 := by
  let P:=joinFixed hi hk hL j A B
  have hA:∀v∈A.val,j.val+1<v:=fun v hv=>(mem_Ioc.mp ((prefixFam_mem_iff L M r _ i A.val).mp A.property |>.2.2.1 hv)).1
  have hB:∀v∈B.val.val,v < j.val+1:=fun v hv=>(mem_Ioo.mp ((tailFam_mem L r n _ _).mp B.val.property |>.1 hv)).2
  apply rankGT_injective P.val
  · exact mid_mem P hi hk
  · exact mem_insert_self _ _
  · rw [mid_rank P hi hk]
    change r-i-1=rankGT (merge _ _ _) (j.val+1)
    rw [rankGT_merge_mid _ _ _ hA hB]
    exact ((prefixFam_mem_iff L M r _ i A.val).mp A.property).2.2.2.1.symm

abbrev FixedPieces (L M:ℕ→ℕ)(r n i k:ℕ) :=
    Σ j:Fin (L (r+1)),PrefixFiber L M r (j.val+1) i × TailFiber L r n (j.val+1) (k-r)

def forgetPieces {L M:ℕ→ℕ}{r n i k:ℕ}(z:FixedPieces L M r n i k) :
    ℕ×Finset ℕ×Finset ℕ := (z.1.val,z.2.1.val,z.2.2.val.val)

theorem forgetPieces_injective {L M:ℕ→ℕ}{r n i k:ℕ}:
    Function.Injective (forgetPieces (L:=L) (M:=M) (r:=r) (n:=n) (i:=i) (k:=k)) := by
  rintro ⟨j,A,B⟩ ⟨j',A',B'⟩ h
  have hj:j=j':=Fin.ext (congrArg Prod.fst h)
  subst j'
  have hA:A=A':=Subtype.ext (congrArg (fun t:ℕ×Finset ℕ×Finset ℕ=>t.2.1) h)
  have hB:B=B':=Subtype.ext (Subtype.ext (congrArg (fun t:ℕ×Finset ℕ×Finset ℕ=>t.2.2) h))
  subst A'
  subst B'
  rfl

def fixedEquiv (L M:ℕ→ℕ)(r n i k:ℕ)(hi:i < r)(hk:r≤k)(hkn:k < n-1)
    (hL:Antitone L)(hM:∀a < r,0<M a):
    FixedDesc L M r i k ≃
      (Σ j:Fin (L (r+1)),PrefixFiber L M r (j.val+1) i × TailFiber L r n (j.val+1) (k-r)) where
  toFun := splitFixed hi hk hkn hM
  invFun z:=joinFixed hi hk hL z.1 z.2.1 z.2.2
  left_inv P:=by
    apply Subtype.ext
    change merge ((midIndex P hi hk hM).val+1) (high P.val (midVal P hi hk)) (low P.val (midVal P hi hk))=P.val
    rw [midIndex_val,split_merge _ _ (mid_mem P hi hk)]
  right_inv z:=by
    rcases z with ⟨j,A,B⟩
    let P:=joinFixed hi hk hL j A B
    have hmid:=join_mid hi hk hL j A B
    have hidx:midIndex P hi hk hM=j:=by
      apply Fin.ext
      have he:=midIndex_val P hi hk hM
      change midVal P hi hk=j.val+1 at hmid
      omega
    have hA:∀v∈A.val,j.val+1<v:=fun v hv=>(mem_Ioc.mp ((prefixFam_mem_iff L M r _ i A.val).mp A.property |>.2.2.1 hv)).1
    have hB:∀v∈B.val.val,v < j.val+1:=fun v hv=>(mem_Ioo.mp ((tailFam_mem L r n _ _).mp B.val.property |>.1 hv)).2
    apply forgetPieces_injective
    change ((midIndex P hi hk hM).val,high P.val (midVal P hi hk),low P.val (midVal P hi hk)) =
      (j.val,A.val,B.val.val)
    rw [hidx]
    change midVal P hi hk=j.val+1 at hmid
    rw [hmid]
    change (j.val,high (merge (j.val+1) A.val B.val.val) (j.val+1),
      low (merge (j.val+1) A.val B.val.val) (j.val+1)) = _
    rw [high_merge _ _ _ hA hB,low_merge _ _ _ hA hB]

#print axioms fixedEquiv
end
end FMPInverse
