module
public import FMPActualPolynomial
public import FMPFreeCount
public import FMPLinearCofactor
@[expose] public section
namespace FMPShifted
open FMPPolyExterior FMPAlgebra FMPInverse Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def Lbar (S:Shape) (i:ℕ):ℕ := if i<S.n then S.L i else 0

theorem Lbar_in (S:Shape) {i:ℕ} (hi:i<S.n):Lbar S i=S.L i:=by simp [Lbar,hi]

theorem Lbar_anti (S:Shape):Antitone (Lbar S):=by
  intro i j hij
  by_cases hj:j<S.n
  · rw [Lbar_in S hj,Lbar_in S (lt_of_le_of_lt hij hj)]
    rcases eq_or_lt_of_le hij with he|hlt
    · simp [he]
    · exact (S.outer_strict i j hlt hj).le
  · simp [Lbar,hj]

theorem mM_anti (S:Shape):Antitone (mM S.M S.r):=by
  intro i j hij
  by_cases hj:j<S.r
  · have hi:=lt_of_le_of_lt hij hj
    simp only [mM,ite_eq_left hi,ite_eq_left hj]
    rcases eq_or_lt_of_le hij with he|hlt
    · simp [he]
    · exact (S.inner_strict i j hlt hj).le
  · unfold mM
    rw [ite_eq_right hj]
    by_cases hi:i<S.r
    · rw [ite_eq_left hi]
      exact S.inner_pos i hi
    · rw [ite_eq_right hi]

def mEntry (S:Shape) (i j:ℕ):ℚ :=
  if mM S.M S.r j≤S.L i then
    (chooseP ((S.L i:ℤ)-(mM S.M S.r j:ℤ)+(i:ℤ)-(j:ℤ)-1) (S.L i-mM S.M S.r j)).eval 0
  else 0

theorem mEntry_fixed (S:Shape) (i j:ℕ)(hj:j<S.r):
    mEntry S i j=(fixedEntryP S i j).eval 0:=by
  unfold mEntry fixedEntryP mM
  rw [ite_eq_left hj]
  by_cases h:S.M j≤S.L i
  · rw [ite_eq_left h,ite_eq_left h]
    congr 2
    ring
  · simp [h]

theorem mEntry_free (S:Shape) (i:Fin S.n) (j:ℕ) (hj:S.r≤j)(hjn:j+1<S.n):
    mEntry S i.val j=freeCol S (S.n-2-j) i := by
  unfold mEntry mM
  rw [ite_eq_right (not_lt.mpr hj),ite_eq_left (show 1≤S.L i.val from S.outer_pos i.val i.isLt)]
  unfold freeCol freeEntryP
  rw [chooseP_eval,chooseP_eval]
  congr 1
  push_cast
  have h:S.n-2-j+j+2=S.n:=by omega
  exact_mod_cast (show (0:ℤ)+((S.L i.val:ℤ)-1+(i.val:ℤ)-(j:ℤ)-1) =
    ((S.n-2-j:ℕ):ℤ)+((S.L i.val:ℤ)+(i.val:ℤ)-(S.n:ℤ)) by omega)

theorem mEntry_zero (S:Shape) {i j:ℕ} (_hi:i<S.n) (hj:j+1<S.n) (hij:i≤j):
    mEntry S i j=0 := by
  unfold mEntry
  let m:=mM S.M S.r j
  by_cases hm:m≤S.L i
  · rw [ite_eq_left hm,chooseP_eval,zero_add]
    have hjn:j<S.n:=by omega
    have hml:m<S.L j:=by
      unfold m mM
      by_cases hjr:j<S.r
      · rw [ite_eq_left hjr];exact S.nonempty j hjn
      · rw [ite_eq_right hjr];have h1:=S.outer_pos (j+1) hj
        have h2:=S.outer_strict j (j+1) (by omega) hj
        omega
    have hs:S.L j+j≤S.L i+i:=by
      have hh:=S.outer_endpoint_mono i j hij hjn
      omega
    have hnonneg : 0≤(S.L i:ℤ)-(m:ℤ)+(i:ℤ)-(j:ℤ)-1 := by omega
    let a:ℕ:=Int.toNat ((S.L i:ℤ)-(m:ℤ)+(i:ℤ)-(j:ℤ)-1)
    have ha:((a:ℕ):ℤ)=(S.L i:ℤ)-(m:ℤ)+(i:ℤ)-(j:ℤ)-1:=Int.toNat_of_nonneg hnonneg
    have halt:a<S.L i-m:=by omega
    rw [←ha]
    push_cast
    rw [Ring.choose_natCast,Nat.choose_eq_zero_of_lt halt]
    rfl
  · rw [ite_eq_right hm]

theorem mEntry_lower (S:Shape) (k j:Fin (S.n-1)):
    mEntry S (k.val+1) j.val =
      Hentry (uL (Lbar S)) (mM S.M S.r) (Lbar S 0+1) k.val j.val := by
  have hk:k.val+1<S.n:=by have h:=k.isLt;omega
  have hj:j.val+1<S.n:=by have h:=j.isLt;omega
  have h0:0<S.n:=by omega
  unfold Hentry uL
  rw [Lbar_in S hk,Lbar_in S h0]
  by_cases hle:j.val≤k.val
  · rw [ite_eq_left hle]
    have hK:S.L (k.val+1)<S.L 0+1:=by
      have hh:=S.outer_strict 0 (k.val+1) (by omega) hk
      omega
    rw [card_weakSeq _ _ _ _ hK]
    unfold mEntry
    let m:=mM S.M S.r j.val
    by_cases hm:m≤S.L (k.val+1)
    · rw [ite_eq_left hm,ite_eq_left hm,chooseP_eval,zero_add]
      have harg:((S.L (k.val+1)-m+(k.val-j.val):ℕ):ℤ)=
        (S.L (k.val+1):ℤ)-(m:ℤ)+(↑(k.val+1):ℤ)-(j.val:ℤ)-1:=by omega
      rw [←harg]
      have hcast : ((↑((S.L (k.val+1)-m+(k.val-j.val):ℕ):ℤ):ℚ)) =
          ((S.L (k.val+1)-m+(k.val-j.val):ℕ):ℚ) := by norm_cast
      rw [hcast,Ring.choose_natCast]
      congr 1
      change (S.L (k.val+1)-m+(k.val-j.val)).choose (S.L (k.val+1)-m) =
        (S.L (k.val+1)-m+(k.val-j.val)).choose (k.val-j.val)
      have hh:=Nat.choose_symm (show S.L (k.val+1)-m ≤ S.L (k.val+1)-m+(k.val-j.val) by omega)
      rw [show S.L (k.val+1)-m+(k.val-j.val)-(S.L (k.val+1)-m)=k.val-j.val by omega] at hh
      exact hh.symm
    · simp [hm,m]
  · rw [ite_eq_right hle]
    exact mEntry_zero S hk hj (by omega)

theorem tailVec_entry (S:Shape) (i:Fin S.n):
    tailVec S i = FMPAlgebra.rowF S.r i.val (S.L i.val) := rfl
def constColumns (S:Shape):List (Vec S.n) :=
  (fixedPolys S).map (fun b=>evalVec b 0) ++ baseCols S

theorem constColumns_length (S:Shape) (hq:0<S.n-S.r):
    (constColumns S).length=S.n-1 := by
  simp [constColumns,fixedPolys,baseCols]
  omega

theorem constColumn_get (S:Shape) (hq:0<S.n-S.r) (j:Fin (S.n-1)) (i:Fin S.n):
    (constColumns S)[j.val]! i=mEntry S i.val j.val := by
  have hj:j.val+1<S.n:=by have h:=j.isLt;omega
  unfold constColumns
  let xs:List (Vec S.n):=(fixedPolys S).map (fun b=>evalVec b 0)
  let ys:List (Vec S.n):=baseCols S
  change (xs++ys)[j.val]! i=_
  have hx:xs.length=S.r:=by simp [xs,fixedPolys]
  have hy:ys.length=S.n-S.r-1:=by simp [ys,baseCols]
  have hn:(xs++ys).length=S.n-1:=by simp [hx,hy];omega
  rw [getElem!_pos _ _ (by rw [hn];exact j.isLt)]
  by_cases hjr:j.val<S.r
  · rw [List.getElem_append_left (by omega : j.val<xs.length)]
    have hget:xs[j.val]! = evalVec (fun i:Fin S.n=>fixedEntryP S i.val j.val) 0 := by
      have hm:xs=List.ofFn (fun k:Fin S.r=>evalVec (fun i:Fin S.n=>fixedEntryP S i.val k.val) 0) := by
        simp [xs,fixedPolys,List.map_ofFn,Function.comp_def]
      rw [hm,getElem!_pos _ _ (by simp [hjr]),List.getElem_ofFn]
    have hidx:j.val<xs.length:=by omega
    rw [getElem!_pos xs j.val hidx] at hget
    rw [hget,mEntry_fixed S i.val j.val hjr]
    rfl
  · rw [List.getElem_append_right (by omega : xs.length≤j.val)]
    have hidx:j.val-S.r<S.n-S.r-1:=by omega
    have hget:ys[j.val-S.r]! = freeCol S (S.n-2-j.val):=by
      unfold ys baseCols
      rw [getElem!_pos _ _ (by simp;omega),List.getElem_map,List.getElem_reverse,List.getElem_range]
      congr 1
      simp
      omega
    have hidx':j.val-xs.length<ys.length:=by omega
    rw [←getElem!_pos ys _ hidx',hx,hget,mEntry_free S i _ (by omega) hj]

theorem constColumn_first_zero (S:Shape) (hq:0<S.n-S.r) (i0:Fin S.n) (hi:i0.val=0)
    (v:Vec S.n) (hv:v∈constColumns S):v i0=0 :=by
  obtain ⟨j,hj,hget⟩:=List.mem_iff_getElem.mp hv
  have hn:(constColumns S).length=S.n-1:=constColumns_length S hq
  let k:Fin (S.n-1):=⟨j,by omega⟩
  have hh:=constColumn_get S hq k i0
  rw [getElem!_pos _ _ (by exact hj)] at hh
  rw [←hget]
  change (constColumns S)[k.val] i0=0
  rw [hh]
  exact mEntry_zero S i0.isLt (by have h:=k.isLt;omega) (by omega)

theorem actualH_eq (S:Shape) (hq:0<S.n-S.r) (k j:Fin (S.n-1)):
    (constColumns S)[j.val]! ⟨k.val+1,by have h:=k.isLt;omega⟩=
      Hmatrix (uL (Lbar S)) (mM S.M S.r) (Lbar S 0+1) (S.n-1) k j := by
  rw [constColumn_get S hq]
  exact mEntry_lower S k j

theorem shape_diagonal (S:Shape) (hc:S.Connected) (j:ℕ) (hj:j<S.n-1):
    mM S.M S.r j≤uL (Lbar S) j :=by
  have h:j+1<S.n:=by omega
  unfold uL
  rw [Lbar_in S h]
  unfold mM
  by_cases hjr:j<S.r
  · rw [ite_eq_left hjr]
    exact hc j h
  · rw [ite_eq_right hjr]
    exact S.outer_pos _ h

theorem shape_u_bound (S:Shape) (j:ℕ) (hj:j<S.n-1):
    uL (Lbar S) j<Lbar S 0+1 := by
  unfold uL
  rw [Lbar_in S (by omega : j+1<S.n),Lbar_in S (by omega : 0<S.n)]
  have h:=S.outer_strict 0 (j+1) (by omega) (by omega)
  omega

theorem eval_pos_ext {P Q:ℚ[X]} (h:∀ t:ℕ,0<t→P.eval (t:ℚ)=Q.eval (t:ℚ)):P=Q :=by
  apply eq_of_infinite_eval_eq
  have hinj:Function.Injective (fun t:ℕ=>((t+1:ℕ):ℚ)) := by
    intro i j hh
    change ((i+1:ℕ):ℚ)=((j+1:ℕ):ℚ) at hh
    have h : i+1=j+1 := by exact_mod_cast hh
    omega
  exact (Set.infinite_range_of_injective hinj).mono (by rintro x ⟨t,rfl⟩; exact h _ (by omega))

theorem actual_eq_poly (S:Shape) (hq:0<S.n-S.r) {P:ℚ[X]} (h:S.IsOrderPolynomial P):
    P=actualContinuation S := by
  apply eval_pos_ext
  intro t ht
  rw [actualContinuation_eval S ht hq,h t]

#print axioms actualH_eq
#print axioms actual_eq_poly

#print axioms mEntry_lower

end
end FMPShifted
