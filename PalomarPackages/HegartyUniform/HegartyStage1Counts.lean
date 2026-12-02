module

public import HegartyInitialCounts
@[expose] public section

open Finset HegartyStabilityComb HegartyInitialCounts
namespace HegartyStage1Counts

theorem card_parts (X : Finset ℤ) (n : ℤ) (hX : ∀ x∈X,1≤x ∧ x≤n) :
    (X.card:ℤ)=lc X n+mc X n+qc X n+tc X n := by
  let A:=X∩L n
  let B:=X∩M n
  let C:=X∩Q n
  let D:=X∩T n
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp [A,B,L,M] at hx hx'
    omega
  have hABC : Disjoint (A∪B) C := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [A,B,C,L,M,Q,Finset.mem_union,Finset.mem_inter,Finset.mem_Icc] at hx hx'
    rcases hx with h|h <;> omega
  have hABCD : Disjoint (A∪B∪C) D := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [A,B,C,D,L,M,Q,T,Finset.mem_union,Finset.mem_inter,Finset.mem_Icc] at hx hx'
    rcases hx with (h|h)|h <;> omega
  have hEq : A∪B∪C∪D=X := by
    ext x
    by_cases hx : x∈X
    · have hxx:=hX x hx
      simp only [A,B,C,D,L,M,Q,T,Finset.mem_union,Finset.mem_inter,Finset.mem_Icc,hx,true_and,iff_true]
      omega
    · simp [A,B,C,D,hx]
  have hcards : (A∪B∪C∪D).card=A.card+B.card+C.card+D.card := by
    rw [Finset.card_union_of_disjoint hABCD,Finset.card_union_of_disjoint hABC,Finset.card_union_of_disjoint hAB]
  rw [hEq] at hcards
  change (X.card:ℤ)=(A.card:ℤ)+B.card+C.card+D.card
  omega

def gamma (P : Finset ℤ) (n a : ℤ) : ℤ := ((T n\P).filter (fun z=>n-a<z)).card

theorem middle_bound_gamma (P : Finset ℤ) (n a : ℤ) (hn : 0≤n) (hf : FourFree P)
    (ha : a∈P∩M n) (hmin : ∀ z∈P∩M n,a≤z) :
    32*mc P n≤8*(gc P n-gamma P n a)+max 0 (4*n-24*a)+1000000 := by
  have h := middle_tradeoff n P (P∩M n) hn hf (by intro x hx; exact hx) a ha hmin
  have hc := Finset.card_filter_add_card_filter_not (s:=T n\P) (fun z=> n-a<z)
  have he : ((T n\P).filter (fun z=> ¬n-a<z))=((T n\P).filter (fun z=>z≤n-a)) := by
    ext z
    simp
  rw [he] at hc
  unfold gamma gc mc
  omega

theorem initial_bounds (P N : Finset ℤ) (n a : ℤ) (hn : 0≤n)
    (hP : ∀ x∈P,1≤x ∧ x≤n) (hN : ∀ x∈N,1≤x ∧ x≤n)
    (hf : FourFree (signed P N))
    (hPR : FullResidues (P∩T n)) (hNR : FullResidues (N∩T n))
    (hMzero : mc N n=0) (ha : a∈P∩M n) (hmin : ∀z∈P∩M n,a≤z)
    (hsize : 33*n-128 ≤ 32*((P.card:ℤ)+N.card)) :
    8*(gc P n+gc N n)+n-1000000≤32*mc P n ∧
    gc P n+gc N n-1000000≤4*(lc P n+lc N n) ∧
    gc P n-1000000≤2*qc P n := by
  have hpl := card_parts P n hP
  have hnl := card_parts N n hN
  have htgP := count_tg P n hn
  have htgN := count_tg N n hn
  have hqlP := q_tradeoff P n hn (own_free hf) hPR
  have hqlN := q_tradeoff N n hn (own_free (swap_free hf)) hNR
  have hll := l_tradeoff P N n hn hf hPR hNR
  have hum := middle_tradeoff n P (P∩M n) hn (own_free hf) (by intro x hx;exact hx) a ha hmin
  have hF := Finset.card_filter_le (T n\P) (fun z=>z≤n-a)
  have hA := Finset.mem_Icc.mp (Finset.mem_inter.mp ha).2
  change 4*mc P n≤(((T n\P).filter (fun z=>z≤n-a)).card:ℤ)+24576+max (n/2-3*a) 0 at hum
  have hF' : (((T n\P).filter (fun z=>z≤n-a)).card:ℤ)≤gc P n := by
    unfold gc
    exact_mod_cast hF
  have hmax : 8*max (n/2-3*a) 0≤n := by omega
  have hmup : 32*mc P n≤8*gc P n+n+196608 := by omega
  have htcap : tc P n+tc N n≤n+1-gc P n-gc N n := by omega
  have hgP : 0≤gc P n := Int.natCast_nonneg _
  have hgN : 0≤gc N n := Int.natCast_nonneg _
  refine ⟨?_,?_,?_⟩
  · linarith only [hsize,hpl,hnl,hMzero,htcap,hll,hqlP,hqlN]
  · linarith only [hsize,hpl,hnl,hMzero,htcap,hmup,hqlP,hqlN,hgN]
  · linarith only [hsize,hpl,hnl,hMzero,htcap,hmup,hll,hqlN,hgN]

def gap1 (P : Finset ℤ) (n s1 : ℤ) : ℤ := ((T n\P).filter (fun z=>z<s1)).card
def gap2 (P : Finset ℤ) (n s1 s2 : ℤ) : ℤ :=
  ((T n\P).filter (fun z=>s1<z ∧ z<s2)).card
def gap3 (P : Finset ℤ) (n s2 : ℤ) : ℤ := ((T n\P).filter (fun z=>s2<z)).card

theorem gap_split (P : Finset ℤ) (n s1 s2 : ℤ) (h1 : s1∈P∩T n) (h2 : s2∈P∩T n)
    (hs : s1≤s2) :
    gc P n=gap1 P n s1+gap2 P n s1 s2+gap3 P n s2 := by
  let U:=T n\P
  let A:=U.filter (fun z=>z<s1)
  let B:=U.filter (fun z=>s1<z ∧ z<s2)
  let C:=U.filter (fun z=>s2<z)
  have hab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp [A,B] at hz hz'
    omega
  have habc : Disjoint (A∪B) C := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [A,B,C,Finset.mem_union,Finset.mem_filter] at hz hz'
    rcases hz with h|h <;> omega
  have he : A∪B∪C=U := by
    ext z
    by_cases hz : z∈U
    · have h1' : z≠s1 := by intro e; subst z; exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp h1).1
      have h2' : z≠s2 := by intro e; subst z; exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp h2).1
      simp only [A,B,C,Finset.mem_union,Finset.mem_filter,hz,true_and,iff_true]
      omega
    · simp [A,B,C,hz]
  have hc : (A∪B∪C).card=A.card+B.card+C.card := by
    rw [Finset.card_union_of_disjoint habc,Finset.card_union_of_disjoint hab]
  rw [he] at hc
  change (U.card:ℤ)=(A.card:ℤ)+B.card+C.card
  omega

theorem gap1_exact (P : Finset ℤ) (n s1 : ℤ) (h1 : s1∈P∩T n)
    (hmin : ∀z∈P∩T n,s1≤z) :
    gap1 P n s1=s1-n/2-1 := by
  have h1t := Finset.mem_Icc.mp (Finset.mem_inter.mp h1).2
  have he : (T n\P).filter (fun z=>z<s1)=Icc (n/2+1) (s1-1) := by
    ext z
    simp only [T,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_Icc]
    constructor
    · intro hz
      omega
    · intro hz
      have hzn : z∉P := by
        intro hzP
        have hz' : z∈P∩T n := Finset.mem_inter.mpr ⟨hzP,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
        have := hmin z hz'
        omega
      exact ⟨⟨⟨by omega,by omega⟩,hzn⟩,by omega⟩
  unfold gap1
  rw [he, Int.card_Icc_of_le (a:=n/2+1) (b:=s1-1) (by omega)]
  omega

theorem gap3_exact (P : Finset ℤ) (n s2 : ℤ) (h2 : s2∈P∩T n)
    (hmax : ∀z∈P∩T n,z≤s2) :
    gap3 P n s2=n-s2 := by
  have h2t := Finset.mem_Icc.mp (Finset.mem_inter.mp h2).2
  have he : (T n\P).filter (fun z=>s2<z)=Icc (s2+1) n := by
    ext z
    simp only [T,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_Icc]
    constructor
    · intro hz; omega
    · intro hz
      have hzn : z∉P := by
        intro hzP
        have hz' : z∈P∩T n := Finset.mem_inter.mpr ⟨hzP,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
        have := hmax z hz'
        omega
      exact ⟨⟨⟨by omega,by omega⟩,hzn⟩,by omega⟩
  unfold gap3
  rw [he, Int.card_Icc_of_le (a:=s2+1) (b:=n) (by omega)]
  omega

theorem gamma_above (P : Finset ℤ) (n a s2 : ℤ) (_hn : 0≤n) (ha : a∈M n)
    (h2 : s2∈P∩T n) (hmax : ∀ z∈P∩T n,z≤s2)
    (hgap : 16*gc P n≤n) (hnpos : 0<n) :
    gap3 P n s2≤gamma P n a := by
  have hga := gap3_exact P n s2 h2 hmax
  have hgc := Finset.card_filter_le (T n\P) (fun z=>s2<z)
  have ham := Finset.mem_Icc.mp ha
  unfold gap3 gc at *
  have hsa : n-a≤s2 := by omega
  have hsub : ((T n\P).filter (fun z=>s2<z))⊆((T n\P).filter (fun z=>n-a<z)) := by
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1,by omega⟩
  have hh := Finset.card_le_card hsub
  unfold gamma
  omega

#print axioms initial_bounds
#print axioms gap_split
#print axioms gamma_above
end HegartyStage1Counts
