/- Exact AP line payment, repurposing the previously verified
   finite wide-line arithmetic rather than the old polylog repair. -/
module
public import SecondMaxNoIntervals

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior
open scoped Classical

namespace APModels
variable {n c : ℕ} {A : Finset (Finset ℕ)} (M : APModels n c A)

/-- A primitive positive pair covered by the line belongs to its positive
axis lift. This is a literal coordinate identity, not an abstraction. -/
lemma positive_line_pair_axis {d u v : ℕ} (hu : c<u) (huv : u<v)
    (hP : ({u,v}:Finset ℕ)∈M.linePairs d) :
    ({u,v}:Finset ℕ)∈M.positiveAxisLift d := by
  classical
  obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hP
  obtain ⟨S,hSd,hp⟩ := M.pool_witness hq
  have hd := hSd ▸ M.step_pos S
  have hm : IsCenteredModel c d (M.cell S) S.val := by simpa only [hSd] using M.model S
  have hmatch := liftPair_spec hd hm hp
  have hsort := sorted_pair_finset_injective hmatch.2.2.1 huv heq
  have huq : (liftPair c d q).1=u := congrArg Prod.fst hsort
  have hvq : (liftPair c d q).2=v := congrArg Prod.snd hsort
  have h1 := (centered_point_mem hm (primitive_pair_coordinates hp).1).2
  have h2 := (centered_point_mem hm (primitive_pair_coordinates hp).2).2
  change (((liftPair c d q).1):ℤ)=c+(d:ℤ)*q.1 at h1
  change (((liftPair c d q).2):ℤ)=c+(d:ℤ)*q.2 at h2
  rw [huq] at h1
  rw [hvq] at h2
  have hdZ : (0:ℤ)<d := by exact_mod_cast hd
  have hq1 : 0<q.1 := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hdZ.le (le_of_not_gt hn)
    omega
  have hq2 : 0<q.2 := hq1.trans hp.2.1
  let x := q.1.toNat
  let y := q.2.toNat
  have hxZ : (x:ℤ)=q.1 := Int.toNat_of_nonneg hq1.le
  have hyZ : (y:ℤ)=q.2 := Int.toNat_of_nonneg hq2.le
  have hx : 1≤x := by omega
  have hxy : x<y := by have := hp.2.1;omega
  have hy3 : 3≤y := by
    by_contra hn
    have hry : y=2 := by omega
    have hrx : x=1 := by omega
    have hbad := hp.2.2.2.2.2.2
    exact hbad (Or.inl (by omega))
  have hmax := (M.cell_bounds d (M.cell S) (M.mem_cells_iff.mpr ⟨S,hSd,rfl⟩)).2
  have hqR := hp.2.2.1
  have hyX : y≤M.rightMax d := by omega
  have hcop := hp.2.2.2.2.2.1
  have hnx : q.1.natAbs=x := by
    have hh := Int.natAbs_of_nonneg hq1.le
    omega
  have hny : q.2.natAbs=y := by
    have hh := Int.natAbs_of_nonneg hq2.le
    omega
  have hcop' : x.Coprime y := by
    rw [←hnx,←hny]
    exact hcop
  have haxis : (x,y)∈axisPairs (M.rightMax d) := mem_axisPairs.mpr ⟨hx,hxy,hy3,hyX,hcop'⟩
  have hxu : c+d*x=u := by
    have hh : ((c:ℤ)+(d:ℤ)*(x:ℤ))=(u:ℤ) := by rw [hxZ,h1]
    exact_mod_cast hh
  have hyv : c+d*y=v := by
    have hh : ((c:ℤ)+(d:ℤ)*(y:ℤ))=(v:ℤ) := by rw [hyZ,h2]
    exact_mod_cast hh
  exact Finset.mem_image.mpr ⟨(x,y),haxis,by simp only [hxu,hyv]⟩

theorem wide_line_exact_charge {d a b : ℕ} {J H : Finset (Finset ℕ)}
    (hc : c∈Icc 1 n) (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hd : 0<d) (hsize : 200*max 1 (exteriorWidth n c a b)≤n)
    (hsub : ∀ S∈A,S⊆Icc 1 n) (hcore : ∀ T∈J,Icc a b⊆T)
    (hH : H⊆crossMissingPairs n c a b J)
    (hov : ¬Disjoint (M.linePairs d) H) :
    (M.lineMembers d).card+(M.linePairs d∩H).card≤(M.linePairs d).card := by
  classical
  have hov' : ¬Disjoint (M.linePairs d) (pairLayer c d (crossMissingPairs n c a b J)) := by
    obtain ⟨Q,hQP,hQH⟩ := Finset.not_disjoint_iff.mp hov
    exact Finset.not_disjoint_iff.mpr ⟨Q,hQP,
      Finset.mem_filter.mpr ⟨hH hQH,M.linePair_step hQP⟩⟩
  obtain ⟨hds,hwide⟩ := M.crossOverlap_wide hc hca hab hbn hov'
  let s := exteriorWidth n c a b
  let X := M.rightMax d
  change d≤s at hds
  change n-s≤d*X at hwide
  change 200*max 1 s≤n at hsize
  let L := M.leftMax d
  let T := M.positiveAxisLift d
  let C := (T∩missingPairs n c J).card
  have hX : 100≤X := by
    by_contra hlt
    have hp := Nat.mul_le_mul (show d≤max 1 s from hds.trans (le_max_right _ _))
      (show X≤99 by omega)
    have hss : s≤max 1 s := le_max_right _ _
    omega
  have hratioN : 100*s≤d*X := by
    have hss : s≤max 1 s := le_max_right _ _
    omega
  have hratio : (s:ℝ)/(d:ℝ)≤(X:ℝ)/100 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr
    have hh : 100*(s:ℝ)≤(d:ℝ)*X := by exact_mod_cast hratioN
    linarith
  have hLratio : (L:ℝ)≤(X:ℝ)/100 := by
    have hLd := (Nat.le_div_iff_mul_le hd).mp (M.maxima_sharp hsub hd).1
    have hcs : c-1≤s := by unfold s exteriorWidth;omega
    have hLr : (L:ℝ)≤(s:ℝ)/(d:ℝ) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
      exact_mod_cast hLd.trans hcs
    linarith
  have htail : ((a-c-1:ℕ):ℝ)/(d:ℝ)+((n-b:ℕ):ℝ)/(d:ℝ)+2≤(X:ℝ)/100+2 := by
    have hsum : (a-c-1)+(n-b)≤s := by unfold s exteriorWidth;omega
    have hsumr : ((a-c-1:ℕ):ℝ)+((n-b:ℕ):ℝ)≤s := by exact_mod_cast hsum
    have hh := div_le_div_of_nonneg_right hsumr (by positivity : (0:ℝ)≤d)
    rw [add_div] at hh
    linarith
  have hne : (M.cells d).Nonempty := by
    by_contra hnot
    have he := Finset.not_nonempty_iff_eq_empty.mp hnot
    have : X=0 := by simp [X,rightMax,he]
    omega
  have hTsub : T⊆M.linePairs d := M.positiveAxisLift_subset hne
  have hC := M.positiveAxis_collision hca hab hbn hd hsub hcore
  have hTlower := M.positiveAxisLift_lower hd
  have hD : ((M.lineMembers d).card:ℝ)≤((L:ℝ)+1)*((X:ℝ)+1) := by
    exact_mod_cast M.lineMembers_rect d
  have hpayment := wide_line_budget_arithmetic
    (X:=(X:ℝ)) (L:=(L:ℝ))
    (T:=((a-c-1:ℕ):ℝ)/(d:ℝ)+((n-b:ℕ):ℝ)/(d:ℝ)+2)
    (D:=(M.lineMembers d).card) (P:=T.card) (C:=C)
    (by exact_mod_cast hX) (by positivity) hLratio (by positivity) htail hD hTlower hC
  have hcoll : M.linePairs d∩H⊆T∩missingPairs n c J := by
    intro Q hQ
    obtain ⟨hQP,hQH⟩ := Finset.mem_inter.mp hQ
    obtain ⟨hQM,u,v,hcu,hua,hbv,hvn,he⟩ := Finset.mem_filter.mp (hH hQH)
    subst Q
    exact Finset.mem_inter.mpr ⟨M.positive_line_pair_axis hcu (by omega) hQP,hQM⟩
  have hCcard := Finset.card_le_card hcoll
  have hPcard := Finset.card_le_card hTsub
  have hCr : ((M.linePairs d∩H).card:ℝ)≤C := by exact_mod_cast hCcard
  have hPr : (T.card:ℝ)≤(M.linePairs d).card := by exact_mod_cast hPcard
  have hfin : (M.lineMembers d).card+((M.linePairs d∩H).card:ℝ)≤(M.linePairs d).card := by
    linarith only [hpayment,hCr,hPr,sq_nonneg (X:ℝ)]
  exact_mod_cast hfin

theorem total_positive_line_charge {a b : ℕ} {J H : Finset (Finset ℕ)}
    (hc : c∈Icc 1 n) (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hsize : 200*max 1 (exteriorWidth n c a b)≤n)
    (hsub : ∀ S∈A,S⊆Icc 1 n) (hcore : ∀ T∈J,Icc a b⊆T)
    (hH : H⊆crossMissingPairs n c a b J) :
    A.card+(M.totalPairs∩H).card≤M.totalPairs.card+M.positiveLines.card := by
  classical
  let I := Icc 1 n
  have hline : ∀ d∈I,(M.lineMembers d).card+(M.linePairs d∩H).card≤
      (M.linePairs d).card+(if d∈M.positiveLines then 1 else 0) := by
    intro d hd
    by_cases hov : Disjoint (M.linePairs d) H
    · have hcard : (M.linePairs d∩H).card=0 := by rw [Finset.disjoint_iff_inter_eq_empty.mp hov];simp
      rw [hcard,add_zero]
      by_cases hp : d∈M.positiveLines
      · rw [if_pos hp]
        have h := M.line_defect d
        split at h <;> omega
      · rw [if_neg hp]
        have hh : ¬(M.linePairs d).card<(M.lineMembers d).card :=
          fun hh=>hp (Finset.mem_filter.mpr ⟨hd,hh⟩)
        omega
    · have hh := M.wide_line_exact_charge hc hca hab hbn (Finset.mem_Icc.mp hd).1
        hsize hsub hcore hH hov
      omega
  have hsum := Finset.sum_le_sum hline
  have hI : M.totalPairs∩H=I.biUnion (fun d=>M.linePairs d∩H) := by
    ext Q
    simp [I,totalPairs,Finset.mem_inter,Finset.mem_biUnion]
    tauto
  have hcardI : (M.totalPairs∩H).card=∑ d∈I,(M.linePairs d∩H).card := by
    rw [hI]
    apply Finset.card_biUnion
    intro d hd e he hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (M.linePairs_disjoint hne))
  have hboole : (∑ d∈I,if d∈M.positiveLines then 1 else 0)=M.positiveLines.card := by
    rw [Finset.sum_boole]
    have hh : I.filter (fun d=>d∈M.positiveLines)=M.positiveLines := by
      ext d
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp (fun hd=>(Finset.mem_filter.mp hd).1)
    rw [hh]
    rfl
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←hcardI,←M.totalPairs_card,hboole,
    M.lineMembers_sum_card] at hsum
  exact hsum

end APModels
end Erdos272Eventual
