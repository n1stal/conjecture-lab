module
public import SSExtSaturation
public import SSExtWeight
public import SSExtTickets
public import SSExtStatements
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- Simonovits and Sós's asymptotic purity question: for every fixed k≥2,
every extremal k-arithmetic-intersecting family on a sufficiently long
integer interval consists only of arithmetic progressions. -/
theorem eventually_all_extremizers_are_progressions : SimonovitsSosExtremizerPurity := by
  classical
  intro k hk
  obtain ⟨C,hC⟩:=croat_bound
  obtain ⟨B,Ns,hB⟩:=extremal_deficit_small k hk
  let L:=32*C
  let M:=directionM B
  let H:=midWidth B
  have hM:1≤M := by dsimp [M,directionM];omega
  have hH:1≤H := by dsimp [H,midWidth];omega
  obtain ⟨K,hK,Nw,hW⟩:=all_step_weight M H 64 hM hH (by decide)
  obtain ⟨Nr,hNr⟩:=eventually_scale (1048576*(B+1))
  obtain ⟨Nf,hNf⟩:=eventually_scale (8*(L+1))
  obtain ⟨Nd,hNd⟩:=eventually_scale (bandScale M L)
  obtain ⟨Nk,hNk⟩:=eventually_scale (4*K*K*(4*(L+2)+B)+K+2)
  refine ⟨Ns+Nw+Nr+Nf+Nd+Nk+16,?_⟩
  intro n hn F hF
  have hn16 : 16≤n := by omega
  have hnpos : 0<n := by omega
  obtain ⟨hbig,hdef⟩:=hB n (by omega) F hF
  have hrsize:=hNr n (by omega)
  obtain ⟨c,_,_,hc,hc',hholes⟩:=unit_dense_frame hF.1 hk
    ((deficit_term (F:=F) (d:=1) (by decide) hnpos).trans hdef) hrsize
  obtain ⟨R⟩:=unit_strip_rows hc hc' hholes hrsize
  have huv : R.u<R.v := by have :=R.u_bounds.2;have :=R.v_bounds.1;omega
  obtain ⟨e⟩:=rowExtensions_exists hF.1 hk R.U_mem (hasStep_prog (interval_hasStep huv))
  let t:=(missingSupersets n R.u R.v F).card
  let m:=16*t/n
  have ht : t≤(croatPart F).card := missingSupersets_le_croat hF hk hbig R.U_mem huv
  have hmL : m≤L*(n.sqrt+1) := fringe_width_le hnpos (ht.trans (hC k n F hk hF.1))
  have hwidth : m+1≤n/8 := by
    have h:=hNf n (by omega)
    apply (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    nlinarith only [h,hmL,Nat.zero_le n.sqrt]
  have hmn : m≤n := by have := Nat.div_le_self n 8;omega
  have hsafe:=centralSafe_sub_safe hwidth
  have hx (S : Finset ℕ) (hS:S∈croatPart F) : S\(e S hS).P⊆fringeSet n m :=
    anomalies_in_fringe hF.1 hk R.u_bounds.1 R.v_bounds.2 huv hn16 hS (e S hS)
  let E:=strongBand n m M F
  let D:=n.sqrt/M
  have hEd : 0<D ∧ D≤2*E.card :=
    strong_band_dense hF.1 hmn hmL hdef (hNd n (by omega))
  have hEs : E⊆Icc D (2*D) := strongBand_sub
  have hEs' : E⊆strongSteps n m F := by
    intro d hd
    exact (mem_filter.mp hd).2
  have hKs := fixed_direction_strong hF.1 hK hmn hmL hdef (hNk n (by omega))
  let Z:=∑ d∈allowedSteps n E,min (d/Nat.gcd d K) (n/D)*ticketWeight n H d
  have hmass : 64*Z≤n := hW n (by omega) E hEs hEd.2
  have hticket : (croatPart F).card≤(2*m)*Z :=
    croat_ticket_bound hF.1 hk R e hmn hsafe hx hEs' hEd.1 hEd.2
      (fun d hd => (mem_Icc.mp (hEs hd)).1) hKs
  have hmprod : m*n≤16*t := Nat.div_mul_le_self (16*t) n
  have hclaim : 64*(croatPart F).card ≤ 32*t := by
    calc _ ≤ 64*((2*m)*Z) := Nat.mul_le_mul_left _ hticket
         _ = (2*m)*(64*Z) := by ring
         _ ≤ (2*m)*n := Nat.mul_le_mul_left _ hmass
         _ = 2*(m*n) := by ring
         _ ≤ 2*(16*t) := Nat.mul_le_mul_left _ hmprod
         _ = _ := by ring
  have hempty : croatPart F=∅ := Finset.card_eq_zero.mp (by omega)
  intro S hS
  by_contra h
  have hcS : S∈croatPart F := mem_filter.mpr ⟨hS,h⟩
  simpa [hempty] using hcS

/-- Literal unpacked endpoint. The finite maximizing class is nonempty at every n. -/
theorem simonovits_sos_extremizer_question :
    ∀ k : ℕ, 2≤k → ∃ N : ℕ, ∀ n≥N, ∀ F : Finset (Finset ℕ),
      IsExtremalK k n F → ∀ S∈F, IsProg S :=
  eventually_all_extremizers_are_progressions

theorem eventually_attained_by_progressions :
    ∀ k : ℕ, 2≤k → ∃ N : ℕ, ∀ n≥N, ∃ F : Finset (Finset ℕ),
      IsExtremalK k n F ∧ ∀ S∈F, IsProg S :=
  extremizer_purity_attained eventually_all_extremizers_are_progressions

#print axioms eventually_all_extremizers_are_progressions
#print axioms simonovits_sos_extremizer_question
#print axioms eventually_attained_by_progressions
end SimonovitsSos
