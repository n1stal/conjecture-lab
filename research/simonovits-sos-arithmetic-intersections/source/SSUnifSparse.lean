module
public import SSUnifSparseBand
public import SSUnifSparseTickets
public import SSExtWeight

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- The large effective ground regime uniformly in k: the threshold on
floor(n/(k-1)) depends only on the absolute saturation constant B, never on k. -/
theorem sublinear_purity : ∀ B : ℕ, ∃ G0 N : ℕ, ∀ k n (F : Finset (Finset ℕ)),
    2≤k → k<n → N≤n → G0≤n/(k-1) → 2≤F.card → IsExtremalK k n F →
    deficit n F≤B*n*(k-1)*((n/(k-1)).sqrt+1) → ∀ S∈F,IsProg S := by
  classical
  intro B
  obtain ⟨C,hC⟩:=croat_bound
  let L:=32*C
  let M:=directionM B
  let H:=midWidth B
  have hM:1≤M := by dsimp [M,directionM];omega
  have hH:1≤H := by dsimp [H,midWidth];omega
  obtain ⟨K,hK,Gw,hW⟩:=all_step_weight M H 64 hM hH (by decide)
  obtain ⟨Gr,hGr⟩:=eventually_scale (1048576*(B+1))
  obtain ⟨Nf,hNf⟩:=eventually_scale (8*(L+1))
  obtain ⟨Gd,hGd⟩:=eventually_scale (bandScale M L)
  obtain ⟨Gk,hGk⟩:=eventually_scale (4*K*K*(4*(L+2)+B)+K+2)
  refine ⟨Gw+Gr+Gd+Gk+1,Nf+16,?_⟩
  intro k n F hk hkn hn hg0 hbig hF hdef S hS
  have hn16 : 16≤n := by omega
  have hnpos : 0<n := by omega
  let s:=k-1
  let g:=n/s
  let q:=g.sqrt+1
  let w:=s*q
  have hs : 1≤s := by dsimp [s];omega
  have hq : 1≤q := by dsimp [q];omega
  have hw : 1≤w := Nat.mul_pos hs hq
  have hsg : s*g≤n := by
    dsimp [g]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self n s
  have hns : n<s*(g+1) := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0<s)).mp (show n/s<g+1 by dsimp [g];omega)
    simpa [Nat.mul_comm] using h
  have hscale (U : ℕ) (hU : U*q≤g) : U*w≤n := by
    calc
      U*w=s*(U*q) := by dsimp [w];ring
      _ ≤ s*g := Nat.mul_le_mul_left s hU
      _ ≤ n := hsg
  have hroot : n.sqrt+1≤w := by
    have hgs : g<q*q := Nat.lt_succ_sqrt g
    have hnsq : n<s*(q*q) := hns.trans_le (Nat.mul_le_mul_left s (by omega))
    have hsq : s*(q*q)≤w*w := by
      have hmul:=Nat.mul_le_mul_right (q*q) (Nat.le_mul_of_pos_left s hs)
      calc
        s*(q*q)≤(s*s)*(q*q) := hmul
        _ = w*w := by dsimp [w];ring
    have hrt : n.sqrt<w := Nat.sqrt_lt.mpr (hnsq.trans_le hsq)
    omega
  change Gw+Gr+Gd+Gk+1≤g at hg0
  have hdef' : deficit n F≤B*n*w := by
    change deficit n F≤B*n*s*q at hdef
    simpa [w,Nat.mul_assoc] using hdef
  have hrsize : 1048576*(B+1)*w≤n := hscale _ (hGr g (by omega))
  obtain ⟨c,_,_,hc,hc',hholes⟩:=unit_dense_frame_scaled hF.1 hk hw
    ((deficit_term (F:=F) (d:=1) (by decide) hnpos).trans hdef') hrsize
  obtain ⟨R⟩:=unit_strip_rows_scaled hw hc hc' hholes hrsize
  have huv : R.u<R.v := by have :=R.u_bounds.2;have :=R.v_bounds.1;omega
  obtain ⟨e⟩:=rowExtensions_exists hF.1 hk R.U_mem (hasStep_prog (interval_hasStep huv))
  let t:=(missingSupersets n R.u R.v F).card
  let m:=16*t/n
  have ht : t≤(croatPart F).card := missingSupersets_le_croat hF hk hbig R.U_mem huv
  have hmL : m≤L*(n.sqrt+1) := fringe_width_le hnpos (ht.trans (hC k n F hk hF.1))
  have hmW : m≤L*w := hmL.trans (Nat.mul_le_mul_left L hroot)
  have hwidth : m+1≤n/8 := by
    have h:=hNf n (by omega)
    apply (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    nlinarith only [h,hmL,Nat.zero_le n.sqrt]
  have hmn : m≤n := by have := Nat.div_le_self n 8;omega
  have hsafe:=centralSafe_sub_safe hwidth
  have hx (A : Finset ℕ) (hA:A∈croatPart F) : A\(e A hA).P⊆fringeSet n m :=
    anomalies_in_fringe hF.1 hk R.u_bounds.1 R.v_bounds.2 huv hn16 hA (e A hA)
  let E:=scaledStrongBand g n m M F
  let D:=g.sqrt/M
  have hEd : 0<D ∧ D≤2*E.card :=
    strong_band_dense_scaled hF.1 hs hsg hns hmn hmW hdef' (hGd g (by omega))
  have hEs : E⊆Icc D (2*D) := scaledStrongBand_sub
  have hEs' : E⊆strongSteps n m F := by
    intro d hd
    exact (mem_filter.mp hd).2
  have hKs := fixed_direction_strong_scaled hF.1 hw hK hmn hmW hdef'
    (hscale _ (hGk g (by omega)))
  let Z:=∑ d∈allowedSteps g E,min (d/Nat.gcd d K) (g/D)*ticketWeight g H d
  have hmass : 64*Z≤g := hW g (by omega) E hEs hEd.2
  have hticket : (croatPart F).card≤(2*m)*(s*Z) :=
    croat_ticket_bound_eff hF.1 hk R e hmn hsafe hx hEs' hEd.1 hEd.2
      (fun d hd => (mem_Icc.mp (hEs hd)).1) hKs
  have hmprod : m*n≤16*t := Nat.div_mul_le_self (16*t) n
  have hclaim : 64*(croatPart F).card ≤ 32*t := by
    calc _ ≤ 64*((2*m)*(s*Z)) := Nat.mul_le_mul_left _ hticket
         _ = (2*m)*(s*(64*Z)) := by ring
         _ ≤ (2*m)*(s*g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s hmass)
         _ ≤ (2*m)*n := Nat.mul_le_mul_left _ hsg
         _ = 2*(m*n) := by ring
         _ ≤ 2*(16*t) := Nat.mul_le_mul_left _ hmprod
         _ = _ := by ring
  have hempty : croatPart F=∅ := Finset.card_eq_zero.mp (by omega)
  by_contra h
  have hcS : S∈croatPart F := mem_filter.mpr ⟨hS,h⟩
  simpa [hempty] using hcS

#print axioms sublinear_purity
end SimonovitsSos
