module
public import SSUnifSparseCount
public import SSExtTickets

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem croat_ticket_bound_eff {k n m c H K D : ℕ} {F : Finset (Finset ℕ)}
    {Eset : Finset ℕ} (hF : AdmissibleK k n F) (hk : 2≤k)
    (R : ScaledUnitRows n c H ((k-1)*((n/(k-1)).sqrt+1)) F)
    (ext : RowExtensions F (Icc R.u R.v))
    (hm : m≤n) (hmid : centralSafe n⊆safeSet n m)
    (hX : ∀ S (hS : S∈croatPart F),S\(ext S hS).P⊆fringeSet n m)
    (hEset : Eset⊆strongSteps n m F) (hD : 0<D)
    (hEcard : D≤2*Eset.card) (hElo : ∀ e∈Eset,D≤e)
    (hK : K∈strongSteps n m F) :
    (croatPart F).card≤(2*m)*
      ((k-1)*(∑ d∈allowedSteps (n/(k-1)) Eset,min (d/Nat.gcd d K) ((n/(k-1))/D)*ticketWeight (n/(k-1)) H d)) := by
  classical
  let C := croatPart F
  have hEn : Eset.Nonempty := card_pos.mp (by omega)
  obtain ⟨e,he⟩:=hEn
  obtain ⟨_,_,Q,hQ,hQs⟩:=strongSteps_spec (hEset he)
  obtain ⟨_,_,A,hA,hAs⟩:=strongSteps_spec hK
  have hQsize : 2≤Q.card := (mem_filter.mp hQ).2.2.1
  have hAsize : 2≤A.card := (mem_filter.mp hA).2.2.1
  obtain ⟨b,hb⟩:=card_pos.mp (show 0<Q.card by omega)
  obtain ⟨a,ha⟩:=card_pos.mp (show 0<A.card by omega)
  let T := scaledTicketPool (n/(k-1)) c H K e a b (k-1) Eset
  have htrace : ∀ S (hS:S∈C), S∩safeSet n m=(ext S hS).P∩safeSet n m :=
    fun S hS=>safe_trace_eq hm (ext S hS).subS (hX S hS)
  have hex : ∀ S (hS:S∈C), ∃ x y : ℕ,
      x∈S\(ext S hS).P ∧ x∈fringeSet n m ∧
      y∈(ext S hS).P∩safeSet n m ∧
      y+(ext S hS).d∈(ext S hS).P∩safeSet n m ∧
      ((ext S hS).d,y)∈T := by
    intro S hS
    let E := ext S hS
    obtain ⟨x,hx⟩:=anomaly_nonempty (hS:=hS) E
    obtain ⟨y,hy,hy',hlo,hhi⟩:=row_central_ticket_scaled hF hk R hmid hS E (htrace S hS)
    have hd : E.d∈allowedSteps (n/(k-1)) Eset := extension_allowed_eff hF hk hS E (htrace S hS) hEset ⟨e,he⟩
    have hmodK := (strong_inter_extension_eff hF hk hS E (htrace S hS) hA hAs).2.2
      y (mem_inter.mp hy).1 a ha
    have hmodE := (strong_inter_extension_eff hF hk hS E (htrace S hS) hQ hQs).2.2
      y (mem_inter.mp hy).1 b hb
    have hr := extResidues_of_modEq E.stepP.1 hmodK hmodE
    have hY : y∈scaledYs (n/(k-1)) c H K e a b E.d (k-1) := mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,hhi⟩,hr⟩
    have hT : (E.d,y)∈T := mem_biUnion.mpr ⟨E.d,hd,mem_image.mpr ⟨y,hY,rfl⟩⟩
    exact ⟨x,y,hx,hX S hS hx,hy,hy',hT⟩
  choose x y hx hxF hy hy' hT using hex
  let f : {S // S∈C}→ℕ×(ℕ×ℕ) := fun S =>
    (x S.1 S.2,((ext S.1 S.2).d,y S.1 S.2))
  have hinj : Function.Injective f := by
    intro S V heq
    apply Subtype.ext
    by_contra hne
    let P := ext S.1 S.2
    let Q' := ext V.1 V.2
    have hxeq : x S.1 S.2=x V.1 V.2 := congrArg Prod.fst heq
    have hdeq : P.d=Q'.d := congrArg (fun p : ℕ×(ℕ×ℕ)=>p.2.1) heq
    have hyeq : y S.1 S.2=y V.1 V.2 := congrArg (fun p : ℕ×(ℕ×ℕ)=>p.2.2) heq
    let z:=y S.1 S.2
    let a0:=x S.1 S.2
    have hzS : z∈P.P∩safeSet n m := hy S.1 S.2
    have hz'S : z+P.d∈P.P∩safeSet n m := hy' S.1 S.2
    have hzV : z∈Q'.P∩safeSet n m := by
      dsimp [z,Q']
      rw [hyeq]
      exact hy V.1 V.2
    have hz'V : z+P.d∈Q'.P∩safeSet n m := by
      dsimp [z]
      rw [hyeq,hdeq]
      exact hy' V.1 V.2
    have haS : a0∈S.1\P.P := hx S.1 S.2
    have haV : a0∈V.1\Q'.P := by
      dsimp [a0,Q']
      rw [hxeq]
      exact hx V.1 V.2
    have hgap : ∀ w∈S.1,z<w→w<z+P.d→False := by
      intro w hw hlo hhi
      have hwJ : w∈safeSet n m :=
        mem_Icc.mpr ⟨(mem_Icc.mp (mem_inter.mp hzS).2).1.trans hlo.le,
          hhi.le.trans (mem_Icc.mp (mem_inter.mp hz'S).2).2⟩
      have hh : w∈S.1∩safeSet n m := mem_inter.mpr ⟨hw,hwJ⟩
      rw [htrace S.1 S.2] at hh
      exact hasStep_gap P.stepP (mem_inter.mp hzS).1 (mem_inter.mp hh).1 hlo hhi
    obtain ⟨l,_,hl⟩:=hF.1.2 (mem_filter.mp S.2).1 (mem_filter.mp V.2).1 hne
    have hzI : z∈S.1∩V.1 := mem_inter.mpr
      ⟨P.subS (mem_inter.mp hzS).1,Q'.subS (mem_inter.mp hzV).1⟩
    have hz'I : z+P.d∈S.1∩V.1 := mem_inter.mpr
      ⟨P.subS (mem_inter.mp hz'S).1,Q'.subS (mem_inter.mp hz'V).1⟩
    have hinc := P.contains_ap_from_gap (Q:=S.1∩V.1) ⟨l,hl⟩
      inter_subset_left (mem_inter.mp hzS).1 hzI hz'I hgap
    exact (mem_sdiff.mp haS).2 (hinc (mem_inter.mpr ⟨(mem_sdiff.mp haS).1,(mem_sdiff.mp haV).1⟩))
  have hc := card_le_card_of_injOn f
    (fun S _=>mem_product.mpr ⟨hxF S.1 S.2,hT S.1 S.2⟩ :
      Set.MapsTo f (univ : Finset {S // S∈C}) ((fringeSet n m).product T))
    hinj.injOn
  have hcount : C.card≤(fringeSet n m).card*T.card := by simpa [card_product] using hc
  exact hcount.trans (Nat.mul_le_mul (fringe_card_le hm)
    (scaledTicketPool_card (by omega : 1≤k-1) hD he (hElo e he)))


end SimonovitsSos
