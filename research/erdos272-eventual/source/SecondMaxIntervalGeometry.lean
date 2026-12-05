/- Exact interval charges for the eventual second maximum of Erdős #272.
Independent module. Absolute coordinates
(ground [1,n], center c, common interval [a,b], union [u0,v0]). -/
module
public import CoreLineBudget

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior
open scoped Classical

noncomputable def chargedInteriorPairs (a b u0 v0 : ℕ) (J : Finset (Finset ℕ)) :
    Finset (Finset ℕ) := by
  classical
  exact (((Icc (u0+1) a).product (Icc b (v0-1))).filter
    (fun p=>Icc p.1 p.2∈J)).image (fun p=>({p.1-1,p.2+1}:Finset ℕ))

lemma chargedInteriorPairs_spec {a b u0 v0 : ℕ} {J : Finset (Finset ℕ)} {Q : Finset ℕ}
    (hvpos : 0<v0) (hQ : Q∈chargedInteriorPairs a b u0 v0 J) :
    ∃u v:ℕ,u0<u ∧ u≤a ∧ b≤v ∧ v<v0 ∧ Icc u v∈J ∧ Q={u-1,v+1} := by
  classical
  obtain ⟨⟨u,v⟩,hp,he⟩:=Finset.mem_image.mp hQ
  obtain ⟨hm,hJ⟩:=Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩:=Finset.mem_product.mp hm
  obtain ⟨hu0,hua⟩:=Finset.mem_Icc.mp hu
  obtain ⟨hbv,hv0⟩:=Finset.mem_Icc.mp hv
  exact ⟨u,v,by omega,hua,hbv,by omega,hJ,he.symm⟩

lemma chargedInteriorPairs_sub_missing {n c a b u0 v0 : ℕ} {J : Finset (Finset ℕ)}
    (hc : c<u0) (ha : u0≤a) (hab : a≤b) (hb : b≤v0) (hn : v0≤n) :
    chargedInteriorPairs a b u0 v0 J⊆missingPairs n c J := by
  classical
  intro Q hQ
  obtain ⟨u,v,hu,hua,hbv,hvv,hJ,rfl⟩:=chargedInteriorPairs_spec (by omega) hQ
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Icc u v,hJ,?_⟩
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · simp [show u-1≠v+1 by omega]
  · rw [Finset.disjoint_left]
    intro x hx hxI
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> have hh:=Finset.mem_Icc.mp hxI <;> omega

/-- Actual interval rows on two endpoint boundaries cost precisely the two
boundary widths plus one corner; all interior rows inject to charged pairs. -/
theorem interval_boundary_charge {a b u0 v0 : ℕ} {J : Finset (Finset ℕ)}
    (hu0 : u0≤a) (hab : a≤b) (hv0 : b≤v0)
    (hinterval : ∀T∈J,∃u v:ℕ,u0≤u ∧ u≤a ∧ b≤v ∧ v≤v0 ∧ T=Icc u v) :
    J.card≤(chargedInteriorPairs a b u0 v0 J).card+(a-u0)+(v0-b)+1 := by
  classical
  let X := {T : Finset ℕ // T∈J}
  choose u v hlu hua hbv hvu hrep using (fun T:X=>hinterval T.val T.property)
  let JL : Finset X := Finset.univ.filter (fun T=>u T=u0)
  let JR : Finset X := Finset.univ.filter (fun T=>u T≠u0 ∧ v T=v0)
  let JI : Finset X := Finset.univ.filter (fun T=>u T≠u0 ∧ v T≠v0)
  have hcover : (Finset.univ:Finset X)⊆JL∪JR∪JI := by
    intro T hT
    simp only [JL,JR,JI,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have hsum : J.card≤JL.card+JR.card+JI.card := by
    have h:=Finset.card_le_card hcover
    have h1:=Finset.card_union_le JL JR
    have h2:=Finset.card_union_le (JL∪JR) JI
    have he : Fintype.card X=J.card := by dsimp [X];simp
    rw [Finset.card_univ,he] at h
    omega
  have hL : JL.card≤v0-b+1 := by
    have h : JL.card≤(Icc b v0).card := by
      apply Finset.card_le_card_of_injOn v
      · intro T hT
        exact Finset.mem_Icc.mpr ⟨hbv T,hvu T⟩
      · intro S hS T hT he
        have hs: u S=u0 := (Finset.mem_filter.mp hS).2
        have ht: u T=u0 := (Finset.mem_filter.mp hT).2
        apply Subtype.ext
        rw [hrep S,hrep T,hs,ht,he]
    rw [Nat.card_Icc] at h
    omega
  have hR : JR.card≤a-u0 := by
    have h : JR.card≤(Icc (u0+1) a).card := by
      apply Finset.card_le_card_of_injOn u
      · intro T hT
        have hne: u T≠u0 := (Finset.mem_filter.mp hT).2.1
        have hl:=hlu T
        exact Finset.mem_Icc.mpr ⟨by omega,hua T⟩
      · intro S hS T hT he
        have hs: v S=v0 := (Finset.mem_filter.mp hS).2.2
        have ht: v T=v0 := (Finset.mem_filter.mp hT).2.2
        apply Subtype.ext
        rw [hrep S,hrep T,hs,ht,he]
    rw [Nat.card_Icc] at h
    omega
  have hI : JI.card≤(chargedInteriorPairs a b u0 v0 J).card := by
    let f : X→Finset ℕ := fun T=>{u T-1,v T+1}
    apply Finset.card_le_card_of_injOn f
    · intro T hT
      have hne := (Finset.mem_filter.mp hT).2
      have hl:=hlu T
      have hr:=hvu T
      apply Finset.mem_image.mpr
      refine ⟨(u T,v T),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
      · exact Finset.mem_Icc.mpr ⟨by omega,hua T⟩
      · exact Finset.mem_Icc.mpr ⟨hbv T,by omega⟩
      · rw [←hrep T]
        exact T.property
    · intro S hS T hT he
      have hs:=hlu S;have ht:=hlu T
      have hnS: u S≠u0 :=(Finset.mem_filter.mp hS).2.1
      have hnT: u T≠u0 :=(Finset.mem_filter.mp hT).2.1
      change ({u S-1,v S+1}:Finset ℕ)={u T-1,v T+1} at he
      have hltS:u S-1<v S+1:=by have h1:=hua S;have h2:=hbv S;omega
      have hltT:u T-1<v T+1:=by have h1:=hua T;have h2:=hbv T;omega
      have hp:=sorted_pair_finset_injective hltS hltT he
      have he1:=congrArg Prod.fst hp
      have he2:=congrArg Prod.snd hp
      change u S-1=u T-1 at he1
      change v S+1=v T+1 at he2
      apply Subtype.ext
      rw [hrep S,hrep T,show u S=u T by omega,show v S=v T by omega]
  omega

noncomputable def omittedPoints (n c : ℕ) (A : Finset (Finset ℕ)) : Finset ℕ := by
  classical
  exact ((Icc 1 n).erase c).filter (fun x=>∃B∈A,x∉B)

/-- Noninterval avoiders have distinct genuinely private points, outside
all the actual interval rows; this uses actual interval intersections. -/
theorem noninterval_tip_outside_union {n c p u0 v0 : ℕ} {A J : Finset (Finset ℕ)}
    (hJA:J⊆A) (hJI:∀T∈J,IsInterval T) (hU:∀x∈Icc u0 v0,∃T∈J,x∈T)
    (hsub:∀T∈A,T⊆Icc 1 n) (hnoC:∀T∈A,c∉T)
    (hp:∀T∈A,p∈T) (hpair:∀S∈A,∀T∈A,S≠T→IsInterval (S∩T)) :
    (A.filter (fun T=>¬IsInterval T)).card≤((((Icc 1 n).erase c)\Icc u0 v0).card) := by
  classical
  let R:=A.filter (fun T=>¬IsInterval T)
  let X:={T:Finset ℕ // T∈R}
  have hex : ∀T:X,∃x∈T.val,∀S∈A,S≠T.val→x∉S := by
    intro T
    exact noninterval_has_private_point (Finset.mem_filter.mp T.property).1 hp hpair
      (Finset.mem_filter.mp T.property).2
  choose f hf hprivate using hex
  have hmaps : Set.MapsTo f (↑(Finset.univ:Finset X):Set X)
      (↑(((Icc 1 n).erase c)\Icc u0 v0):Set ℕ) := by
    intro T _
    have hTA: T.val∈A :=(Finset.mem_filter.mp T.property).1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_,hsub T.val hTA (hf T)⟩,?_⟩
    · intro he
      exact hnoC T.val hTA (he ▸ hf T)
    · intro hI
      obtain ⟨S,hS,hx⟩:=hU (f T) hI
      apply hprivate T S (hJA hS) _ hx
      intro h
      exact (Finset.mem_filter.mp T.property).2 (h ▸ hJI S hS)
  have hinj : Function.Injective f := by
    intro S T he
    apply Subtype.ext
    by_contra hne
    apply hprivate S T.val (Finset.mem_filter.mp T.property).1 (fun he=>hne he.symm)
    exact he.symm ▸ hf T
  simpa [X,R] using Finset.card_le_card_of_injOn f hmaps hinj.injOn

lemma outside_nonzero_card {n c a b:ℕ} (hc: c∈Icc 1 n)
    (hca:c<a)(hab:a≤b)(hbn:b≤n) :
    (((Icc 1 n).erase c)\Icc a b).card=(c-1)+(a-c-1)+(n-b) := by
  have hs:Icc a b⊆(Icc 1 n).erase c:=by
    intro x hx
    obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hx
    have hci:=Finset.mem_Icc.mp hc
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have h:=Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_erase_of_mem hc,Nat.card_Icc,Nat.card_Icc] at h
  have hci:=Finset.mem_Icc.mp hc
  omega

lemma outside_core_sub_omitted {n c a b:ℕ} {A J:Finset (Finset ℕ)}
    (hJA:J⊆A) (hcore:commonCore n J=Icc a b) :
    ((Icc 1 n).erase c)\Icc a b⊆omittedPoints n c A := by
  classical
  intro x hx
  obtain ⟨hxE,hxI⟩:=Finset.mem_sdiff.mp hx
  refine Finset.mem_filter.mpr ⟨hxE,?_⟩
  by_contra hno
  have hall:∀T∈J,x∈T:=by
    intro T hT
    by_contra hn
    exact hno ⟨T,hJA hT,hn⟩
  apply hxI
  rw [←hcore]
  exact commonCore_mem.mpr ⟨Finset.mem_of_mem_erase hxE,hall⟩

end Erdos272Eventual
