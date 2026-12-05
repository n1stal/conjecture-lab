module
public import ESWeakP2Petridis

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Pointwise Classical BigOperators

section Booster
variable {Γ:Type*} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]

/-- Han--Wang's finite sumset booster, with generation in the equivalent
translation-invariance form. -/
theorem sumset_booster (S:Finset Γ) (hzero:0∈S)
    (hgen:∀X:Finset Γ,X.Nonempty→(∀s∈S,X+{s}=X)→X=univ)
    (eta:ℚ) (he:0<eta) (he':eta<1/4)
    (hlarge:∀A:Finset Γ,(1/2-eta)*(Fintype.card Γ:ℚ)≤(A.card:ℚ)→
      (1/2+eta)*(Fintype.card Γ:ℚ)≤((A+S).card:ℚ))
    (X:Finset Γ) (hX:X.Nonempty) (hXsize:2*X.card≤Fintype.card Γ) :
    (1+2*eta)*(X.card:ℚ)≤((X+S).card:ℚ) := by
  classical
  let N:=Fintype.card Γ
  let eligible:Finset Γ→Prop:=fun Y=>Y.Nonempty ∧ 2*Y.card≤N
  let choices:=((Finset.univ : Finset Γ).powerset).filter eligible
  let ratio:Finset Γ→ℚ:=fun Y=>((Y+S).card:ℚ)/(Y.card:ℚ)
  have mem_choice (Y:Finset Γ):Y∈choices↔eligible Y:=by
    simp [choices,eligible]
  have hXc:X∈choices:=(mem_choice X).mpr ⟨hX,hXsize⟩
  obtain ⟨Z,hZ,hZmin⟩:=exists_min_image choices ratio ⟨X,hXc⟩
  let r:=ratio Z
  let minimal:=choices.filter (fun Y=>ratio Y=r)
  have hZ':Z∈minimal:=mem_filter.mpr ⟨hZ,rfl⟩
  obtain ⟨Y,hY,hYcard⟩:=exists_min_image minimal Finset.card ⟨Z,hZ'⟩
  have hYc:Y∈choices:=(mem_filter.mp hY).1
  obtain ⟨hYn,hYsize⟩:Y.Nonempty∧2*Y.card≤N:=(mem_choice Y).mp hYc
  have hYr:ratio Y=r:=(mem_filter.mp hY).2
  have hmin (Q:Finset Γ)(hq:eligible Q):r*(Q.card:ℚ)≤((Q+S).card:ℚ):=by
    have hq' := hZmin Q ((mem_choice Q).mpr hq)
    change r≤((Q+S).card:ℚ)/(Q.card:ℚ) at hq'
    exact (le_div_iff₀ (by exact_mod_cast hq.1.card_pos)).mp hq'
  have hYeq:((Y+S).card:ℚ)=r*(Y.card:ℚ):=by
    change ((Y+S).card:ℚ)/(Y.card:ℚ)=r at hYr
    exact (div_eq_iff (by exact_mod_cast hYn.card_ne_zero)).mp hYr
  by_contra hgoal
  have hXlt:((X+S).card:ℚ)<(1+2*eta)*(X.card:ℚ):=lt_of_not_ge hgoal
  have hr:r<1+2*eta:=by
    have h:=hmin X ⟨hX,hXsize⟩
    exact lt_of_mul_lt_mul_right (h.trans_lt hXlt) (by positivity)
  have hr2:r<2:=by linarith
  have hr0:0≤r:=by unfold r ratio; positivity
  have hYpos:(0:ℚ)<(Y.card:ℚ):=by exact_mod_cast hYn.card_pos
  have hYN:2*(Y.card:ℚ)≤(N:ℚ):=by exact_mod_cast hYsize
  by_cases hsmall:2*r*(Y.card:ℚ)≤(N:ℚ)
  · have hinvariant:∀s∈S,Y+{s}=Y:=by
      intro s hs
      let T:=Y+{s}
      let U:=Y∪T
      let I:=Y∩T
      have hTc:T.card=Y.card:=card_add_singleton Y s
      have hUsub:U⊆Y+S:=by
        intro a ha
        rcases mem_union.mp ha with hy|ht
        · exact mem_add.mpr ⟨a,hy,0,hzero,by simp⟩
        · obtain ⟨b,hb,c,hc,rfl⟩:=mem_add.mp ht
          rw [mem_singleton] at hc
          subst c
          exact mem_add.mpr ⟨b,hb,s,hs,rfl⟩
      have hUsize:2*U.card≤N:=by
        have hU: (U.card:ℚ)≤((Y+S).card:ℚ):=by exact_mod_cast card_le_card hUsub
        rw [hYeq] at hU
        exact_mod_cast (show 2*(U.card:ℚ)≤(N:ℚ) by nlinarith)
      have hUn:U.Nonempty:=hYn.mono (subset_union_left)
      have hIUn:(U.card:ℚ)+(I.card:ℚ)=2*(Y.card:ℚ):=by
        have h:=card_union_add_card_inter Y T
        change U.card+I.card=Y.card+T.card at h
        rw [hTc] at h
        exact_mod_cast (show U.card+I.card=2*Y.card by omega)
      have hIn:I.Nonempty:=by
        by_contra hi
        have hi0:I.card=0:=by
          rw [card_eq_zero]
          exact not_nonempty_iff_eq_empty.mp hi
        have hu0: (U.card:ℚ)≤((Y+S).card:ℚ):=by exact_mod_cast card_le_card hUsub
        rw [hYeq] at hu0
        have hc:(I.card:ℚ)=0:=by exact_mod_cast hi0
        nlinarith [mul_pos (sub_pos.mpr hr2) hYpos]
      have hIsize:2*I.card≤N:=(Nat.mul_le_mul_left 2 (card_le_card inter_subset_left)).trans hYsize
      have hI:=hmin I ⟨hIn,hIsize⟩
      have hU:=hmin U ⟨hUn,hUsize⟩
      have hIsub:I+S⊆(Y+S)∩(T+S):=by
        intro x hx
        obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hx
        obtain ⟨ha,ha'⟩:=mem_inter.mp ha
        exact mem_inter.mpr ⟨mem_add.mpr ⟨a,ha,b,hb,rfl⟩,mem_add.mpr ⟨a,ha',b,hb,rfl⟩⟩
      have hUs:U+S=(Y+S)∪(T+S):=by simp [U,Finset.union_add]
      have hTs:(T+S).card=(Y+S).card:=by
        have h:T+S=(Y+S)+{s}:=by dsimp [T]; abel
        rw [h,card_add_singleton]
      have hTotal:((I+S).card:ℚ)+((U+S).card:ℚ)≤2*((Y+S).card:ℚ):=by
        have hu:=card_union_add_card_inter (Y+S) (T+S)
        rw [←hUs,hTs] at hu
        have hm:=card_le_card hIsub
        exact_mod_cast (show (I+S).card+(U+S).card≤2*(Y+S).card by omega)
      have hIe:((I+S).card:ℚ)=r*(I.card:ℚ):=by
        rw [hYeq] at hTotal
        nlinarith [congrArg (fun a:ℚ=>r*a) hIUn]
      have hIratio:ratio I=r:=by
        change ((I+S).card:ℚ)/(I.card:ℚ)=r
        exact (div_eq_iff (by exact_mod_cast hIn.card_ne_zero)).mpr hIe
      have hIm:I∈minimal:=mem_filter.mpr ⟨(mem_choice I).mpr ⟨hIn,hIsize⟩,hIratio⟩
      have hIc:Y.card≤I.card:=hYcard I hIm
      have hIY:I=Y:=eq_of_subset_of_card_le inter_subset_left hIc
      have hYT:Y⊆T:=by rw [←hIY]; exact inter_subset_right
      exact eq_of_subset_of_card_le hYT (by rw [hTc]) |>.symm
    have hfull:=hgen Y hYn hinvariant
    rw [hfull,card_univ] at hYsize
    have hp:0<N:=by
      dsimp [N]
      exact Fintype.card_pos_iff.mpr ⟨(0:Γ)⟩
    omega
  · have hbig: (N:ℚ)<2*r*(Y.card:ℚ):=lt_of_not_ge hsmall
    have hYe:(1/2-eta)*(N:ℚ)≤(Y.card:ℚ):=by
      by_contra hno
      have hylt:(Y.card:ℚ)<(1/2-eta)*(N:ℚ):=lt_of_not_ge hno
      have hNpos:(0:ℚ)<(N:ℚ):=by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:Γ)⟩ : 0<Fintype.card Γ)
      have hh1:2*r*(Y.card:ℚ)<2*(1+2*eta)*(Y.card:ℚ):=by gcongr
      have hh2:2*(1+2*eta)*(Y.card:ℚ)≤
          2*(1+2*eta)*((1/2-eta)*(N:ℚ)):=by gcongr
      have hh3:2*(1+2*eta)*((1/2-eta)*(N:ℚ))≤(N:ℚ):=by
        nlinarith [mul_nonneg (sq_nonneg eta) hNpos.le]
      exact (not_lt_of_ge ((hh1.le.trans hh2).trans hh3)) hbig
    have hL:=hlarge Y hYe
    rw [hYeq] at hL
    have hR:r*(Y.card:ℚ)<(1+2*eta)*(Y.card:ℚ):=by gcongr
    have hR':(1+2*eta)*(Y.card:ℚ)≤(1/2+eta)*(N:ℚ):=by
      nlinarith [mul_nonneg (show 0≤1+2*eta by linarith)
        (sub_nonneg.mpr hYN)]
    linarith

end Booster
end ErdosSos1986.P2
