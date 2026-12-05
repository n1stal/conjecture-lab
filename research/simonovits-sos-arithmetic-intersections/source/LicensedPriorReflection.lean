/-
# Elementary arithmetic-intersection helpers for the licensed alternate build

Independent proof source and explicit adapters to @gdyan2022's Apache-2.0
Left to Solve proof of Szabó's original estimate.  This file belongs ONLY to
an isolated alternate tree, with `LicensedPriorBase` in place of the private
prior.  Source-only draft: no compiler claim.
-/
module
public import LicensedPriorBase

@[expose] public section
namespace Erdos272Prior
open Finset
open scoped Classical

/-- The earlier callers take the count theorem under this spelling. -/
theorem card_natAP {a d k : ℕ} (hd : 0<d) : (natAP a d k).card=k :=
  natAP_card hd

/-- An intersection may have equal members if their nonemptiness is known. -/
theorem arithInter_inter_nonempty {N : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hF : Erdos272.IsArithInterSet N F) (hS : S∈F) (hT : T∈F)
    (hn : S.Nonempty) : (S∩T).Nonempty := by
  by_cases h : S=T
  · subst T
    simpa using hn
  · exact arithInter_nonempty hF hS hT h

/-- A center-containing family of sets of cardinality ≤3 is admissible. -/
theorem small_star_admissible {N c : ℕ} {A : Finset (Finset ℕ)}
    (hsub : A⊆(Icc 1 N).powerset) (hc : ∀ S∈A,c∈S)
    (hsize : ∀ S∈A,S.card≤3) : Erdos272.IsArithInterSet N A := by
  refine ⟨hsub,?_⟩
  intro S hS T hT hST
  have hpos : (S∩T).Nonempty := ⟨c,Finset.mem_inter.mpr ⟨hc S hS,hc T hT⟩⟩
  apply nonempty_small_isAP hpos
  by_contra hno
  have hs : S = S∩T := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (by have hh:=hsize S hS;omega)).symm
  have ht : T = S∩T := (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by have hh:=hsize T hT;omega)).symm
  exact hST (hs.trans ht.symm)

/-- The ordinary closed natural interval predicate, allowing the empty interval. -/
def IsInterval (S : Finset ℕ) : Prop := ∃ a b : ℕ,S=Icc a b

/-- A non-interval progression contained in [1,N] has spacing at least two
whenever it has two or more points.  The endpoint estimate is then immediate. -/
theorem noninterval_progression_card_le_half {N : ℕ} {S : Finset ℕ}
    (hsub : S⊆Icc 1 N) (hAP : ∃ l : ℕ∞,(S:Set ℕ).IsAPOfLength l)
    (hno : ¬IsInterval S) : (S.card:ℝ)≤(N:ℝ)/2+1 := by
  by_cases hlarge : 2≤S.card
  · obtain ⟨l,hl⟩:=hAP
    obtain ⟨a,d,hd,hrep⟩:=nat_ap_eq_natAP hl hlarge
    have hd2 : 2≤d := by
      by_contra h
      have hd1 : d=1 := by omega
      apply hno
      refine ⟨a,a+S.card-1,?_⟩
      ext x
      constructor
      · intro hx
        have hxNatAP : x∈natAP a d S.card :=
          (congrArg (fun T : Finset ℕ => x∈T) hrep).mp hx
        have hx' : ∃ i<S.card,a+i*d=x := mem_natAP.mp hxNatAP
        obtain ⟨i,hi,hx⟩:=hx'
        rw [hd1,mul_one] at hx
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      · intro hx
        obtain ⟨ha,hb⟩:=Finset.mem_Icc.mp hx
        have hin : x∈natAP a d S.card := by
          apply mem_natAP.mpr
          refine ⟨x-a,by omega,?_⟩
          rw [hd1,mul_one]
          omega
        exact (congrArg (fun T : Finset ℕ => x∈T) hrep).mpr hin
    have htop : a+(S.card-1)*d∈S := by
      have hh : a+(S.card-1)*d∈natAP a d S.card :=
        mem_natAP.mpr ⟨S.card-1,by omega,rfl⟩
      exact (congrArg (fun T : Finset ℕ => a+(S.card-1)*d∈T) hrep).mpr hh
    have htopN := (Finset.mem_Icc.mp (hsub htop)).2
    have hmul : (S.card-1)*2≤(S.card-1)*d := Nat.mul_le_mul_left _ hd2
    have hcount : 2*S.card≤N+2 := by omega
    have hreal : (2:ℝ)*(S.card:ℝ)≤(N:ℝ)+2 := by exact_mod_cast hcount
    linarith
  · have hsmall : (S.card:ℝ)≤1 := by exact_mod_cast (show S.card≤1 by omega)
    linarith only [hsmall,Nat.cast_nonneg (α:=ℝ) N]

/-- Reflection of the actual finite ground [1,N]. -/
def reflectPoint (N x : ℕ) : ℕ := N+1-x

def reflectSet (N : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (reflectPoint N)

def reflectFamily (N : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (reflectSet N)

theorem reflectPoint_mem {N x : ℕ} (hx : x∈Icc 1 N) :
    reflectPoint N x∈Icc 1 N := by
  obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨by unfold reflectPoint;omega,by unfold reflectPoint;omega⟩

theorem reflectPoint_injOn (N : ℕ) :
    Set.InjOn (reflectPoint N) (Icc 1 N:Set ℕ) := by
  intro x hx y hy heq
  have h1 := Finset.mem_Icc.mp (show x∈Icc 1 N from hx)
  have h2 := Finset.mem_Icc.mp (show y∈Icc 1 N from hy)
  unfold reflectPoint at heq
  omega

/-- These are literal equalities to the Apache source's reflection maps. -/
lemma reflectSet_LTS (N : ℕ) (S : Finset ℕ) : reflectSet N S=Szabo272.Qm N S := rfl

lemma reflectFamily_LTS (N : ℕ) (F : Finset (Finset ℕ)) :
    reflectFamily N F=Szabo272.Ql N F := rfl

theorem reflectSet_card {N : ℕ} {S : Finset ℕ} (hS : S⊆Icc 1 N) :
    (reflectSet N S).card=S.card := by
  rw [reflectSet_LTS]
  exact Szabo272.Q9 hS

theorem reflectFamily_card {N : ℕ} {F : Finset (Finset ℕ)}
    (hsub : ∀ S∈F,S⊆Icc 1 N) : (reflectFamily N F).card=F.card := by
  rw [reflectFamily_LTS]
  exact Szabo272.Wi hsub

theorem reflectFamily_admissible {N : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet N F) : Erdos272.IsArithInterSet N (reflectFamily N F) := by
  rw [reflectFamily_LTS]
  exact Szabo272.W1 hF

/-- The ordered pair is reconstructed from its two-element set. -/
theorem sorted_pair_finset_injective {a b x y : ℕ} (hab : a<b) (hxy : x<y)
    (heq : ({a,b}:Finset ℕ)={x,y}) : (a,b)=(x,y) := by
  have ha : a=x ∨ a=y := by
    have h : a∈({x,y}:Finset ℕ) := by rw [←heq];simp
    simpa using h
  have hb : b=x ∨ b=y := by
    have h : b∈({x,y}:Finset ℕ) := by rw [←heq];simp
    simpa using h
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst_vars <;>
    first | rfl | omega

/-- Distance from an anchor and the side of the anchor determine a point. -/
theorem anchorDistance_inj_of_side {c a b : ℕ}
    (hdist : anchorDistance c a=anchorDistance c b)
    (hside : decide (c≤a)=decide (c≤b)) : a=b := by
  by_cases ha : c≤a
  · have hb : c≤b := by
      by_contra hb
      simp [ha,hb] at hside
    simp only [anchorDistance,max_eq_right ha,max_eq_right hb,
      min_eq_left ha,min_eq_left hb] at hdist
    omega
  · have hb : ¬c≤b := by
      intro hb
      simp [ha,hb] at hside
    have ha' : a≤c := by omega
    have hb' : b≤c := by omega
    simp only [anchorDistance,max_eq_left ha',max_eq_left hb',
      min_eq_right ha',min_eq_right hb'] at hdist
    omega

end Erdos272Prior
