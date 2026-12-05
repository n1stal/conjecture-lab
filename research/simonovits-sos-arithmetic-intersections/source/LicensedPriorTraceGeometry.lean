/-
# Independent AP clipping and trace geometry

Derived from elementary integer-grid arithmetic and the public Szabó 1999
private-witness argument. No private September formalization proof source
used. This source-only module belongs to the licensed alternate tree.
-/
module
public import LicensedPriorReflection

@[expose] public section
namespace Erdos272Prior
open Finset
open scoped Classical

def HasAPCover (S T : Finset ℕ) : Prop :=
  ∃ A : Finset ℕ,A⊆S ∧ (∃ l : ℕ∞,(A:Set ℕ).IsAPOfLength l) ∧ T⊆A

def HasWitnessAt (S : Finset ℕ) (c p : ℕ) : Prop := ∃ x,IsWitnessPair S c {p,x}

def AllTriplesCovered (S : Finset ℕ) (c p : ℕ) : Prop := ∀ x∈S,HasAPCover S {c,p,x}

def traceAt (S : Finset ℕ) (c p : ℕ) : Finset ℕ := S∩Icc (min c p) (max c p)

/-- The integer grid through the lower anchor, stopped at the upper anchor. -/
def apTrace (c p d : ℕ) : Finset ℕ :=
  natAP (min c p) d (anchorDistance c p/d+1)

lemma trace_mem_transport {A B : Finset ℕ} (he : A=B) {x : ℕ} : x∈A ↔ x∈B := by
  rw [he]

lemma trace_dist {a b : ℕ} (h : a≤b) : anchorDistance a b=b-a := by
  simp [anchorDistance,min_eq_left h,max_eq_right h]

lemma trace_modEq_of_anchor {c x d : ℕ} (h : d∣anchorDistance c x) : Nat.ModEq d c x := by
  rcases le_total c x with hc|hx
  · apply (Nat.modEq_iff_dvd' hc).mpr
    simpa [anchorDistance,hc] using h
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hx).mpr
    simpa [anchorDistance,hx] using h

lemma trace_anchor_pair_sub {A : Finset ℕ} {u v : ℕ} (hu : u∈A) (hv : v∈A) :
    ({u,v}:Finset ℕ)⊆A := by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact hu
  · exact hv

lemma trace_anchor_card {A : Finset ℕ} {u v : ℕ}
    (hu : u∈A) (hv : v∈A) (hne : u≠v) : 2≤A.card := by
  have h:=Finset.card_le_card (trace_anchor_pair_sub hu hv)
  simpa [hne] using h

lemma traceAt_left {A : Finset ℕ} {c p : ℕ} (hc : c∈A) : c∈traceAt A c p :=
  Finset.mem_inter.mpr ⟨hc,Finset.mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩⟩

lemma traceAt_right {A : Finset ℕ} {c p : ℕ} (hp : p∈A) : p∈traceAt A c p :=
  Finset.mem_inter.mpr ⟨hp,Finset.mem_Icc.mpr ⟨min_le_right _ _,le_max_right _ _⟩⟩

lemma traceAt_subset {A : Finset ℕ} {c p : ℕ} : traceAt A c p⊆A := Finset.inter_subset_left

lemma traceAt_mono {A B : Finset ℕ} (h : A⊆B) (c p : ℕ) : traceAt A c p⊆traceAt B c p := by
  intro x hx
  obtain ⟨hxA,hxI⟩:=Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨h hxA,hxI⟩

lemma traceAt_idem (A : Finset ℕ) (c p : ℕ) : traceAt (traceAt A c p) c p=traceAt A c p := by
  simp [traceAt,Finset.inter_assoc]

/-- The grid membership characterization is literal for all positive steps. -/
lemma mem_apTrace {c p d x : ℕ} (hd : 0<d) :
    x∈apTrace c p d ↔ min c p≤x ∧ x≤max c p ∧ d∣(x-min c p) := by
  unfold apTrace
  rw [mem_natAP]
  constructor
  · rintro ⟨i,hi,hx⟩
    have hib : i≤anchorDistance c p/d := by omega
    have hm:=Nat.mul_le_mul_right d hib
    have hdiv:=Nat.div_mul_le_self (anchorDistance c p) d
    have hdist : min c p+anchorDistance c p=max c p := by
      unfold anchorDistance
      have hle : min c p≤max c p := (min_le_left _ _).trans (le_max_left _ _)
      omega
    refine ⟨by omega,by omega,⟨i,?_⟩⟩
    rw [Nat.mul_comm d i]
    omega
  · rintro ⟨hxlo,hxhi,⟨i,hi⟩⟩
    rw [Nat.mul_comm d i] at hi
    have hmul : i*d≤anchorDistance c p := by unfold anchorDistance;omega
    have hib : i≤anchorDistance c p/d := (Nat.le_div_iff_mul_le hd).mpr hmul
    exact ⟨i,by omega,by omega⟩

lemma apTrace_lower {c p d : ℕ} (hd : 0<d) : min c p∈apTrace c p d := by
  apply (mem_apTrace hd).mpr
  exact ⟨le_rfl,(min_le_left _ _).trans (le_max_left _ _),by simp⟩

lemma apTrace_upper {c p d : ℕ} (hd : 0<d) (hdiv : d∣anchorDistance c p) :
    max c p∈apTrace c p d := by
  apply (mem_apTrace hd).mpr
  exact ⟨(min_le_left _ _).trans (le_max_left _ _),le_rfl,hdiv⟩

lemma apTrace_c_mem {c p d : ℕ} (hd : 0<d) (hdiv : d∣anchorDistance c p) :
    c∈apTrace c p d := by
  rcases le_total c p with h|h
  · simpa [min_eq_left h] using apTrace_lower (c:=c) (p:=p) hd
  · simpa [max_eq_left h] using apTrace_upper (c:=c) (p:=p) hd hdiv

lemma apTrace_p_mem {c p d : ℕ} (hd : 0<d) (hdiv : d∣anchorDistance c p) :
    p∈apTrace c p d := by
  rcases le_total c p with h|h
  · simpa [max_eq_right h] using apTrace_upper (c:=c) (p:=p) hd hdiv
  · simpa [min_eq_right h] using apTrace_lower (c:=c) (p:=p) hd

lemma apTrace_isAP {c p d : ℕ} (hd : 0<d) :
    ∃ l : ℕ∞,(apTrace c p d:Set ℕ).IsAPOfLength l :=
  ⟨(anchorDistance c p/d+1:ℕ),by unfold apTrace;exact natAP_isAP hd⟩

lemma apTrace_lower_step {c p d : ℕ} (hcp : c≠p) (hd : 0<d)
    (hdiv : d∣anchorDistance c p) : min c p+d∈apTrace c p d := by
  have hle:=Nat.le_of_dvd (anchorDistance_pos hcp) hdiv
  have hdist : min c p+d≤max c p := by
    unfold anchorDistance at hle
    omega
  apply (mem_apTrace hd).mpr
  exact ⟨by omega,hdist,by simp⟩

lemma apTrace_step_divides {c p d e : ℕ} (hcp : c≠p) (hd : 0<d) (he : 0<e)
    (hediv : e∣anchorDistance c p) (hsub : apTrace c p e⊆apTrace c p d) : d∣e := by
  have hh := (mem_apTrace hd).mp (hsub (apTrace_lower_step hcp he hediv))
  simpa using hh.2.2

/-- Every congruent point between two points of an actual progression lies
in the progression; proof uses the real finite index interval, not a hull assumption. -/
lemma natAP_between {a d k u v x : ℕ} (hd : 0<d)
    (hu : u∈natAP a d k) (hv : v∈natAP a d k)
    (hux : u≤x) (hxv : x≤v) (hdiv : d∣(x-u)) : x∈natAP a d k := by
  obtain ⟨i,hi,hui⟩:=mem_natAP.mp hu
  obtain ⟨j,hj,hvj⟩:=mem_natAP.mp hv
  obtain ⟨r,hr⟩:=hdiv
  rw [Nat.mul_comm d r] at hr
  have hx' : a+(i+r)*d=x := by
    rw [Nat.add_mul]
    omega
  have hir : i+r≤j := by
    by_contra hh
    have hjlt : j < i + r := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right hjlt hd
    omega
  exact mem_natAP.mpr ⟨i+r,hir.trans_lt hj,hx'⟩

/-- An AP containing both anchors clips to exactly the grid between them. -/
lemma actual_AP_clip {A : Finset ℕ} {c p : ℕ} (hc : c∈A) (hp : p∈A)
    (hcp : c≠p) (hAP : ∃ l : ℕ∞,(A:Set ℕ).IsAPOfLength l) :
    ∃ d : ℕ,0<d ∧ d∣anchorDistance c p ∧ traceAt A c p=apTrace c p d ∧
      ∀ x∈A,d∣anchorDistance c x := by
  obtain ⟨l,hl⟩:=hAP
  obtain ⟨a,d,hd,hrep⟩:=nat_ap_eq_natAP hl (trace_anchor_card hc hp hcp)
  have hcn: c∈natAP a d A.card := (trace_mem_transport hrep).mp hc
  have hpn: p∈natAP a d A.card := (trace_mem_transport hrep).mp hp
  have hmin : min c p∈natAP a d A.card := by
    rcases le_total c p with hh|hh
    · simpa [min_eq_left hh] using hcn
    · simpa [min_eq_right hh] using hpn
  have hmax : max c p∈natAP a d A.card := by
    rcases le_total c p with hh|hh
    · simpa [max_eq_right hh] using hpn
    · simpa [max_eq_left hh] using hcn
  refine ⟨d,hd,natAP_dvd_anchorDistance hcn hpn,?_,?_⟩
  · ext x
    rw [traceAt,Finset.mem_inter,Finset.mem_Icc,mem_apTrace hd]
    constructor
    · rintro ⟨hx,hlo,hhi⟩
      have hdiv:=natAP_dvd_anchorDistance hmin ((trace_mem_transport hrep).mp hx)
      rw [trace_dist hlo] at hdiv
      exact ⟨hlo,hhi,hdiv⟩
    · rintro ⟨hlo,hhi,hdiv⟩
      exact ⟨(trace_mem_transport hrep).mpr (natAP_between hd hmin hmax hlo hhi hdiv),hlo,hhi⟩
  · intro x hx
    exact natAP_dvd_anchorDistance hcn ((trace_mem_transport hrep).mp hx)

lemma trace_cover_pair {S : Finset ℕ} {u v : ℕ} (hu : u∈S) (hv : v∈S) :
    HasAPCover S {u,v} := by
  have hsmall : ({u,v}:Finset ℕ).card≤2 := by
    have h:=Finset.card_insert_le u ({v}:Finset ℕ)
    simpa using h
  have hne : ({u,v}:Finset ℕ).Nonempty := ⟨u,by simp⟩
  obtain ⟨l,_hl,hAP⟩:=nonempty_small_isAP hne hsmall
  exact ⟨{u,v},trace_anchor_pair_sub hu hv,⟨l,hAP⟩,fun _ h=>h⟩

lemma trace_cover_weaken {S U V : Finset ℕ} (h : HasAPCover S U) (hVU : V⊆U) :
    HasAPCover S V := by
  obtain ⟨A,hAS,hAP,hUA⟩:=h
  exact ⟨A,hAS,hAP,hVU.trans hUA⟩

lemma trace_cover_repeated {S : Finset ℕ} {u v x : ℕ} (hu : u∈S) (hv : v∈S)
    (hx : x=u ∨ x=v) : HasAPCover S {u,v,x} := by
  apply trace_cover_weaken (trace_cover_pair hu hv)
  intro y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy ⊢
  rcases hy with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h]
    exact hx

end Erdos272Prior
