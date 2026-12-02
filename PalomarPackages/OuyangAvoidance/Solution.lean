module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace OuyangAvoidance
open Finset

def good : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, a => a % 3 = 2 ∨ (a % 3 = 0 ∧ good k (a / 3))

def shifts : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => insert 1 ((shifts k).image (fun x => 3*x))

def dense : ℕ → ℕ → Finset ℕ
  | 0, N => range N
  | k+1, N => ((dense k N).image (fun x => 3*x)) ∪
      ((range (3^k*N)).image (fun x => 3*x+2))

theorem shifts_card (k : ℕ) : (shifts k).card = k+1 := by
  induction k with
  | zero => simp [shifts]
  | succ k ih =>
    rw [shifts, card_insert_of_notMem]
    · rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega), ih]
    · simp only [mem_image, not_exists, not_and]
      intro a _ h
      omega

theorem shifts_lt (k f : ℕ) (hf : f ∈ shifts k) : f < 3^k := by
  induction k generalizing f with
  | zero => simp [shifts] at hf; omega
  | succ k ih =>
    simp only [shifts, mem_insert, mem_image] at hf
    rw [pow_succ]
    have hp : 0 < 3^k := by positivity
    rcases hf with rfl | ⟨g,hg,rfl⟩
    · omega
    · have := ih g hg; omega

theorem dense_iff (k N a : ℕ) : a ∈ dense k N ↔ a < 3^k*N ∧ good k a := by
  induction k generalizing a with
  | zero => simp [dense, good]
  | succ k ih =>
    simp only [dense, mem_union, mem_image, mem_range, ih, good, pow_succ]
    constructor
    · rintro (⟨b,⟨hb,hg⟩,rfl⟩ | ⟨b,hb,rfl⟩)
      · constructor
        · nlinarith
        · right; constructor
          · omega
          · have : (3*b)/3 = b := by omega
            rwa [this]
      · constructor
        · nlinarith
        · left; omega
    · rintro ⟨ha, (h2 | ⟨h0,hg⟩)⟩
      · right
        refine ⟨a/3,?_,by omega⟩
        by_contra! h
        have : 3*(a/3) ≤ a := by omega
        nlinarith
      · left
        refine ⟨a/3,⟨?_,hg⟩,by omega⟩
        by_contra! h
        have : 3*(a/3) ≤ a := by omega
        nlinarith

theorem dense_card (k N : ℕ) : 2*(dense k N).card = (3^k+1)*N := by
  induction k with
  | zero => simp [dense]
  | succ k ih =>
    rw [dense, card_union_of_disjoint]
    · rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega),
          card_image_of_injective _ (by intro a b h; dsimp at h; omega), card_range, pow_succ]
      nlinarith
    · rw [disjoint_left]
      intro a ha hb
      obtain ⟨x,_,hx⟩ := mem_image.mp ha
      obtain ⟨y,_,hy⟩ := mem_image.mp hb
      omega

theorem private_shift (k a : ℕ) (ha : good k a) :
    ∃ t f : ℕ, t+f=a ∧ f ∈ shifts k ∧
      ∀ g ∈ shifts k, good k (t+g) → t+g=a := by
  induction k generalizing a with
  | zero =>
    refine ⟨a,0,by omega,by simp [shifts],?_⟩
    intro g hg _
    simp [shifts] at hg
    omega
  | succ k ih =>
    simp only [good] at ha
    rcases ha with h2 | ⟨h0,hg⟩
    · refine ⟨a-1,1,by omega,by simp [shifts],?_⟩
      intro g hgm hgood
      simp only [shifts, mem_insert, mem_image] at hgm
      rcases hgm with rfl | ⟨g',_,rfl⟩
      · omega
      · simp only [good] at hgood
        omega
    · obtain ⟨t,f,ht,hf,hpriv⟩ := ih (a/3) hg
      refine ⟨3*t,3*f,by omega,by simp [shifts,hf],?_⟩
      intro g hgm hgood
      simp only [shifts, mem_insert, mem_image] at hgm
      rcases hgm with rfl | ⟨g',hg',rfl⟩
      · simp only [good] at hgood
        omega
      · simp only [good] at hgood
        rcases hgood with hbad | ⟨_,hgood⟩
        · omega
        · have he : (3*t+3*g')/3=t+g' := by omega
          rw [he] at hgood
          have := hpriv g' hg' hgood
          omega



noncomputable def pick (k : ℕ) (a : ℕ) (ha : good k a) : ℕ :=
  Classical.choose (private_shift k a ha)

theorem pick_spec (k a : ℕ) (ha : good k a) :
    (∃ f ∈ shifts k, pick k a ha+f=a) ∧
      ∀ g ∈ shifts k, good k (pick k a ha+g) → pick k a ha+g=a := by
  obtain ⟨f,hf,hmem,hpriv⟩ := Classical.choose_spec (private_shift k a ha)
  exact ⟨⟨f,hmem,hf⟩,hpriv⟩

theorem pick_le (k a : ℕ) (ha : good k a) : pick k a ha ≤ a := by
  obtain ⟨f,_,h⟩ := (pick_spec k a ha).1
  omega

theorem pick_inj (k a b : ℕ) (ha : good k a) (hb : good k b)
    (h : pick k a ha=pick k b hb) : a=b := by
  obtain ⟨f,hf,hfb⟩ := (pick_spec k b hb).1
  rw [← h] at hfb
  have hh : good k (pick k a ha + f) := by rwa [hfb]
  have he := (pick_spec k a ha).2 f hf hh
  omega

def restricted {p : ℕ} (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)) :
    Finset (ZMod p) := ((A.product B).filter (fun z => z ∉ R)).image (fun z => z.1+z.2)

def Matching {p : ℕ} (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)) : Prop :=
    R ⊆ A.product B ∧
    (∀ a b₁ b₂, (a,b₁) ∈ R → (a,b₂) ∈ R → b₁=b₂) ∧
    (∀ a₁ a₂ b, (a₁,b) ∈ R → (a₂,b) ∈ R → a₁=a₂) ∧
    (∀ b ∈ B, ∃ a ∈ A, (a,b) ∈ R)

theorem cast_inj_of_lt {p a b : ℕ} (ha : a<p) (hb : b<p)
    (h : (a : ZMod p)=(b : ZMod p)) : a=b := by
  have hv := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using hv

/-- The recursive integer construction transfers to every modulus large enough,
    by choosing complete periods and keeping each private translate wrap-free. -/
theorem avoidance_aux (p k N : ℕ) (hbound : 3^k*N+3^k ≤ p) (hlarge : p < (3^k+1)*N) :
    ∃ A B F : Finset (ZMod p), ∃ R : Finset (ZMod p × ZMod p),
      A.card=B.card ∧ p<A.card+B.card ∧ Matching A B R ∧
      F.card=k+1 ∧ Disjoint F (restricted A B R) := by
  classical
  let D := dense k N
  have hd : ∀ a ∈ D, a<3^k*N ∧ good k a := fun a ha => (dense_iff k N a).mp ha
  let t : ℕ → ℕ := fun a => if h : good k a then pick k a h else 0
  have t_eq (a : ℕ) (h : good k a) : t a=pick k a h := dite_eq_left h
  have tle (a : ℕ) (ha : a ∈ D) : t a≤a := by
    rw [t_eq a (hd a ha).2]; exact pick_le k a _
  have tinj (a b : ℕ) (ha : a∈D) (hb : b∈D) (he : t a=t b) : a=b := by
    rw [t_eq a (hd a ha).2,t_eq b (hd b hb).2] at he
    exact pick_inj k a b _ _ he
  have hpw : 0<3^k := by positivity
  have hqN : 3^k*N ≤ p := le_trans (Nat.le_add_right _ _) hbound
  have ppos : 0<p := by omega
  have acast_inj (a b : ℕ) (ha : a∈D) (hb : b∈D) (he : (a:ZMod p)=(b:ZMod p)) : a=b :=
    cast_inj_of_lt (by have := (hd a ha).1; omega) (by have := (hd b hb).1; omega) he
  have bcast_inj (a b : ℕ) (ha : a∈D) (hb : b∈D) (he : -(t a:ZMod p)= -(t b:ZMod p)) : a=b := by
    apply tinj a b ha hb
    apply cast_inj_of_lt (p := p) (a := t a) (b := t b) (by have := (hd a ha).1; have := tle a ha; omega)
      (by have := (hd b hb).1; have := tle b hb; omega)
    exact neg_injective he
  let A := D.image (fun a : ℕ => (a:ZMod p))
  let B := D.image (fun a => -(t a:ZMod p))
  let R := D.image (fun a : ℕ => ((a:ZMod p),-(t a:ZMod p)))
  let F := (shifts k).image (fun f : ℕ => (f:ZMod p))
  have hA : A.card=D.card := card_image_of_injOn (fun a ha b hb h => acast_inj a b ha hb h)
  have hB : B.card=D.card := card_image_of_injOn (fun a ha b hb h => bcast_inj a b ha hb h)
  have hF : F.card=k+1 := by
    change ((shifts k).image (fun f : ℕ => (f:ZMod p))).card = k+1
    rw [card_image_of_injOn,shifts_card]
    intro a ha b hb he
    apply cast_inj_of_lt (by have := shifts_lt k a ha; omega) (by have := shifts_lt k b hb; omega) he
  refine ⟨A,B,F,R,by omega,?_,?_,hF,?_⟩
  · have he := dense_card k N
    change 2*D.card=(3^k+1)*N at he
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩,mem_image.mpr ⟨a,ha,rfl⟩⟩
    · intro a b₁ b₂ h₁ h₂
      obtain ⟨x,hx,hxe⟩ := mem_image.mp h₁
      obtain ⟨y,hy,hye⟩ := mem_image.mp h₂
      have he := acast_inj x y hx hy ((congrArg Prod.fst hxe).trans (congrArg Prod.fst hye).symm)
      subst y
      exact (congrArg Prod.snd hxe).symm.trans (congrArg Prod.snd hye)
    · intro a₁ a₂ b h₁ h₂
      obtain ⟨x,hx,hxe⟩ := mem_image.mp h₁
      obtain ⟨y,hy,hye⟩ := mem_image.mp h₂
      have he := bcast_inj x y hx hy ((congrArg Prod.snd hxe).trans (congrArg Prod.snd hye).symm)
      subst y
      exact (congrArg Prod.fst hxe).symm.trans (congrArg Prod.fst hye)
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact ⟨(a:ZMod p),mem_image.mpr ⟨a,ha,rfl⟩,mem_image.mpr ⟨a,ha,rfl⟩⟩
  · rw [disjoint_left]
    intro z hz hres
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,y⟩,hxy,hsum⟩ := mem_image.mp hres
    obtain ⟨hprod,hnot⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hprod
    obtain ⟨a,ha,hae⟩ := mem_image.mp hx
    obtain ⟨b,hb,hbe⟩ := mem_image.mp hy
    have hsum' : (a : ZMod p)-(t b:ZMod p)=(f:ZMod p) := by
      rw [← hae,← hbe] at hsum
      simpa only [sub_eq_add_neg] using hsum
    have hcast : (a:ZMod p)=((t b+f:ℕ):ZMod p) := by
      rw [Nat.cast_add]
      exact (sub_eq_iff_eq_add.mp hsum').trans (add_comm _ _)
    have hnat : a=t b+f := cast_inj_of_lt (by have := (hd a ha).1; omega)
      (by have := (hd b hb).1; have := tle b hb; have := shifts_lt k f hf; omega) hcast
    have hgood : good k (t b+f) := by rw [← hnat]; exact (hd a ha).2
    have hpriv := (pick_spec k b (hd b hb).2).2 f hf
    rw [t_eq b (hd b hb).2] at hgood hnat
    have he := hpriv hgood
    have hab : a=b := by omega
    subst b
    apply hnot
    exact mem_image.mpr ⟨a,ha,Prod.ext hae hbe⟩



/-- Explicit logarithmic avoidance: k+1 absent sums as soon as p ≥ 4·9^k.
    No primality needed for the construction; in particular it holds in every
    sufficiently large prime field. -/
theorem logarithmic_avoidance (p k : ℕ) (hp : 4*(3^k)^2 ≤ p) :
    ∃ A B F : Finset (ZMod p), ∃ R : Finset (ZMod p × ZMod p),
      A.card=B.card ∧ p<A.card+B.card ∧ Matching A B R ∧
      F.card=k+1 ∧ Disjoint F (restricted A B R) := by
  let q := 3^k
  have hq : 0<q := by dsimp [q]; positivity
  have hp' : 4*q^2 ≤ p := hp
  let d := p/q
  have hd : 4*q ≤ d := by
    apply (Nat.le_div_iff_mul_le hq).2
    nlinarith
  let N := d-1
  have hN : N+1=d := by dsimp [N]; omega
  have hmul : q*N+q=q*d := by nlinarith
  have hmod : p%q+q*d=p := Nat.mod_add_div p q
  have hrem : p%q<q := Nat.mod_lt _ hq
  have hNbig : 2*q≤N := by dsimp [N]; omega
  apply avoidance_aux p k N
  · change q*N+q ≤ p
    omega
  · change p < (q+1)*N
    calc
      p = p%q + q*d := hmod.symm
      _ < q*N + 2*q := by omega
      _ ≤ (q+1)*N := by nlinarith

/-- The exact unbounded avoiding-set question: for every requested number m,
    all sufficiently large prime fields (in fact all residue rings) have
    a matching example above the sum-cardinality threshold p. -/
theorem unbounded_avoidance (m : ℕ) :
    ∃ P : ℕ, ∀ p : ℕ, P≤p → Nat.Prime p →
      ∃ A B F : Finset (ZMod p), ∃ R : Finset (ZMod p × ZMod p),
        A.card=B.card ∧ p<A.card+B.card ∧ Matching A B R ∧
        m≤F.card ∧ Disjoint F (restricted A B R) := by
  refine ⟨4*(3^m)^2,?_⟩
  intro p hp _
  obtain ⟨A,B,F,R,hAB,hbig,hR,hF,hdisj⟩ := logarithmic_avoidance p m hp
  exact ⟨A,B,F,R,hAB,hbig,hR,by omega,hdisj⟩

theorem good_period (k a : ℕ) : good k (a+3^k) ↔ good k a := by
  induction k generalizing a with
  | zero => simp [good]
  | succ k ih =>
    simp only [good,pow_succ]
    have hm : (a+3^k*3)%3=a%3 := by omega
    have hd : (a+3^k*3)/3=a/3+3^k := by omega
    rw [hm,hd,ih]

/-- The private-translate construction in Remark 4.2 works for arbitrarily
    many shifts while preserving periodic density greater than one half. -/
theorem periodic_private (k : ℕ) :
    ∃ q : ℕ, 0<q ∧ ∃ F : Finset ℕ, ∃ S : ℕ → Prop,
      F.card=k+1 ∧ (∀ a, S (a+q) ↔ S a) ∧
      (∃ C : Finset ℕ, (∀ a, a∈C ↔ a<q ∧ S a) ∧ 2*C.card=q+1) ∧
      (∀ a, S a → ∃ t f : ℕ, t+f=a ∧ f∈F ∧
        ∀ g∈F, S (t+g) → t+g=a) := by
  refine ⟨3^k,by positivity,shifts k,good k,shifts_card k,good_period k,?_,private_shift k⟩
  refine ⟨dense k 1,?_,?_⟩
  · intro a
    simpa only [Nat.mul_one] using dense_iff k 1 a
  · simpa only [Nat.mul_one] using dense_card k 1

theorem restricted_bound (p k : ℕ) (hp : 4*(3^k)^2 ≤ p) :
    ∃ A B : Finset (ZMod p), ∃ R : Finset (ZMod p × ZMod p),
      A.card=B.card ∧ p<A.card+B.card ∧ Matching A B R ∧
      (restricted A B R).card+(k+1)≤p := by
  have hq : 0<3^k := by positivity
  have hp0 : 0<p := by nlinarith
  let _ : NeZero p := ⟨by omega⟩
  obtain ⟨A,B,F,R,hAB,hbig,hR,hF,hdisj⟩ := logarithmic_avoidance p k hp
  refine ⟨A,B,R,hAB,hbig,hR,?_⟩
  have h := (F ∪ restricted A B R).card_le_univ
  rw [card_union_of_disjoint hdisj,ZMod.card,hF] at h
  omega

end OuyangAvoidance
#print axioms OuyangAvoidance.restricted_bound
#print axioms OuyangAvoidance.periodic_private
#print axioms OuyangAvoidance.logarithmic_avoidance
#print axioms OuyangAvoidance.unbounded_avoidance
