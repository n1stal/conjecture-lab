module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace CDLZigzag
open Finset
noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 2)
/-- Generic finite indexed configuration definitions, using each unordered
pair exactly once via its smaller index. -/
def indexPairs (n:ℕ):Finset (Fin n×Fin n):=
  ((univ:Finset (Fin n)) ×ˢ (univ:Finset (Fin n))).filter (fun ij=>ij.1 < ij.2)
def configFrequency {n:ℕ}(X:Fin n→Point)(d:ℝ):ℕ:=
  ((indexPairs n).filter (fun ij=>dist (X ij.1) (X ij.2)=d)).card
def configDistances {n:ℕ}(X:Fin n→Point):Finset ℝ:=
  (indexPairs n).image (fun ij=>dist (X ij.1) (X ij.2))
def ExactProfile {n:ℕ}(X:Fin n→Point):Prop:=
  Set.BijOn (configFrequency X) (configDistances X:Set ℝ) {k:ℕ|0<k∧k<n}
def ConfigLine {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ a b c:ℝ,(a≠0∨b≠0)∧∀i,a*X i 0+b*X i 1=c
def ConfigCirclePlusPoint {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ c p:Point,∃ r:ℝ,∀ i,dist (X i) c=r∨X i=p

/-- Equal step progression on a line, independent of the labeling. -/
def EquispacedLine {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ a v:Point,v≠0 ∧ Set.range X=Set.range (fun j:Fin n=>a+(j.val:ℝ) • v)

def angularPoint (c:Point) (r θ:ℝ):Point:=
  c+r • WithLp.toLp 2 (fun i:Fin 2=>if i=0 then Real.cos θ else Real.sin θ)

/-- Equal angular step progression on a circle, independent of labeling. -/
def EquispacedCircle {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ c:Point,∃ r θ α:ℝ,0<r ∧ α≠0 ∧
    Set.range X=Set.range (fun j:Fin n=>angularPoint c r (θ+(j.val:ℝ)*α))

/-- Equal angular step on a circle together with the center. Permitting
any arc length and radius strengthens the excluded source family. -/
def EquispacedArcCenter {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ c:Point,∃ r θ α:ℝ,0<r ∧ α≠0 ∧
    Set.range X=insert c (Set.range (fun j:Fin (n-1)=>angularPoint c r (θ+(j.val:ℝ)*α)))

def P (i:ℕ):Point := WithLp.toLp 2 (fun j:Fin 2=>if j=0 then (i:ℝ) else ((i%2:ℕ):ℝ))

@[simp] theorem P0 (i:ℕ):P i 0=i:=by simp [P]
@[simp] theorem P1 (i:ℕ):P i 1=((i%2:ℕ):ℝ):=by simp [P]

theorem P_injective:Function.Injective P:=by
  intro i j h
  have h0:=congrArg (fun p:Point=>p 0) h
  simpa using h0

def lagSq (d:ℕ):ℝ := (d:ℝ)^2+((d%2:ℕ):ℝ)
def lagDist (d:ℕ):ℝ := dist (P 0) (P d)

theorem parity_diff_sq {i j:ℕ} (h:i≤j):
    (((i%2:ℕ):ℝ)-((j%2:ℕ):ℝ))^2=(((j-i)%2:ℕ):ℝ):=by
  have h1:i%2=0∨i%2=1:=by omega
  have h2:j%2=0∨j%2=1:=by omega
  rcases h1 with hi|hi <;> rcases h2 with hj|hj
  all_goals
    have hz: (j-i)%2=if i%2=j%2 then 0 else 1:=by simp [hi,hj]; omega
    rw [hz,hi,hj]
    norm_num

theorem dist_sq_P {i j:ℕ} (h:i≤j):dist (P i) (P j)^2=lagSq (j-i):=by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs,P0,P1,lagSq,parity_diff_sq h,Nat.cast_sub h]
  ring

theorem lagDist_sq (d:ℕ):lagDist d^2=lagSq d:=by
  simpa [lagDist] using (dist_sq_P (i:=0) (j:=d) (Nat.zero_le d))

theorem lagSq_strict:StrictMono lagSq:=by
  intro a b hab
  have ha:a%2≤1:=by omega
  have hb:0≤((b%2:ℕ):ℝ):=by positivity
  by_cases h:a=0
  · subst a
    have hp:0<(b:ℝ):=by exact_mod_cast hab
    simp [lagSq]
    exact add_pos_of_pos_of_nonneg (pow_pos hp _) hb
  · have hA:1≤(a:ℝ):=by exact_mod_cast (show 1≤a by omega)
    have hAB:(a:ℝ)+1≤b:=by exact_mod_cast (show a+1≤b by omega)
    have hmod:((a%2:ℕ):ℝ)≤1:=by exact_mod_cast ha
    unfold lagSq
    nlinarith

theorem lagDist_strict:StrictMono lagDist:=by
  intro a b h
  have hh:=lagSq_strict h
  rw [←lagDist_sq,←lagDist_sq] at hh
  have ha:0≤lagDist a:=dist_nonneg
  have hb:0≤lagDist b:=dist_nonneg
  nlinarith

theorem dist_P_eq_lag {i j:ℕ} (h:i≤j):dist (P i) (P j)=lagDist (j-i):=by
  have hd:=dist_sq_P h
  rw [←lagDist_sq] at hd
  have h1:0≤dist (P i) (P j):=dist_nonneg
  have h2:0≤lagDist (j-i):=dist_nonneg
  nlinarith

def pairs (n:ℕ):Finset (ℕ×ℕ):=
  ((range n) ×ˢ (range n)).filter (fun ij=>ij.1 < ij.2)

def frequency (n:ℕ) (d:ℝ):ℕ:=
  ((pairs n).filter (fun ij=>dist (P ij.1) (P ij.2)=d)).card

def distanceValues (n:ℕ):Finset ℝ:=
  (pairs n).image (fun ij=>dist (P ij.1) (P ij.2))

theorem mem_pairs {n:ℕ} {ij:ℕ×ℕ}:ij∈pairs n ↔ ij.1 < ij.2 ∧ ij.2 < n :=by
  simp [pairs]
  omega

theorem mem_distanceValues {n:ℕ} {d:ℝ}:d∈distanceValues n ↔
    ∃ j:ℕ,0<j ∧ j<n ∧ lagDist j=d :=by
  constructor
  · intro h
    obtain ⟨ij,hp,hd⟩:=mem_image.mp h
    obtain ⟨he,hn⟩:=mem_pairs.mp hp
    refine ⟨ij.2-ij.1,by omega,by omega,?_⟩
    rw [←dist_P_eq_lag he.le,hd]
  · rintro ⟨j,hj,hjn,rfl⟩
    exact mem_image.mpr ⟨(0,j),mem_pairs.mpr ⟨hj,hjn⟩,rfl⟩

theorem frequency_lag (n k:ℕ) (hk:0<k) (hkn:k<n):
    frequency n (lagDist k)=n-k:=by
  unfold frequency
  let f:ℕ→ℕ×ℕ:=fun i=>(i,i+k)
  have he:((pairs n).filter (fun ij=>dist (P ij.1) (P ij.2)=lagDist k))=(range (n-k)).image f :=by
    ext ij
    simp only [mem_filter,mem_image,mem_range,mem_pairs]
    constructor
    · rintro ⟨⟨h,h'⟩,hd⟩
      rw [dist_P_eq_lag h.le] at hd
      have he:=lagDist_strict.injective hd
      refine ⟨ij.1,by omega,?_⟩
      ext <;> simp [f]
      omega
    · rintro ⟨i,hi,rfl⟩
      refine ⟨⟨?_,?_⟩,?_⟩
      · dsimp [f];omega
      · dsimp [f];omega
      · change dist (P i) (P (i+k))=lagDist k
        rw [dist_P_eq_lag (by omega)]
        simp
  rw [he,card_image_of_injective,card_range]
  intro a b h
  exact congrArg Prod.fst h

theorem profile_bijection (n:ℕ):
    Set.BijOn (frequency n) (distanceValues n:Set ℝ) {k:ℕ|0<k∧k<n}:=by
  constructor
  · intro d hd
    obtain ⟨j,hj,hjn,rfl⟩:=mem_distanceValues.mp hd
    rw [frequency_lag n j hj hjn]
    exact ⟨by omega,by omega⟩
  constructor
  · intro d hd e he h
    obtain ⟨j,hj,hjn,rfl⟩:=mem_distanceValues.mp hd
    obtain ⟨k,hk,hkn,rfl⟩:=mem_distanceValues.mp he
    rw [frequency_lag n j hj hjn,frequency_lag n k hk hkn] at h
    congr
    omega
  · intro k hk
    have hk0:0<k:=hk.1
    have hkn:k<n:=hk.2
    refine ⟨lagDist (n-k),mem_distanceValues.mpr ⟨n-k,by omega,by omega,rfl⟩,?_⟩
    rw [frequency_lag n (n-k) (by omega) (by omega)]
    omega

/-- Coordinates of any nondegenerate affine line satisfy a nontrivial
linear equation, which the zigzag witnesses violate. -/
def FitsLine (n:ℕ):Prop :=
  ∃ a b c:ℝ,(a≠0∨b≠0)∧∀i<n,a*P i 0+b*P i 1=c

theorem not_line {n:ℕ} (hn:6≤n):¬FitsLine n:=by
  rintro ⟨a,b,c,hne,h⟩
  have h0:=h 0 (by omega)
  have h1:=h 1 (by omega)
  have h2:=h 2 (by omega)
  norm_num at h0 h1 h2
  have ha:a=0:=by linarith
  have hb:b=0:=by linarith
  simp [ha,hb] at hne

theorem dist_sq_center (i:ℕ) (c:Point):
    dist (P i) c^2=((i:ℝ)-c 0)^2+(((i%2:ℕ):ℝ)-c 1)^2:=by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq,sq_abs]

theorem even_row_not_circle (c:Point) (r:ℝ):
    ∃ i:ℕ,i≤4∧i%2=0∧dist (P i) c≠r:=by
  by_contra! h
  have h0:=h 0 (by norm_num) (by norm_num)
  have h2:=h 2 (by norm_num) (by norm_num)
  have h4:=h 4 (by norm_num) (by norm_num)
  have s0:=dist_sq_center 0 c
  have s2:=dist_sq_center 2 c
  have s4:=dist_sq_center 4 c
  rw [h0] at s0;rw [h2] at s2;rw [h4] at s4
  norm_num at s0 s2 s4
  nlinarith

theorem odd_row_not_circle (c:Point) (r:ℝ):
    ∃ i:ℕ,i≤5∧i%2=1∧dist (P i) c≠r:=by
  by_contra! h
  have h1:=h 1 (by norm_num) (by norm_num)
  have h3:=h 3 (by norm_num) (by norm_num)
  have h5:=h 5 (by norm_num) (by norm_num)
  have s1:=dist_sq_center 1 c
  have s3:=dist_sq_center 3 c
  have s5:=dist_sq_center 5 c
  rw [h1] at s1;rw [h3] at s3;rw [h5] at s5
  norm_num at s1 s3 s5
  nlinarith

def FitsCirclePlusPoint (n:ℕ):Prop :=
  ∃ c p:Point,∃ r:ℝ,∀ i<n,dist (P i) c=r∨P i=p

theorem not_circle_plus_point {n:ℕ}(hn:6≤n):¬FitsCirclePlusPoint n:=by
  rintro ⟨c,p,r,h⟩
  obtain ⟨i,hi,hie,hin⟩:=even_row_not_circle c r
  obtain ⟨j,hj,hjo,hjn⟩:=odd_row_not_circle c r
  have hpi: P i=p:=(h i (by omega)).resolve_left hin
  have hpj:P j=p:=(h j (by omega)).resolve_left hjn
  have he:=P_injective (hpi.trans hpj.symm)
  omega

/-- For every n≥6 a genuine planar zigzag has exactly the n−1 distinct
distance multiplicities 1 through n−1, yet is not contained in a line or
even a circle together with a single exceptional point. This disproves
the strengthened three-family classification in CDL Problem 5.2. -/
theorem zigzag_counterexample (n:ℕ) (hn:6≤n):
    Function.Injective P ∧
    Set.BijOn (frequency n) (distanceValues n:Set ℝ) {k:ℕ|0<k∧k<n} ∧
    ¬FitsLine n ∧ ¬FitsCirclePlusPoint n :=
  ⟨P_injective,profile_bijection n,not_line hn,not_circle_plus_point hn⟩

#print axioms zigzag_counterexample

def zig (n:ℕ)(i:Fin n):Point:=P i.val

theorem toNatPair_injective {n:ℕ} : Function.Injective
    (fun ij:Fin n×Fin n=>(ij.1.val,ij.2.val)):=by
  intro i j h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem indexed_to_nat (n:ℕ):
    (indexPairs n).image (fun ij=>(ij.1.val,ij.2.val))=pairs n:=by
  ext ij
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩:=mem_image.mp h
    have hl:p.1<p.2:=(mem_filter.mp hp).2
    exact mem_pairs.mpr ⟨hl,p.2.isLt⟩
  · intro h
    obtain ⟨hle,hj⟩:=mem_pairs.mp h
    let p:Fin n×Fin n:=(⟨ij.1,by omega⟩,⟨ij.2,hj⟩)
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hle⟩,rfl⟩

theorem zig_distances (n:ℕ):configDistances (zig n)=distanceValues n:=by
  rw [distanceValues,←indexed_to_nat,Finset.image_image]
  rfl

theorem zig_frequency (n:ℕ)(d:ℝ):configFrequency (zig n) d=frequency n d:=by
  unfold configFrequency frequency
  let f:Fin n×Fin n→ℕ×ℕ:=fun ij=>(ij.1.val,ij.2.val)
  have he:((indexPairs n).filter (fun ij=>dist (zig n ij.1) (zig n ij.2)=d)).image f =
      (pairs n).filter (fun ij=>dist (P ij.1) (P ij.2)=d):=by
    rw [←indexed_to_nat]
    ext ij
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨p,⟨hp,hd⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,hd⟩
    · rintro ⟨⟨p,hp,rfl⟩,hd⟩
      exact ⟨p,⟨hp,hd⟩,rfl⟩
  rw [←he,card_image_of_injective _ toNatPair_injective]

theorem zig_profile (n:ℕ):ExactProfile (zig n):=by
  unfold ExactProfile
  rw [zig_distances,show configFrequency (zig n)=frequency n from funext (zig_frequency n)]
  exact profile_bijection n

theorem zig_config_not_line {n:ℕ}(hn:6≤n):¬ConfigLine (zig n):=by
  rintro ⟨a,b,c,hne,h⟩
  apply not_line hn
  exact ⟨a,b,c,hne,fun i hi=>h (⟨i,hi⟩:Fin n)⟩

theorem zig_config_not_circle_plus {n:ℕ}(hn:6≤n):¬ConfigCirclePlusPoint (zig n):=by
  rintro ⟨c,p,r,h⟩
  apply not_circle_plus_point hn
  exact ⟨c,p,r,fun i hi=>h (⟨i,hi⟩:Fin n)⟩

theorem zig_config_injective (n:ℕ):Function.Injective (zig n):=by
  intro a b h
  exact Fin.ext (P_injective h)

theorem exact_profile_card_image {n:ℕ}{X:Fin n→Point}(h:ExactProfile X):
    (configDistances X).card=n-1 ∧
    (configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1):=by
  have he:(configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1):=by
    ext k
    constructor
    · intro hk
      obtain ⟨d,hd,rfl⟩:=mem_image.mp hk
      obtain ⟨lo,hi⟩:=h.1 hd
      apply Finset.mem_Icc.mpr
      omega
    · intro hk
      obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hk
      have hpos:0<k∧k<n:=by omega
      obtain ⟨d,hd,rfl⟩:=h.2.2 hpos
      exact mem_image.mpr ⟨d,hd,rfl⟩
  refine ⟨?_,he⟩
  have hh:=congrArg Finset.card he
  rw [card_image_of_injOn h.2.1,Nat.card_Icc] at hh
  omega

/-- Uniform counterexample in the actual n-point Euclidean configuration
model. The profile is stated both through pair frequencies and exact cardinality. -/
theorem all_n_counterexample_proof (n:ℕ)(hn:6≤n):
    ∃ X:Fin n→Point,Function.Injective X ∧
      (configDistances X).card=n-1 ∧
      (configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1) ∧
      ¬ConfigLine X ∧ ¬ConfigCirclePlusPoint X :=by
  obtain ⟨hc,he⟩:=exact_profile_card_image (zig_profile n)
  exact ⟨zig n,zig_config_injective n,hc,he,zig_config_not_line hn,zig_config_not_circle_plus hn⟩

/-- Negative answer to Problem 5.2, in fact excluding the entire broader
classes of points fitting any line or any circle plus any exceptional point. -/
theorem problem_5_2_false_proof:
    ¬∃ N:ℕ,∀ n≥N,∀ X:Fin n→Point,Function.Injective X →
      (configDistances X).card=n-1 →
      (configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1) →
      ConfigLine X ∨ ConfigCirclePlusPoint X :=by
  rintro ⟨N,h⟩
  let n:=max N 6
  obtain ⟨X,hinj,hc,he,hl,hq⟩:=all_n_counterexample_proof n (le_max_right _ _)
  exact (h n (le_max_left _ _) X hinj hc he).elim hl hq

#print axioms all_n_counterexample_proof
#print axioms problem_5_2_false_proof

theorem equispacedLine_fits {n:ℕ}{X:Fin n→Point}(h:EquispacedLine X):ConfigLine X:=by
  obtain ⟨a,v,hv,he⟩:=h
  have hne:v 1≠0 ∨ -v 0≠0:=by
    by_contra! hz
    apply hv
    ext i
    fin_cases i
    · change v 0=0
      linarith [hz.2]
    · exact hz.1
  refine ⟨v 1,-v 0,v 1*a 0-v 0*a 1,hne,?_⟩
  intro i
  have hi:X i∈Set.range X:=⟨i,rfl⟩
  rw [he] at hi
  obtain ⟨j,hj⟩:=hi
  rw [←hj]
  change v 1*(a 0+(j.val:ℝ)*v 0)+(-v 0)*(a 1+(j.val:ℝ)*v 1)=_
  ring

theorem angularPoint_dist (c:Point) (r θ:ℝ) (hr:0<r):
    dist (angularPoint c r θ) c=r:=by
  have hh:dist (angularPoint c r θ) c^2=r^2:=by
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
    simp only [Real.dist_eq,sq_abs]
    change (c 0+r*Real.cos θ-c 0)^2+(c 1+r*Real.sin θ-c 1)^2=r^2
    linear_combination r^2*(Real.cos_sq_add_sin_sq θ)
  nlinarith [dist_nonneg (x:=angularPoint c r θ) (y:=c)]

theorem equispacedCircle_fits {n:ℕ}{X:Fin n→Point}(h:EquispacedCircle X):
    ConfigCirclePlusPoint X:=by
  obtain ⟨c,r,θ,α,hr,_,he⟩:=h
  refine ⟨c,c,r,?_⟩
  intro i
  left
  have hi:X i∈Set.range X:=⟨i,rfl⟩
  rw [he] at hi
  obtain ⟨j,hj⟩:=hi
  rw [←hj]
  exact angularPoint_dist c r _ hr

theorem equispacedArcCenter_fits {n:ℕ}{X:Fin n→Point}(h:EquispacedArcCenter X):
    ConfigCirclePlusPoint X:=by
  obtain ⟨c,r,θ,α,hr,_,he⟩:=h
  refine ⟨c,c,r,?_⟩
  intro i
  have hi:X i∈Set.range X:=⟨i,rfl⟩
  rw [he] at hi
  rcases Set.mem_insert_iff.mp hi with h|⟨j,hj⟩
  · exact Or.inr h
  · left
    rw [←hj]
    exact angularPoint_dist c r _ hr

theorem source_problem_5_2_false_proof:
    ¬∃ N:ℕ,∀ n≥N,∀ X:Fin n→Point,Function.Injective X →
      (configDistances X).card=n-1 →
      (configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1) →
      EquispacedLine X ∨ EquispacedCircle X ∨ EquispacedArcCenter X :=by
  rintro ⟨N,h⟩
  let n:=max N 6
  obtain ⟨X,hinj,hc,he,hl,hq⟩:=all_n_counterexample_proof n (le_max_right _ _)
  rcases h n (le_max_left _ _) X hinj hc he with l|c|a
  · exact hl (equispacedLine_fits l)
  · exact hq (equispacedCircle_fits c)
  · exact hq (equispacedArcCenter_fits a)

#print axioms source_problem_5_2_false_proof
end
end CDLZigzag
