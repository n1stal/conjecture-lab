module
public import SSExtFinal

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- Distinct present directions have lcm times minimum span at most n. -/
theorem order_present_compatible {k n d e : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hF : AdmissibleK k n F) (hne : d≠e)
    (hd : (apDir F d).Nonempty) (he : (apDir F e).Nonempty) :
    d*e ≤ (n/(k-1))*Nat.gcd d e := by
  obtain ⟨S,hS⟩:=hd
  obtain ⟨T,hT⟩:=he
  obtain ⟨hSF,hs⟩:=mem_filter.mp hS
  obtain ⟨hTF,ht⟩:=mem_filter.mp hT
  have hST : S≠T := by
    intro hh
    subst T
    exact hne (hasStep_unique hs ht)
  have hsize := hF.2 S hSF T hTF hST
  obtain ⟨l,_,hl⟩:=hF.1.2 hSF hTF hST
  obtain ⟨j,hj⟩:=hasStep_of_prog ⟨l,hl⟩ (hk.trans hsize)
  obtain ⟨x,hx,hy⟩:=hasStep_adjacent_exists hj
  have hdv := hasStep_dvd_diff hs (mem_inter.mp hx).1 (mem_inter.mp hy).1 (by omega : x≤x+j)
  have hev := hasStep_dvd_diff ht (mem_inter.mp hx).2 (mem_inter.mp hy).2 (by omega : x≤x+j)
  simp only [Nat.add_sub_cancel_left] at hdv hev
  have hL:=Nat.le_of_dvd hj.1 (Nat.lcm_dvd hdv hev)
  have hspan : j*(k-1)≤n := by
    obtain ⟨hj0,hjc,r,b,hr,hrep⟩:=hj
    let last:=b+((S∩T).card-1)
    have hm : r+j*last∈S∩T := by
      have hm' : r+j*last∈nativeAP j r b (S∩T).card :=
        mem_nativeAP.mpr ⟨last,by dsimp [last];omega,by dsimp [last];omega,rfl⟩
      exact Eq.mpr (congrArg (fun V : Finset ℕ=>r+j*last∈V) hrep) hm' 
    have hlast := (mem_Icc.mp (ext_row_ground hF hSF (mem_inter.mp hm).1)).2
    have hidx : k-1≤last := by dsimp [last];omega
    exact (Nat.mul_le_mul_left j hidx).trans (by omega)
  have hjs : j≤n/(k-1) := (Nat.le_div_iff_mul_le (by omega : 0<k-1)).mpr hspan
  have hmul := Nat.mul_le_mul_left (Nat.gcd d e) (hL.trans hjs)
  rw [Nat.gcd_mul_lcm] at hmul
  simpa only [Nat.mul_comm] using hmul

/-- Harmless ceiling slack in upperCell gives this exact scalar lower bound. -/
theorem order_upper_cell_lower {n d : ℕ} (hd : 0<d) :
    n*n ≤ 4*d*d*upperCell n d := by
  let q:=n/d
  have hn : n≤d*(q+1) := by
    change n≤d*(n/d+1)
    exact (Nat.lt_mul_div_succ n hd).le
  have hu : (q+1)*(q+1)≤4*upperCell n d := by
    have hm := Nat.mod_lt ((q+3)^2) (by decide : 0<4)
    have hs := Nat.mod_add_div ((q+3)^2) 4
    change (q+1)*(q+1)≤4*((q+3)^2/4)
    nlinarith
  calc
    n*n ≤ (d*(q+1))*(d*(q+1)) := Nat.mul_le_mul hn hn
    _ = (d*d)*((q+1)*(q+1)) := by ring
    _ ≤ (d*d)*(4*upperCell n d) := Nat.mul_le_mul_left _ hu
    _ = 4*d*d*upperCell n d := by ring

/-- Absolute lower directional deficit on the exact natural second-order scale.
This does not yet subtract the crooked rows; uniform purity does that later. -/
theorem order_direction_deficit_lower {k n : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hkn : k≤n) (hn : 64≤n) (hF : AdmissibleK k n F) :
    n*(k-1)*((n/(k-1)).sqrt+1) ≤ 256*deficit n F := by
  classical
  let s:=k-1
  let g:=n/s
  let q:=g.sqrt
  let w:=q+1
  have hs : 0<s := by dsimp [s];omega
  have hg : 1≤g := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    simpa [s] using (show k-1≤n by omega)
  have hq : 1≤q := Nat.le_sqrt.mpr (by simpa using hg)
  have hw : 0<w := by dsimp [w];omega
  have hwg : g<w*w := by
    have h := Nat.sqrt_le_add g
    change g≤q*q+q+q at h
    dsimp [w]
    nlinarith
  have hwsq : w*w≤4*g := by
    have hwq : w≤2*q := by dsimp [w];omega
    calc
      w*w ≤ (2*q)*(2*q) := Nat.mul_le_mul hwq hwq
      _ = 4*(q*q) := by ring
      _ ≤ 4*g := Nat.mul_le_mul_left _ (Nat.sqrt_le g)
  have hgN : g≤n := Nat.div_le_self _ _
  have hnq : 8≤n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hqN : q≤n.sqrt := Nat.sqrt_le_sqrt hgN
  have h4w : 4*w≤n := by
    have hwN : w≤n.sqrt+1 := by dsimp [w];omega
    have hh : 4*(n.sqrt+1)≤n.sqrt*n.sqrt := by
      have h := Nat.mul_le_mul_right n.sqrt hnq
      nlinarith
    exact ((Nat.mul_le_mul_left 4 hwN).trans hh).trans (Nat.sqrt_le n)
  have hpair (a : ℕ) (ha : w≤a) :
      ¬((apDir F a).Nonempty ∧ (apDir F (a+1)).Nonempty) := by
    rintro ⟨haF,hbF⟩
    have h := order_present_compatible hk hF (by omega : a≠a+1) haF hbF
    have hd : Nat.gcd a (a+1)=1 := by
      rw [Nat.add_comm a 1,Nat.gcd_add_self_right,Nat.gcd_one_right]
    rw [hd,mul_one] at h
    change a*(a+1)≤g at h
    have hprod : w*w≤a*(a+1) := Nat.mul_le_mul ha (by omega)
    omega
  let pick (i : ℕ) := if (apDir F (2*w+2*i)).Nonempty then 2*w+2*i+1 else 2*w+2*i
  have hpick (i : ℕ) : 2*w+2*i≤pick i ∧ pick i≤2*w+2*i+1 := by
    by_cases h : (apDir F (2*w+2*i)).Nonempty <;> simp [pick,h]
  have hzero (i : ℕ) : (apDir F (pick i)).card=0 := by
    have ha : w≤2*w+2*i := by omega
    by_cases hp : (apDir F (2*w+2*i)).Nonempty
    · have hnot : ¬(apDir F (2*w+2*i+1)).Nonempty :=
        fun hh=>hpair _ ha ⟨hp,hh⟩
      dsimp only [pick]
      rw [ite_eq_left hp,Finset.not_nonempty_iff_eq_empty.mp hnot,Finset.card_empty]
    · dsimp only [pick]
      rw [ite_eq_right hp,Finset.not_nonempty_iff_eq_empty.mp hp,Finset.card_empty]
  let P := (range w).image pick
  have hPinj : Set.InjOn pick (range w : Set ℕ) := by
    intro i hi j hj he
    have hi' := hpick i
    have hj' := hpick j
    omega
  have hPc : P.card=w := by
    change ((range w).image pick).card=w
    rw [card_image_of_injOn hPinj,card_range]
  have hPspec {d : ℕ} (hd : d∈P) :
      1≤d ∧ d≤4*w ∧ (apDir F d).card=0 := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hd
    have hp := hpick i
    have hi' := mem_range.mp hi
    exact ⟨by omega,by omega,hzero i⟩
  have hPsub : P⊆Icc 1 n := by
    intro d hd
    exact mem_Icc.mpr ⟨(hPspec hd).1,(hPspec hd).2.1.trans h4w⟩
  have hper (d : ℕ) (hd : d∈P) :
      n*n≤(64*w*w)*(upperCell n d-(apDir F d).card) := by
    obtain ⟨hd0,hd4,hdz⟩:=hPspec hd
    rw [hdz,Nat.sub_zero]
    have h := order_upper_cell_lower (n:=n) (show 0<d by omega)
    calc
      n*n ≤ 4*d*d*upperCell n d := h
      _ ≤ (4*(4*w)*(4*w))*upperCell n d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd4) hd4)
      _ = (64*w*w)*upperCell n d := by ring
  have hsum : w*(n*n)≤(64*w*w)*deficit n F := by
    calc
      w*(n*n) = ∑ d∈P,n*n := by simp [hPc]
      _ ≤ ∑ d∈P,(64*w*w)*(upperCell n d-(apDir F d).card) :=
        Finset.sum_le_sum hper
      _ = (64*w*w)*(∑ d∈P,(upperCell n d-(apDir F d).card)) := by rw [Finset.mul_sum]
      _ ≤ (64*w*w)*deficit n F := by
        apply Nat.mul_le_mul_left
        unfold deficit
        exact Finset.sum_le_sum_of_subset_of_nonneg hPsub (by intros; exact Nat.zero_le _)
  have hdiv : g*s≤n := Nat.div_mul_le_self n s
  have hscale : s*(w*w)≤4*n := by
    calc
      s*(w*w)≤s*(4*g) := Nat.mul_le_mul_left _ hwsq
      _ = 4*(g*s) := by ring
      _ ≤ 4*n := Nat.mul_le_mul_left _ hdiv
  have hcancel : n*n≤64*w*deficit n F := by
    apply Nat.le_of_mul_le_mul_left (c:=w) _ hw
    calc w*(n*n) ≤ (64*w*w)*deficit n F := hsum
      _ = w*(64*w*deficit n F) := by ring
  change n*s*w≤256*deficit n F
  apply Nat.le_of_mul_le_mul_left (c:=w) _ hw
  calc
    w*(n*s*w) = n*(s*(w*w)) := by ring
    _ ≤ n*(4*n) := Nat.mul_le_mul_left _ hscale
    _ = 4*(n*n) := by ring
    _ ≤ 4*(64*w*deficit n F) := Nat.mul_le_mul_left _ hcancel
    _ = w*(256*deficit n F) := by ring

/-- Existential-constant form of the uniform missing-step estimate. -/
theorem order_missing_constants : ∃ C≥1,∃ N,∀ k n F,2≤k→k≤n→N≤n→
    AdmissibleK k n F → n*(k-1)*((n/(k-1)).sqrt+1)≤C*deficit n F := by
  exact ⟨256,by decide,64,fun _ _ _ hk hkn hn hF=>order_direction_deficit_lower hk hkn hn hF⟩

end SimonovitsSos

#print axioms SimonovitsSos.order_direction_deficit_lower
#print axioms SimonovitsSos.order_missing_constants
