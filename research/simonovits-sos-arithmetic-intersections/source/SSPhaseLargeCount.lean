module
public import SSPhaseLargeGeometry

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem phase_endpoint_ground {k n d : ℕ} {F : Finset (Finset ℕ)} {S : Finset ℕ}
    (hF : AdmissibleK k n F) (hS : S∈apDir F d) :
    1≤phaseLo S ∧ phaseHi S≤n := by
  have hs := (mem_filter.mp hS).2
  exact ⟨(mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1
      (phaseLo_mem (phase_hasStep_nonempty hs)))).1,
    (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1
      (phaseHi_mem (phase_hasStep_nonempty hs)))).2⟩

theorem phase_step_span_cap {k n d : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hbig : 2≤F.card) (hF : AdmissibleK k n F)
    (hd : (apDir F d).Nonempty) : (k-1)*d≤n-1 := by
  obtain ⟨S,hS⟩:=hd
  have hh:=phase_span_self hk (mem_filter.mp hS).2
    (ext_row_card hF hbig (mem_filter.mp hS).1)
  obtain ⟨ha,hb⟩:=phase_endpoint_ground hF hS
  omega

/-- Physical compatibility, retaining the true ambient span n−1 rather than n. -/
theorem phase_steps_lcm {k n d e : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hF : AdmissibleK k n F) (hne : d≠e)
    (hd : (apDir F d).Nonempty) (he : (apDir F e).Nonempty) :
    (k-1)*Nat.lcm d e≤n-1 := by
  obtain ⟨S,hS⟩:=hd
  obtain ⟨T,hT⟩:=he
  obtain ⟨hSF,hs⟩:=mem_filter.mp hS
  obtain ⟨hTF,ht⟩:=mem_filter.mp hT
  have hST : S≠T := by
    intro h
    subst T
    exact hne (hasStep_unique hs ht)
  obtain ⟨l,_,hl⟩:=hF.1.2 hSF hTF hST
  have hcard := hF.2 S hSF T hTF hST
  obtain ⟨j,hj⟩:=hasStep_of_prog ⟨l,hl⟩ (hk.trans hcard)
  obtain ⟨x,hx,hy⟩:=hasStep_adjacent_exists hj
  have hdivd := hasStep_dvd_diff hs (mem_inter.mp hx).1 (mem_inter.mp hy).1 (by omega : x≤x+j)
  have hdive := hasStep_dvd_diff ht (mem_inter.mp hx).2 (mem_inter.mp hy).2 (by omega : x≤x+j)
  simp only [Nat.add_sub_cancel_left] at hdivd hdive
  have hL:=Nat.le_of_dvd hj.1 (Nat.lcm_dvd hdivd hdive)
  have hm:=Nat.mul_le_mul_left (k-1) hL
  have hspan:=phase_span_self hk hj hcard
  have h1:=(mem_Icc.mp (ext_row_ground hF hSF
    (mem_inter.mp (phaseLo_mem (phase_hasStep_nonempty hj))).1)).1
  have h2:=(mem_Icc.mp (ext_row_ground hF hSF
    (mem_inter.mp (phaseHi_mem (phase_hasStep_nonempty hj))).1)).2
  omega

theorem phase_code_triangle {k n d D : ℕ} {F : Finset (Finset ℕ)} {S : Finset ℕ}
    (hk : 2≤k) (hbig : 2≤F.card) (hF : AdmissibleK k n F)
    (hdD : d≤D) (hD : (apDir F D).Nonempty) (hS : S∈apDir F d) :
    (phaseCode n d S).1+(phaseCode n d S).2 ≤ n/d-(((k-1)*D)/d) := by
  obtain ⟨T,hT⟩:=hD
  have hspan := (phase_span_all hk hbig hF hS hT).2.2.1
  rw [max_eq_right hdD] at hspan
  have hs:=(mem_filter.mp hS).2
  have hd:=hs.1
  let a:=phaseLo S/d
  let b:=phaseHi S/d
  let L:=(k-1)*D
  have hab : a≤b := Nat.div_le_div_right (phaseHi_ge (phaseLo_mem (phase_hasStep_nonempty hs)))
  have hbN : b≤n/d := Nat.div_le_div_right (phase_endpoint_ground hF hS).2
  have hmod : phaseHi S%d=phaseLo S%d := phase_hi_modEq_lo hs
  have hl:=Nat.mod_add_div (phaseLo S) d
  have hh:=Nat.mod_add_div (phaseHi S) d
  change phaseLo S%d+d*a=phaseLo S at hl
  change phaseHi S%d+d*b=phaseHi S at hh
  have hdiff : L≤d*(b-a) := by
    rw [Nat.mul_sub]
    change L+phaseLo S≤phaseHi S at hspan
    omega
  have hLd : L/d≤b-a := by
    have h := Nat.div_le_div_right (c:=d) hdiff
    simpa [Nat.mul_comm d (b-a),Nat.mul_div_cancel _ hd] using h
  change a+(n/d-b)≤n/d-L/d
  omega

/-- Encode one below-diagonal endpoint pair in either orientation, injectively. -/
def phasePair (p : ℕ×ℕ) (b : Bool) : ℕ×ℕ :=
  match b with
  | false => (p.1,p.1+p.2+1)
  | true => (p.1+p.2+1,p.1)

theorem phasePair_inj : Function.Injective (fun z : (ℕ×ℕ)×Bool=>phasePair z.1 z.2) := by
  rintro ⟨⟨a,b⟩,e⟩ ⟨⟨c,d⟩,f⟩ hh
  cases e <;> cases f
  · change (a,a+b+1)=(c,c+d+1) at hh
    have h1:=congrArg Prod.fst hh
    have h2:=congrArg Prod.snd hh
    change a=c at h1
    change a+b+1=c+d+1 at h2
    have hbd : b=d := by omega
    exact Prod.ext (Prod.ext h1 hbd) rfl
  · change (a,a+b+1)=(c+d+1,c) at hh
    have h1:=congrArg Prod.fst hh
    have h2:=congrArg Prod.snd hh
    change a=c+d+1 at h1
    change a+b+1=c at h2
    omega
  · change (a+b+1,a)=(c,c+d+1) at hh
    have h1:=congrArg Prod.fst hh
    have h2:=congrArg Prod.snd hh
    change a+b+1=c at h1
    change a=c+d+1 at h2
    omega
  · change (a+b+1,a)=(c+d+1,c) at hh
    have h1:=congrArg Prod.fst hh
    have h2:=congrArg Prod.snd hh
    change a+b+1=c+d+1 at h1
    change a=c at h2
    have hbd : b=d := by omega
    exact Prod.ext (Prod.ext h2 hbd) rfl

theorem phasePair_range {p : ℕ×ℕ} {q : ℕ} (hp : p.1+p.2≤q) (e : Bool) :
    phasePair p e∈(range (q+2)).product (range (q+2)) := by
  apply Finset.mem_product.mpr
  cases e <;> simp only [phasePair,mem_range] <;> omega

/-- Twice the number of same-residue rows is bounded by the square
of that triangle's rounded side. -/
theorem phase_class_triangle {k n d D : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hbig : 2≤F.card) (hF : AdmissibleK k n F)
    (hdD : d≤D) (hD : (apDir F D).Nonempty) :
    2*(apDir F d).card≤(n/d-(((k-1)*D)/d)+2)^2 := by
  classical
  let q:=n/d-(((k-1)*D)/d)
  let A:=(apDir F d).product (univ : Finset Bool)
  let R:=(range (q+2)).product (range (q+2))
  let f : Finset ℕ×Bool→ℕ×ℕ := fun z=>phasePair (phaseCode n d z.1) z.2
  have hcnt : A.card≤R.card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have hS := (Finset.mem_product.mp hz).1
      exact phasePair_range (phase_code_triangle hk hbig hF hdD hD hS) _
    · intro z hz w hw he
      have hS := (Finset.mem_product.mp hz).1
      have hT := (Finset.mem_product.mp hw).1
      have hh : (phaseCode n d z.1,z.2)=(phaseCode n d w.1,w.2) := by
        apply phasePair_inj
        exact he
      have hf : phaseCode n d z.1=phaseCode n d w.1 := congrArg Prod.fst hh
      have hb : z.2=w.2 := congrArg (fun p : (ℕ×ℕ)×Bool => p.2) hh
      exact Prod.ext (phase_code_inj hF hS hT hf) hb
  have ha : A.card=2*(apDir F d).card := by
    calc
      A.card=(apDir F d).card*(univ : Finset Bool).card := Finset.card_product _ _
      _=2*(apDir F d).card := by simp [Nat.mul_comm]
  have hr : R.card=(q+2)^2 := by
    calc
      R.card=(range (q+2)).card*(range (q+2)).card := Finset.card_product _ _
      _=(q+2)^2 := by simp [pow_two]
  rw [ha,hr] at hcnt
  exact hcnt

/-- Uniform integer triangular endpoint estimate, valid with one stray
large-direction row and with empty small classes. -/
theorem phase_class_upper {k n d D : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hbig : 2≤F.card) (hF : AdmissibleK k n F)
    (hn : 1≤n) (hd : 0<d) (hd6 : d≤6) (hdD : d≤D)
    (hD : (apDir F D).Nonempty) :
    2*d*d*(apDir F d).card≤(n-1-(k-1)*D)^2+512*n := by
  let L:=(k-1)*D
  let X:=n-1
  let Y:=X-L
  let q:=n/d-L/d
  have hL := phase_step_span_cap hk hbig hF hD
  change L≤X at hL
  have hLq : L/d≤n/d := Nat.div_le_div_right (by dsimp [X] at hL;omega)
  have hnq := Nat.div_mul_le_self n d
  have hlq := Nat.lt_mul_div_succ L hd
  have hqd : d*(q+2)≤Y+19 := by
    have hqeq : q+L/d=n/d := by dsimp [q];omega
    have hmul := congrArg (fun x : ℕ=>d*x) hqeq
    rw [Nat.mul_add] at hmul
    rw [Nat.mul_comm (n/d) d] at hnq
    rw [Nat.mul_add] at hlq
    rw [Nat.mul_one] at hlq
    have hY : Y+1+L=n := by dsimp [Y,X];omega
    rw [Nat.mul_add]
    omega
  have hc := phase_class_triangle hk hbig hF hdD hD
  change 2*(apDir F d).card≤(q+2)^2 at hc
  have hmul:=Nat.mul_le_mul_left (d*d) hc
  have hsq := Nat.pow_le_pow_left hqd 2
  have hYle : Y≤n := by dsimp [Y,X];omega
  calc
    2*d*d*(apDir F d).card≤(d*(q+2))^2 := by
      simpa only [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hmul
    _≤(Y+19)^2 := hsq
    _≤Y^2+512*n := by nlinarith

end SimonovitsSos

#print axioms SimonovitsSos.phase_class_upper
#print axioms SimonovitsSos.phase_steps_lcm
