module
public import PrimeBound
public import RealizeFactor
@[expose] public section
namespace ChromaticSpectrum

def modulus (r d : ℕ) : ℕ := r+d+1
def lower (r d : ℕ) : ℕ := modulus r d*(r+d)
def goodPrimes (r d : ℕ) : Finset ℕ :=
  (primesLE (r^3)).filter (fun p=>lower r d≤p ∧ p%modulus r d≤r)

@[simp] theorem mem_goodPrimes {r d p : ℕ} : p∈goodPrimes r d ↔
    (p≤r^3 ∧ p.Prime) ∧ lower r d≤p ∧ p%modulus r d≤r := by
  simp [goodPrimes]

theorem modulus_pos (r d : ℕ) : 0<modulus r d := by simp [modulus]

theorem quotient_upper {r d p : ℕ} (hr : 2≤r) (hd : 1≤d) (hp : p≤r^3) :
    p/modulus r d≤r^2-r := by
  have hk : 2*r≤r^2 := by nlinarith
  have he : r^2-r+r=r^2 := Nat.sub_add_cancel (by omega)
  have hm := congrArg (fun x : ℕ => r*x) he
  rw [Nat.mul_add] at hm
  have hm' : r*(r^2-r)+r*r=r^3 := by simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using hm
  have hu : r*r≤2*(r^2-r) := by
    rw [←pow_two]
    omega
  have hmin : r^3≤(r+2)*(r^2-r) := by
    rw [Nat.add_mul]
    omega
  have hmod : r+2≤modulus r d := by unfold modulus; omega
  have hprod : r^3≤modulus r d*(r^2-r) := hmin.trans (Nat.mul_le_mul_right _ hmod)
  have hlt : p<modulus r d*(r^2-r+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := modulus_pos r d
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (modulus_pos r d)).mpr (by simpa [mul_comm] using hlt))

theorem good_prime_realized {r d p : ℕ} (hr : d+2≤r) (hd : 1≤d)
    (hp : p∈goodPrimes r d) :
    ∃ A B : Finset (Fin (r^2)), pairValue d A B=p := by
  rw [mem_goodPrimes] at hp
  let b := p/modulus r d-d
  let j := p%modulus r d
  have hl : r+d≤p/modulus r d := (Nat.le_div_iff_mul_le (modulus_pos r d)).mpr (by
    simpa [lower,mul_comm] using hp.2.1)
  have hu := quotient_upper (by omega : 2≤r) hd hp.1.1
  have hj : j≤r := hp.2.2
  have hb : r≤b := by dsimp [b]; omega
  have hb2 : b+j≤r^2 := by dsimp [b,j] at *; omega
  obtain ⟨A,B,hval⟩ := realize_pair_value (r^2) r b j d hb hj hb2
  have he : b+d=p/modulus r d := Nat.sub_add_cancel (by omega)
  refine ⟨A,B,?_⟩
  rw [hval,he]
  change modulus r d*(p/modulus r d)+p%modulus r d=p
  rw [Nat.add_comm]
  exact Nat.mod_add_div p (modulus r d)

def badLow (r d : ℕ) : Finset ℕ :=
  (primesLE (r^3)).filter (fun p=>p<lower r d)
def badResidue (r d : ℕ) : Finset ℕ :=
  (primesLE (r^3)).filter (fun p=>r<p%modulus r d)

theorem bad_low_card (r d : ℕ) (hr : d+2≤r) : (badLow r d).card≤4*r^2 := by
  have hsub : badLow r d⊆Finset.range (lower r d) := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h1 : modulus r d≤2*r := by unfold modulus; omega
  have h2 : r+d≤2*r := by omega
  have hh := Nat.mul_le_mul h1 h2
  unfold lower at hcard
  nlinarith

theorem bad_residue_card (r d : ℕ) (hr : d+2≤r) (hd : 1≤d) :
    (badResidue r d).card≤d*(r^2)+r^2 := by
  classical
  have hf (p:↥(badResidue r d)) : p.val≤r^3 ∧ r<p.val%modulus r d := by
    exact ⟨(mem_primesLE.mp (Finset.mem_filter.mp p.property).1).1,(Finset.mem_filter.mp p.property).2⟩
  let f : ↥(badResidue r d) → Fin (r^2+1) × Fin d := fun p =>
    (⟨p.val/modulus r d,by have := quotient_upper (by omega : 2≤r) hd (hf p).1; omega⟩,
     ⟨p.val%modulus r d-(r+1),by
       have h := Nat.mod_lt p.val (modulus_pos r d)
       have hp := (hf p).2
       unfold modulus at h hp ⊢
       omega⟩)
  have hinj : Function.Injective f := by
    intro p q hpq
    have h1 := congrArg (fun p : Fin (r^2+1) × Fin d=>p.1.val) hpq
    have h2 := congrArg (fun p : Fin (r^2+1) × Fin d=>p.2.val) hpq
    change p.val/modulus r d=q.val/modulus r d at h1
    change p.val%modulus r d-(r+1)=q.val%modulus r d-(r+1) at h2
    have hp := (hf p).2
    have hq := (hf q).2
    have hm : p.val%modulus r d=q.val%modulus r d := by omega
    apply Subtype.ext
    rw [←Nat.mod_add_div p.val (modulus r d),←Nat.mod_add_div q.val (modulus r d),h1,hm]
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hcard
  have hd2 : d≤r^2 := by
    have h : r≤r^2 := by nlinarith
    omega
  nlinarith

theorem good_prime_card (r d : ℕ) (hr : d+2≤r) (hd : 1≤d) :
    (primesLE (r^3)).card≤(goodPrimes r d).card+(d+5)*r^2 := by
  classical
  have hsub : primesLE (r^3)⊆goodPrimes r d ∪ (badLow r d ∪ badResidue r d) := by
    intro p hp
    by_cases h1 : p<lower r d
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h1⟩))
    by_cases h2 : r<p%modulus r d
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,by omega⟩)
  have h := Finset.card_le_card hsub
  have h' := Finset.card_union_le (goodPrimes r d) (badLow r d ∪ badResidue r d)
  have h'' := Finset.card_union_le (badLow r d) (badResidue r d)
  have hl := bad_low_card r d hr
  have hm := bad_residue_card r d hr hd
  nlinarith

end ChromaticSpectrum
