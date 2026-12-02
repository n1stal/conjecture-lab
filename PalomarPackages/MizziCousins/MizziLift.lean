module
public import MizziModel
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Max
@[expose] public section
namespace Mizzi

namespace OrbitModel
variable {V I : Type*} (M : OrbitModel V I) (R : I → I → ℤ → Prop)

def Periodic : Prop := ∀ i j z t, ((M.m i:ℤ) ∣ t ∨ (M.m j:ℤ) ∣ t) →
  (R i j z ↔ R i j (z+t))

theorem periodic_of_fits {A : V → V → Prop} (h : M.Fits R A 0) : M.Periodic R := by
  intro i j z t hd
  rcases hd with hd|hd
  · have he : M.point i 0 = M.point i t := (M.eq_iff ..).2 ⟨rfl, by simpa using Int.dvd_neg.mpr hd⟩
    have h1 := h i j 0 z
    have h2 := h i j t z
    rw [he] at h1
    simpa [add_comm] using h1.symm.trans h2
  · have he : M.point j z = M.point j (z+t) := (M.eq_iff ..).2 ⟨rfl, by
      have : z-(z+t) = -t := by ring
      rw [this,Int.dvd_neg]; exact hd⟩
    have h1 := h i j 0 z
    have h2 := h i j 0 (z+t)
    rw [he] at h1
    simpa using h1.symm.trans h2

theorem next_eq_add {k : ℕ} (hk:0<k) (i:Fin k) :
    next hk i = i + ⟨1%k,Nat.mod_lt _ hk⟩ := by
  apply Fin.ext
  simp only [next,Fin.add_def]
  rw [Nat.add_mod i.val 1 k,Nat.mod_eq_of_lt i.isLt]

theorem rotate_min {k : ℕ} (hk : 0<k) (f : Fin k → I) (hf : Function.Injective f)
    (E : I→I→Prop) (hE : ∀ i, E (f i) (f (next hk i))) :
    ∃ g : Fin k→I, Function.Injective g ∧ (∀ i, E (g i) (g (next hk i))) ∧
      (∀ i, M.m (g ⟨0,hk⟩) ≤ M.m (g i)) ∧ (∀ i, ∃ j, g i = f j) := by
  classical
  let F := Finset.univ.image (M.m ∘ f)
  have hF : F.Nonempty := ⟨M.m (f ⟨0,hk⟩),Finset.mem_image.mpr ⟨⟨0,hk⟩,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.min'_mem F hF)
  letI : NeZero k := ⟨by omega⟩
  let g := fun i => f (i+j)
  have hzero : (⟨0,hk⟩ : Fin k) = 0 := by
    apply Fin.ext
    simp [Fin.val_zero]
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i l h
    exact add_right_cancel (hf h)
  · intro i
    have hh := hE (i+j)
    dsimp [g]
    rw [next_eq_add] at hh ⊢
    simpa [add_assoc,add_left_comm,add_comm] using hh
  · intro i
    change M.m (f (⟨0,hk⟩+j)) ≤ M.m (f (i+j))
    rw [hzero,zero_add]
    change M.m (f j) = F.min' hF at hj
    rw [hj]
    exact Finset.min'_le F _ (Finset.mem_image.mpr ⟨i+j,Finset.mem_univ _,rfl⟩)
  · intro i
    exact ⟨i+j,rfl⟩

theorem edge_sums {k : ℕ} (hk : 0<k) (f : Fin k→I)
    (h : ∀ i, ∃ z, R (f i) (f (next hk i)) z) :
    ∃ r : ℕ→ℤ, ∀ i : Fin k, R (f i) (f (next hk i)) (r i.val) := by
  classical
  let r := fun n => if hn : n<k then Classical.choose (h ⟨n,hn⟩) else 0
  refine ⟨r,?_⟩
  intro i
  have hh := Classical.choose_spec (h i)
  simpa [r,i.isLt] using hh

theorem even_cycle_pair {A B : V→V→Prop} (hA : M.Fits R A 0)
    (hB : M.Fits R B 1) {k : ℕ} (hk : k%2=1)
    (f : Fin k→I) (hf : Function.Injective f)
    (he : ∀ i, M.m (f i)%2=0)
    (h : ∀ i, ∃ z, R (f i) (f (next (by omega : 0<k) i)) z) :
    (HasTwo A k ∧ HasCycle B (2*k)) ∨ (HasTwo B k ∧ HasCycle A (2*k)) := by
  have hk0 : 0<k := by omega
  obtain ⟨g,hg,hge,hmin,hgf⟩ := M.rotate_min hk0 f hf (fun i j => ∃ z, R i j z) h
  have he' (i : Fin k) : M.m (g i)%2=0 := by
    obtain ⟨j,hj⟩ := hgf i
    simpa [hj] using he j
  obtain ⟨r,hr⟩ := edge_sums R hk0 g hge
  obtain ⟨b,hb,x,hx⟩ := labels k hk r
  have hh (i : Fin k) : R (g i) (g (next hk0 i)) (x i.val+x (next hk0 i).val+b) := by
    rw [hx]
    simpa using hr i
  let t : ℤ := (M.m (g ⟨0,hk0⟩):ℤ)/2
  have h2t : 2*t = (M.m (g ⟨0,hk0⟩):ℤ) := by
    dsimp [t]
    have := he' ⟨0,hk0⟩
    omega
  have ht : 0<t := by
    have := M.m_pos (g ⟨0,hk0⟩)
    omega
  have htm (i : Fin k) : t < (M.m (g i):ℤ) := by
    have := hmin i
    omega
  have hper := M.periodic_of_fits R hA
  have hcl (i j : I) (z : ℤ) (hd : (M.m j:ℤ)∣2*t) : R i j z → R i j (z+2*t) :=
    (hper i j z (2*t) (Or.inr hd)).1
  have hpd : (M.m (g ⟨0,hk0⟩):ℤ) ∣ 2*t := by rw [h2t]
  have hnd (i : Fin k) : ¬ (M.m (g i):ℤ)∣1 := by
    apply M.not_dvd_small _ (by decide)
    have := he' i
    have := M.m_pos (g i)
    omega
  rcases hb with hb|hb
  · subst b
    exact Or.inl ⟨M.lift_two R hA hk g hg x hh t ht htm hcl hpd,
      M.lift_double R hB hk g hg x hh 0 (-1) (by norm_num) (by simpa using hnd)⟩
  · subst b
    exact Or.inr ⟨M.lift_two R hB hk g hg x hh t ht htm hcl hpd,
      M.lift_double R hA hk g hg x hh 1 0 (by norm_num) (by simpa using hnd)⟩

theorem odd_cycle_both {A : V→V→Prop} (hA : M.Fits R A 0)
    {k : ℕ} (hk : k%2=1) (f : Fin k→I) (hf : Function.Injective f)
    (ho : ∀ i, M.m (f i)%2=1 ∧ 1<M.m (f i))
    (h : ∀ i, ∃ z, R (f i) (f (next (by omega : 0<k) i)) z) :
    HasCycle A k ∧ HasCycle A (2*k) := by
  have hk0 : 0<k := by omega
  obtain ⟨r,hr⟩ := edge_sums R hk0 f h
  let t : ℤ := M.m (f ⟨0,hk0⟩)
  have ht : t%2=1 := by
    dsimp [t]
    have := (ho ⟨0,hk0⟩).1
    omega
  let s := fun i => if i=k-1 then r i + t else r i
  have hper := M.periodic_of_fits R hA
  have hsr (i : Fin k) : R (f i) (f (next hk0 i)) (s i.val) := by
    dsimp [s]
    by_cases hi : i.val=k-1
    · have hz : next hk0 i = ⟨0,hk0⟩ := by
        apply Fin.ext
        have : i.val+1=k := by omega
        simp [next,this]
      rw [if_pos hi]
      exact (hper _ _ _ t (Or.inr (by rw [hz]))).1 (hr i)
    · simpa [hi] using hr i
  let q := if lbl r k %2=0 then r else s
  have hqpar : lbl q k %2=0 := by
    dsimp [q]
    split_ifs with hp
    · exact hp
    · rw [show lbl s k = lbl r k + t from lbl_last_add r k hk0 t]
      omega
  have hq (i : Fin k) : R (f i) (f (next hk0 i)) (q i.val) := by
    dsimp [q]
    split_ifs
    · exact hr i
    · exact hsr i
  obtain ⟨x,hx⟩ := labels_no_shift k hk q hqpar
  have hh (i : Fin k) : R (f i) (f (next hk0 i)) (x i.val+x (next hk0 i).val+0) := by
    rw [add_zero,hx]
    exact hq i
  refine ⟨⟨hk0,_,M.lift_cycle R hA hk0 f hf x hh⟩,
    M.lift_double R hA hk f hf x hh 1 (-1) (by norm_num) ?_⟩
  intro i
  apply M.not_dvd_small _ (by decide)
  have := (ho i).1
  have := (ho i).2
  omega
end OrbitModel
end Mizzi
