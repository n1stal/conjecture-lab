module
public import MizziLift
public import MizziOddGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
@[expose] public section
namespace Mizzi
open scoped BigOperators
namespace OrbitModel
variable {V I : Type*} (M : OrbitModel V I) (R : I → I → ℤ → Prop)

noncomputable def idx (v : V) : I := Classical.choose (M.cover v)
noncomputable def idxLabel (v : V) : ℤ := Classical.choose (Classical.choose_spec (M.cover v))
theorem idxLabel_spec (v : V) : M.point (M.idx v) (M.idxLabel v) = v :=
  Classical.choose_spec (Classical.choose_spec (M.cover v))

noncomputable def move (s : I→ℤ) (v : V) : V := M.point (M.idx v) (M.idxLabel v+s (M.idx v))

theorem move_point (s : I→ℤ) (i : I) (x : ℤ) :
    M.move s (M.point i x) = M.point i (x+s i) := by
  let v := M.point i x
  have h := (M.eq_iff ..).1 (M.idxLabel_spec v)
  unfold move
  change M.point (M.idx v) (M.idxLabel v+s (M.idx v)) = _
  apply (M.eq_iff ..).2
  refine ⟨h.1,?_⟩
  have hi := h.1
  rw [hi] at h ⊢
  have he : M.idxLabel v+s i-(x+s i) = M.idxLabel v-x := by ring
  rw [he]
  exact h.2

noncomputable def moveEquiv (s : I→ℤ) : V≃V where
  toFun := M.move s
  invFun := M.move (fun i => -s i)
  left_inv v := by
    obtain ⟨i,x,rfl⟩ := M.cover v
    rw [M.move_point,M.move_point]
    congr 1
    ring
  right_inv v := by
    obtain ⟨i,x,rfl⟩ := M.cover v
    rw [M.move_point,M.move_point]
    congr 1
    ring

theorem symm_of_fits {A : V→V→Prop} (hA : M.Fits R A 0)
    (hs : ∀ u v, A u v ↔ A v u) : ∀ i j z, R i j z ↔ R j i z := by
  intro i j z
  have h1 := hA i j 0 z
  have h2 := hA j i z 0
  simpa using h1.symm.trans ((hs _ _).trans h2)

theorem no_self_two {A B : V→V→Prop} (hA : M.Fits R A 0) (hB : M.Fits R B 1)
    (ha : ∀ u, ¬ A u u) (hb : ∀ u, ¬ B u u) : ∀ i z, ¬R i i z := by
  intro i z h
  let x := z/2
  by_cases he : z%2=0
  · have hz : x+x+0=z := by dsimp [x]; omega
    exact ha _ ((hA i i x x).2 (hz ▸ h))
  · have hz : x+x+1=z := by dsimp [x]; omega
    exact hb _ ((hB i i x x).2 (hz ▸ h))

theorem no_self_odd {A : V→V→Prop} (hA : M.Fits R A 0)
    (ha : ∀ u, ¬ A u u) (ho : ∀ i, M.m i %2=1) : ∀ i z, ¬ R i i z := by
  intro i z hR
  let s := if z%2=0 then z else z+(M.m i:ℤ)
  have hs : s%2=0 := by
    dsimp [s]; split_ifs <;> have := ho i <;> omega
  have hr : R i i s := by
    dsimp [s]
    split_ifs
    · exact hR
    · exact (M.periodic_of_fits R hA i i z _ (Or.inl (Int.dvd_refl _))).1 hR
  let x := s/2
  have hz : x+x+0=s := by dsimp [x]; omega
  exact ha _ ((hA i i x x).2 (hz ▸ hr))

def quotientGraph (P : I→Prop) (hs : ∀ i j z, R i j z ↔ R j i z) : SimpleGraph I where
  Adj i j := P i ∧ P j ∧ i≠j ∧ ∃ z, R i j z
  symm := ⟨by
    intro i j h
    obtain ⟨hi,hj,hn,z,hz⟩ := h
    exact ⟨hj,hi,Ne.symm hn,z,(hs _ _ _).1 hz⟩⟩
  loopless := ⟨fun i h => h.2.2.1 rfl⟩

theorem odd_common_multiple [Fintype I] :
    ∃ q : ℤ, q%2=1 ∧ ∀ i, M.m i %2=1 → (M.m i:ℤ)∣q := by
  classical
  let f : I→ℤ := fun i => if M.m i%2=1 then M.m i else 1
  let q := ∏ i, f i
  have hp (i : I) : f i %2=1 := by
    dsimp [f]
    split_ifs with he
    · exact_mod_cast he
    · decide
  have hprod (s : Finset I) : (∏ i∈s, f i)%2=1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Int.mul_emod,hp,ih]
      decide
  refine ⟨q,hprod _,?_⟩
  intro i hi
  have hd := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  simpa [f,hi,q] using hd

theorem even_coloring_iso [Fintype I] {A B : V→V→Prop}
    (hA : M.Fits R A 0) (hB : M.Fits R B 1)
    (hself : ∀ i z, ¬R i i z)
    (color : I→Bool)
    (hcolor : ∀ i j, M.m i%2=0 → M.m j%2=0 → i≠j →
        (∃ z, R i j z) → color i≠color j) :
    ∃ e : V≃V, ∀ u v, B u v ↔ A (e u) (e v) := by
  classical
  obtain ⟨q,hq,hqd⟩ := M.odd_common_multiple
  let t : ℤ := (q+1)/2
  let s := fun i => if M.m i%2=0 ∧ color i then 1-t else t
  have hsum (i j : I) (hij : ∃ z, R i j z) :
      s i+s j=1 ∨ ((M.m i:ℤ)∣(s i+s j-1) ∨ (M.m j:ℤ)∣(s i+s j-1)) := by
    have hi : i≠j := by
      intro h; subst j; obtain ⟨z,hz⟩ := hij; exact hself _ _ hz
    by_cases hei : M.m i%2=0
    · by_cases hej : M.m j%2=0
      · left
        have hcl := hcolor i j hei hej hi hij
        cases hc : color i <;> cases hd : color j <;> simp [s,hei,hej,hc,hd] at hcl ⊢ <;> omega
      · right
        right
        have hd := hqd j (by omega)
        have he : t+t-1=q := by dsimp [t]; omega
        simp only [s,hej,false_and,ite_false]
        split_ifs
        · rw [show 1-t+t-1=0 by ring]; simp
        · rwa [he]
    · right
      left
      have hd := hqd i (by omega)
      have he : t+t-1=q := by dsimp [t]; omega
      simp only [s,hei,false_and,ite_false]
      split_ifs
      · rw [show t+(1-t)-1=0 by ring]; simp
      · rwa [he]
  refine ⟨M.moveEquiv s,?_⟩
  intro u v
  obtain ⟨i,x,rfl⟩ := M.cover u
  obtain ⟨j,y,rfl⟩ := M.cover v
  change B (M.point i x) (M.point j y) ↔ A (M.move s _) (M.move s _)
  rw [M.move_point,M.move_point,hB,hA,add_zero]
  by_cases h : ∃ z, R i j z
  · rcases hsum i j h with he|hd
    · have hh : x+s i+(y+s j)=x+y+1 := by omega
      rw [hh]
    · have hh : x+y+1+(s i+s j-1)=x+s i+(y+s j) := by ring
      rw [←hh]
      exact M.periodic_of_fits R hA _ _ _ _ hd
  · exact iff_of_false (fun hz=>h ⟨_,hz⟩) (fun hz=>h ⟨_,hz⟩)

theorem moved_coloring_auto {A : V→V→Prop} (hA : M.Fits R A 0)
    (hself : ∀ i z, ¬R i i z) (hmove : ∃ i, 1<M.m i)
    (color : I→Bool)
    (hc : ∀ i j, 1<M.m i → 1<M.m j → i≠j → (∃ z, R i j z) → color i≠color j) :
    ∃ e : V≃V, (∀ u v, A u v ↔ A (e u) (e v)) ∧ ∃ v, e v≠v := by
  classical
  let s : I→ℤ := fun i => if 1<M.m i then (if color i then 1 else -1) else 0
  refine ⟨M.moveEquiv s,?_,?_⟩
  · intro u v
    obtain ⟨i,x,rfl⟩ := M.cover u
    obtain ⟨j,y,rfl⟩ := M.cover v
    change A (M.point i x) (M.point j y) ↔ A (M.move s _) (M.move s _)
    rw [M.move_point,M.move_point,hA,hA,add_zero,add_zero]
    by_cases h : ∃ z, R i j z
    · have hi : i≠j := by
        intro he; subst j; obtain ⟨z,hz⟩ := h; exact hself _ _ hz
      by_cases hmi : 1<M.m i
      · by_cases hmj : 1<M.m j
        · have hcl := hc i j hmi hmj hi h
          have he : s i+s j=0 := by
            cases ha : color i <;> cases hb : color j <;> simp [s,hmi,hmj,ha,hb] at hcl ⊢
          have hh : x+s i+(y+s j)=x+y := by omega
          rw [hh]
        · have he : M.m j=1 := by have := M.m_pos j; omega
          rw [show x+s i+(y+s j) = x+y+(s i+s j) by ring]
          exact M.periodic_of_fits R hA _ _ _ _ (Or.inr (by simp [he]))
      · have he : M.m i=1 := by have := M.m_pos i; omega
        rw [show x+s i+(y+s j) = x+y+(s i+s j) by ring]
        exact M.periodic_of_fits R hA _ _ _ _ (Or.inl (by simp [he]))
    · exact iff_of_false (fun hz=>h ⟨_,hz⟩) (fun hz=>h ⟨_,hz⟩)
  · obtain ⟨i,hi⟩ := hmove
    refine ⟨M.point i 0,?_⟩
    change M.move s (M.point i 0) ≠ _
    rw [M.move_point]
    intro he
    have hd := ((M.eq_iff ..).1 he).2
    have hnd : ¬ (M.m i:ℤ)∣1 := M.not_dvd_small i (by decide) (by exact_mod_cast hi)
    simp [s,hi] at hd
    split_ifs at hd <;> simp_all [Int.dvd_neg]

theorem abstract_tf_pair [Fintype I] {A B : V→V→Prop}
    (hA : M.Fits R A 0) (hB : M.Fits R B 1)
    (hs : ∀ u v, A u v ↔ A v u) (ha : ∀ u, ¬ A u u) (hb : ∀ u, ¬ B u u)
    (hno : ¬ ∃ e : V≃V, ∀ u v, B u v ↔ A (e u) (e v)) :
    ∃ k : ℕ, 3≤k ∧ k%2=1 ∧
      ((HasTwo A k ∧ HasCycle B (2*k)) ∨ (HasTwo B k ∧ HasCycle A (2*k))) := by
  let Q := quotientGraph R (fun i=>M.m i%2=0) (M.symm_of_fits R hA hs)
  rcases coloring_or_odd_cycle Q with ⟨cl,hcl⟩|⟨k,hk,hodd,hk0,f,hf,he⟩
  · exact (hno (M.even_coloring_iso R hA hB (M.no_self_two R hA hB ha hb) cl
      (fun i j hi hj hn h=>hcl _ _ ⟨hi,hj,hn,h⟩))).elim
  · refine ⟨k,hk,hodd,M.even_cycle_pair R hA hB hodd f hf
      (fun i => (he i).1) (fun i => (he i).2.2.2)⟩

theorem abstract_asymm {A : V→V→Prop}
    (hA : M.Fits R A 0) (hs : ∀ u v, A u v ↔ A v u) (ha : ∀ u, ¬ A u u)
    (ho : ∀ i, M.m i%2=1) (hm : ∃ i, 1<M.m i)
    (hno : ¬ ∃ e : V≃V, (∀ u v, A u v ↔ A (e u) (e v)) ∧ ∃ v,e v≠v) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧ HasCycle A k ∧ HasCycle A (2*k) := by
  let Q := quotientGraph R (fun i=>1<M.m i) (M.symm_of_fits R hA hs)
  rcases coloring_or_odd_cycle Q with ⟨cl,hcl⟩|⟨k,hk,hodd,hk0,f,hf,he⟩
  · exact (hno (M.moved_coloring_auto R hA (M.no_self_odd R hA ha ho) hm cl
      (fun i j hi hj hn h=>hcl _ _ ⟨hi,hj,hn,h⟩))).elim
  · refine ⟨k,hk,hodd,M.odd_cycle_both R hA hodd f hf
      (fun i => ⟨ho _,(he i).1⟩) (fun i => (he i).2.2.2)⟩

end OrbitModel
end Mizzi
