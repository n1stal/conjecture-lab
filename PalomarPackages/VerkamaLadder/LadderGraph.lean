module

public import LadderBound

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace D5.S3.Combinatorics.Permutation.Verkama62Local

def posAdj {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  (i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j)

theorem posAdj_comm {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    posAdj π i j ↔ posAdj π j i := by unfold posAdj; tauto

theorem value_posAdj {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (valueGraph π).Adj (π i) (π j) ↔ posAdj π i j := by
  rw [value_adj]
  simp only [Equiv.symm_apply_apply, posAdj]
  tauto

theorem Double.adj_u_old {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (e : Double π S) (i : Fin n) (hi : i ∈ S) :
    posAdj π e.u i ↔ i = e.x := by
  have hval : π i < π e.u := by
    by_cases hiy : i = e.y
    · exact hiy ▸ e.hyu
    · exact (e.old_below _ hi hiy).trans (e.hvy.trans e.hyu)
  constructor
  · intro he
    by_contra hn
    have hp := e.old_left _ hi hn
    unfold posAdj at he
    omega
  · rintro rfl
    exact Or.inl ⟨e.hux,hval⟩

theorem Double.adj_v_old {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (e : Double π S) (i : Fin n) (hi : i ∈ S) :
    posAdj π e.v i ↔ i = e.y := by
  have hpos : i < e.v := by
    by_cases hix : i = e.x
    · exact hix ▸ e.hxv
    · exact (e.old_left _ hi hix).trans (e.hux.trans e.hxv)
  constructor
  · intro he
    by_contra hn
    have hv := e.old_below _ hi hn
    unfold posAdj at he
    omega
  · rintro rfl
    exact Or.inr ⟨hpos,e.hvy⟩

/-- The ladder with alternating rail names. Swapping the two rail names at
every odd rung gives the usual Cartesian product P_r □ K₂. -/
def ladderAdj (i j : ℕ) (b c : Bool) : Prop :=
  b ≠ c ∧ i ≤ j+1 ∧ j ≤ i+1

theorem LadderChain.positive {n : ℕ} {π : Equiv.Perm (Fin n)}
    {r : ℕ} {T : Finset (Fin n)} {y x : Fin n}
    (c : LadderChain π r T y x) : 1 ≤ r := by
  cases c <;> omega

structure ChainModel {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ)
    (T : Finset (Fin n)) (y x : Fin n) where
  f : ℕ → Bool → Fin n
  mem : ∀ i < r, ∀ b, f i b ∈ T
  inj : ∀ i < r, ∀ j < r, ∀ b c, f i b = f j c → i = j ∧ b = c
  adj : ∀ i < r, ∀ j < r, ∀ b c, posAdj π (f i b) (f j c) ↔ ladderAdj i j b c
  lastY : ∀ i < r, ∀ b, f i b = y ↔ i+1 = r ∧ b = false
  lastX : ∀ i < r, ∀ b, f i b = x ↔ i+1 = r ∧ b = true

theorem LadderChain.model {n : ℕ} {π : Equiv.Perm (Fin n)}
    {r : ℕ} {T : Finset (Fin n)} {y x : Fin n} (c : LadderChain π r T y x) :
    Nonempty (ChainModel π r T y x) := by
  induction c with
  | base y x hyx hxy =>
    let f : ℕ → Bool → Fin n := fun _ b => if b then x else y
    refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
    · intro i hi b
      cases b <;> simp [f]
    · intro i hi j hj b c he
      constructor
      · omega
      · cases b <;> cases c <;> simp [f, ne_of_lt hyx, ne_of_gt hyx] at he ⊢
    · intro i hi j hj b c
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst i; subst j
      cases b <;> cases c <;> simp [f, posAdj, ladderAdj, hyx,hxy,
        not_lt_of_ge hyx.le, not_lt_of_ge hxy.le]
    · intro i hi b
      have hi0 : i = 0 := by omega
      subst i
      cases b <;> simp [f,ne_of_lt hyx,ne_of_gt hyx]
    · intro i hi b
      have hi0 : i = 0 := by omega
      subst i
      cases b <;> simp [f,ne_of_lt hyx,ne_of_gt hyx]
  | @step r T e old ih =>
    obtain ⟨F⟩ := ih
    have hp : 1 ≤ r := old.positive
    let g : ℕ → Bool → Fin n := fun i b => if i < r then F.f i b else if b then e.v else e.u
    have huv : e.u ≠ e.v := ne_of_lt (e.hux.trans e.hxv)
    have oldNew (i : ℕ) (hi : i < r) (b c : Bool) :
        ¬ F.f i b = (if c then e.v else e.u) := by
      cases c
      · intro h; change F.f i b = e.u at h; exact e.hu (h ▸ F.mem i hi b)
      · intro h; change F.f i b = e.v at h; exact e.hv (h ▸ F.mem i hi b)
    have oldAdjNew (i : ℕ) (hi : i < r) (b c : Bool) :
        posAdj π (F.f i b) (if c then e.v else e.u) ↔ ladderAdj i r b c := by
      cases c
      · change posAdj π (F.f i b) e.u ↔ _
        rw [posAdj_comm π (F.f i b) e.u, e.adj_u_old _ (F.mem i hi b), F.lastX _ hi]
        cases b <;> simp [ladderAdj] <;> omega
      · change posAdj π (F.f i b) e.v ↔ _
        rw [posAdj_comm π (F.f i b) e.v, e.adj_v_old _ (F.mem i hi b), F.lastY _ hi]
        cases b <;> simp [ladderAdj] <;> omega
    refine ⟨⟨g,?_,?_,?_,?_,?_⟩⟩
    · intro i hi b
      by_cases h : i < r
      · simp [g,h,F.mem i h b]
      · cases b <;> simp [g,h]
    · intro i hi j hj b c he
      by_cases h₁ : i < r <;> by_cases h₂ : j < r
      · exact F.inj i h₁ j h₂ b c (by simpa [g,h₁,h₂] using he)
      · exact (oldNew i h₁ b c (by simpa [g,h₁,h₂] using he)).elim
      · exact (oldNew j h₂ c b (by simpa [g,h₁,h₂] using he.symm)).elim
      · constructor
        · omega
        · cases b <;> cases c <;> simp [g,h₁,h₂,huv,huv.symm] at he ⊢
    · intro i hi j hj b c
      by_cases h₁ : i < r <;> by_cases h₂ : j < r
      · simpa [g,h₁,h₂] using F.adj i h₁ j h₂ b c
      · have hjr : j = r := by omega
        subst j
        simpa [g,h₁] using oldAdjNew i h₁ b c
      · have hir : i = r := by omega
        subst i
        have hswap : ladderAdj j r c b ↔ ladderAdj r j b c := by
          unfold ladderAdj; tauto
        simpa [g,h₂,posAdj_comm π (if b then e.v else e.u) (F.f j c),hswap]
          using oldAdjNew j h₂ c b
      · have hir : i = r := by omega
        have hjr : j = r := by omega
        subst i; subst j
        have hpos := e.hux.trans e.hxv
        have hval := e.hvy.trans e.hyu
        cases b <;> cases c <;> simp [g,posAdj,ladderAdj,hpos,hval,
          not_lt_of_ge hpos.le,not_lt_of_ge hval.le]
    · intro i hi b
      by_cases h : i < r
      · have hh := oldNew i h b false
        simp [g,h] at hh ⊢
        omega
      · have hir : i = r := by omega
        subst i
        cases b <;> simp [g,huv,huv.symm]
    · intro i hi b
      by_cases h : i < r
      · have hh := oldNew i h b true
        simp [g,h] at hh ⊢
        omega
      · have hir : i = r := by omega
        subst i
        cases b <;> simp [g,huv,huv.symm]

/-- A standard induced ladder graph in the inversion graph. -/
def HasInducedLadder {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ) : Prop :=
  ∃ f : Fin r × Bool ↪ Fin n, ∀ a b,
    (valueGraph π).Adj (f a) (f b) ↔ ladderAdj a.1.val b.1.val a.2 b.2

theorem HasLadder.induced {n : ℕ} {π : Equiv.Perm (Fin n)} {r : ℕ}
    (h : HasLadder π r) : HasInducedLadder π r := by
  obtain ⟨T,y,x,c⟩ := h
  obtain ⟨M⟩ := c.model
  let f : Fin r × Bool ↪ Fin n :=
    { toFun := fun a => π (M.f a.1.val a.2)
      inj' := by
        intro a b he
        obtain ⟨h₁,h₂⟩ := M.inj a.1.val a.1.isLt b.1.val b.1.isLt a.2 b.2
          (π.injective he)
        exact Prod.ext (Fin.ext h₁) h₂ }
  refine ⟨f,?_⟩
  intro a b
  exact (value_posAdj π _ _).trans (M.adj _ a.1.isLt _ b.1.isLt _ _)

/-- All-rung bound stated without the recursive occurrence predicate: forbid
an induced ordinary ladder (alternating rail names). -/
theorem general_induced_ladder_bound {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (havoid : ¬ HasInducedLadder π (k+2))
    (hc : (valueGraph π).Connected)
    (hd : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected) :
    (3*k+4)*n ≤ (2*k+2)*inversions π Finset.univ + 6*k+6 :=
  general_ladder_bound k hk π hn (fun h => havoid h.induced) hc hd

#print axioms general_induced_ladder_bound

end D5.S3.Combinatorics.Permutation.Verkama62Local
