module
public import TableauBasic

@[expose] public section
open Finset
namespace BrentiHilbert

noncomputable def standardizeLabels {μ : YoungDiagram} {q : ℕ}
    (f : Semistandard μ q) : Labels μ (standardize f) q := by
  let T:=standardize f
  let g : Fin μ.card→Fin q := fun i=>f.val (T.val.symm i)
  refine ⟨g,?_,?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with he|hlt
    · rw [he]
    · have hk : tableauKey f.val (T.val.symm i)<tableauKey f.val (T.val.symm j) :=
        (standardize_lt_iff f _ _).mp (by simpa [T] using hlt)
      rcases (tableauKey_lt _ _ _).mp hk with hh|hh
      · exact hh.le
      · exact hh.1.le
  · intro i hi
    have hlt : prevIdx μ i<nextIdx μ i := by
      simp [prevIdx,nextIdx]
    have hk : tableauKey f.val (T.val.symm (prevIdx μ i))<
        tableauKey f.val (T.val.symm (nextIdx μ i)) :=
      (standardize_lt_iff f _ _).mp (by simpa [T] using hlt)
    rcases (tableauKey_lt _ _ _).mp hk with hh|hh
    · exact hh
    · exfalso
      change (T.val.symm (prevIdx μ i)).val.1<(T.val.symm (nextIdx μ i)).val.1 at hi
      rcases hh.2 with h|h <;> omega

theorem rows_anti_of_equal {μ : YoungDiagram} {T : Standard μ} {q : ℕ}
    (g : Labels μ T q) {i j : Fin μ.card} (hij : i≤j) (he : g.val i=g.val j) :
    rowAt μ T j≤rowAt μ T i := by
  have haux : ∀ n:ℕ, ∀ hn:n<μ.card,i.val≤n→n≤j.val→
      rowAt μ T ⟨n,hn⟩≤rowAt μ T i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hin hnj
      by_cases hn0:n=i.val
      · subst n
        rfl
      · have hpred : n-1<μ.card := by omega
        have hprev : i.val≤n-1 := by omega
        have hpn : n-1<n := by omega
        have hipp:=ih (n-1) hpn hpred hprev (by omega)
        let k : Fin (μ.card-1) := ⟨n-1,by omega⟩
        have hp : prevIdx μ k=⟨n-1,hpred⟩ := rfl
        have hq : nextIdx μ k=⟨n,hn⟩ := by
          apply Fin.ext
          change n-1+1=n
          omega
        have hle1:i≤prevIdx μ k := by change i.val≤n-1; omega
        have hle2:nextIdx μ k≤j := by rw [hq]; exact hnj
        have hle3:prevIdx μ k≤nextIdx μ k := by simp [prevIdx,nextIdx]
        have hvals : g.val (prevIdx μ k)=g.val (nextIdx μ k) := by
          apply le_antisymm (g.property.1 hle3)
          calc
            _ ≤ g.val j := g.property.1 hle2
            _ = g.val i := he.symm
            _ ≤ _ := g.property.1 hle1
        have hrow : rowAt μ T (nextIdx μ k)≤rowAt μ T (prevIdx μ k) := by
          apply le_of_not_gt
          intro hh
          have hstrict := g.property.2 k hh
          exact (ne_of_lt hstrict) hvals
        rw [hp,hq] at hrow
        exact le_trans hrow hipp
  exact haux j.val j.isLt hij (le_refl _)

def unstandardize {μ : YoungDiagram} {q : ℕ}
    (T : Standard μ) (g : Labels μ T q) : Semistandard μ q := by
  let f : Cell μ→Fin q := fun c=>g.val (T.val c)
  refine ⟨f,?_,?_⟩
  · intro c d hr hc
    have h : c≤d := ⟨hr.le,hc⟩
    exact g.property.1 (T.property h)
  · intro c d hc hr
    have h : c≤d := ⟨hr.le,hc.le⟩
    have hlt : T.val c<T.val d := lt_of_le_of_ne (T.property h) (fun eq=>by
      have hEq := T.val.injective eq
      have : c.val.1=d.val.1 := congrArg (fun z:Cell μ=>z.val.1) hEq
      omega)
    have hweak := g.property.1 hlt.le
    rcases eq_or_lt_of_le hweak with he|he
    · have hrow := rows_anti_of_equal g hlt.le he
      simp [rowAt] at hrow
      omega
    · exact he

theorem rank_key_order {μ : YoungDiagram} {q : ℕ}
    (T : Standard μ) (g : Labels μ T q) {c d : Cell μ}
    (h : T.val c<T.val d) :
    tableauKey (unstandardize T g).val c<tableauKey (unstandardize T g).val d := by
  rw [tableauKey_lt]
  have hweak:=g.property.1 h.le
  rcases eq_or_lt_of_le hweak with he|hlt
  · right
    refine ⟨he,?_⟩
    have hr := rows_anti_of_equal g h.le he
    simp [rowAt] at hr
    rcases eq_or_lt_of_le hr with heq|hl
    · right
      refine ⟨heq.symm,?_⟩
      apply lt_of_not_ge
      intro hc
      have hcd : d≤c := ⟨heq.le,hc⟩
      exact (not_le_of_gt h) (T.property hcd)
    · exact Or.inl hl
  · exact Or.inl hlt

theorem standardize_unstandardize {μ : YoungDiagram} {q : ℕ}
    (T : Standard μ) (g : Labels μ T q) :
    standardize (unstandardize T g)=T := by
  let R:=standardize (unstandardize T g)
  let e : Fin μ.card≃Fin μ.card := T.val.symm.trans R.val
  have hmono : StrictMono e := by
    intro i j h
    apply (standardize_lt_iff _ _ _).mpr
    apply rank_key_order T g
    simpa using h
  have hmono' : StrictMono e.symm := by
    intro i j h
    apply hmono.lt_iff_lt.mp
    simpa using h
  have hEq : ∀ i,e i=i := by
    intro i
    have h1 := StrictMono.id_le hmono i
    have h2 := StrictMono.id_le hmono' (e i)
    simp only [id_eq,Equiv.symm_apply_apply] at h1 h2
    exact le_antisymm h2 h1
  apply Subtype.ext
  ext c
  simpa [e,R] using congrArg Fin.val (hEq (T.val c))

noncomputable def tableauEquiv (μ : YoungDiagram) (q : ℕ) :
    Semistandard μ q ≃ Σ T:Standard μ,Labels μ T q where
  toFun f := ⟨standardize f,standardizeLabels f⟩
  invFun P := unstandardize P.1 P.2
  left_inv f := by
    apply Subtype.ext
    funext c
    change f.val ((standardize f).val.symm ((standardize f).val c))=f.val c
    rw [Equiv.symm_apply_apply]
  right_inv P := by
    rcases P with ⟨T,g⟩
    have h := standardize_unstandardize T g
    apply Sigma.ext h
    -- The label sequence is uniquely determined on ranked cells.
    have h1 : (standardizeLabels (unstandardize T g)).val=
        g.val := by
      funext i
      change g.val (T.val ((standardize (unstandardize T g)).val.symm i))=g.val i
      rw [h,Equiv.apply_symm_apply]
    apply (Subtype.heq_iff_coe_eq (by intro x; dsimp only; rw [h])).mpr
    exact h1

#print axioms tableauEquiv
end BrentiHilbert
