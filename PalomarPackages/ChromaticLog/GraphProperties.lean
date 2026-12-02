module
public import CompleteGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
@[expose] public section
namespace ChromaticLog

theorem pathReachable {m s : ℕ} (j : Fin m) (i : Fin (s+2)) :
    (thetaGraph m s).Reachable (Sum.inl false) (pathVertex j i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    exact ih.trans (SimpleGraph.Adj.reachable (G:=thetaGraph m s) ⟨j,i,Or.inl ⟨rfl,rfl⟩⟩)

theorem theta_connected (m s : ℕ) (hm : 0<m) : (thetaGraph m s).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl false,?_⟩
  intro v
  cases v with
  | inl b =>
    cases b with
    | false => exact SimpleGraph.Reachable.rfl
    | true =>
      have h := pathReachable (⟨0,hm⟩:Fin m) (Fin.last (s+1))
      simpa using h
  | inr x =>
    have h := pathReachable x.1 x.2.castSucc.succ
    simpa using h

theorem theta_ne_bot (m s : ℕ) (hm : 0<m) : thetaGraph m s≠⊥ := by
  intro h
  let j : Fin m := ⟨0,hm⟩
  let i : Fin (s+1) := 0
  have ha : (thetaGraph m s).Adj (pathVertex j i.castSucc) (pathVertex j i.succ) :=
    ⟨j,i,Or.inl ⟨rfl,rfl⟩⟩
  rw [h] at ha
  exact ha

theorem theta_not_endpoint_adj (m s : ℕ) (hs : 0<s) :
    ¬(thetaGraph m s).Adj (Sum.inl false) (Sum.inl true) := by
  rintro ⟨j,i,h⟩
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have e1 := pathVertex_injective j ((pathVertex_zero j).trans h1)
    have e2 := pathVertex_injective j ((pathVertex_last j).trans h2)
    have v1 := congrArg Fin.val e1
    have v2 := congrArg Fin.val e2
    simp at v1 v2
    omega
  · have e1 := pathVertex_injective j ((pathVertex_last j).trans h1)
    have e2 := pathVertex_injective j ((pathVertex_zero j).trans h2)
    have v1 := congrArg Fin.val e1
    have v2 := congrArg Fin.val e2
    simp at v1 v2

theorem theta_ne_top (m s : ℕ) (hs : 0<s) : thetaGraph m s≠⊤ := by
  intro h
  have ha : (thetaGraph m s).Adj (Sum.inl false) (Sum.inl true) := by
    rw [h]
    change (Sum.inl false : ThetaVertex m s) ≠ Sum.inl true
    simp
  exact theta_not_endpoint_adj m s hs ha

theorem witness_card : Fintype.card (ThetaVertex 3 31)=95 := by simp

end ChromaticLog
