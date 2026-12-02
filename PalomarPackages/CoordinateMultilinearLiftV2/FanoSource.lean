module
public import VamosSource
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Module Submodule Finset Matrix
open PureMulti
set_option linter.unusedSectionVars false
def fanoH:Finset (Finset (Fin 7)):=
  {{0,1,3},{1,2,4},{2,3,6},{0,4,6},{1,5,6},{3,4,5},{0,2,5}}
def nonfanoH:Finset (Finset (Fin 7)):=fanoH.erase {3,4,5}
variable {K:Type*}[hK:Field K]

theorem fano_data_from_ranks {W:Type*}[AddCommGroup W][Module K W][FiniteDimensional K W]
    (m:ℕ)(hm:0<m)(H:Finset (Finset (Fin 7)))(hH:H=fanoH∨H=nonfanoH)
    (V:Fin 7→Submodule K W)
    (rankAt:∀(S:Finset (Fin 7))(p:ℕ),pavingRank 3 H S=p→finrank K ↥(S.sup V)=p*m):
    FanoData (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) :=by
  have h0:finrank K ↥(V 0:Submodule K (W))=1*m:=by
    have h:=rankAt {0} 1 (by rcases hH with rfl|rfl <;> decide)
    have he:({0}:Finset (Fin 7)).sup V=V 0:=by simp [Finset.sup_singleton]
    rw [he] at h
    exact h
  have h1:finrank K ↥(V 1:Submodule K (W))=1*m:=by
    have h:=rankAt {1} 1 (by rcases hH with rfl|rfl <;> decide)
    have he:({1}:Finset (Fin 7)).sup V=V 1:=by simp [Finset.sup_singleton]
    rw [he] at h
    exact h
  have h2:finrank K ↥(V 2:Submodule K (W))=1*m:=by
    have h:=rankAt {2} 1 (by rcases hH with rfl|rfl <;> decide)
    have he:({2}:Finset (Fin 7)).sup V=V 2:=by simp [Finset.sup_singleton]
    rw [he] at h
    exact h
  have h3:finrank K ↥(V 3:Submodule K (W))=1*m:=by
    have h:=rankAt {3} 1 (by rcases hH with rfl|rfl <;> decide)
    have he:({3}:Finset (Fin 7)).sup V=V 3:=by simp [Finset.sup_singleton]
    rw [he] at h
    exact h
  have h4:finrank K ↥(V 4:Submodule K (W))=1*m:=by
    have h:=rankAt {4} 1 (by rcases hH with rfl|rfl <;> decide)
    have he:({4}:Finset (Fin 7)).sup V=V 4:=by simp [Finset.sup_singleton]
    rw [he] at h
    exact h
  have h5:finrank K ↥(V 5:Submodule K (W))=1*m:=by
    have h:=rankAt {5} 1 (by rcases hH with rfl|rfl <;> decide)
    have he:({5}:Finset (Fin 7)).sup V=V 5:=by simp [Finset.sup_singleton]
    rw [he] at h
    exact h
  have h6:finrank K ↥(V 6:Submodule K (W))=1*m:=by
    have h:=rankAt {6} 1 (by rcases hH with rfl|rfl <;> decide)
    have he:({6}:Finset (Fin 7)).sup V=V 6:=by simp [Finset.sup_singleton]
    rw [he] at h
    exact h
  have h01:finrank K ↥((V 0⊔V 1):Submodule K (W))=2*m:=by
    have h:=rankAt {0,1} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({0,1}:Finset (Fin 7)).sup V=V 0⊔V 1:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h12:finrank K ↥((V 1⊔V 2):Submodule K (W))=2*m:=by
    have h:=rankAt {1,2} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({1,2}:Finset (Fin 7)).sup V=V 1⊔V 2:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h02:finrank K ↥((V 0⊔V 2):Submodule K (W))=2*m:=by
    have h:=rankAt {0,2} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({0,2}:Finset (Fin 7)).sup V=V 0⊔V 2:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h23:finrank K ↥((V 2⊔V 3):Submodule K (W))=2*m:=by
    have h:=rankAt {2,3} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({2,3}:Finset (Fin 7)).sup V=V 2⊔V 3:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h04:finrank K ↥((V 0⊔V 4):Submodule K (W))=2*m:=by
    have h:=rankAt {0,4} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({0,4}:Finset (Fin 7)).sup V=V 0⊔V 4:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h15:finrank K ↥((V 1⊔V 5):Submodule K (W))=2*m:=by
    have h:=rankAt {1,5} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({1,5}:Finset (Fin 7)).sup V=V 1⊔V 5:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h13:finrank K ↥((V 1⊔V 3):Submodule K (W))=2*m:=by
    have h:=rankAt {1,3} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({1,3}:Finset (Fin 7)).sup V=V 1⊔V 3:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h14:finrank K ↥((V 1⊔V 4):Submodule K (W))=2*m:=by
    have h:=rankAt {1,4} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({1,4}:Finset (Fin 7)).sup V=V 1⊔V 4:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h56:finrank K ↥((V 5⊔V 6):Submodule K (W))=2*m:=by
    have h:=rankAt {5,6} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({5,6}:Finset (Fin 7)).sup V=V 5⊔V 6:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h16:finrank K ↥((V 1⊔V 6):Submodule K (W))=2*m:=by
    have h:=rankAt {1,6} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({1,6}:Finset (Fin 7)).sup V=V 1⊔V 6:=by simp [Finset.sup_insert,Finset.sup_singleton]
    rw [he] at h
    exact h
  have h012:finrank K ↥((V 0⊔V 1⊔V 2):Submodule K (W))=3*m:=by
    have h:=rankAt {0,1,2} 3 (by rcases hH with rfl|rfl <;> decide)
    have he:({0,1,2}:Finset (Fin 7)).sup V=V 0⊔V 1⊔V 2:=by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]
    rw [he] at h
    exact h
  have h013:finrank K ↥((V 0⊔V 1⊔V 3):Submodule K (W))=2*m:=by
    have h:=rankAt {0,1,3} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({0,1,3}:Finset (Fin 7)).sup V=V 0⊔V 1⊔V 3:=by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]
    rw [he] at h
    exact h
  have h124:finrank K ↥((V 1⊔V 2⊔V 4):Submodule K (W))=2*m:=by
    have h:=rankAt {1,2,4} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({1,2,4}:Finset (Fin 7)).sup V=V 1⊔V 2⊔V 4:=by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]
    rw [he] at h
    exact h
  have h025:finrank K ↥((V 0⊔V 2⊔V 5):Submodule K (W))=2*m:=by
    have h:=rankAt {0,2,5} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({0,2,5}:Finset (Fin 7)).sup V=V 0⊔V 2⊔V 5:=by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]
    rw [he] at h
    exact h
  have h236:finrank K ↥((V 2⊔V 3⊔V 6):Submodule K (W))=2*m:=by
    have h:=rankAt {2,3,6} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({2,3,6}:Finset (Fin 7)).sup V=V 2⊔V 3⊔V 6:=by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]
    rw [he] at h
    exact h
  have h046:finrank K ↥((V 0⊔V 4⊔V 6):Submodule K (W))=2*m:=by
    have h:=rankAt {0,4,6} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({0,4,6}:Finset (Fin 7)).sup V=V 0⊔V 4⊔V 6:=by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]
    rw [he] at h
    exact h
  have h156:finrank K ↥((V 1⊔V 5⊔V 6):Submodule K (W))=2*m:=by
    have h:=rankAt {1,5,6} 2 (by rcases hH with rfl|rfl <;> decide)
    have he:({1,5,6}:Finset (Fin 7)).sup V=V 1⊔V 5⊔V 6:=by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]
    rw [he] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply disjoint_of_rank_add
    rw [←sup_assoc,h012,h0,h12]
    omega
  · apply disjoint_of_rank_add
    rw [h12,h1,h2];omega
  · exact block_sizes_of_rank _ _ _ m h01 h013
  · exact block_sizes_of_rank _ _ _ m h12 h124
  · exact block_sizes_of_rank _ _ _ m h02 h025
  · apply le_of_rank_sup
    rw [show (V 3⊔V 2)⊔V 6=V 2⊔V 3⊔V 6 from by ac_rfl,h236,sup_comm (V 3),h23]
  · apply le_of_rank_sup
    rw [show (V 4⊔V 0)⊔V 6=V 0⊔V 4⊔V 6 from by ac_rfl,h046,sup_comm (V 4),h04]
  · apply le_of_rank_sup
    rw [show (V 5⊔V 1)⊔V 6=V 1⊔V 5⊔V 6 from by ac_rfl,h156,sup_comm (V 5),h15]
  · apply disjoint_of_rank_add
    rw [sup_comm,h13,h3,h1];omega
  · apply disjoint_of_rank_add
    rw [sup_comm,h14,h4,h1];omega
  · apply disjoint_of_rank_add
    rw [sup_comm,h56,h6,h5];omega
  · apply disjoint_of_rank_add
    rw [sup_comm,h16,h6,h1];omega
  · intro h
    have hz:=Submodule.finrank_eq_zero.mpr h
    omega

theorem fano_data_from_code (m:ℕ)(hm:0<m)(H:Finset (Finset (Fin 7)))
    (hH:H=fanoH∨H=nonfanoH)(C:Submodule K (Matrix (Fin 7) (Fin m) K))
    (hC:∀U:Submodule K (Fin 7→K),matrixCodeRank C U=m*qPavingRank 3 H U):
    let V:=blockSpace (codeColumns C)
    FanoData (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) :=by
  let V:=blockSpace (codeColumns C)
  have hr:=paving_block_space_rank H C hC
  have rankAt (S:Finset (Fin 7))(p:ℕ)(hp:pavingRank 3 H S=p):finrank K ↥((S.sup V):Submodule K (Fin (finrank K C)→K))=p*m :=by
    have h:=hr S
    rw [hp] at h
    exact h.trans (Nat.mul_comm _ _)
  exact fano_data_from_ranks m hm H hH V rankAt

theorem fano_q_not_multilinear (h2:(2:K)≠0)(m:ℕ)(hm:0<m)(C:Submodule K (Matrix (Fin 7) (Fin m) K))
    (hC:∀U:Submodule K (Fin 7→K),matrixCodeRank C U=m*qPavingRank 3 fanoH U):False:=by
  let V:=blockSpace (codeColumns C)
  have h:=fano_data_from_code m hm fanoH (Or.inl rfl) C hC
  apply h2 (fano_forces_two_zero h ?_)
  apply le_of_rank_sup
  have h345:=paving_block_space_rank fanoH C hC {3,4,5}
  have h34:=paving_block_space_rank fanoH C hC {3,4}
  rw [show pavingRank 3 fanoH {3,4,5}=2 from by decide] at h345
  rw [show pavingRank 3 fanoH {3,4}=2 from by decide] at h34
  change finrank K ↥(({3,4,5}:Finset (Fin 7)).sup V)=_ at h345
  change finrank K ↥(({3,4}:Finset (Fin 7)).sup V)=_ at h34
  rw [show ({3,4,5}:Finset (Fin 7)).sup V=V 3⊔V 4⊔V 5 from by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]] at h345
  rw [show ({3,4}:Finset (Fin 7)).sup V=V 3⊔V 4 from by simp [Finset.sup_insert,Finset.sup_singleton]] at h34
  exact h345.trans h34.symm

theorem nonfano_q_not_multilinear (h2:(2:K)=0)(m:ℕ)(hm:0<m)(C:Submodule K (Matrix (Fin 7) (Fin m) K))
    (hC:∀U:Submodule K (Fin 7→K),matrixCodeRank C U=m*qPavingRank 3 nonfanoH U):False:=by
  let V:=blockSpace (codeColumns C)
  have h:=fano_data_from_code m hm nonfanoH (Or.inr rfl) C hC
  apply nonfano_impossible_two_zero h h2
  apply disjoint_of_rank_add
  have h345:=paving_block_space_rank nonfanoH C hC {3,4,5}
  have h34:=paving_block_space_rank nonfanoH C hC {3,4}
  have h5:=paving_block_space_rank nonfanoH C hC {5}
  rw [show pavingRank 3 nonfanoH {3,4,5}=3 from by decide] at h345
  rw [show pavingRank 3 nonfanoH {3,4}=2 from by decide] at h34
  rw [show pavingRank 3 nonfanoH {5}=1 from by decide] at h5
  change finrank K ↥(({3,4,5}:Finset (Fin 7)).sup V)=_ at h345
  change finrank K ↥(({3,4}:Finset (Fin 7)).sup V)=_ at h34
  change finrank K ↥(({5}:Finset (Fin 7)).sup V)=_ at h5
  rw [show ({3,4,5}:Finset (Fin 7)).sup V=V 3⊔V 4⊔V 5 from by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]] at h345
  rw [show ({3,4}:Finset (Fin 7)).sup V=V 3⊔V 4 from by simp [Finset.sup_insert,Finset.sup_singleton]] at h34
  rw [show ({5}:Finset (Fin 7)).sup V=V 5 from by simp] at h5
  rw [sup_comm,h345,h34,h5]
  omega

#print axioms fano_q_not_multilinear
#print axioms nonfano_q_not_multilinear
end
end CoordinateMulti
