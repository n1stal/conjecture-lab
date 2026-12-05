module
public import SSUnionLevels

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

lemma fourteen_mul_le_two_pow (p:ℕ) (hp:8≤p) : 14*p≤2^p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases he:p=8
    · subst p; decide
    · have hprev : 8≤p-1 := by omega
      have hlt : p-1<p := by omega
      have h := ih (p-1) hlt hprev
      have hs : p=p-1+1 := by omega
      conv_rhs => rw [hs,pow_succ]
      omega

lemma witness_grows {q p C k:ℕ} (hl:100000≤p) (hs:q+2=groundCount p)
    (hbig:2^(200000*(k+1))≤p) (hC:C<p) :
    C*(14*q+23)^k<witnessCount p := by
  have h14 := fourteen_mul_le_two_pow p (by omega)
  have hhost0 : 14*q+23≤14*(groundCount p) := by omega
  have hhost : 14*q+23≤2^(2*p) := by
    calc
      _≤14*groundCount p := hhost0
      _=(14*p)*2^p := by unfold groundCount;ring
      _≤(2^p)*(2^p) := Nat.mul_le_mul_right _ h14
      _=2^(2*p) := by rw [←pow_add];congr 1;omega
  have hCp : C<2^(2*p) :=
    hC.trans (p.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht : p≤100000*(p/100000+1) := by omega
  have hExp : 2*p*(k+1)≤(200000*(k+1))*(p/100000+1) := by
    calc
      2*p*(k+1)=(2*(k+1))*p := by ring
      _≤(2*(k+1))*(100000*(p/100000+1)) := Nat.mul_le_mul_left _ ht
      _=(200000*(k+1))*(p/100000+1) := by ring
  have hW : 2^(2*p*(k+1))≤witnessCount p := by
    calc
      _≤2^((200000*(k+1))*(p/100000+1)) := Nat.pow_le_pow_right (by decide) hExp
      _=(2^(200000*(k+1)))^(p/100000+1) := pow_mul _ _ _
      _≤witnessCount p := Nat.pow_le_pow_left hbig _
  calc
    C*(14*q+23)^k≤C*(2^(2*p))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhost _)
    _<2^(2*p)*(2^(2*p))^k := Nat.mul_lt_mul_of_pos_right hCp (Nat.pow_pos (Nat.pow_pos (by decide)))
    _=2^(2*p*(k+1)) := by rw [←pow_succ',←pow_mul]
    _≤witnessCount p := hW

/-- The union of the two fixed classes is not polynomially bounded,
even though each separate class has a uniform fifth-power bound. -/
theorem union_not_polynomial (hCode:CodeHyp) :
    ¬ PolynomialClass (nativeClass selectedLevels false∪nativeClass selectedLevels true) := by
  rintro ⟨C,k,hpoly⟩
  let B:=max 100000 (max (2^(200000*(k+1))) (C+1))
  obtain ⟨p,hp,hprime⟩:=Nat.exists_infinite_primes B
  have hp0:100000≤p := (le_max_left _ _).trans hp
  have hbig:2^(200000*(k+1))≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hC:C<p := by
    have hh:C+1≤p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    omega
  let q:=groundCount p-2
  have hs : q+2=groundCount p := by
    have hpos : p≤groundCount p := by
      simpa [groundCount] using (Nat.mul_le_mul_left p (show 1≤2^p from Nat.one_le_two_pow))
    dsimp [q]
    omega
  obtain ⟨D,hD,hN⟩:=selected_level_exists hCode hprime hp0 hs
  obtain ⟨F,hF,hcard⟩:=level_union_family hD
  have hbound:=hpoly (14*q+22) F hF
  rw [hcard,hN] at hbound
  change witnessCount p≤C*(14*q+23)^k at hbound
  have hcontra:=witness_grows hp0 hs hbig hC
  exact (not_lt_of_ge hbound hcontra).elim

/-- Simonovits–Sós, 1980, p.312 §6: the two polynomial graph-
intersection classes question has a negative answer. Representatives
are actual simple graphs without isolated vertices. Membership means
complete edge-set isomorphism after ignoring host isolated vertices.
All graph families in the polynomial bounds are unrestricted. -/
theorem polynomial_graph_classes_not_closed_under_union_of_code (hCode:CodeHyp) :
    ∃ L0 L1 : Set GraphRepresentative,
      (∀ P∈L0∪L1,Valid P.2 ∧ ∀v,∃w,adj P.2 v w) ∧
      PolynomialClass L0 ∧ PolynomialClass L1 ∧ ¬PolynomialClass (L0∪L1) := by
  refine ⟨nativeClass selectedLevels false,nativeClass selectedLevels true,?_,
    nativeClass_poly _ _,nativeClass_poly _ _,union_not_polynomial hCode⟩
  intro P hP
  rcases hP with hP|hP
  · obtain ⟨q,D,hD,i,j,hij,hcol,rfl⟩:=hP
    exact ⟨representative_valid _ _,representative_no_isolates _ _⟩
  · obtain ⟨q,D,hD,i,j,hij,hcol,rfl⟩:=hP
    exact ⟨representative_valid _ _,representative_no_isolates _ _⟩

end SSGraphIntersections.UnionCounterexample

#print axioms SSGraphIntersections.UnionCounterexample.polynomial_graph_classes_not_closed_under_union_of_code
