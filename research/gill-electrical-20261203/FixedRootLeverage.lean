module
public import Leverage
@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [DecidableEq OA] [DecidableEq OB]

/-- An actual-quantum nonviolated proper facet bounds each adverse move from
a *fixed* tight word by the Laplacian of all positive moves from that word,
not by adverse edges elsewhere in the graph. Arbitrary outcome types. -/
theorem fixed_root_leverage (W:A→B→OA→OB→ℝ) (L:ℝ)
    (hf:ProperFacet W L)
    (hno:∀ a₀ a₁ b₀ b₁ ε x y,0<ε → restrictedBornScore W a₀ a₁ b₀ b₁ ε x y≤L)
    (a:A→OA) (b:B→OB) (h:payoff W a b=L)
    (M:A→B→ℝ) (hc:∀i j o p,localCross W i j (a i) o (b j) p≤M i j)
    (i:A) (j:B) (o:OA) (p:OB) (u:A→ℝ) (v:B→ℝ) :
    (M i j-localCross W i j (a i) o (b j) p)*(u i-v j)^2≤lapQ M u v := by
  obtain ⟨a₁,b₁,h1,ha1,hb1⟩:=facet_event_coverage W L hf i j o p
  let T:=restricted W a a₁ b b₁
  have hq:=no_advantage_pair_tangent W L a a₁ b b₁ h h1 hno 1 (by norm_num) u v
  change 0≤tangentQ (rA T) (rB T) (rCross T) 1 u v at hq
  rw [lapQ_eq] at hq
  let E:A×B→ℝ:=fun s=>(M s.1 s.2-rCross T s.1 s.2)*(u s.1-v s.2)^2
  have hn (s:A×B):0≤E s := by
    apply mul_nonneg _ (sq_nonneg _)
    apply sub_nonneg.mpr
    change rCross (restricted W a a₁ b b₁) s.1 s.2≤M s.1 s.2
    rw [restricted_cross_local]
    exact hc _ _ _ _
  have he:E (i,j)=(M i j-localCross W i j (a i) o (b j) p)*(u i-v j)^2 := by
    unfold E
    change (M i j-rCross (restricted W a a₁ b b₁) i j)*_=_
    rw [restricted_cross_local,ha1,hb1]
  have ht:∑ s:A×B,E s=lapQ M u v-lapQ (rCross T) u v := by
    simp [E,Fintype.sum_prod_type,sub_mul,Finset.sum_sub_distrib,lapQ]
  have hle:=Finset.single_le_sum (f:=E) (fun s _=>hn s) (Finset.mem_univ (i,j))
  rw [he,ht] at hle
  linarith

def signedRoot (W:A→B→Bool→Bool→ℝ) (a:A→Bool) (b:B→Bool) (i:A) (j:B) : ℝ :=
  localCross W i j (a i) (!(a i)) (b j) (!(b j))

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem root_bound (W:A→B→Bool→Bool→ℝ) (a:A→Bool) (b:B→Bool)
    (i:A) (j:B) (o p:Bool) :
    localCross W i j (a i) o (b j) p ≤ max (signedRoot W a b i j) 0 := by
  by_cases h₁:o=a i
  · subst o
    simp [localCross]
  · by_cases h₂:p=b j
    · subst p
      simp [localCross]
    · have ea:o= !(a i) := by cases o <;> cases e:a i <;> simp_all
      have eb:p= !(b j) := by cases p <;> cases e:b j <;> simp_all
      rw [ea,eb]
      exact le_max_left _ _

theorem positive_root_laplacian (W:A→B→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hno:∀ a₀ a₁ b₀ b₁ ε x y,0<ε → restrictedBornScore W a₀ a₁ b₀ b₁ ε x y≤L)
    (a:A→Bool) (b:B→Bool) (h:payoff W a b=L) (i:A) (j:B)
    (he:signedRoot W a b i j<0) (u:A→ℝ) (v:B→ℝ) :
    (-signedRoot W a b i j)*(u i-v j)^2≤lapQ (fun k l=>max (signedRoot W a b k l) 0) u v := by
  have ht:=fixed_root_leverage W L hf hno a b h _ (root_bound W a b)
    i j (!(a i)) (!(b j)) u v
  change (max (signedRoot W a b i j) 0-signedRoot W a b i j)*_≤_ at ht
  simpa [max_eq_right he.le] using ht


theorem endpoint_energy (M:A→B→ℝ) (i:A) (j:B) (h:M i j=0) (α β:ℝ) :
    lapQ M (fun k=>if k=i then α else 0) (fun l=>if l=j then β else 0)=
      (∑l,M i l)*α^2+(∑k,M k j)*β^2 := by
  classical
  have H (k:A) (l:B):
      M k l*((if k=i then α else 0)-(if l=j then β else 0))^2=
        (if k=i then M k l*α^2 else 0)+(if l=j then M k l*β^2 else 0) := by
    by_cases hx:k=i <;> by_cases hy:l=j <;> simp_all
  unfold lapQ
  simp_rw [H]
  simp [Finset.sum_add_distrib,Finset.sum_ite_eq',←Finset.sum_mul]

theorem incident_positive_mass (W:A→B→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hno:∀ a₀ a₁ b₀ b₁ ε x y,0<ε → restrictedBornScore W a₀ a₁ b₀ b₁ ε x y≤L)
    (a:A→Bool) (b:B→Bool) (h:payoff W a b=L) (i:A) (j:B)
    (he:signedRoot W a b i j<0) :
    let w:=-signedRoot W a b i j
    let P:=∑l,max (signedRoot W a b i l) 0
    let Q:=∑k,max (signedRoot W a b k j) 0
    w*(P+Q)≤P*Q ∧ w<P ∧ w<Q := by
  let w:=-signedRoot W a b i j
  let M:=fun k l=>max (signedRoot W a b k l) 0
  let P:=∑l,M i l
  let Q:=∑k,M k j
  change w*(P+Q)≤P*Q ∧ w<P ∧ w<Q
  have hw:0<w:=neg_pos.mpr he
  have hM:M i j=0:=max_eq_right he.le
  have test (α β:ℝ) : w*(α-β)^2≤P*α^2+Q*β^2 := by
    have ht:=positive_root_laplacian W L hf hno a b h i j he
      (fun k=>if k=i then α else 0) (fun l=>if l=j then β else 0)
    change w*((if i=i then α else 0)-(if j=j then β else 0))^2≤lapQ M _ _ at ht
    simpa [endpoint_energy M i j hM,P,Q] using ht
  have hP:w≤P:=by simpa using test 1 0
  have hQ:w≤Q:=by simpa using test 0 1
  have hsum:0<P+Q:=by linarith
  have ht:=test Q (-P)
  have hh:w*(P+Q)*(P+Q)≤(P*Q)*(P+Q):=by nlinarith only [ht]
  have hz: w*(P+Q)≤P*Q:=(mul_le_mul_iff_left₀ hsum).mp hh
  refine ⟨hz,?_,?_⟩
  · by_contra! H
    nlinarith only [hz,mul_pos hw (lt_of_lt_of_le hw hP),mul_le_mul_of_nonneg_right H (le_trans hw.le hQ)]
  · by_contra! H
    nlinarith only [hz,mul_pos hw (lt_of_lt_of_le hw hQ),mul_le_mul_of_nonneg_right H (le_trans hw.le hP)]
#print axioms fixed_root_leverage
#print axioms positive_root_laplacian
#print axioms incident_positive_mass
end
end GillBell

