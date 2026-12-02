module
public import Model
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
open Finset Set
namespace CPPGeometric

theorem Q_convex (d:ℕ) : Convex ℝ (Q d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_⟩
  · intro i
    change 0≤a*x i+b*y i ∧ a*x i+b*y i≤1
    exact ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1),by
      nlinarith [mul_le_mul_of_nonneg_left (hx.1 i).2 ha,mul_le_mul_of_nonneg_left (hy.1 i).2 hb]⟩
  · change (∑ i, (a*x i+b*y i))≤(d:ℝ)-1
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]

theorem Q_antiblocking (d:ℕ) : Antiblocking d (Q d) := by
  refine ⟨fun x hx i=>(hx.1 i).1,?_⟩
  intro x hx y hy
  exact ⟨fun i=>⟨(hy i).1,(hy i).2.trans (hx.1 i).2⟩,
    (sum_le_sum fun i _ => (hy i).2).trans hx.2⟩

theorem V_finite (d:ℕ) : (V d).Finite := by
  classical
  let f : (Fin d→Bool)→(Fin d→ℝ) := fun b i=>if b i then 1 else 0
  apply (Set.finite_range f).subset
  intro x hx
  refine ⟨fun i=>decide (x i=1),?_⟩
  funext i
  rcases hx.1 i with h|h <;> simp [f,h]

theorem V_subset_Q (d:ℕ) : V d ⊆ Q d := by
  intro x hx
  refine ⟨?_,hx.2⟩
  intro i
  rcases hx.1 i with h|h <;> simp [h]

theorem Q_full_dim (d:ℕ) (hd:4≤d) : (interior (Q d)).Nonempty := by
  let U : Set (Fin d→ℝ) := Set.univ.pi (fun _=>Ioo (0:ℝ) (1/2))
  have hopen : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _=>isOpen_Ioo)
  have hsub : U⊆Q d := by
    intro x hx
    have h (i:Fin d) : x i∈Ioo (0:ℝ) (1/2) := hx i (Set.mem_univ _)
    refine ⟨fun i=>⟨(h i).1.le,by linarith [(h i).2]⟩,?_⟩
    have hsum : (∑ i,x i)≤∑ _i:Fin d,(1/2:ℝ) := sum_le_sum (fun i _=>(h i).2.le)
    simp at hsum
    have hd' : (4:ℝ)≤d := by exact_mod_cast hd
    linarith
  have hU : (fun _ : Fin d=> (1/4:ℝ)) ∈ U := by
    intro i _
    norm_num
  exact ⟨_,(interior_maximal hsub hopen) hU⟩

noncomputable def frac {d:ℕ} (x:Fin d→ℝ) : Finset (Fin d) := by
  classical exact univ.filter (fun i=>0<x i ∧ x i<1)

theorem mem_frac {d:ℕ} (x:Fin d→ℝ) (i:Fin d) :
    i∈frac x ↔ 0<x i ∧ x i<1 := by classical simp [frac]

theorem binary_of_not_frac {d:ℕ} {x:Fin d→ℝ} (hx:x∈Q d) {i:Fin d} (hi:i∉frac x) :
    x i=0 ∨ x i=1 := by
  rw [mem_frac] at hi
  have h := hx.1 i
  by_cases h0:x i=0
  · exact Or.inl h0
  · right
    by_contra! h1
    exact hi ⟨lt_of_le_of_ne h.1 (Ne.symm h0),lt_of_le_of_ne h.2 h1⟩

theorem sum_update_delta {d:ℕ} (x:Fin d→ℝ) (i:Fin d) (v:ℝ) :
    (∑ k, Function.update x i v k)=(∑ k,x k)-x i+v := by
  classical
  rw [sum_update_of_mem (mem_univ i)]
  have h:=sum_erase_add _ x (mem_univ i)
  rw [show Finset.univ \ {i}=Finset.univ.erase i by ext j; simp]
  linarith

theorem sum_other_binary {d:ℕ} (x:Fin d→ℝ) (i:Fin d)
    (h : ∀ j≠i, x j=0 ∨ x j=1) :
    (∑ j ∈ univ.erase i,x j) = (((univ.erase i).filter fun j=>x j=1).card:ℝ) := by
  classical
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro j hj
  rcases h j (mem_erase.mp hj).1 with h0|h1
  · simp [h0]
  · simp [h1]

theorem update_box {d:ℕ} (x:Fin d→ℝ) (hx:∀ i,0≤x i ∧ x i≤1) (i:Fin d) (v:ℝ)
    (hv:0≤v ∧ v≤1) : ∀ j,0≤Function.update x i v j ∧ Function.update x i v j≤1 := by
  classical
  intro j
  by_cases h:j=i
  · subst j; simpa using hv
  · simpa [Function.update_of_ne h] using hx j

theorem frac_update_subset {d:ℕ} (x:Fin d→ℝ) (i:Fin d) (v:ℝ)
    (hi:i∈frac x) : frac (Function.update x i v) ⊆ frac x := by
  classical
  intro j hj
  by_cases h:j=i
  · subst j; exact hi
  · rw [mem_frac,Function.update_of_ne h] at hj
    exact (mem_frac x j).mpr hj

theorem frac_update_boundary_lt {d:ℕ} (x:Fin d→ℝ) (i:Fin d) (v:ℝ)
    (hi:i∈frac x) (hv:v=0 ∨ v=1) :
    (frac (Function.update x i v)).card < (frac x).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨frac_update_subset x i v hi,?_⟩
  intro h
  have h' : i∈frac (Function.update x i v) := h ▸ hi
  rw [mem_frac,Function.update_self] at h'
  rcases hv with h0|h1 <;> simp_all

theorem one_fraction_split {d:ℕ} (_hd:4≤d) (x:Fin d→ℝ) (hx:x∈Q d)
    (i:Fin d) (hi:i∈frac x) (honly:∀ j∈frac x,j=i) :
    Function.update x i 0∈Q d ∧ Function.update x i 1∈Q d := by
  classical
  have hbin (j:Fin d) (hji:j≠i) : x j=0 ∨ x j=1 :=
    binary_of_not_frac hx (fun h=>hji (honly j h))
  have hsum:=sum_other_binary x i hbin
  have hsplit:=sum_erase_add _ x (mem_univ i)
  have hxf:= (mem_frac x i).mp hi
  let k := ((univ.erase i).filter fun j=>x j=1).card
  have hk : (k:ℝ)+x i≤(d:ℝ)-1 := by
    dsimp [k]; linarith [hx.2]
  have hklt:(k:ℝ)<(d:ℝ)-1 := by linarith
  have hkNat : k+1<d := by
    have hh:(↑(k+1):ℝ)<(d:ℝ) := by push_cast; linarith
    exact_mod_cast hh
  have hk' : (k:ℝ)+1≤(d:ℝ)-1 := by
    have hh:(↑(k+2):ℝ)≤(d:ℝ) := by exact_mod_cast (show k+2≤d by omega)
    push_cast at hh; linarith
  constructor
  · refine ⟨update_box x hx.1 i 0 (by norm_num),?_⟩
    rw [sum_update_delta]
    linarith [hx.2]
  · refine ⟨update_box x hx.1 i 1 (by norm_num),?_⟩
    rw [sum_update_delta]
    dsimp [k] at hk'
    linarith

/-- Two-coordinate update preserving total sum when increments are opposite. -/
noncomputable def alter {d:ℕ} (x:Fin d→ℝ) (i j:Fin d) (e:ℝ) : Fin d→ℝ :=
  Function.update (Function.update x i (x i+e)) j (x j-e)

theorem alter_sum {d:ℕ} (x:Fin d→ℝ) (i j:Fin d) (hij:i≠j) (e:ℝ) :
    (∑ k,alter x i j e k)=∑ k,x k := by
  classical
  rw [alter,sum_update_delta,sum_update_delta,Function.update_of_ne hij.symm]
  ring

theorem alter_in_Q {d:ℕ} {x:Fin d→ℝ} (hx:x∈Q d) {i j:Fin d} (hij:i≠j) (e:ℝ)
    (hi:0≤x i+e ∧ x i+e≤1) (hj:0≤x j-e ∧ x j-e≤1) :
    alter x i j e∈Q d := by
  refine ⟨update_box _ (update_box _ hx.1 i _ hi) j _ hj,?_⟩
  rw [alter_sum x i j hij]
  exact hx.2

theorem alter_frac_subset {d:ℕ} {x:Fin d→ℝ} {i j:Fin d}
    (hi:i∈frac x) (hj:j∈frac x) (e:ℝ) : frac (alter x i j e) ⊆ frac x := by
  classical
  intro k hk
  by_cases hki:k=i
  · subst k; exact hi
  · by_cases hkj:k=j
    · subst k; exact hj
    · rw [mem_frac,alter,Function.update_of_ne hkj,Function.update_of_ne hki] at hk
      exact (mem_frac x k).mpr hk

theorem alter_frac_lt {d:ℕ} {x:Fin d→ℝ} {i j:Fin d} (hij:i≠j)
    (hi:i∈frac x) (hj:j∈frac x) (e:ℝ)
    (hboundary:(x i+e=0 ∨ x i+e=1) ∨ (x j-e=0 ∨ x j-e=1)) :
    (frac (alter x i j e)).card < (frac x).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨alter_frac_subset hi hj e,?_⟩
  intro h
  rcases hboundary with hbi|hbj
  · have hn:i∈frac (alter x i j e):=h ▸ hi
    rw [mem_frac,alter,Function.update_of_ne hij,Function.update_self] at hn
    rcases hbi with h0|h1 <;> simp_all
  · have hn:j∈frac (alter x i j e):=h ▸ hj
    rw [mem_frac,alter,Function.update_self] at hn
    rcases hbj with h0|h1 <;> simp_all

theorem Q_subset_hull (d:ℕ) (hd:4≤d) : Q d ⊆ convexHull ℝ (V d) := by
  classical
  intro x hx
  generalize hcard : (frac x).card=n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn:n=0
    · have hf:(frac x)=∅ := card_eq_zero.mp (hcard.trans hn)
      apply subset_convexHull ℝ (V d)
      exact ⟨fun i=>binary_of_not_frac hx (by rw [hf]; simp),hx.2⟩
    · have hpos : 0<(frac x).card := by omega
      obtain ⟨i,hi⟩:=card_pos.mp hpos
      have hfi:0<x i ∧ x i<1 := (mem_frac x i).mp hi
      by_cases hone:∀ j∈frac x,j=i
      · obtain ⟨h0,h1⟩:=one_fraction_split hd x hx i hi hone
        have h0lt:=frac_update_boundary_lt x i 0 hi (Or.inl rfl)
        have h1lt:=frac_update_boundary_lt x i 1 hi (Or.inr rfl)
        have hu0:=ih _ (h0lt.trans_le (le_of_eq hcard)) h0 rfl
        have hu1:=ih _ (h1lt.trans_le (le_of_eq hcard)) h1 rfl
        have hc: (1-x i) • Function.update x i 0 + (x i) • Function.update x i 1 ∈ convexHull ℝ (V d) :=
          convex_convexHull ℝ _ hu0 hu1 (sub_nonneg.mpr hfi.2.le) hfi.1.le (by ring)
        have heq:(1-x i) • Function.update x i 0 + (x i) • Function.update x i 1 = x := by
          funext k
          change (1-x i)*Function.update x i 0 k+x i*Function.update x i 1 k=x k
          by_cases h:k=i
          · subst k; simp
          · simp [Function.update_of_ne h]; ring
        rwa [heq] at hc
      · push Not at hone
        obtain ⟨j,hj,hji⟩:=hone
        have hij:i≠j:=hji.symm
        have hfj:0<x j ∧ x j<1 := (mem_frac x j).mp hj
        let ep:=min (1-x i) (x j)
        let em:=min (x i) (1-x j)
        have hep:0<ep := lt_min (by linarith) hfj.1
        have hem:0<em := lt_min hfi.1 (by linarith)
        have hep1:ep≤1-x i:=min_le_left _ _
        have hep2:ep≤x j:=min_le_right _ _
        have hem1:em≤x i:=min_le_left _ _
        have hem2:em≤1-x j:=min_le_right _ _
        have hy:alter x i j ep∈Q d := alter_in_Q hx hij ep
          ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
        have hz:alter x i j (-em)∈Q d := alter_in_Q hx hij (-em)
          ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
        have hbpos:(x i+ep=0 ∨ x i+ep=1) ∨ (x j-ep=0 ∨ x j-ep=1) := by
          rcases le_total (1-x i) (x j) with h|h
          · left; right; dsimp [ep]; rw [min_eq_left h]; ring
          · right; left; dsimp [ep]; rw [min_eq_right h]; ring
        have hbneg:(x i+(-em)=0 ∨ x i+(-em)=1) ∨ (x j-(-em)=0 ∨ x j-(-em)=1) := by
          rcases le_total (x i) (1-x j) with h|h
          · left; left; dsimp [em]; rw [min_eq_left h]; ring
          · right; right; dsimp [em]; rw [min_eq_right h]; ring
        have hylt:=alter_frac_lt hij hi hj ep hbpos
        have hzlt:=alter_frac_lt hij hi hj (-em) hbneg
        have huy:=ih _ (hylt.trans_le (le_of_eq hcard)) hy rfl
        have huz:=ih _ (hzlt.trans_le (le_of_eq hcard)) hz rfl
        let a:=em/(ep+em)
        let b:=ep/(ep+em)
        have hden:0<ep+em:=add_pos hep hem
        have ha:0≤a := div_nonneg hem.le hden.le
        have hb:0≤b := div_nonneg hep.le hden.le
        have hab:a+b=1 := by dsimp [a,b]; field_simp; ring
        have hcross:a*ep=b*em := by dsimp [a,b]; ring
        have hc:=convex_convexHull ℝ (V d) huy huz ha hb hab
        have heq:a • alter x i j ep+b • alter x i j (-em)=x := by
          funext k
          change a*alter x i j ep k+b*alter x i j (-em) k=x k
          by_cases hki:k=i
          · subst k
            simp only [alter,Function.update_of_ne hij,Function.update_self]
            nlinarith
          · by_cases hkj:k=j
            · subst k
              simp only [alter,Function.update_self]
              nlinarith
            · simp [alter,Function.update_of_ne hki,Function.update_of_ne hkj]
              rw [←add_mul,hab,one_mul]
        rwa [heq] at hc

theorem Q_hull (d:ℕ) (hd:4≤d) : Q d=convexHull ℝ (V d) :=
  Set.Subset.antisymm (Q_subset_hull d hd) (convexHull_min (V_subset_Q d) (Q_convex d))

end CPPGeometric
