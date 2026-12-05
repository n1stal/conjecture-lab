module
public import ESSBase
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 500000

theorem essWindow_subset {T a b : ℕ} (h : a≤b) :
    primeWindow T a ⊆ primeWindow T b := by
  intro p hp
  simp only [primeWindow,Finset.mem_filter,Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1,hp.1.2.trans h⟩,hp.2⟩

theorem essWindow_mass_mono {T a b : ℕ} (h : a≤b) :
    harmMass (primeWindow T a) ≤ harmMass (primeWindow T b) := by
  unfold harmMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (essWindow_subset h)
    (fun _ _ _ => by positivity)

theorem essWindow_empty {T y : ℕ} (h : y≤T) : primeWindow T y=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h1 := (primeWindow_members hp).1
  have h2 := (primeWindow_members hp).2.1
  omega

theorem ess_exists_mass (T t : ℕ) :
    ∃ y : ℕ, (t:ℝ)≤harmMass (primeWindow T y) := by
  classical
  obtain ⟨C,hC⟩:=prime_reciprocal_lower T
  obtain ⟨u,hu⟩:=exists_nat_gt
    (|C|+(t:ℝ)+(T:ℝ)+|Real.log (Real.log 2)|+10)
  let y:=ordinaryUpper (u+1)
  have hTy : T≤y := by
    have huT : (T:ℝ)<(u:ℝ) := by
      linarith only [hu,abs_nonneg C,abs_nonneg (Real.log (Real.log 2)),
        show (0:ℝ)≤t by positivity]
    have huT' : T≤u := by exact_mod_cast huT.le
    exact huT'.trans ((Nat.le_succ u).trans
      ((ordinaryLower_ge (u+1)).trans (ordinaryLower_le_upper (u+1))))
  have hy2 : 2≤y := ordinaryUpper_two _
  have hlog : 0<Real.log (y:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have hlogle : Real.log (Real.log (y:ℝ))≤Real.log (Real.log ((y:ℝ)+1)) :=
    Real.log_le_log hlog (Real.log_le_log (by exact_mod_cast (show 0<y by omega)) (by linarith))
  have hu0 : (0:ℝ)≤u := by positivity
  have hlog2 : (0.69:ℝ)<Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hL : ((1000*(u+1):ℕ):ℝ)*Real.log 2 ≥ (u:ℝ) := by
    push_cast
    have hh:=mul_le_mul_of_nonneg_left hlog2.le (show 0≤1000*((u:ℝ)+1) by positivity)
    nlinarith only [hh,hu0]
  have htlog : (t:ℝ)+C≤Real.log (Real.log (y:ℝ)) := by
    dsimp [y]
    rw [ordinaryUpper_loglog]
    linarith only [hu,hL,le_abs_self C,neg_abs_le (Real.log (Real.log 2)),
      show (0:ℝ)≤T by positivity]
  have h := hC y (max_le hy2 hTy)
  change Real.log (Real.log ((y:ℝ)+1))≤C+harmMass (primeWindow T y) at h
  exact ⟨y,by linarith only [htlog,hlogle,h]⟩

noncomputable def leastHarmonicCutoff (T t:ℕ) : ℕ :=
  Nat.find (ess_exists_mass T t)

theorem leastHarmonicCutoff_lower (T t:ℕ) :
    (t:ℝ)≤harmMass (primeWindow T (leastHarmonicCutoff T t)) :=
  Nat.find_spec (ess_exists_mass T t)

theorem leastHarmonicCutoff_above {T t:ℕ} (ht:0<t) :
    T<leastHarmonicCutoff T t := by
  by_contra! hy
  have h:=leastHarmonicCutoff_lower T t
  rw [essWindow_empty hy] at h
  simp [harmMass] at h
  omega

theorem leastHarmonicCutoff_mass {T t:ℕ} (hT:0<T) (ht:0<t) :
    (t:ℝ)≤harmMass (primeWindow T (leastHarmonicCutoff T t)) ∧
    harmMass (primeWindow T (leastHarmonicCutoff T t))≤(t:ℝ)+1/(T:ℝ) := by
  classical
  let y:=leastHarmonicCutoff T t
  refine ⟨leastHarmonicCutoff_lower T t,?_⟩
  have hTy : T<y := leastHarmonicCutoff_above ht
  have hy0 : 0<y := by omega
  have hpred : y-1<leastHarmonicCutoff T t := by change y-1<y;omega
  have hh : ¬ (t:ℝ)≤harmMass (primeWindow T (y-1)) :=
    Nat.find_min (ess_exists_mass T t) hpred
  have hs : primeWindow T y⊆insert y (primeWindow T (y-1)) := by
    intro p hp
    rcases primeWindow_members hp with ⟨hTp,hpy,hpP⟩
    by_cases hep : p=y
    · exact Finset.mem_insert.mpr (Or.inl hep)
    · apply Finset.mem_insert.mpr
      right
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hpP⟩
  have hnot : y∉primeWindow T (y-1) := by
    intro hp
    have hpy := (primeWindow_members hp).2.1
    omega
  have hmass : harmMass (primeWindow T y)≤(y:ℝ)⁻¹+harmMass (primeWindow T (y-1)) := by
    unfold harmMass
    calc
      _≤∑ p∈insert y (primeWindow T (y-1)),(p:ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>by positivity)
      _=_ := Finset.sum_insert hnot
  have hdiv : (y:ℝ)⁻¹≤1/(T:ℝ) := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast hT) (by exact_mod_cast hTy.le)
  change harmMass (primeWindow T y)≤(t:ℝ)+1/(T:ℝ)
  linarith only [hmass,hdiv,lt_of_not_ge hh]

theorem essCutoff_exists {T m q:ℕ} (hT:100≤T) (hm:1≤m) (hq:1≤q) :
    Nonempty (CutoffData T m q) := by
  classical
  have hT0 : 0<T := by omega
  have hTm : (1:ℝ)≤T := by exact_mod_cast (show 1≤T by omega)
  have hdiv : 1/(T:ℝ)<1 := (div_lt_one (by linarith : (0:ℝ)<T)).2 (by
    exact_mod_cast (show 1<T by omega))
  have hX0 : 0<essX m q := by unfold essX; positivity
  have hD0 : 0<essDelta q := by unfold essDelta; positivity
  have ht (j:ℕ) : 0<essTime m q j := by unfold essTime; omega
  let Y (j:ℕ):=leastHarmonicCutoff T (essTime m q j)
  have hY (j:ℕ) : (essTime m q j:ℝ)≤harmMass (essPrefix T Y j) ∧
      harmMass (essPrefix T Y j)≤(essTime m q j:ℝ)+1/(T:ℝ) :=
    leastHarmonicCutoff_mass hT0 (ht j)
  refine ⟨⟨Y,strictMono_nat_of_lt_succ ?_,fun j=>leastHarmonicCutoff_above (ht j),hY⟩⟩
  intro j
  by_contra! hj
  have hmono : harmMass (essPrefix T Y (j+1))≤harmMass (essPrefix T Y j) :=
    essWindow_mass_mono hj
  have h1 := (hY (j+1)).1
  have h2 := (hY j).2
  have hD : (1:ℝ)≤(essDelta q:ℝ) := by exact_mod_cast hD0
  rw [essTime_succ,Nat.cast_add] at h1
  linarith only [h1,h2,hmono,hdiv,hD]

theorem essWindow_mass_split {T a b:ℕ} (hTa:T≤a) (hab:a≤b) :
    harmMass (primeWindow T a)+harmMass (primeWindow a b)=harmMass (primeWindow T b) := by
  have h1:=primeWindow_mass_split hTa
  have h2:=primeWindow_mass_split hab
  have h3:=primeWindow_mass_split (hTa.trans hab)
  linarith only [h1,h2,h3]

theorem essBand_mass {T m q:ℕ} (D:CutoffData T m q) (j:ℕ) :
    (essTarget m q j:ℝ)-1/(T:ℝ)≤harmMass (essBand T D.Y j) ∧
    harmMass (essBand T D.Y j)≤(essTarget m q j:ℝ)+1/(T:ℝ) := by
  cases j with
  | zero =>
    rw [essBand_zero]
    have h:=D.mass 0
    simp [essTarget,essTime] at h ⊢
    have hdiv : 0≤(T:ℝ)⁻¹ := by positivity
    exact ⟨by linarith only [h.1,hdiv],h.2⟩
  | succ j =>
    rw [essBand_succ,essTarget_succ]
    have h:=essWindow_mass_split (D.above j).le (D.strict.monotone (Nat.le_succ j))
    change harmMass (essPrefix T D.Y j)+harmMass (primeWindow (D.Y j) (D.Y (j+1)))=
      harmMass (essPrefix T D.Y (j+1)) at h
    have h1:=D.mass j
    have h2:=D.mass (j+1)
    rw [essTime_succ,Nat.cast_add] at h2
    constructor <;> linarith only [h,h1.1,h1.2,h2.1,h2.2]

theorem essSpan_mass {T m q:ℕ} (D:CutoffData T m q) {i j:ℕ} (hij:i≤j) :
    (((j-i)*essDelta q:ℕ):ℝ)-1/(T:ℝ)≤harmMass (primeWindow (D.Y i) (D.Y j)) ∧
    harmMass (primeWindow (D.Y i) (D.Y j))≤(((j-i)*essDelta q:ℕ):ℝ)+1/(T:ℝ) := by
  have h:=essWindow_mass_split (D.above i).le (D.strict.monotone hij)
  change harmMass (essPrefix T D.Y i)+harmMass (primeWindow (D.Y i) (D.Y j))=
    harmMass (essPrefix T D.Y j) at h
  have h1:=D.mass i
  have h2:=D.mass j
  have htime : essTime m q j=essTime m q i+(j-i)*essDelta q := by
    unfold essTime
    rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le hij]
  rw [htime,Nat.cast_add] at h2
  constructor <;> linarith only [h,h1.1,h1.2,h2.1,h2.2]

end ESS1967
