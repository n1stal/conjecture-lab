module
public import SharpRounding

@[expose] public section
namespace DouaiBarycentric
open DouaiSharp Finset Set Int
open scoped Topology
variable {d:ℕ}

/-- Finite-coordinate version of the canonical simplex rounding property. -/
def FinRoundingLaw {d:ℕ} (b:Fin d→ℝ) : Prop :=
  ∀ (m:Fin d→ℕ) (M:ℕ), (∑ i,m i)=M →
    (∀i,(m i:ℝ)<((M:ℝ)+1)*b i) →∀i,(m i:ℝ)=(M:ℝ)*b i

def roundingMasses (d:ℕ) : Set (Fin d→ℝ) :=
  {b|(∀ i,0<b i) ∧ (∑ i,b i)=1 ∧ FinRoundingLaw b}

/-- Simultaneous Dirichlet approximation via the standard finite-box
pigeonhole argument. Adapted from Mathlib's
NumberTheory.DiophantineApproximation.Basic, Michael Geißer and
Michael Stoll, Apache-2.0 (avoids unrelated irrationality imports). -/
theorem finite_dirichlet {q:ℕ} (ξ:Fin d→ℝ) (hq:0<q) :
    ∃ j:Fin d→ℤ,∃ M:ℕ,0<M ∧ M≤q^d ∧ ∀i,|(M:ℝ)*ξ i-j i|<1/(q:ℝ) := by
  let f (m:ℕ) (i:Fin d) : ℤ := ⌊fract (ξ i*m)*q⌋
  have hqR:0<(q:ℝ):=by exact_mod_cast hq
  have hfu m i:fract (ξ i*m)*q<q:=mul_lt_of_lt_one_left hqR (fract_lt_one _)
  conv in |_| < _ => rw [mul_comm,lt_div_iff₀ hqR,←abs_of_pos hqR,←abs_mul]
  let D:=range (q^d+1)
  have hwd (m) (_:m∈D):f m∈Fintype.piFinset (fun _=>Ico (0:ℤ) q):=by
    simp_rw [Fintype.mem_piFinset,Finset.mem_Ico]
    exact fun i=>⟨by positivity,by exact_mod_cast (floor_le _).trans_lt (hfu ..)⟩
  have hD:#(Fintype.piFinset fun _:Fin d=>Ico (0:ℤ) q)<#D:=by simp [D]
  obtain ⟨x,hx,y,hy,hxy,hfxy⟩:∃x∈D,∃y∈D,x<y∧f x=f y:=by
    obtain ⟨x,hx,y,hy,hne,hf⟩:=exists_ne_map_eq_of_card_lt_of_maps_to hD hwd
    obtain h|rfl|h:=lt_trichotomy x y
    exacts [⟨x,hx,y,hy,h,hf⟩,by contradiction,⟨y,hy,x,hx,h,hf.symm⟩]
  refine ⟨fun i=>⌊ξ i*y⌋-⌊ξ i*x⌋,y-x,by omega,by grind,fun i=>?_⟩
  rw [cast_sub,Nat.cast_sub hxy.le]
  convert_to |fract (ξ i*y)*q-fract (ξ i*x)*q|<1
  · grind [fract]
  exact abs_sub_lt_one_of_floor_eq_floor congr($hfxy i).symm

theorem simplex_box_closed (d:ℕ) :
    IsClosed {b:Fin d→ℝ|(∀ i,0≤b i) ∧ (∑i,b i)=1} := by
  have he:{b:Fin d→ℝ|(∀ i,0≤b i)∧(∑ i,b i)=1}=
      (⋂ i:Fin d,{b:Fin d→ℝ|0≤b i})∩{b:Fin d→ℝ|(∑i,b i)=1}:=by ext; simp
  rw [he]
  exact (isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ (fun i _=>continuous_apply i)) continuous_const)

theorem closure_rounding_nonneg {b:Fin d→ℝ} (hb:b∈closure (roundingMasses d)):
    (∀ i,0≤b i)∧(∑i,b i)=1 := by
  have hsub : roundingMasses d ⊆ {b:Fin d→ℝ|(∀ i,0≤b i) ∧ (∑i,b i)=1} := by
    intro x hx
    exact ⟨fun i=>(hx.1 i).le,hx.2.1⟩
  exact closure_minimal hsub (simplex_box_closed d) hb

/-- A boundary mass of the standard probability simplex admits a
nontrivial positive-coordinate rounding. Its zero coordinates can
be chosen to have rounding integer zero. -/
theorem boundary_rounding {b:Fin d→ℝ} (hn:∀i,0≤b i) (hs:∑i,b i=1) (hd:0<d) :
    ∃ m:Fin d→ℕ,∃ M:ℕ,0<M∧(∑i,m i)=M∧
      (∀i,0<b i→(m i:ℝ)<((M:ℝ)+1)*b i)∧
      (∀i,b i=0→m i=0) := by
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let S:=univ.filter (fun i:Fin d=>0<b i)
  have hS:S.Nonempty:=by
    by_contra! h
    have hz:∀i:Fin d,b i=0:=by
      intro i
      have hi:i∉S:=by rw [h];simp
      simp [S] at hi
      linarith [hn i]
    simp [hz] at hs
  obtain ⟨a,ha,hmin⟩:=exists_min_image S b hS
  have haPos:0<b a:=(mem_filter.mp ha).2
  let ε:=min (b a) (1/(d:ℝ))
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hePos:0<ε:=lt_min haPos (one_div_pos.mpr hdR)
  obtain ⟨q,hq⟩:=exists_nat_one_div_lt hePos
  let Q:=q+1
  have hQ:0<Q:=by simp [Q]
  have hQR:0<(Q:ℝ):=by exact_mod_cast hQ
  have happrox:1/(Q:ℝ)<ε:=by simpa [Q] using hq
  have hsmall:1/(Q:ℝ)<1/(d:ℝ):=happrox.trans_le (min_le_right _ _)
  have hsmallOne:1/(Q:ℝ)≤1:=by
    have hh:1≤(Q:ℝ):=by exact_mod_cast hQ
    simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hh
  have htotal:((d:ℝ)/Q)<1:=by
    rw [div_lt_iff₀ hQR]
    have hh:=one_div_lt_one_div_of_lt hQR (show (Q:ℝ)<(Q:ℝ)+1 by linarith)
    have he:= (div_lt_div_iff₀ hQR hdR).mp hsmall
    simpa using he
  obtain ⟨j,M,hMp,_,he⟩:=finite_dirichlet b hQ
  have hMR:0<(M:ℝ):=by exact_mod_cast hMp
  have hjNon:∀i,0≤j i:=by
    intro i
    have hi:-(1/(Q:ℝ))<(M:ℝ)*b i-j i := (abs_lt.mp (he i)).1
    have hu:(M:ℝ)*b i-j i<1/(Q:ℝ):=(abs_lt.mp (he i)).2
    have hprod:0≤(M:ℝ)*b i:=mul_nonneg hMR.le (hn i)
    have hh:(-1:ℝ)<j i:=by linarith
    exact_mod_cast (show (-1:ℤ)<j i from by exact_mod_cast hh)
  let m:Fin d→ℕ:=fun i=>(j i).toNat
  have hmj:∀i,(m i:ℝ)=j i:=by
    intro i
    exact_mod_cast Int.toNat_of_nonneg (hjNon i)
  have hsum: (∑i,m i)=M := by
    have hl:∑i:Fin d,(-(1/(Q:ℝ)))<∑i:Fin d,((M:ℝ)*b i-j i):=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _=>(abs_lt.mp (he i)).1)
    have hu:∑i:Fin d,((M:ℝ)*b i-j i)<∑i:Fin d,1/(Q:ℝ):=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _=>(abs_lt.mp (he i)).2)
    simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sum_sub_distrib,←mul_sum,hs,mul_one] at hl hu
    have hsd:(-1:ℝ)<(M:ℝ)-∑i:Fin d,(m i:ℝ) ∧
        (M:ℝ)-∑i:Fin d,(m i:ℝ)<1:=by
      simp_rw [hmj]
      have ht : (d:ℝ)*(1/(Q:ℝ))<1 := by simpa [div_eq_mul_inv] using htotal
      constructor<;>linarith [ht]
    have hz:(-1:ℤ)<(M:ℤ)-(∑i,m i:ℕ) ∧ (M:ℤ)-(∑i,m i:ℕ)<1:=by exact_mod_cast hsd
    omega
  refine ⟨m,M,hMp,hsum,?_,?_⟩
  · intro i hi
    rw [hmj]
    have hiS:i∈S:=mem_filter.mpr ⟨mem_univ _,hi⟩
    have h1:1/(Q:ℝ)<b i:=happrox.trans_le ((min_le_left _ _).trans (hmin i hiS))
    have h2:-(1/(Q:ℝ))<(M:ℝ)*b i-j i:=(abs_lt.mp (he i)).1
    linarith
  · intro i hi
    have hh:=he i
    rw [hi,mul_zero,zero_sub,abs_neg] at hh
    have hz:|(j i:ℝ)|<1:=hh.trans_le hsmallOne
    have hzi:|j i|<1:=by exact_mod_cast hz
    simp [m,Int.abs_lt_one_iff.mp hzi]

/-- The closure of all positive normalized rounding masses contains no
boundary point. The approximation is taken at the boundary limit, not
at any unknown finite-dimensional polytope. -/
theorem closure_rounding_pos (hd:0<d) {b:Fin d→ℝ}
    (hb:b∈closure (roundingMasses d)):∀i,0<b i := by
  obtain ⟨hn,hs⟩:=closure_rounding_nonneg hb
  obtain ⟨m,M,hMp,hm,hmpos,hmz⟩:=boundary_rounding hn hs hd
  intro i
  by_contra! h
  have hz:b i=0:=le_antisymm h (hn i)
  let S:=univ.filter (fun j:Fin d=>0<b j)
  let O:=⋂ j∈S,{x:Fin d→ℝ|(m j:ℝ)<((M:ℝ)+1)*x j}
  have hO:IsOpen O:=isOpen_biInter_finset (fun j _=>isOpen_lt continuous_const
      (continuous_const.mul (continuous_apply j)))
  have hbO:b∈O:=by
    simp only [O,mem_iInter,Set.mem_ofPred_eq]
    intro j hj
    exact hmpos j (mem_filter.mp hj).2
  obtain ⟨c,hcO,hc⟩: (O∩roundingMasses d).Nonempty:=
    (mem_closure_iff.mp hb) O hO hbO
  have hcpos:∀j,(m j:ℝ)<((M:ℝ)+1)*c j := by
    intro j
    by_cases hp:0<b j
    · have hj:j∈S:=mem_filter.mpr ⟨mem_univ _,hp⟩
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hcO j) hj
    · have hj:b j=0:=le_antisymm (le_of_not_gt hp) (hn j)
      rw [hmz j hj,Nat.cast_zero]
      exact mul_pos (by positivity) (hc.1 j)
  have hh:=hc.2.2 m M hm hcpos i
  rw [hmz i hz,Nat.cast_zero] at hh
  exact (ne_of_gt (mul_pos (by exact_mod_cast hMp) (hc.1 i))) hh.symm

/-- Uniform strictly positive lower bound for every coordinate of every
rounding mass in a fixed finite dimension. -/
theorem rounding_uniform_epsilon (hd:0<d) :
    ∃ ε:ℝ,0<ε ∧ ∀b∈roundingMasses d,∀i,ε≤b i := by
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let K:=closure (roundingMasses d)
  by_cases hK:K.Nonempty
  · have hsub:K⊆Set.Icc (0:Fin d→ℝ) 1 := by
      intro b hb
      obtain ⟨hn,hs⟩:=closure_rounding_nonneg hb
      constructor
      · exact hn
      · intro i
        change b i≤1
        rw [←hs]
        exact single_le_sum (fun j _=>hn j) (mem_univ i)
    have hc:IsCompact K:=isCompact_Icc.of_isClosed_subset isClosed_closure hsub
    have H:∀i:Fin d,∃ b∈K,IsMinOn (fun x=>x i) K b :=
      fun i=>hc.exists_isMinOn hK (continuous_apply i).continuousOn
    choose b hb hmin using H
    obtain ⟨i,_,hi⟩:=exists_min_image (univ:Finset (Fin d)) (fun j=>b j j) univ_nonempty
    refine ⟨b i i,closure_rounding_pos hd (hb i) i,?_⟩
    intro x hx j
    exact (hi j (mem_univ _)).trans (hmin j (subset_closure hx))
  · refine ⟨1,by norm_num,?_⟩
    intro b hb
    exact (hK ⟨b,subset_closure hb⟩).elim

#print axioms rounding_uniform_epsilon
end DouaiBarycentric
