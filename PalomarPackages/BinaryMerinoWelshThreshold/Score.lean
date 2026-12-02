module
public import AxisAverage
@[expose] public section
namespace BinaryMW
open Finset Classical
noncomputable section

def growth (x:ℝ) := x^3/(x-1)

theorem growth_ge_eight {x:ℝ}(hx:2≤x) : 8≤growth x := by
  unfold growth
  apply (le_div_iff₀ (by linarith)).mpr
  have h : 0≤(x-2)*(x*x+2*x-4):=mul_nonneg (by linarith) (by nlinarith)
  nlinarith

theorem growth_square_ge {x:ℝ}(hx:2≤x) : (x+2)^3≤(growth x)^2 := by
  unfold growth
  rw [div_pow,←pow_mul]
  apply (le_div_iff₀ (pow_pos (by linarith : 0<x-1) _)).mpr
  have h : x^6-(x+2)^3*(x-1)^2=(x-2)^6+11*(x-2)^5+46*(x-2)^4+87*(x-2)^3+68*(x-2)^2+16*(x-2):=by ring
  have h₂:0≤x-2:=by linarith
  have hn:0≤(x-2)^6+11*(x-2)^5+46*(x-2)^4+87*(x-2)^3+68*(x-2)^2+16*(x-2):=by positivity
  norm_num at *
  linarith

theorem avg_left_growth (m:ℕ){x:ℝ}(hx:2≤x)(hx3:x≤3) :
    avg (fun A:Columns (3*m) (2*m)=>liftAxis A x)≤4*(growth x)^m := by
  have h:=avg_left_axis (n:=3*m) (r:=2*m) hx hx3
  have ht:0<x-1:=by linarith
  have he: (x-1)^(2*m)*(1+1/(x-1))^(3*m)=(growth x)^m := by
    rw [pow_mul,pow_mul,←mul_pow]
    congr 1
    unfold growth
    field_simp
    ring
  rw [he,pow_mul] at h
  have h3:(2:ℝ)^3=8:=by norm_num
  rw [h3] at h
  have hp:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) (growth_ge_eight hx) m
  linarith

theorem avg_right_growth (m:ℕ){x:ℝ}(hx:2≤x)(hx3:x≤3) :
    avg (fun A:Columns (3*m) (2*m)=>rightAxis A x)≤4*(growth x)^(2*m) := by
  have h:=avg_right_axis (n:=3*m) (r:=2*m) hx hx3
  have ht:0<x-1:=by linarith
  have he:(x*x)^(3*m)/(x-1)^(2*m)=(growth x)^(2*m):=by
    rw [pow_mul,pow_mul,←div_pow,pow_mul]
    congr 1
    unfold growth
    rw [div_pow]
    ring
  rw [he,pow_mul (x+2)] at h
  have hp:=pow_le_pow_left₀ (by positivity : 0≤(x+2)^3) (growth_square_ge hx) m
  rw [←pow_mul] at hp
  rw [←pow_mul] at hp
  rw [←pow_mul] at h
  linarith

theorem avg_sub {X:Type*}[Fintype X](f g:X→ℝ) : avg (fun a=>f a-g a)=avg f-avg g:=by
  unfold avg;rw [Finset.sum_sub_distrib,sub_div]

theorem avg_div_const {X:Type*}[Fintype X](f:X→ℝ)(c:ℝ) : avg (fun a=>f a/c)=avg f/c:=by
  unfold avg;rw [←Finset.sum_div];ring

theorem avg_const {X:Type*}[Fintype X][Nonempty X](c:ℝ) : avg (fun _:X=>c)=c := by
  unfold avg
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have h:(Fintype.card X:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem fullBases_le {n r:ℕ}(A:Columns n r) : fullBases A≤n.choose r:=by
  unfold fullBases
  exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_powersetCard])

theorem liftAxis_nonneg {n r:ℕ}(A:Columns n r){x:ℝ}(hx:2≤x) : 0≤liftAxis A x:=by
  unfold liftAxis;apply Finset.sum_nonneg;intro S _;exact pow_nonneg (by linarith) _

theorem rightAxis_nonneg {n r:ℕ}(A:Columns n r){x:ℝ}(hx:2≤x) : 0≤rightAxis A x:=by
  unfold rightAxis;apply Finset.sum_nonneg;intro S _
  exact div_nonneg (pow_nonneg (by nlinarith) _) (pow_nonneg (by linarith) _)

theorem exists_good_columns (m:ℕ){x:ℝ}(hx:2≤x)(hx3:x≤3) :
    ∃ A:Columns (3*m) (2*m), ((3*m).choose (2*m):ℝ)/8≤fullBases A ∧
      liftAxis A x≤64*(growth x)^m ∧ rightAxis A x≤64*(growth x)^(2*m) := by
  let N:ℝ:=(3*m).choose (2*m)
  let L:ℝ:=64*(growth x)^m
  let R:ℝ:=64*(growth x)^(2*m)
  have hN:0<N:=by dsimp[N];exact_mod_cast Nat.choose_pos (by omega : 2*m≤3*m)
  have hg:0<growth x:=lt_of_lt_of_le (by norm_num) (growth_ge_eight hx)
  have hL:0<L:=by dsimp[L];positivity
  have hR:0<R:=by dsimp[R];positivity
  let score := fun A:Columns (3*m) (2*m)=>(fullBases A:ℝ)/N-liftAxis A x/L-rightAxis A x/R
  have hS : (1/8:ℝ)≤avg score:=by
    dsimp[score]
    rw [avg_sub,avg_sub,avg_div_const,avg_div_const,avg_div_const]
    have hB: (1/4:ℝ)≤avg (fun A:Columns (3*m) (2*m)=>fullBases A)/N:=by
      apply (le_div_iff₀ hN).mpr
      have h:=avg_bases (n:=3*m) (r:=2*m)
      dsimp[N];linarith
    have h1:avg (fun A:Columns (3*m) (2*m)=>liftAxis A x)/L≤1/16:=by
      apply (div_le_iff₀ hL).mpr
      have h:=avg_left_growth m hx hx3
      dsimp[L];linarith
    have h2:avg (fun A:Columns (3*m) (2*m)=>rightAxis A x)/R≤1/16:=by
      apply (div_le_iff₀ hR).mpr
      have h:=avg_right_growth m hx hx3
      dsimp[R];linarith
    linarith
  have hmax:∃ A,avg score≤score A:=by
    obtain ⟨A,_,hA⟩:=Finset.exists_max_image (univ:Finset (Columns (3*m) (2*m))) score Finset.univ_nonempty
    exact ⟨A,(avg_mono (fun B=>hA B (mem_univ B))).trans_eq (avg_const _)⟩
  obtain ⟨A,hA⟩:=hmax
  have hA':(1/8:ℝ)≤score A:=hS.trans hA
  dsimp[score] at hA'
  have hBn:(fullBases A:ℝ)/N≤1:=by
    apply (div_le_iff₀ hN).mpr
    simp only [one_mul]; dsimp[N]; exact_mod_cast fullBases_le A
  have hLn:0≤liftAxis A x/L:=div_nonneg (liftAxis_nonneg A hx) hL.le
  have hRn:0≤rightAxis A x/R:=div_nonneg (rightAxis_nonneg A hx) hR.le
  refine ⟨A,?_,?_,?_⟩
  · have h:(1/8:ℝ)≤(fullBases A:ℝ)/N:=by linarith
    have h':= (le_div_iff₀ hN).mp h
    dsimp[N] at h';linarith
  · have h:liftAxis A x/L≤1:=by linarith
    simpa [L] using (div_le_iff₀ hL).mp h
  · have h:rightAxis A x/R≤1:=by linarith
    simpa [R] using (div_le_iff₀ hR).mp h
#print axioms exists_good_columns
end
end BinaryMW
