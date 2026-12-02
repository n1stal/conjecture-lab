module
public import TipSegment
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset
theorem parallel_lattice_length {n:ℕ}(U W A O:Fin n→ℤ)(t:ℝ)(ht:0<t)(hne:A≠O)
    (hc:∀j,(U j:ℝ)-(W j:ℝ)=t*((A j:ℝ)-(O j:ℝ))):
    (latticeLength U W:ℝ)=t*(latticeLength A O:ℝ):=by
  let Z:Fin n→ℤ:=fun j=>W j+(A j-O j)
  have hz:W≠Z:=by
    intro he;apply hne;funext j;have hh:=congrFun he j;change W j=W j+(A j-O j) at hh;omega
  have H:=lattice_scaled_segment W Z U t ht hz (fun j=>by simp [Z,hc j])
  have L:latticeLength Z W=latticeLength A O:=by
    unfold latticeLength;congr 1;funext j;congr 1;dsimp [Z];ring
  simpa only [L] using H
theorem integer_tip_span {n:ℕ}(U W A O C:Fin n→ℤ)(a w g:ℝ)(ha:1≤a)(hw:w≤ -g)(hg:0<g)(hne:A≠O)
    (hU:∀j,(U j:ℝ)-(O j:ℝ)=a*((A j:ℝ)-(O j:ℝ)))
    (hW:∀j,(W j:ℝ)-(O j:ℝ)=w*((A j:ℝ)-(O j:ℝ)))
    (hC:∀j,(C j:ℝ)-(O j:ℝ)= -g*((A j:ℝ)-(O j:ℝ))):
    2≤latticeLength U W ∧ (latticeLength U W=2→U=A ∧ W=C ∧ g=1):=by
  have L:=parallel_lattice_length U W A O (a-w) (by linarith) hne (fun j=>by linarith only [hU j,hW j])
  have M:=parallel_lattice_length O C A O g hg hne (fun j=>by linarith only [hC j])
  have Apos:1≤(latticeLength A O:ℝ):=by exact_mod_cast length_pos hne
  have Cne:O≠C:=by
    rintro rfl;have hz:latticeLength O O=0:=by apply gcd_eq_zero_iff.mpr;intro j _;simp
    rw [hz] at M;push_cast at M;nlinarith [mul_pos hg (show 0<(latticeLength A O:ℝ) by linarith)]
  have Cpos:1≤(latticeLength O C:ℝ):=by exact_mod_cast length_pos Cne
  have ha':0≤(a-1)*(latticeLength A O:ℝ):=mul_nonneg (by linarith) (by positivity)
  have hw':0≤(-w-g)*(latticeLength A O:ℝ):=mul_nonneg (by linarith) (by positivity)
  refine ⟨by exact_mod_cast (show 2≤(latticeLength U W:ℝ) by nlinarith),?_⟩
  intro eq;rw [eq] at L;push_cast at L
  have A1:(latticeLength A O:ℝ)=1:=by nlinarith
  have C1:(latticeLength O C:ℝ)=1:=by nlinarith
  rw [A1,C1] at M;rw [A1] at L
  have g1:g=1:=by linarith
  have a1:a=1:=by linarith
  have w1:w=(-g):=by linarith
  refine ⟨?_,?_,g1⟩
  · funext j;have H:=hU j;rw [a1,one_mul] at H;exact_mod_cast (show (U j:ℝ)=A j by linarith)
  · funext j;have H:=hW j;rw [w1,←hC] at H;exact_mod_cast (show (W j:ℝ)=C j by linarith)
#print axioms integer_tip_span
end DouaiSharp
