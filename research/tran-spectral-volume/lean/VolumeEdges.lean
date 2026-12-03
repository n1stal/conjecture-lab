module
public import VolumeNecessity
public import VolumeSimplex
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2500000

def headSet(m D:ℕ):Finset (Fin (D-1)):=univ.filter fun i=>gapIndex i<negCount m
def tailSet(m D:ℕ):Finset (Fin (D-1)):=univ.filter fun i=>D-posCount m<gapIndex i
def centerSet(m D:ℕ):Finset (Fin (D-1)):=univ.filter fun i=>central m D (gapIndex i)
def edgeSet(m D:ℕ):Finset (Fin (D-1)):=univ.filter fun i=>¬central m D (gapIndex i)
def edgeBarySet(m D:ℕ):Finset (Option (Fin (D-1))):=
  insert none ((edgeSet m D).map ⟨Option.some,fun _ _ h=>Option.some.inj h⟩)

theorem card_headSet {m D:ℕ}(hm:2≤ m)(hD:m*m≤ D):(headSet m D).card=negCount m-1:=by
  have q0:=negCount_pos hm
  have hp:2≤ posCount m:=by unfold posCount;omega
  have hd:negCount m+posCount m≤ D:=(counts_sum m).trans_le hD
  let q:Fin (D-1):=⟨negCount m-1,by omega⟩
  have e:headSet m D=Iio q:=by
    ext i
    simp only [headSet,mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def]
    change (i.val+1<negCount m)↔ i.val<negCount m-1
    omega
  rw [e,Fin.card_Iio]

theorem card_tailSet {m D:ℕ}(hm:2≤ m)(hD:m*m≤ D):(tailSet m D).card=posCount m-1:=by
  have q0:=negCount_pos hm
  have hp:2≤ posCount m:=by unfold posCount;omega
  have hd:negCount m+posCount m≤ D:=(counts_sum m).trans_le hD
  let t:Fin (D-1):=⟨D-posCount m,by omega⟩
  have e:tailSet m D=Ici t:=by
    ext i
    simp [tailSet,gapIndex,t,Fin.le_def] <;> omega
  rw [e,Fin.card_Ici]
  dsimp [t] <;> omega

theorem edge_union(m D:ℕ):edgeSet m D=headSet m D∪tailSet m D:=by
  ext i
  rw [edgeSet,headSet,tailSet,Finset.mem_filter,Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,central]
  constructor
  · intro h
    by_cases e:negCount m≤gapIndex i
    · exact Or.inr (lt_of_not_ge (fun hh=>h ⟨e,hh⟩))
    · exact Or.inl (lt_of_not_ge e)
  · rintro (h|h) ⟨a,b⟩
    · exact (not_lt.mpr a) h
    · exact (not_lt.mpr b) h
theorem head_tail_disjoint{m D:ℕ}(hD:m*m≤ D):Disjoint (headSet m D) (tailSet m D):=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp [headSet,tailSet] at hi hj
  have hd:negCount m+posCount m≤ D:=(counts_sum m).trans_le hD
  omega
theorem card_edgeSet{m D:ℕ}(hm:2≤ m)(hD:m*m≤ D):(edgeSet m D).card=m*m-2:=by
  rw [edge_union,card_union_of_disjoint (head_tail_disjoint hD),card_headSet hm hD,card_tailSet hm hD]
  have h:=counts_sum m
  have q0:=negCount_pos hm
  have hp:2≤ posCount m:=by unfold posCount;omega
  omega

theorem card_edgeBarySet{m D:ℕ}(hm:2≤ m)(hD:m*m≤ D):(edgeBarySet m D).card=m*m-1:=by
  unfold edgeBarySet
  rw [card_insert_of_notMem (by simp),card_map,card_edgeSet hm hD]
  have m2:2≤ m*m:=by nlinarith [hm]
  omega

theorem center_edge_disjoint(m D:ℕ):Disjoint (centerSet m D) (edgeSet m D):=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [centerSet,edgeSet,mem_filter,mem_univ,true_and] at hi hj
  exact hj hi
theorem sum_center_edge {m D:ℕ}(w:Coords (D-1)):
    (∑i∈centerSet m D,w i)+(∑i∈edgeSet m D,w i)=∑i,w i:=by
  rw [←sum_union (center_edge_disjoint m D)]
  have e:centerSet m D∪edgeSet m D=univ:=by ext i;simp [centerSet,edgeSet];tauto
  rw [e]

theorem edge_some_mem{m D:ℕ}{i:Fin (D-1)}(hi:i∈edgeSet m D):some i∈edgeBarySet m D:=
  mem_insert.mpr (Or.inr (mem_map.mpr ⟨i,hi,rfl⟩))

theorem center_mass_lower {m D:ℕ}(hm:2≤ m)(hD:m*m≤ D)(w:Coords (D-1))(hw:w∈simplex (D-1))
    (s:ℝ)(hs:0≤ s)(he:∀j∈edgeBarySet m D,bary j w≤ s)
    (hsmall:(m*m-1:ℕ)*(s:ℝ)≤1/2):
    (1:ℝ)/2≤∑i∈centerSet m D,w i:=by
  have eb:(∑i∈edgeSet m D,w i)≤((edgeSet m D).card:ℝ)*s:=by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply sum_le_sum;intro i hi
    exact he (some i) (edge_some_mem hi)
  have sl:slack w≤ s:=he none (by simp [edgeBarySet])
  have hcard:=card_edgeSet hm hD
  rw [hcard] at eb
  have hh:((m*m-2:ℕ):ℝ)+1=((m*m-1:ℕ):ℝ):=by
    have m2:2≤ m*m:=by nlinarith
    exact_mod_cast (show m*m-2+1=m*m-1 by omega)
  have decomp:=sum_center_edge (m:=m) (D:=D) w
  unfold slack at sl
  nlinarith only [eb,sl,hsmall,hh,decomp]

def outerRate(m n:ℕ)(i:Fin (physDim m n-1)):ℝ:=
  (gapIndex i:ℝ)+(physDim m n:ℝ)*gapH m (physDim m n) (gapIndex i)/(m:ℝ)
def outerCoeff(m n:ℕ)(i:Fin (physDim m n-1)):ℝ:=outerRate m n i/(gapIndex i:ℝ)

theorem rate_head{m n:ℕ}(hm:2≤ m)(i:Fin (physDim m n-1))(hi:gapIndex i<negCount m):
    outerRate m n i=(gapIndex i:ℝ)*(1+(n:ℝ)):=by
  have dR:(physDim m n:ℝ)=(m:ℝ)*(n:ℝ):=by exact_mod_cast dim_eq m n
  rw [outerRate,gapH,ite_eq_left hi,dR]
  have mp:(m:ℝ)≠0:=by exact_mod_cast (show m≠0 by omega)
  field_simp <;> ring

theorem rate_center{m n:ℕ}(hm:2≤ m)(i:Fin (physDim m n-1))(hi:central m (physDim m n) (gapIndex i)):
    outerRate m n i=(gapIndex i:ℝ)+(physDim m n:ℝ)*alpha m:=by
  unfold outerRate
  rw [mul_div_assoc,h_central_div hm hi]

theorem rate_tail{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(i:Fin (physDim m n-1))
    (hi:physDim m n-posCount m<gapIndex i):
    outerRate m n i=((n:ℝ)-1)*((physDim m n:ℝ)-(gapIndex i:ℝ)):=by
  have hq:negCount m≤ gapIndex i:=by
    have hd:negCount m+posCount m≤physDim m n:=by rw [counts_sum,dim_eq];exact Nat.mul_le_mul_left m hmn
    omega
  have dR:(physDim m n:ℝ)=(m:ℝ)*(n:ℝ):=by exact_mod_cast dim_eq m n
  rw [outerRate,gapH,ite_eq_right (not_lt.mpr hq),ite_eq_right (not_le.mpr hi),dR]
  have mp:(m:ℝ)≠0:=by exact_mod_cast (show m≠0 by omega)
  field_simp <;> ring

theorem alpha_pos{m:ℕ}(hm:2≤ m):0<alpha m:=by
  have h:(2:ℝ)≤ m:=by exact_mod_cast hm
  unfold alpha;linarith
theorem rate_pos{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(i:Fin (physDim m n-1)):0<outerRate m n i:=by
  have j0:0<(gapIndex i:ℝ):=by exact_mod_cast gapIndex_pos i
  have jD:(gapIndex i:ℝ)<physDim m n:=by exact_mod_cast gapIndex_lt i
  by_cases hh:gapIndex i<negCount m
  · rw [rate_head hm i hh];positivity
  by_cases ht:physDim m n-posCount m<gapIndex i
  · rw [rate_tail hm hmn i ht]
    have nn:2≤ n:=hm.trans hmn
    have nr:(2:ℝ)≤ n:=by exact_mod_cast nn
    exact mul_pos (by linarith) (by linarith)
  rw [rate_center hm i ⟨not_lt.mp hh,not_lt.mp ht⟩]
  positivity [alpha_pos hm]

theorem coeff_pos{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(i:Fin (physDim m n-1)):0<outerCoeff m n i:=
  div_pos (rate_pos hm hmn i) (by exact_mod_cast gapIndex_pos i)

#print axioms card_edgeBarySet
#print axioms center_mass_lower
#print axioms rate_pos
end
end AbsoluteVolume
