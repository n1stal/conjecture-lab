module
public import ExcessPhysicalArithmetic
@[expose] public section
namespace ExcessSharp
open InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
def basisR(v:KKind)(a i:D):ℝ:=(raw v a i:ℝ)/Real.sqrt (normK v)
def basisC(v:KKind)(a i:D):ℂ:=(basisR v a i:ℂ)
def bellR(i j:D):ℝ:=if i=j then 1/2 else 0
def bellC(i j:D):ℂ:=(bellR i j:ℂ)
theorem bell_norm : ∑i:D,∑j:D,Complex.normSq (bellC i j)=1:=by
  simp[bellC,bellR,Complex.normSq_ofReal]
  norm_num
theorem basis_dot(v w:KKind)(a b:D):∑i:D,basisR v a i*basisR w b i=
    (zdot v w a b:ℝ)/(Real.sqrt (normK v)*Real.sqrt (normK w)):=by
  unfold zdot
  push_cast
  rw[divsum]
  apply Finset.sum_congr rfl;intro i _
  unfold basisR;ring
theorem basis_orth(v:KKind)(a b:D):∑i:D,star (basisC v a i)*basisC v b i=
    if a=b then 1 else 0:=by
  simp only[basisC,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sum]
  rw[basis_dot,zdot_row]
  have vp:(0:ℝ)<normK v:=by exact_mod_cast norm_pos v
  rw[Real.mul_self_sqrt vp.le]
  split <;>simp_all[ne_of_gt vp]
theorem exact_born(v w:KKind)(a b:D):
    amplitude bellC (basisC v) (basisC w) a b=probRaw v w a b:=by
  have vp:(0:ℝ)<normK v:=by exact_mod_cast norm_pos v
  have wp:(0:ℝ)<normK w:=by exact_mod_cast norm_pos w
  simp only[amplitude,bellC,basisC,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,
    ←Complex.ofReal_sum,Complex.normSq_ofReal]
  have ee(i:D):(∑j:D,bellR i j*basisR v a i*basisR w b j)=
      (basisR v a i*basisR w b i)/2:=by
    rw[Finset.sum_eq_single i]
    · simp[bellR];ring
    · intro j _ h;simp[bellR,Ne.symm h]
    · simp
  simp_rw[ee]
  rw[←divsum,basis_dot]
  unfold probRaw
  rw[←pow_two,div_pow,div_pow,mul_pow,Real.sq_sqrt vp.le,Real.sq_sqrt wp.le]
  ring
def kindA {n:ℕ}:X n→KKind
  | Sum.inl _=>Sum.inl 0
  | Sum.inr p=>Sum.inl p
def kindB {n:ℕ}:Y n→KKind
  | Sum.inl _=>Sum.inl 0
  | Sum.inr t=>Sum.inr t
def which (v:D):P:=if h:v.val < 3 then ⟨v.val,h⟩ else 0
theorem which_small (v:D)(h:v≠3):Fin.castLE (by decide :3≤4) (which v)=v:=by
  have e:v.val < 3:=by have a:=v.isLt;have u:v.val≠3:=fun E=>h (Fin.ext E);omega
  apply Fin.ext;simp[which,e]
def labelA {n:ℕ}:X n→D→C n
  | Sum.inl i=>fun _=>i
  | Sum.inr p=>pal p
def labelB {n:ℕ}:Y n→D→C n
  | Sum.inl i=>fun _=>i
  | Sum.inr t=>fun v=>tag t (which v)
def phys(n:ℕ):Beh (X n) (Y n) (C n):=fun x y c d=>group (probRaw (kindA x) (kindB y)) (labelA x) (labelB y) c d
theorem phys_ns(n:ℕ):noSignal (phys n):=by
  classical
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x y c d;exact group_nonneg _ _ _ _ _ (prob_nonneg _ _)
  · intro x y;exact (group_total _ _ _).trans (prob_total _ _)
  · intro x y y' c
    simp only[phys,group_right]
    apply Finset.sum_congr rfl;intro a _
    by_cases h:labelA x a=c <;>simp[h,prob_right]
  · intro x x' y d
    simp only[phys,group_left]
    rw[Finset.sum_comm]
    conv_rhs => rw[Finset.sum_comm]
    apply Finset.sum_congr rfl;intro b _
    by_cases h:labelB y b=d <;>simp[h,prob_left]
theorem phys_represented(n:ℕ):represented 4 4 (phys n):=by
  refine ⟨bellC,fun x=>basisC (kindA x),fun y=>basisC (kindB y),labelA,labelB,
    bell_norm,fun x=>basis_orth (kindA x),fun y=>basis_orth (kindB y),?_⟩
  intro x y c d
  unfold phys
  have eq:amplitude bellC (basisC (kindA x)) (basisC (kindB y))=probRaw (kindA x) (kindB y):=by
    funext a b;exact exact_born _ _ _ _
  change group (probRaw (kindA x) (kindB y)) (labelA x) (labelB y) c d =
    group (amplitude bellC (basisC (kindA x)) (basisC (kindB y))) (labelA x) (labelB y) c d
  rw[eq]
theorem phys_ququart(n:ℕ):ququart (phys n):=⟨(phys_ns n).1,phys_represented n⟩
theorem diag_formula {n:ℕ}(x:X n)(y:Y n):
    diagZ (phys n) (x,y)=∑u:D,∑v:D,if labelA x u=labelB y v then probRaw (kindA x) (kindB y) u v else 0:=by
  classical unfold diagZ phys;rw[group_diag]
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro v _
  by_cases h:labelA x u=labelB y v <;>simp[h]
theorem phys_anchor {n:ℕ}(i j:C n):
    diagZ (phys n) (Sum.inl i,Sum.inl j)=if i=j then 1 else 0:=by
  classical
  rw[diag_formula]
  by_cases h:i=j <;>simp[labelA,labelB,h,kindA,kindB,prob_total]
theorem phys_extra {n:ℕ}(p:P)(j:C n)(no:¬allowed p j):
    diagZ (phys n) (Sum.inr p,Sum.inl j)=0:=by
  classical
  rw[diag_formula]
  have h(u:D)(v:D):labelA (Sum.inr p) u≠labelB (Sum.inl j) v:=fun e=>no ⟨u,e⟩
  simp[h]
theorem phys_block {n:ℕ}(i:C n)(t:T)(no:¬inTag t i):
    diagZ (phys n) (Sum.inl i,Sum.inr t)=0:=by
  classical
  rw[diag_formula]
  have h(u:D)(v:D):labelA (Sum.inl i) u≠labelB (Sum.inr t) v:=fun e=>no ⟨which v,e.symm⟩
  simp[h]
theorem phys_pair {n:ℕ}(p:P)(t:T):
    diagZ (phys n) (Sum.inr p,Sum.inr t)=0:=by
  classical
  rw[diag_formula]
  have term(u v:D):(if labelA (Sum.inr p:X n) u=labelB (Sum.inr t:Y n) v then probRaw (kindA (Sum.inr p:X n)) (kindB (Sum.inr t:Y n)) u v else 0)=0:=by
    by_cases h:labelA (Sum.inr p:X n) u=labelB (Sum.inr t:Y n) v
    · have eq:pal p u=tag (n:=n) t (which v):=h
      obtain ⟨hp,hu⟩:=pal_eq eq
      have eu:u=t p:=by simpa[←hp] using hu
      subst u
      have zd:zdot (Sum.inl p) (Sum.inr t) (t p) v=0:=by
        by_cases s:v=3
        · subst v;exact spare_exclusion t p
        · have e:=which_small v s
          rw[←hp] at e
          rw[←e]
          exact exclusion t p
      simp only[h,ite_true,kindA,kindB,probRaw]
      rw[eu,zd];norm_num
    · simp[h]
  simp[term]
theorem phys_score_count(n:ℕ):scoreMap (realW (w n)) (diagZ (phys n))=(posCount (w n):ℝ):=by
  classical
  rw[score_eval]
  unfold posCount
  simp only[Nat.cast_sum]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rw[phys_anchor]
      by_cases h:i=j
      · simp[realW,w_aa,h]
      · by_cases e:goes i j <;>simp[realW,w_aa,h,e]
    | inr t=>
      by_cases h:inTag t i
      · simp[realW,w_ab,h]
      · rw[phys_block i t h];simp[realW,w_ab,h]
  | inr p =>
    cases y with
    | inl j=>
      by_cases h:allowed p j
      · simp[realW,w_ea,h]
      · rw[phys_extra p j h];simp[realW,w_ea,h]
    | inr t=>rw[phys_pair];simp[realW,w_eb]
theorem phys_score(n:ℕ):scoreMap (realW (w n)) (diagZ (phys n))=12+n:=by
  rw[phys_score_count,pos_count];push_cast;rfl
#print axioms phys_score
#print axioms phys_represented
end
end ExcessSharp
