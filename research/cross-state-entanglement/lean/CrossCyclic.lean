module
public import CrossLOCC
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
namespace Cross
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {C D:Type}[Fintype C][DecidableEq C][Fintype D][DecidableEq D]
variable {r K:ℕ}[NeZero K]

def cyclic (j:Fin K):Fin K≃Fin K where
  toFun i:=i+j
  invFun i:=i-j
  left_inv:=fun i=>by simp
  right_inv:=fun i=>by simp

theorem sum_cyclic {G:Type}[AddCommMonoid G](f:Fin K→G)(j:Fin K):
    ∑i:Fin K,f (cyclic j i)=∑i:Fin K,f i:=
  Fintype.sum_equiv (cyclic j) _ _ (fun _=>rfl)

theorem sum_cyclic_other {G:Type}[AddCommMonoid G](f:Fin K→G)(i:Fin K):
    ∑j:Fin K,f (cyclic j i)=∑j:Fin K,f j:=by
  calc
    _=∑j:Fin K,f (cyclic i j):=sum_congr rfl fun j _=>by simp[cyclic,add_comm]
    _=_:=sum_cyclic _ _

/-- Summation over a padded finite support; entries beyond r
do not contribute at all. -/
theorem sum_pad {G:Type}[AddCommMonoid G](hr:r≤K)(f:Fin r→G):
    (∑i:Fin K,if h:i.val<r then f ⟨i.val,h⟩ else 0)=∑j:Fin r,f j:=by
  classical
  let F:Finset (Fin K):=univ.filter (fun i=>i.val<r)
  have h:(∑i:Fin K,if h:i.val<r then f ⟨i.val,h⟩ else 0)=
      ∑i∈F,if h:i.val<r then f ⟨i.val,h⟩ else 0:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro i _ hi
    have hn:¬i.val<r:=by simpa[F] using hi
    simp[hn]
  rw[h]
  symm
  apply sum_bij (fun j (_:j∈univ)=>Fin.castLE hr j)
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,j.isLt⟩
  · intro x _ y _ he
    exact Fin.ext (congrArg (fun z:Fin K=>z.val) he)
  · intro i hi
    have hil: i.val<r:=(mem_filter.mp hi).2
    exact ⟨⟨i.val,hil⟩,mem_univ _,Fin.ext rfl⟩
  · intro j _
    simp[Fin.val_castLE,j.isLt]

def rankKet (e:Fin r↪C)(f:Fin r↪D)(a:Fin r→ℝ):C×D→ℂ:=
  ∑i:Fin r,(a i:ℂ) • evec (e i,f i)

def padded (a:Fin r→ℝ)(i:Fin K):ℝ:=
  if h:i.val<r then a ⟨i.val,h⟩ else 0

def cyclicAlice (e:Fin r↪C)(a:Fin r→ℝ)(j:Fin K):Matrix C (Fin K) ℂ:=
  fun p i=>if h:(cyclic j i).val<r then
    (a ⟨(cyclic j i).val,h⟩:ℂ)*evec (e ⟨(cyclic j i).val,h⟩) p else 0

def cyclicBob (f:Fin r↪D)(base:D)(j:Fin K)(t:Option (Fin K)):Matrix D (Fin K) ℂ:=
  fun p i=>match t with
    | none => if h:(cyclic j i).val<r then evec (f ⟨(cyclic j i).val,h⟩) p else 0
    | some u => if i=u∧¬(cyclic j u).val<r then evec base p else 0

theorem cyclicAlice_column (e:Fin r↪C)(a:Fin r→ℝ)(j i:Fin K):
    (fun p=>cyclicAlice e a j p i)=if h:(cyclic j i).val<r then
      (Complex.ofReal (a ⟨(cyclic j i).val,h⟩)) • evec (e ⟨(cyclic j i).val,h⟩) else 0:=by
  funext p
  unfold cyclicAlice
  split_ifs <;> rfl

theorem cyclicBob_column_none (f:Fin r↪D)(base:D)(j i:Fin K):
    (fun p=>cyclicBob f base j none p i)=if h:(cyclic j i).val<r then
      evec (f ⟨(cyclic j i).val,h⟩) else 0:=by
  funext p
  unfold cyclicBob
  split_ifs <;> rfl

theorem cyclicBob_column_some (f:Fin r↪D)(base:D)(j i u:Fin K):
    (fun p=>cyclicBob f base j (some u) p i)=if i=u∧¬(cyclic j u).val<r then evec base else 0:=by
  funext p
  change (if i=u∧¬(cyclic j u).val<r then evec base p else 0)=(if i=u∧¬(cyclic j u).val<r then evec base else 0) p
  split_ifs <;> rfl

theorem gram_column {E:Type}[Fintype E][DecidableEq E](U:Matrix E (Fin K) ℂ)(i j:Fin K):
    (Uᴴ*U) i j=inner (fun p=>U p i) (fun p=>U p j):=by
  simp[inner,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]

theorem cyclicAlice_gram (e:Fin r↪C)(a:Fin r→ℝ)(j:Fin K):
    (cyclicAlice e a j)ᴴ*cyclicAlice e a j=
      diagonal (fun i=>((padded a (cyclic j i)*padded a (cyclic j i):ℝ):ℂ)):=by
  ext u v
  rw[gram_column,cyclicAlice_column,cyclicAlice_column,Matrix.diagonal_apply]
  by_cases he:u=v
  · subst v
    by_cases hu:(cyclic j u).val<r
    · simp only[hu,dite_true,padded,ite_true,inner_smul_l,inner_smul_r,Complex.conj_ofReal,inner_evec,mul_one,Complex.ofReal_mul]
    · simp[hu,padded,inner]
  · have he':(cyclic j u).val≠(cyclic j v).val:=fun h=>he ((cyclic j).injective (Fin.ext h))
    by_cases hu:(cyclic j u).val<r <;> by_cases hv:(cyclic j v).val<r
    · have hne:e ⟨(cyclic j u).val,hu⟩≠e ⟨(cyclic j v).val,hv⟩:=fun h=>he' (congrArg (fun z:Fin r=>z.val) (e.injective h))
      simp only[hu,hv,dite_true,padded,he,ite_false,inner_smul_l,inner_smul_r,inner_evec,hne,mul_zero]
    all_goals simp[hu,hv,padded,he,inner]

theorem cyclicAlice_sum (hr:r≤K)(e:Fin r↪C)(a:Fin r→ℝ):
    (∑j:Fin K,(cyclicAlice e a j)ᴴ*cyclicAlice e a j)=
      ((∑i:Fin r,a i*a i:ℝ):ℂ) • (1:Op (Fin K)):=by
  ext u v
  simp only[Matrix.sum_apply,cyclicAlice_gram,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases he:u=v
  · subst v
    simp only[ite_true,mul_one,←Complex.ofReal_sum]
    congr 1
    rw[sum_cyclic_other (fun i=>padded a i*padded a i) u]
    calc
      _= ∑i:Fin K,if h:i.val<r then a ⟨i.val,h⟩*a ⟨i.val,h⟩ else 0:=by
        apply sum_congr rfl;intro i _;unfold padded;split_ifs <;> simp
      _=_:=sum_pad hr (fun i=>a i*a i)
  · simp[he]

theorem cyclicBob_gram_none (f:Fin r↪D)(base:D)(j:Fin K):
    (cyclicBob f base j none)ᴴ*cyclicBob f base j none=
      diagonal (fun i=>if (cyclic j i).val<r then 1 else 0):=by
  ext u v
  rw[gram_column,cyclicBob_column_none,cyclicBob_column_none,Matrix.diagonal_apply]
  by_cases he:u=v
  · subst v
    by_cases h:(cyclic j u).val<r
    · simp only[h,dite_true,ite_true,inner_evec]
    · simp[h,inner]
  · have he':(cyclic j u).val≠(cyclic j v).val:=fun h=>he ((cyclic j).injective (Fin.ext h))
    by_cases hu:(cyclic j u).val<r <;> by_cases hv:(cyclic j v).val<r
    · have hne:f ⟨(cyclic j u).val,hu⟩≠f ⟨(cyclic j v).val,hv⟩:=fun h=>he' (congrArg (fun z:Fin r=>z.val) (f.injective h))
      simp only[hu,hv,dite_true,he,ite_false,inner_evec,hne]
    all_goals simp[hu,hv,he,inner]

theorem cyclicBob_gram_some (f:Fin r↪D)(base:D)(j u:Fin K):
    (cyclicBob f base j (some u))ᴴ*cyclicBob f base j (some u)=
      diagonal (fun i=>if i=u∧¬(cyclic j u).val<r then 1 else 0):=by
  ext i k
  rw[gram_column,cyclicBob_column_some,cyclicBob_column_some,Matrix.diagonal_apply]
  by_cases hi:i=u
  · subst i
    by_cases hk:k=u
    · subst k
      by_cases hu:(cyclic j u).val<r
      · simp[hu,inner]
      · simp only[hu,not_false_eq_true,true_and,ite_true,inner_evec]
    · by_cases hu:(cyclic j u).val<r <;> simp[hk,Ne.symm hk,hu,inner]
  · by_cases hk:k=u <;> simp[hi,hk,inner]

theorem cyclicBob_sum (f:Fin r↪D)(base:D)(j:Fin K):
    ∑t:Option (Fin K),(cyclicBob f base j t)ᴴ*cyclicBob f base j t=1:=by
  ext i k
  rw[Fintype.sum_option,Matrix.add_apply,cyclicBob_gram_none,Matrix.diagonal_apply]
  simp only[Matrix.sum_apply,cyclicBob_gram_some,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases h:i=k
  · subst k;simp only[ite_true]
    rw[Finset.sum_eq_single i]
    · by_cases hu:(cyclic j i).val<r <;> simp[hu]
    · intro u _ hu;simp[Ne.symm hu]
    · simp
  · simp[h]

/-- Rectangular Kraus action on an actual pure-state projector. -/
theorem adMap_proj {I J:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]
    (U:Matrix J I ℂ)(v:I→ℂ):
    adMap U (ketProj v)=ketProj (U *ᵥ v):=by
  rw[adMap_apply]
  unfold ketProj
  rw[Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  ext p q
  simp only[Matrix.vecMulVec_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,Pi.star_apply,Matrix.conjTranspose_apply,Complex.star_def,map_sum,map_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem product_eqKet_apply (U:Matrix C (Fin K) ℂ)(V:Matrix D (Fin K) ℂ)(p:C×D):
    (productKraus U V *ᵥ eqKet K) p=∑i:Fin K,U p.1 i*V p.2 i:=by
  simp only[Matrix.mulVec,dotProduct,Fintype.sum_prod_type,eqKet,productKraus,mul_ite,mul_one,mul_zero]
  apply sum_congr rfl
  intro i _
  rw[Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp[Ne.symm hk]
  · simp

theorem cyclic_main_vector (hr:r≤K)(e:Fin r↪C)(f:Fin r↪D)(a:Fin r→ℝ)(base:D)(j:Fin K):
    productKraus (cyclicAlice e a j) (cyclicBob f base j none) *ᵥ eqKet K=rankKet e f a:=by
  funext p
  rcases p with ⟨c,d⟩
  rw[product_eqKet_apply]
  have hl:∑i:Fin K,cyclicAlice e a j c i*cyclicBob f base j none d i=
      ∑i:Fin K,if h:(cyclic j i).val<r then (a ⟨(cyclic j i).val,h⟩:ℂ)*evec (e ⟨(cyclic j i).val,h⟩,f ⟨(cyclic j i).val,h⟩) (c,d) else 0:=by
    apply sum_congr rfl
    intro i _
    by_cases h:(cyclic j i).val<r
    · simp only[cyclicAlice,cyclicBob,h,dite_true,evec,Prod.mk.injEq]
      by_cases hc:c=e ⟨(cyclic j i).val,h⟩ <;> by_cases hd:d=f ⟨(cyclic j i).val,h⟩ <;> simp[hc,hd]
    · simp[cyclicAlice,cyclicBob,h]
  rw[hl]
  rw[sum_cyclic (fun i=>if h:i.val<r then (a ⟨i.val,h⟩:ℂ)*evec (e ⟨i.val,h⟩,f ⟨i.val,h⟩) (c,d) else 0) j]
  rw[sum_pad hr (fun i=>(a i:ℂ)*evec (e i,f i) (c,d))]
  simp[rankKet,Finset.sum_apply]

theorem cyclic_extra_vector (e:Fin r↪C)(f:Fin r↪D)(a:Fin r→ℝ)(base:D)(j u:Fin K):
    productKraus (cyclicAlice e a j) (cyclicBob f base j (some u)) *ᵥ eqKet K=0:=by
  funext p
  rw[product_eqKet_apply]
  change (∑i:Fin K,cyclicAlice e a j p.1 i*cyclicBob f base j (some u) p.2 i)=0
  apply sum_eq_zero
  intro i _
  unfold cyclicAlice cyclicBob
  by_cases hi:i=u
  · subst i;split_ifs <;> simp_all
  · simp[hi]

/-- Unnormalized pure target preparation: summing over the K cyclic
messages yields the full unnormalized projector, so no division by
zero target branch weight is ever needed. -/
theorem cyclic_output (hr:r≤K)(e:Fin r↪C)(f:Fin r↪D)(a:Fin r→ℝ)(base:D):
    ∑j:Fin K,∑t:Option (Fin K),adMap (productKraus (cyclicAlice e a j) (cyclicBob f base j t)) (phi K)=
      ketProj (rankKet e f a):=by
  have hs (j:Fin K):∑t:Option (Fin K),adMap (productKraus (cyclicAlice e a j) (cyclicBob f base j t)) (phi K)=
      (1/(K:ℂ)) • ketProj (rankKet e f a):=by
    rw[Fintype.sum_option]
    simp only[phi,map_smul,adMap_proj,cyclic_main_vector hr,cyclic_extra_vector]
    simp[ketProj]
  simp_rw[hs]
  rw[Finset.sum_const,card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  have hK:(K:ℂ)≠0:=by exact_mod_cast (NeZero.ne K)
  have he:(K:ℂ)*(1/(K:ℂ))=1:=by field_simp[hK]
  rw[he,one_smul]

/-- Prepare a finite ensemble of actual pure (possibly
unnormalized) target kets of Schmidt rank at most K, with total
squared norm one. The explicit implementation is one-way LOCC,
not merely separability-preserving. -/
theorem prepare_rank_family {F:Type}[Fintype F](r:F→ℕ)(hr:∀u,r u≤K)
    (e:(u:F)→Fin (r u)↪C)(f:(u:F)→Fin (r u)↪D)
    (a:(u:F)→Fin (r u)→ℝ)(base:D)
    (h:∑u:F,∑i:Fin (r u),a u i*a u i=1):
    ∃L:QMap (Target K) (C×D),OneWay L∧
      L (phi K)=∑u:F,ketProj (rankKet (e u) (f u) (a u)):=by
  let M:OneWayScheme (Fin K) (Fin K) C D (F×Fin K) (Option (Fin K)):=
    { alice:=fun p=>cyclicAlice (e p.1) (a p.1) p.2
      bob:=fun p t=>cyclicBob (f p.1) base p.2 t
      alice_complete:=by
        rw[Fintype.sum_prod_type]
        simp_rw[cyclicAlice_sum (hr _)]
        rw[←Finset.sum_smul,←Complex.ofReal_sum,h,Complex.ofReal_one,one_smul]
      bob_complete:=fun p=>cyclicBob_sum _ _ _ }
  refine ⟨M.channel,M.isOneWay,?_⟩
  unfold OneWayScheme.channel M
  simp only[LinearMap.sum_apply,Fintype.sum_prod_type]
  exact sum_congr rfl fun u _=>cyclic_output (hr u) (e u) (f u) (a u) base

#print axioms cyclic_output
#print axioms prepare_rank_family
end
end Cross
end General
end PlatypusPPT
