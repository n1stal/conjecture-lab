module
public import CPPSplit
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V:Type u} [Fintype V] [DecidableEq V] [PartialOrder V] {t:ℕ} [NeZero t]

def minimalIn (S:Finset V) (x:V) : Prop :=
  x∈S ∧ ∀ y∈S,y≤x → y=x

noncomputable def above (S:Finset V) (x:V) : Finset V := by
  classical exact (S.erase x).filter (fun v=>x≤v)

omit [Fintype V] in
lemma mem_above {S:Finset V} {x v:V} : v∈above S x ↔ v≠x ∧ v∈S ∧ x≤v := by
  classical
  simp [above,and_assoc]

omit [Fintype V] in
lemma above_upper (S:Finset V) (x:V) : upperWithin (above S x) (S.erase x) := by
  constructor
  · intro v hv
    have hh:=mem_above.mp hv
    exact mem_erase.mpr ⟨hh.1,hh.2.1⟩
  · intro u hu v hv huv
    have hh:=mem_above.mp hu
    have hv':=mem_erase.mp hv
    exact mem_above.mpr ⟨hv'.1,hv'.2,hh.2.2.trans huv⟩

noncomputable def insertPairs (S:Finset V) (x:V) :
    Finset ((_f:V→Fin t) × Fin t) :=
  (mapsOn (S.erase x)).sigma (fun f=>univ.filter (fun j:Fin t=>∀ v∈above S x,j≤f v))

lemma insertPairs_mono {S:Finset V} {x:V} (hx:minimalIn S x)
    (p:(_f:V→Fin t) × Fin t) (hp:p∈insertPairs S x) :
    Function.update p.1 x p.2∈mapsOn S := by
  have hp':=mem_sigma.mp hp
  have hvalid:=mem_mapsOn.mp hp'.1
  have hall:∀ v∈above S x,p.2≤p.1 v:=(mem_filter.mp hp'.2).2
  apply mem_mapsOn.mpr
  constructor
  · intro v hv
    have hne:v≠x:=fun h=>hv (h.symm ▸ hx.1)
    rw [Function.update_of_ne hne]
    exact hvalid.1 v (fun h=>hv (mem_erase.mp h).2)
  · intro u hu v hv huv
    by_cases h1:u=x
    · subst u
      by_cases h2:v=x
      · subst v; exact le_rfl
      · rw [Function.update_self,Function.update_of_ne h2]
        exact hall v (mem_above.mpr ⟨h2,hv,huv⟩)
    · have h2:v≠x:=by
        intro h;subst v
        exact h1 (hx.2 u hu huv)
      rw [Function.update_of_ne h1,Function.update_of_ne h2]
      exact hvalid.2 u (mem_erase.mpr ⟨h1,hu⟩) v (mem_erase.mpr ⟨h2,hv⟩) huv

lemma insertPairs_inj {S:Finset V} {x:V}
    (p q:(_f:V→Fin t) × Fin t) (hp:p∈insertPairs S x) (hq:q∈insertPairs S x)
    (h:Function.update p.1 x p.2=Function.update q.1 x q.2) : p=q := by
  have h1:p.2=q.2:=by simpa using congrFun h x
  have h2:p.1=q.1:=by
    funext v
    by_cases hv:v=x
    · subst v
      have hn:x∉S.erase x:=notMem_erase x S
      rw [(mem_mapsOn.mp (mem_sigma.mp hp).1).1 x hn,
        (mem_mapsOn.mp (mem_sigma.mp hq).1).1 x hn]
    · simpa [Function.update_of_ne hv] using congrFun h v
  cases p;cases q;simp_all

lemma insertPairs_surj {S:Finset V} {x:V} (hx:minimalIn S x)
    (f:V→Fin t) (hf:f∈mapsOn S) :
    ∃ p,∃ _hp:p∈insertPairs S x,Function.update p.1 x p.2=f := by
  let g:=mask (S.erase x) f
  have hg:g∈mapsOn (S.erase x):=mask_mem (erase_subset x S) hf
  have hall:(f x)∈univ.filter (fun j:Fin t=>∀ v∈above S x,j≤g v):=by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro v hv
    have hh:=mem_above.mp hv
    have hv':v∈S.erase x:=mem_erase.mpr ⟨hh.1,hh.2.1⟩
    simpa [g,mask,hv'] using (mem_mapsOn.mp hf).2 x hx.1 v hh.2.1 hh.2.2
  refine ⟨⟨g,f x⟩,mem_sigma.mpr ⟨hg,hall⟩,?_⟩
  funext v
  by_cases hv:v=x
  · subst v;simp
  · rw [Function.update_of_ne hv]
    by_cases hs:v∈S
    · simp [g,mask,mem_erase.mpr ⟨hv,hs⟩]
    · have hn:v∉S.erase x:=fun h=>hs (mem_erase.mp h).2
      simp [g,mask,hn,(mem_mapsOn.mp hf).1 v hs]

theorem insert_count {S:Finset V} {x:V} (hx:minimalIn S x) :
    omegaOn (t:=t) S=∑ f∈mapsOn (t:=t) (S.erase x),minOn (above S x) f := by
  classical
  have h:=card_bij (s:=insertPairs (t:=t) S x) (t:=mapsOn (t:=t) S)
    (fun p _=>Function.update p.1 x p.2) (insertPairs_mono hx)
    (fun p hp q hq h=>insertPairs_inj p q hp hq h) (insertPairs_surj hx)
  unfold insertPairs at h
  rw [card_sigma] at h
  exact h.symm

lemma mapsOn_inf {S:Finset V} {a b:V→Fin t} (ha:a∈mapsOn S) (hb:b∈mapsOn S) :
    a⊓b∈mapsOn S := by
  apply mem_mapsOn.mpr
  constructor
  · intro v hv
    change a v⊓b v=0
    rw [(mem_mapsOn.mp ha).1 v hv,(mem_mapsOn.mp hb).1 v hv,inf_idem]
  · intro u hu v hv huv
    exact inf_le_inf ((mem_mapsOn.mp ha).2 u hu v hv huv)
      ((mem_mapsOn.mp hb).2 u hu v hv huv)

lemma mapsOn_sup {S:Finset V} {a b:V→Fin t} (ha:a∈mapsOn S) (hb:b∈mapsOn S) :
    a⊔b∈mapsOn S := by
  apply mem_mapsOn.mpr
  constructor
  · intro v hv
    change a v⊔b v=0
    rw [(mem_mapsOn.mp ha).1 v hv,(mem_mapsOn.mp hb).1 v hv,sup_idem]
  · intro u hu v hv huv
    exact sup_le_sup ((mem_mapsOn.mp ha).2 u hu v hv huv)
      ((mem_mapsOn.mp hb).2 u hu v hv huv)

lemma indicator_sum {α:Type*} [Fintype α] [DecidableEq α] (S:Finset α) (g:α→ℕ) :
    (∑ a,(if a∈S then 1 else 0)*g a)=∑ a∈S,g a := by
  calc
    _ = ∑ a∈univ.filter (fun a=>a∈S),g a := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h:a∈S <;> simp [h]
    _ = _ := by simp

theorem upset_average {B S:Finset V} (hB:upperWithin B S) :
    (∑ b∈mapsOn (t:=t) B,minOn B b)*omegaOn (t:=t) S ≤
      omegaOn (t:=t) B*(∑ f∈mapsOn (t:=t) S,minOn B f) := by
  classical
  let μ : (V→Fin t)→ℕ:=fun f=>if f∈mapsOn B then 1 else 0
  have hlog : ∀ a b,μ a*μ b≤μ (a⊓b)*μ (a⊔b):=by
    intro a b
    by_cases ha:a∈mapsOn (t:=t) B
    · by_cases hb:b∈mapsOn (t:=t) B
      · simp [μ,ha,hb,mapsOn_inf ha hb,mapsOn_sup ha hb]
      · simp [μ,ha,hb]
    · simp [μ,ha]
  have hkg:=fkg (minOn (t:=t) B) (outsideWeight (t:=t) B (S\B)) μ
    (fun _=>Nat.zero_le _) (fun _=>Nat.zero_le _) (fun _=>Nat.zero_le _)
    (minOn_monotone B) (outsideWeight_monotone B (S\B)) hlog
  have hμ : (∑ a,μ a)=omegaOn (t:=t) B := by
    unfold omegaOn
    rw [card_eq_sum_ones]
    simp [μ]
  change (∑ a,(if a∈mapsOn B then 1 else 0)*minOn B a)*
      (∑ a,(if a∈mapsOn B then 1 else 0)*outsideWeight B (S\B) a) ≤
      (∑ a,μ a)*∑ a,(if a∈mapsOn B then 1 else 0)*(minOn B a*outsideWeight B (S\B) a) at hkg
  rw [indicator_sum,indicator_sum,hμ,indicator_sum] at hkg
  rcases split_sums (t:=t) hB with ⟨h1,h2⟩
  rw [←h1,←h2] at hkg
  exact hkg

theorem local_bound {S:Finset V} {x:V} (hx:minimalIn S x) :
    if (above S x).card=0 then omegaOn (t:=t) S=t*omegaOn (t:=t) (S.erase x)
    else (2*t+(above S x).card+1)*omegaOn (t:=t) (S.erase x) ≤
      2*((above S x).card+1)*omegaOn (t:=t) S := by
  split
  · rename_i h0
    have hB:above S x=∅:=card_eq_zero.mp h0
    rw [insert_count hx,hB]
    simp [minOn_empty,omegaOn,mul_comm]
  · rename_i h0
    obtain ⟨p,hp⟩:∃ p,(above S x).card=p+1:=⟨(above S x).card-1,by omega⟩
    have h1:=minOn_average (t:=t) (above S x) p hp
    have h2:=upset_average (t:=t) (above_upper S x)
    rw [←insert_count (t:=t) hx] at h2
    have h3:=Nat.mul_le_mul_right (omegaOn (t:=t) (S.erase x)) h1
    have h4:=Nat.mul_le_mul_left (2*(p+2)) h2
    rw [hp]
    have hcalc : ((2*t+(p+1)+1)*omegaOn (t:=t) (S.erase x))*omegaOn (t:=t) (above S x) ≤
        (2*(p+1+1)*omegaOn (t:=t) S)*omegaOn (t:=t) (above S x) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_right hcalc (omegaOn_pos (t:=t) (above S x))

#print axioms local_bound
end
end CPP
