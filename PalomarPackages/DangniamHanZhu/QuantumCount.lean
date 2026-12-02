module
public import QuantumGood
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false

instance {V:Type*} [Fintype V] [DecidableEq V] : Finite (DotIso V) :=
  Finite.of_injective (fun O:DotIso V => (O.val : Vec V→Vec V))
    (fun _a _b h=>Subtype.ext (LinearEquiv.ext (congrFun h)))

theorem card_K : Nat.card K=2 := by simp [K]

theorem card_vec_dim {E : Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] :
    Nat.card E=2^Module.finrank K E := by rw [Module.natCard_eq_pow_finrank (K:=K),card_K]

theorem card_fiber_le {A B:Type*} [Finite A] [Finite B] (f:A→B) (C:ℕ)
    (h:∀ b, Nat.card {a:A // f a=b}≤C) :
    Nat.card A≤Nat.card B*C := by
  classical
  let _ := Fintype.ofFinite B
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  calc
    _ ≤ ∑ _b:B,C := by exact sum_le_sum (fun b _=>h b)
    _ = _ := by simp [Nat.card_eq_fintype_card,mul_comm]

theorem card_fiber_lower {A B:Type*} [Finite A] [Finite B] (f:A→B) (C:ℕ)
    (h:∀ b, C≤Nat.card {a:A // f a=b}) :
    Nat.card B*C≤Nat.card A := by
  classical
  let _ := Fintype.ofFinite B
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  calc
    _ = ∑ _b:B,C := by simp [Nat.card_eq_fintype_card,mul_comm]
    _ ≤ _ := sum_le_sum (fun b _=>h b)

theorem card_sigma_upper {A:Type*} [Finite A] {B:A→Type*} [∀ a,Finite (B a)]
    (C:ℕ) (h:∀ a,Nat.card (B a)≤C) :
    Nat.card (Sigma B)≤Nat.card A*C := by
  classical
  let _ := Fintype.ofFinite A
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _a:A,C := sum_le_sum (fun a _=>h a)
    _ = _ := by simp [Nat.card_eq_fintype_card,mul_comm]

theorem card_sigma_lower {A:Type*} [Finite A] {B:A→Type*} [∀ a,Finite (B a)]
    (C:ℕ) (h:∀ a,C≤Nat.card (B a)) :
    Nat.card A*C≤Nat.card (Sigma B) := by
  classical
  let _ := Fintype.ofFinite A
  rw [Nat.card_sigma]
  calc
    _ = ∑ _a:A,C := by simp [Nat.card_eq_fintype_card,mul_comm]
    _ ≤ _ := sum_le_sum (fun a _=>h a)

section Frames
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]

abbrev PairFiber (B:LinearMap.BilinForm K E) {k:ℕ} (x:Fin k→E) (v:Fin k→K) :=
  {y:E // ∀ i,B (x i) y=v i}

theorem pairing_fiber_le (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    {k:ℕ} (x:Fin k→E) (hx:LinearIndependent K x) (v:Fin k→K) :
    Nat.card (PairFiber B x v)≤2^(Module.finrank K E-k) := by
  classical
  by_cases h:Nonempty (PairFiber B x v)
  · let z:=Classical.choice h
    let P:=Submodule.span K (Set.range x)
    let f : PairFiber B x v → B.orthogonal P := fun y=>⟨y.val-z.val,by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      have hle : P≤LinearMap.ker (B.flip (y.val-z.val)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        apply LinearMap.mem_ker.mpr
        change B (x i) (y.val-z.val)=0
        rw [LinearMap.BilinForm.sub_right,y.property i,z.property i,sub_self]
      intro u hu
      exact LinearMap.mem_ker.mp (hle hu)⟩
    have hi : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact sub_left_injective (congrArg Subtype.val hab)
    have hc:=Nat.card_le_card_of_injective f hi
    rw [card_vec_dim (E:=B.orthogonal P),LinearMap.BilinForm.finrank_orthogonal hB] at hc
    have hp : Module.finrank K P=k := by
      simp [P,finrank_span_eq_card hx]
    rwa [hp] at hc
  · have hz:Nat.card (PairFiber B x v)=0 := by
      apply Nat.card_eq_zero.mpr
      exact Or.inl (not_nonempty_iff.mp h)
    rw [hz]
    exact Nat.zero_le _

abbrev GramFrame (B:LinearMap.BilinForm K E) {k:ℕ} (G:Fin k→Fin k→K) :=
  {x:Fin k→E // LinearIndependent K x ∧ ∀ i j,B (x i) (x j)=G i j}

def gramExp (n k:ℕ) : ℕ := ∑ j∈range k,(n-j)

theorem gramExp_succ (n k:ℕ) : gramExp n (k+1)=gramExp n k+(n-k) := by
  rw [gramExp,sum_range_succ,gramExp]

theorem gramExp_mono (n:ℕ) : Monotone (gramExp n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [gramExp_succ]
  omega

theorem gramExp_double (n k:ℕ) (hk:k≤n) :
    2*gramExp n k+k*(k-1)=2*n*k := by
  induction k with
  | zero => simp [gramExp]
  | succ k ih =>
    have h:=ih (by omega)
    rw [gramExp_succ]
    by_cases hz:k=0
    · subst k
      simp [gramExp]
    · have hk' : k-1+1=k:=by omega
      have hn' : n-k+k=n:=by omega
      have hh : k*(k-1)+k=k*k := by
        calc
          _ = k*(k-1)+k*1 := by simp
          _ = k*(k-1+1) := by rw [Nat.mul_add]
          _ = k*k := by rw [hk']
      have hn : 2*(n-k)+2*k=2*n := by omega
      rw [Nat.add_sub_cancel]
      nlinarith [hh,hn]

def gramPrefix {k:ℕ} (B:LinearMap.BilinForm K E) (G:Fin (k+1)→Fin (k+1)→K) :
    GramFrame B G → GramFrame B (fun i j:Fin k=>G i.castSucc j.castSucc) :=
  fun x=>⟨fun i=>x.val i.castSucc,x.property.1.comp Fin.castSucc (Fin.castSucc_injective k),
    fun _i _j=>x.property.2 _ _⟩

theorem gramPrefix_fiber_le (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    {k:ℕ} (G:Fin (k+1)→Fin (k+1)→K)
    (p:GramFrame B (fun i j:Fin k=>G i.castSucc j.castSucc)) :
    Nat.card {x:GramFrame B G // gramPrefix B G x=p}≤2^(Module.finrank K E-k) := by
  let f : {x:GramFrame B G // gramPrefix B G x=p} →
      PairFiber B p.val (fun i=>G i.castSucc (Fin.last k)) := fun x=>⟨x.val.val (Fin.last k),by
    intro i
    have he := congrArg (fun z=>z.val i) x.property
    change x.val.val i.castSucc=p.val i at he
    rw [←he]
    exact x.val.property.2 _ _⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact congrArg Subtype.val hab
    · have ha := congrArg (fun z=>z.val j) a.property
      have hb := congrArg (fun z=>z.val j) b.property
      exact ha.trans hb.symm
  exact (Nat.card_le_card_of_injective f hi).trans (pairing_fiber_le B hB p.val p.property.1 _)

theorem gramFrame_count (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate) (k:ℕ)
    (G:Fin k→Fin k→K) :
    Nat.card (GramFrame B G)≤2^(gramExp (Module.finrank K E) k) := by
  induction k with
  | zero =>
    have h : Subsingleton (GramFrame B G) := by
      constructor
      intro a b
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    have hcard:=Nat.card_le_card_of_injective (fun _ : GramFrame B G=>()) (fun _ _ _=>h.elim _ _)
    simp [gramExp]
  | succ k ih =>
    have hf:=card_fiber_le (gramPrefix B G) (2^(Module.finrank K E-k))
      (gramPrefix_fiber_le B hB G)
    have hp:=ih (fun i j:Fin k=>G i.castSucc j.castSucc)
    rw [gramExp_succ,pow_add]
    exact hf.trans (Nat.mul_le_mul_right _ hp)

abbrev FixedPrefixFrame (B:LinearMap.BilinForm K E) {k a:ℕ} (G:Fin k→Fin k→K)
    (ha:a≤k) (x:Fin a→E) :=
  {z:GramFrame B G // ∀ i:Fin a,z.val (Fin.castLE ha i)=x i}

theorem fixedPrefix_equal_card {k:ℕ} (B:LinearMap.BilinForm K E)
    (G:Fin k→Fin k→K) (x:Fin k→E) :
    Nat.card (FixedPrefixFrame B G (Nat.le_refl k) x)≤1 := by
  have h : Subsingleton (FixedPrefixFrame B G (Nat.le_refl k) x) := by
    constructor
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact (a.property i).trans (b.property i).symm
  simpa using Nat.card_le_card_of_injective (fun _ : FixedPrefixFrame B G (Nat.le_refl k) x=>())
    (fun _ _ _=>h.elim _ _)

theorem fixedPrefix_count (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    (k a:ℕ) (G:Fin k→Fin k→K) (ha:a≤k) (x:Fin a→E) :
    Nat.card (FixedPrefixFrame B G ha x)≤2^(gramExp (Module.finrank K E) k-
      gramExp (Module.finrank K E) a) := by
  induction k with
  | zero =>
    have h:a=0:=by omega
    subst a
    simp
  | succ k ih =>
    by_cases h:a=k+1
    · subst a
      simpa using fixedPrefix_equal_card B G x
    · have ha':a≤k:=by omega
      let G':Fin k→Fin k→K:=fun i j=>G i.castSucc j.castSucc
      let p : FixedPrefixFrame B G ha x → FixedPrefixFrame B G' ha' x :=
        fun z=>⟨gramPrefix B G z.val,fun i=>z.property i⟩
      have hfib : ∀ z:FixedPrefixFrame B G' ha' x,
          Nat.card {w:FixedPrefixFrame B G ha x // p w=z}≤2^(Module.finrank K E-k) := by
        intro z
        let f : {w:FixedPrefixFrame B G ha x // p w=z} →
            {w:GramFrame B G // gramPrefix B G w=z.val} :=
          fun w=>⟨w.val.val,congrArg Subtype.val w.property⟩
        have hi:Function.Injective f:=by
          intro w₁ w₂ h'
          have he : w₁.val.val=w₂.val.val :=
            congrArg (fun q:{w:GramFrame B G // gramPrefix B G w=z.val}=>q.val) h'
          exact Subtype.ext (Subtype.ext he)
        exact (Nat.card_le_card_of_injective f hi).trans (gramPrefix_fiber_le B hB G z.val)
      have hcount:=card_fiber_le p (2^(Module.finrank K E-k)) hfib
      have hprev:=ih G' ha'
      have hd:=gramExp_mono (Module.finrank K E) ha'
      rw [gramExp_succ,show gramExp (Module.finrank K E) k+(Module.finrank K E-k)-
          gramExp (Module.finrank K E) a =
          (gramExp (Module.finrank K E) k-gramExp (Module.finrank K E) a)+(Module.finrank K E-k) by omega,pow_add]
      exact hcount.trans (Nat.mul_le_mul_right _ hprev)

end Frames
end
end QuantumCover
