/- Independent actual centered-AP and primitive-pair interface
   for the Apache route. No private prior proof is imported. -/
module
public import LicensedPriorArithmetic
public import LicensedPriorReflection

@[expose] public section
namespace Erdos272Prior
open Finset
open scoped Classical

abbrev ProgressionCell := {p : ℕ×ℕ // 3≤p.1+p.2}

def PrimitiveBadPair (p : ProgressionCell) (q : ℤ×ℤ) : Prop :=
  -(p.val.1:ℤ)≤q.1 ∧ q.1<q.2 ∧ q.2≤(p.val.2:ℤ) ∧
  q.1≠0 ∧ q.2≠0 ∧ q.1.natAbs.Coprime q.2.natAbs ∧
  ¬(q.2=2*q.1 ∨ q.1=2*q.2 ∨ q.2= -q.1)

theorem primitive_pair_coordinates {p : ProgressionCell} {q : ℤ×ℤ}
    (h : PrimitiveBadPair p q) :
    q.1∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) ∧
    q.2∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) := by
  unfold PrimitiveBadPair at h
  simp only [Finset.mem_Icc]
  omega

theorem coprime_cell_positive {p : ProgressionCell}
    (h : p.val.1.Coprime p.val.2) : 0<p.val.1 ∧ 0<p.val.2 := by
  have hp := p.property
  constructor
  · by_contra hn
    have hz : p.val.1=0 := by omega
    have he : p.val.2=1 := by simpa [hz,Nat.Coprime] using h
    omega
  · by_contra hn
    have hz : p.val.2=0 := by omega
    have he : p.val.1=1 := by simpa [hz,Nat.Coprime] using h
    omega

private lemma gcd_double_eq {a b : ℕ} (hc : a.Coprime b) (he : b=2*a) : a=1 := by
  rw [he,Nat.Coprime] at hc
  simpa only [Nat.gcd_mul_left_right] using hc

theorem primitiveBadPair_mixed {p : ProgressionCell}
    (h : p.val.1.Coprime p.val.2) :
    PrimitiveBadPair p (-(p.val.1:ℤ),(p.val.2:ℤ)) := by
  have hp := p.property
  have hpos := coprime_cell_positive h
  refine ⟨le_rfl,by omega,le_rfl,by omega,by omega,?_,?_⟩
  · simpa using h
  · rintro (h1|h2|h3)
    · omega
    · omega
    · have he : p.val.1=p.val.2 := by omega
      have hh : p.val.2=1 := by simpa [he,Nat.Coprime] using h
      omega

theorem primitiveBadPair_positive {p : ProgressionCell} {a b : ℕ}
    (h : (a,b)∈axisPairs p.val.2) :
    PrimitiveBadPair p ((a:ℤ),(b:ℤ)) := by
  obtain ⟨ha,hab,hb,hbp,hc⟩ := mem_axisPairs.mp h
  refine ⟨by omega,by omega,by omega,by omega,by omega,by simpa using hc,?_⟩
  rintro (h1|h2|h3)
  · have he : b=2*a := by omega
    have h1' := gcd_double_eq hc he
    omega
  · omega
  · omega

theorem primitiveBadPair_negative {p : ProgressionCell} {a b : ℕ}
    (h : (a,b)∈axisPairs p.val.1) :
    PrimitiveBadPair p (-(b:ℤ),-(a:ℤ)) := by
  obtain ⟨ha,hab,hb,hbp,hc⟩ := mem_axisPairs.mp h
  refine ⟨by omega,by omega,by omega,by omega,by omega,by simpa using hc.symm,?_⟩
  rintro (h1|h2|h3)
  · omega
  · have he : b=2*a := by omega
    have hh := gcd_double_eq hc he
    omega
  · omega

def IsCenteredModel (c d : ℕ) (p : ProgressionCell) (S : Finset ℕ) : Prop :=
  S.image (fun y : ℕ => (y:ℤ)) =
    (Icc (-(p.val.1:ℤ)) (p.val.2:ℤ)).image (fun z => (c:ℤ)+(d:ℤ)*z)

theorem centered_model_determines_set {c d : ℕ} {p : ProgressionCell}
    {S T : Finset ℕ} (hS : IsCenteredModel c d p S) (hT : IsCenteredModel c d p T) :
    S=T := by
  have he : S.image (fun y : ℕ => (y:ℤ))=T.image (fun y : ℕ => (y:ℤ)) := hS.trans hT.symm
  ext x
  constructor <;> intro hx
  · have hh : (x:ℤ)∈S.image (fun y : ℕ => (y:ℤ)) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [he] at hh
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hh
    have : y=x := by omega
    simpa [this] using hy
  · have hh : (x:ℤ)∈T.image (fun y : ℕ => (y:ℤ)) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [←he] at hh
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hh
    have : y=x := by omega
    simpa [this] using hy

theorem centered_point_mem {c d : ℕ} {p : ProgressionCell} {S : Finset ℕ}
    (hm : IsCenteredModel c d p S) {z : ℤ}
    (hz : z∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ)) :
    ((c:ℤ)+(d:ℤ)*z).toNat∈S ∧
    (((c:ℤ)+(d:ℤ)*z).toNat:ℤ)=(c:ℤ)+(d:ℤ)*z := by
  have h : (c:ℤ)+(d:ℤ)*z∈
      (Icc (-(p.val.1:ℤ)) (p.val.2:ℤ)).image (fun z => (c:ℤ)+(d:ℤ)*z) :=
    Finset.mem_image.mpr ⟨z,hz,rfl⟩
  rw [←hm] at h
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
  rw [←he]
  simpa using hx

theorem centered_model_sharp_bounds {n c d : ℕ} {p : ProgressionCell} {S : Finset ℕ}
    (hd : 0<d) (hm : IsCenteredModel c d p S) (hsub : S⊆Icc 1 n) :
    p.val.1≤(c-1)/d ∧ p.val.2≤(n-c)/d := by
  have hl := centered_point_mem hm (show -(p.val.1:ℤ)∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) from
    Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have hr := centered_point_mem hm (show (p.val.2:ℤ)∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) from
    Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have h1 := (Finset.mem_Icc.mp (hsub hl.1)).1
  have h2 := (Finset.mem_Icc.mp (hsub hr.1)).2
  have hc : 1≤c ∧ c≤n := Finset.mem_Icc.mp (hsub (by
    have h := centered_point_mem hm (show (0:ℤ)∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) from
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    simpa using h.1))
  have hl' : (1:ℤ)≤(c:ℤ)+(d:ℤ)*(-(p.val.1:ℤ)) := by rw [←hl.2];exact_mod_cast h1
  have hr' : (c:ℤ)+(d:ℤ)*(p.val.2:ℤ)≤n := by rw [←hr.2];exact_mod_cast h2
  constructor <;> apply (Nat.le_div_iff_mul_le hd).mpr
  · have h : (p.val.1:ℤ)*(d:ℤ)≤((c-1:ℕ):ℤ) := by
      rw [Nat.cast_sub hc.1, Nat.cast_one]
      have hleft : (1:ℤ)≤(c:ℤ)-(p.val.1:ℤ)*(d:ℤ) := by simpa only [mul_neg,←sub_eq_add_neg,mul_comm] using hl'
      omega
    exact_mod_cast h
  · have h : (p.val.2:ℤ)*(d:ℤ)≤((n-c:ℕ):ℤ) := by
      rw [Nat.cast_sub hc.2];nlinarith only [hr']
    exact_mod_cast h

theorem exists_centered_model_bounded {n c : ℕ} {S : Finset ℕ} {k : ℕ∞}
    (hsub : S⊆Icc 1 n) (hAP : (S:Set ℕ).IsAPOfLength k)
    (hcard : 4≤S.card) (hc : c∈S) :
    ∃ d : ℕ,0<d ∧ d≤n ∧ ∃ p : ProgressionCell,IsCenteredModel c d p S := by
  obtain ⟨a,d,hd,he⟩ := nat_ap_eq_natAP hAP (by omega)
  obtain ⟨i,hi,hic⟩ := mem_natAP.mp (he ▸ hc)
  let p : ProgressionCell := ⟨(i,S.card-1-i),by omega⟩
  have hdN : d≤n := by
    have h := hsub (he.symm ▸ (show a+1*d∈natAP a d S.card from mem_natAP.mpr ⟨1,by omega,rfl⟩))
    have hn := (Finset.mem_Icc.mp h).2
    omega
  refine ⟨d,hd,hdN,p,?_⟩
  unfold IsCenteredModel
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,hjy⟩ := mem_natAP.mp (he ▸ hy)
    refine Finset.mem_image.mpr ⟨(j:ℤ)-i,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · change -(i:ℤ)≤(j:ℤ)-i
      omega
    · change (j:ℤ)-i≤((S.card-1-i:ℕ):ℤ)
      omega
    · rw [←hyx,←hjy,←hic]
      push_cast
      ring
  · intro hx
    obtain ⟨z,hz,hzx⟩ := Finset.mem_image.mp hx
    have hL := (Finset.mem_Icc.mp hz).1
    have hR := (Finset.mem_Icc.mp hz).2
    change -(i:ℤ)≤z at hL
    change z≤((S.card-1-i:ℕ):ℤ) at hR
    let j := ((i:ℤ)+z).toNat
    have hjCast : (j:ℤ)=(i:ℤ)+z := Int.toNat_of_nonneg (by omega)
    have hj : j<S.card := by omega
    refine Finset.mem_image.mpr ⟨a+j*d,he.symm ▸ mem_natAP.mpr ⟨j,hj,rfl⟩,?_⟩
    rw [←hzx,←hic]
    push_cast
    rw [hjCast]
    ring

def liftPair (c d : ℕ) (q : ℤ×ℤ) : ℕ×ℕ :=
  (((c:ℤ)+(d:ℤ)*q.1).toNat,((c:ℤ)+(d:ℤ)*q.2).toNat)

def NaturalMatchedPair (c d : ℕ) (S : Finset ℕ) (q : ℕ×ℕ) : Prop :=
  q.1∈S ∧ q.2∈S ∧ q.1<q.2 ∧ q.1≠c ∧ q.2≠c ∧
  Int.gcd ((q.1:ℤ)-c) ((q.2:ℤ)-c)=d ∧ IsCrooked ({c,q.1,q.2}:Finset ℕ)

/-- Any actual arithmetic progression on three distinct points is equally
    spaced in increasing order. This follows directly from index bounds. -/
private theorem ap_triple_middle {u v w : ℕ} (huv : u<v) (hvw : v<w)
    {k : ℕ∞} (hAP : (({u,v,w}:Finset ℕ):Set ℕ).IsAPOfLength k) :
    u+w=2*v := by
  have hc : ({u,v,w}:Finset ℕ).card=3 := by
    simp [Finset.card_insert_of_notMem,huv.ne,hvw.ne,(huv.trans hvw).ne]
  obtain ⟨a,d,hd,he⟩ := nat_ap_eq_natAP hAP (by omega)
  rw [hc] at he
  obtain ⟨i,hi,hui⟩ := mem_natAP.mp (he ▸ (by simp : u∈({u,v,w}:Finset ℕ)))
  obtain ⟨j,hj,hvj⟩ := mem_natAP.mp (he ▸ (by simp : v∈({u,v,w}:Finset ℕ)))
  obtain ⟨l,hl,hwl⟩ := mem_natAP.mp (he ▸ (by simp : w∈({u,v,w}:Finset ℕ)))
  have hij : i<j := by
    by_contra hn
    have hm := Nat.mul_le_mul_right d (Nat.le_of_not_gt hn)
    omega
  have hjl : j<l := by
    by_contra hn
    have hm := Nat.mul_le_mul_right d (Nat.le_of_not_gt hn)
    omega
  have hi0 : i=0 := by omega
  have hj1 : j=1 := by omega
  have hl2 : l=2 := by omega
  subst i;subst j;subst l
  simp at hui hvj hwl
  omega

theorem liftPair_spec {c d : ℕ} {p : ProgressionCell} {S : Finset ℕ} {q : ℤ×ℤ}
    (hd : 0<d) (hm : IsCenteredModel c d p S) (h : PrimitiveBadPair p q) :
    NaturalMatchedPair c d S (liftPair c d q) := by
  obtain ⟨hcz, hcw⟩ := primitive_pair_coordinates h
  have hu := centered_point_mem hm hcz
  have hv := centered_point_mem hm hcw
  have hd' : (0:ℤ)<d := by exact_mod_cast hd
  have hlt := mul_lt_mul_of_pos_left h.2.1 hd'
  let u := (liftPair c d q).1
  let v := (liftPair c d q).2
  have huC : (u:ℤ)=c+(d:ℤ)*q.1 := hu.2
  have hvC : (v:ℤ)=c+(d:ℤ)*q.2 := hv.2
  have huv : u<v := by omega
  have huc : u≠c := by
    intro he
    have hzero : (d:ℤ)*q.1=0 := by omega
    exact h.2.2.2.1 ((mul_eq_zero.mp hzero).resolve_left hd'.ne')
  have hvc : v≠c := by
    intro he
    have hzero : (d:ℤ)*q.2=0 := by omega
    exact h.2.2.2.2.1 ((mul_eq_zero.mp hzero).resolve_left hd'.ne')
  refine ⟨hu.1,hv.1,huv,huc,hvc,?_,?_⟩
  · rw [show ((u:ℤ)-c)=(d:ℤ)*q.1 by omega,
      show ((v:ℤ)-c)=(d:ℤ)*q.2 by omega]
    unfold Int.gcd
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]
    rw [show q.1.natAbs.gcd q.2.natAbs=1 from h.2.2.2.2.2.1]
    simp
  · intro hAP
    obtain ⟨l,hl⟩ := hAP
    have hbad := h.2.2.2.2.2.2
    apply hbad
    rcases lt_or_gt_of_ne huc with huc'|hcu
    · rcases lt_or_gt_of_ne hvc with hvc'|hcv
      · have hsort : ({c,u,v}:Finset ℕ)={u,v,c} := by ext x;simp;tauto
        rw [hsort] at hl
        have hm := ap_triple_middle huv hvc' hl
        right;left
        have he : (d:ℤ)*(q.1-2*q.2)=0 := by
          have hm' : (u:ℤ)+c=2*v := by exact_mod_cast hm
          linear_combination hm'-huC+2*hvC
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd'.ne')
      · have hsort : ({c,u,v}:Finset ℕ)={u,c,v} := by ext x;simp;tauto
        rw [hsort] at hl
        have hm := ap_triple_middle huc' hcv hl
        right;right
        have he : (d:ℤ)*(q.2+q.1)=0 := by
          have hm' : (u:ℤ)+v=2*c := by exact_mod_cast hm
          linear_combination hm'-huC-hvC
        have hh := (mul_eq_zero.mp he).resolve_left hd'.ne'
        omega
    · left
      have hm := ap_triple_middle hcu huv hl
      have he : (d:ℤ)*(q.2-2*q.1)=0 := by
        have hm' : (c:ℤ)+v=2*u := by exact_mod_cast hm
        linear_combination hm'+2*huC-hvC
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd'.ne')

theorem liftPair_injective_on_models {c d : ℕ} {p r : ProgressionCell}
    {S T : Finset ℕ} {q w : ℤ×ℤ}
    (hd : 0<d) (hS : IsCenteredModel c d p S) (hT : IsCenteredModel c d r T)
    (hq : PrimitiveBadPair p q) (hw : PrimitiveBadPair r w)
    (he : liftPair c d q=liftPair c d w) : q=w := by
  have h1 := (centered_point_mem hS (primitive_pair_coordinates hq).1).2
  have h2 := (centered_point_mem hS (primitive_pair_coordinates hq).2).2
  have h3 := (centered_point_mem hT (primitive_pair_coordinates hw).1).2
  have h4 := (centered_point_mem hT (primitive_pair_coordinates hw).2).2
  have hh1 := congrArg Prod.fst he
  have hh2 := congrArg Prod.snd he
  change ((c:ℤ)+(d:ℤ)*q.1).toNat=((c:ℤ)+(d:ℤ)*w.1).toNat at hh1
  change ((c:ℤ)+(d:ℤ)*q.2).toNat=((c:ℤ)+(d:ℤ)*w.2).toNat at hh2
  rw [hh1] at h1
  rw [hh2] at h2
  apply Prod.ext
  · have hmul : (d:ℤ)*(q.1-w.1)=0 := by linear_combination h3-h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by omega))
  · have hmul : (d:ℤ)*(q.2-w.2)=0 := by linear_combination h4-h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by omega))

end Erdos272Prior
