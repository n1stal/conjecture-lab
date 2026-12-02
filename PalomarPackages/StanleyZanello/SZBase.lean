module
public import SZBasic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
@[expose] public section
open Finset
namespace SZ

/-- Exact cubic coefficient tables for 6 times the restricted partition count,
grouped by n (number of part sizes 2..n+1) and residue mod 60.
The tables are certified by their recurrence, not an interpolation assumption. -/
def coeffTable : List (List (ℤ × ℤ × ℤ × ℤ)) := [
[(6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0), (6,0,0,0), (0,0,0,0)],
[(6,60,0,0), (0,60,0,0), (6,60,0,0), (6,60,0,0), (6,60,0,0), (6,60,0,0), (12,60,0,0), (6,60,0,0), (12,60,0,0), (12,60,0,0), (12,60,0,0), (12,60,0,0), (18,60,0,0), (12,60,0,0), (18,60,0,0), (18,60,0,0), (18,60,0,0), (18,60,0,0), (24,60,0,0), (18,60,0,0), (24,60,0,0), (24,60,0,0), (24,60,0,0), (24,60,0,0), (30,60,0,0), (24,60,0,0), (30,60,0,0), (30,60,0,0), (30,60,0,0), (30,60,0,0), (36,60,0,0), (30,60,0,0), (36,60,0,0), (36,60,0,0), (36,60,0,0), (36,60,0,0), (42,60,0,0), (36,60,0,0), (42,60,0,0), (42,60,0,0), (42,60,0,0), (42,60,0,0), (48,60,0,0), (42,60,0,0), (48,60,0,0), (48,60,0,0), (48,60,0,0), (48,60,0,0), (54,60,0,0), (48,60,0,0), (54,60,0,0), (54,60,0,0), (54,60,0,0), (54,60,0,0), (60,60,0,0), (54,60,0,0), (60,60,0,0), (60,60,0,0), (60,60,0,0), (60,60,0,0)],
[(6,90,450,0), (0,60,450,0), (6,120,450,0), (6,90,450,0), (12,150,450,0), (6,120,450,0), (18,180,450,0), (12,150,450,0), (24,210,450,0), (18,180,450,0), (30,240,450,0), (24,210,450,0), (42,270,450,0), (30,240,450,0), (48,300,450,0), (42,270,450,0), (60,330,450,0), (48,300,450,0), (72,360,450,0), (60,330,450,0), (84,390,450,0), (72,360,450,0), (96,420,450,0), (84,390,450,0), (114,450,450,0), (96,420,450,0), (126,480,450,0), (114,450,450,0), (144,510,450,0), (126,480,450,0), (162,540,450,0), (144,510,450,0), (180,570,450,0), (162,540,450,0), (198,600,450,0), (180,570,450,0), (222,630,450,0), (198,600,450,0), (240,660,450,0), (222,630,450,0), (264,690,450,0), (240,660,450,0), (288,720,450,0), (264,690,450,0), (312,750,450,0), (288,720,450,0), (336,780,450,0), (312,750,450,0), (366,810,450,0), (336,780,450,0), (390,840,450,0), (366,810,450,0), (420,870,450,0), (390,840,450,0), (450,900,450,0), (420,870,450,0), (480,930,450,0), (450,900,450,0), (510,960,450,0), (480,930,450,0)],
[(6,78,630,1800), (0,78,720,1800), (6,126,810,1800), (6,132,900,1800), (12,186,990,1800), (12,198,1080,1800), (18,258,1170,1800), (18,276,1260,1800), (30,342,1350,1800), (30,366,1440,1800), (42,438,1530,1800), (42,468,1620,1800), (60,546,1710,1800), (60,582,1800,1800), (78,666,1890,1800), (84,708,1980,1800), (102,798,2070,1800), (108,846,2160,1800), (132,942,2250,1800), (138,996,2340,1800), (168,1098,2430,1800), (174,1158,2520,1800), (204,1266,2610,1800), (216,1332,2700,1800), (252,1446,2790,1800), (264,1518,2880,1800), (300,1638,2970,1800), (318,1716,3060,1800), (360,1842,3150,1800), (378,1926,3240,1800), (426,2058,3330,1800), (444,2148,3420,1800), (498,2286,3510,1800), (522,2382,3600,1800), (576,2526,3690,1800), (606,2628,3780,1800), (666,2778,3870,1800), (696,2886,3960,1800), (762,3042,4050,1800), (798,3156,4140,1800), (870,3318,4230,1800), (906,3438,4320,1800), (984,3606,4410,1800), (1026,3732,4500,1800), (1110,3906,4590,1800), (1158,4038,4680,1800), (1242,4218,4770,1800), (1296,4356,4860,1800), (1392,4542,4950,1800), (1446,4686,5040,1800), (1548,4878,5130,1800), (1608,5028,5220,1800), (1716,5226,5310,1800), (1782,5382,5400,1800), (1896,5586,5490,1800), (1968,5748,5580,1800), (2088,5958,5670,1800), (2166,6126,5760,1800), (2292,6342,5850,1800), (2376,6516,5940,1800)]]

abbrev Cubic := ℤ × ℤ × ℤ × ℤ
def qcoeff (n r : ℕ) : Cubic := ((coeffTable[n-1]?).getD [])[r]?.getD (0,0,0,0)
def qeval (q : Cubic) (u:ℤ) : ℤ := q.1+q.2.1*u+q.2.2.1*u^2+q.2.2.2*u^3
def qadd (p q : Cubic) : Cubic := (p.1+q.1,p.2.1+q.2.1,p.2.2.1+q.2.2.1,p.2.2.2+q.2.2.2)
def qshift (q : Cubic) : Cubic := (q.1+q.2.1+q.2.2.1+q.2.2.2,
  q.2.1+2*q.2.2.1+3*q.2.2.2,q.2.2.1+3*q.2.2.2,q.2.2.2)

lemma qeval_add (p q : Cubic) (u:ℤ) :
    qeval (qadd p q) u=qeval p u+qeval q u := by unfold qeval qadd; ring
lemma qeval_shift (q : Cubic) (u:ℤ) :
    qeval (qshift q) u=qeval q (u+1) := by unfold qeval qshift; ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma table_one : ∀ r:Fin 60, qcoeff 1 r=(if (r:ℕ)%2=0 then 6 else 0,0,0,0) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma table_init : ∀ n:Fin 5, ∀ r:Fin 60, 2≤(n:ℕ) → (r:ℕ)<(n:ℕ)+1 →
    (qcoeff n r).1=(qcoeff ((n:ℕ)-1) r).1 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma table_same : ∀ n:Fin 5, ∀ r:Fin 60, 2≤(n:ℕ) → (n:ℕ)+1≤(r:ℕ) →
    qcoeff n r=qadd (qcoeff ((n:ℕ)-1) r) (qcoeff n ((r:ℕ)-((n:ℕ)+1))) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma table_shift : ∀ n:Fin 5, ∀ r:Fin 60, 2≤(n:ℕ) → (r:ℕ)<(n:ℕ)+1 →
    qshift (qcoeff n r)=qadd (qshift (qcoeff ((n:ℕ)-1) r)) (qcoeff n (60+(r:ℕ)-((n:ℕ)+1))) := by decide

lemma part_one (t:ℕ) : part 1 t=if t%2=0 then 1 else 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : 2≤t
    · have he : t-2+0+2=t := by omega
      have ht := part_add 0 (t-2)
      rw [he] at ht
      rw [ht, ih (t-2) (by omega)]
      simp [part, show t≠0 by omega, show (t-2)%2=t%2 by omega]
    · have ht : t=0∨t=1 := by omega
      rcases ht with rfl|rfl <;> decide

lemma part_small {n t:ℕ} (hn:1≤n) (ht:t<n+1) : part n t=part (n-1) t := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega: n≠0)
  have hz:t/(a+2)=0 := Nat.div_eq_of_lt (by omega)
  rw [part_succ,hz]
  simp

lemma part_step {n t:ℕ} (hn:1≤n) (ht:n+1≤t) :
    part n t=part (n-1) t+part n (t-(n+1)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega: n≠0)
  have he:t-(a+1+1)+a+2=t := by omega
  have hh:=part_add a (t-(a+1+1))
  rw [he] at hh
  simpa using hh

lemma exact_quasi (n t:ℕ) (hn:1≤n) (hn4:n≤4) :
    (6:ℤ)*(part n t:ℤ)=qeval (qcoeff n (t%60)) (t/60:ℕ) := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases h1:n=1
    · subst n
      rw [part_one,table_one ⟨t%60,Nat.mod_lt _ (by decide)⟩]
      simp only [qeval]
      have hh:(t%60)%2=t%2 := by omega
      rw [hh]
      split <;> simp
    have h2:2≤n := by omega
    have hlow:1≤n-1 := by omega
    have hhigh:n-1≤4 := by omega
    have hN:n-1<n := by omega
    induction t using Nat.strong_induction_on with
    | ind t it =>
      let r : Fin 60 := ⟨t%60,Nat.mod_lt _ (by decide)⟩
      let ni : Fin 5 := ⟨n,by omega⟩
      by_cases ht:t<n+1
      · rw [part_small hn ht, ih (n-1) hN t hlow hhigh]
        have hmod:t%60=t := by omega
        have hdiv:t/60=0 := by omega
        rw [hdiv]
        simp [qeval]
        exact (table_init ni r h2 (show (r:ℕ)<n+1 by dsimp [r]; omega)).symm
      rw [part_step hn (by omega),Nat.cast_add,mul_add,
          ih (n-1) hN t hlow hhigh,it (t-(n+1)) (by omega)]
      by_cases hr:n+1≤t%60
      · have hrem:(t-(n+1))%60=t%60-(n+1) := by omega
        have hdiv:(t-(n+1))/60=t/60 := by omega
        rw [hrem,hdiv]
        have hh:=table_same ni r h2 hr
        change qcoeff n (t%60)=qadd (qcoeff (n-1) (t%60)) (qcoeff n (t%60-(n+1))) at hh
        rw [hh,qeval_add]
      · have hrem:(t-(n+1))%60=60+t%60-(n+1) := by omega
        have hdiv:(t/60)=((t-(n+1))/60)+1 := by omega
        rw [hrem,hdiv,Nat.cast_add,Nat.cast_one,←qeval_shift,←qeval_shift]
        have hh:=table_shift ni r h2 (show (r:ℕ)<(ni:ℕ)+1 from Nat.lt_of_not_ge hr)
        change qshift (qcoeff n (t%60))=qadd (qshift (qcoeff (n-1) (t%60))) (qcoeff n (60+t%60-(n+1))) at hh
        rw [hh,qeval_add]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma table_lead : ∀ r:Fin 60,
    120*(qcoeff 4 r).2.2.2=60^3 ∧
    120*(qcoeff 4 r).2.2.1=3*60^2*(((r:ℕ):ℤ)+7) ∧
    |120*(qcoeff 4 r).2.1-3*60*(((r:ℕ):ℤ)+7)^2|≤1000000 ∧
    |120*(qcoeff 4 r).1-(((r:ℕ):ℤ)+7)^3|≤1000000 := by decide

lemma part_four_error (t:ℕ) :
    |(part 4 t:ℝ)-(1/720:ℝ)*((t:ℝ)+7)^3|≤2000*((t:ℝ)+1) := by
  have hq := exact_quasi 4 t (by decide) (by decide)
  let r : Fin 60 := ⟨t%60,Nat.mod_lt _ (by decide)⟩
  obtain ⟨h3,h2,h1,h0⟩:=table_lead r
  let u : ℤ := ((t/60:ℕ):ℤ)
  have hu:0≤u := by dsimp [u]; positivity
  have hut:u≤t := by dsimp [u]; exact_mod_cast (Nat.div_le_self t 60)
  have ht : (t:ℤ)=60*u+(r:ℕ) := by dsimp [r,u]; omega
  change 6*(part 4 t:ℤ)=qeval (qcoeff 4 r) u at hq
  have hident: 720*(part 4 t:ℤ)-((t:ℤ)+7)^3 =
      (120*(qcoeff 4 r).2.1-3*60*(((r:ℕ):ℤ)+7)^2)*u +
      (120*(qcoeff 4 r).1-(((r:ℕ):ℤ)+7)^3) := by
    rw [ht]
    unfold qeval at hq
    calc
      _ = 120*(6*(part 4 t:ℤ))-(60*u+((r:ℕ):ℤ)+7)^3 := by ring
      _ = _ := by rw [hq]; linear_combination h3*u^3 + h2*u^2
  have hb: |720*(part 4 t:ℤ)-((t:ℤ)+7)^3|≤1000000*((t:ℤ)+1) := by
    rw [hident]
    calc
      _ ≤ |(120*(qcoeff 4 r).2.1-3*60*(((r:ℕ):ℤ)+7)^2)*u|+
        |120*(qcoeff 4 r).1-(((r:ℕ):ℤ)+7)^3| := abs_add_le _ _
      _ ≤ 1000000*u+1000000 := by
        rw [abs_mul,abs_of_nonneg hu]
        gcongr
      _ ≤ _ := by omega
  have hbR : |720*(part 4 t:ℝ)-((t:ℝ)+7)^3|≤1000000*((t:ℝ)+1) := by exact_mod_cast hb
  rw [show (part 4 t:ℝ)-(1/720:ℝ)*((t:ℝ)+7)^3=
    (720*(part 4 t:ℝ)-((t:ℝ)+7)^3)/720 by ring,abs_div]
  norm_num
  linarith
end SZ
