module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
@[expose] public section
namespace HLSmells
open scoped BigOperators
abbrev I:=Fin 10
abbrev O:=Fin 4
abbrev Cell:=I×I
abbrev Behavior:=I→I→O→O→ℝ
def eqProb (p:Behavior) (i j:I):ℝ:=∑c,p i j c c
def det (a b:I→O) (i j:I):ℝ:=if a i=b j then 1 else 0
def pos : List Cell :=[(0,1),(1,2),(2,3),(5,5),(8,7),(9,9)]
def neg : List Cell :=[(1,0),(3,0),(6,0),(8,0),(9,0),(0,3),(0,4),(6,1),(0,8),(9,1),(5,2),(6,2),(7,2),(1,9),(4,3),(6,3),(2,6),(2,9),(7,4),(8,4),(9,4),(3,6),(3,7),(3,8),(3,9),(4,5),(4,7),(4,9),(5,8),(5,9),(6,9),(7,6),(7,9),(9,6),(8,9),(9,8)]
def score (z:I→I→ℝ):ℝ:=(pos.map (fun e=>z e.1 e.2)).sum-(neg.map (fun e=>z e.1 e.2)).sum
def hits (a b:I→O) (T:List Cell):ℕ:=(T.map (fun e=>if a e.1=b e.2 then (1:ℕ) else 0)).sum
def miss (a b:I→O) (T:List Cell):ℕ:=(T.map (fun e=>if a e.1=b e.2 then (0:ℕ) else 1)).sum
def loss (a b:I→O):ℕ:=miss a b pos+hits a b neg
theorem hits_cast (a b:I→O) (T:List Cell) : ((hits a b T:ℕ):ℝ)=(T.map (fun e=>det a b e.1 e.2)).sum:=by
  induction T with
  | nil=>simp [hits]
  | cons e l h=>by_cases he:a e.1=b e.2 <;>simp_all [hits,det]
theorem count (a b:I→O) (T:List Cell):miss a b T+hits a b T=T.length:=by
  induction T with
  | nil=>rfl
  | cons e l h=>by_cases he:a e.1=b e.2 <;>simp [hits,miss,he] at * <;>omega
theorem score_det (a b:I→O):score (det a b)=6-(loss a b:ℝ):=by
  have h:=count a b pos
  have hl:pos.length=6:=by decide
  rw [hl] at h
  have h':(miss a b pos:ℝ)+(hits a b pos:ℝ)=6:=by exact_mod_cast h
  simp only [score,loss,Nat.cast_add,←hits_cast];linarith
theorem miss0 (a b:I→O) (T:List Cell) (h:miss a b T=0):∀e∈T,a e.1=b e.2:=by
  induction T with
  | nil=>simp
  | cons k l ih=>
    intro e he
    by_cases hk:a k.1=b k.2
    · simp [miss,hk] at h
      rcases List.mem_cons.mp he with rfl|hel
      · exact hk
      · exact ih h _ hel
    · simp [miss,hk] at h
theorem hit0 (a b:I→O) (T:List Cell) (h:hits a b T=0):∀e∈T,a e.1≠b e.2:=by
  induction T with
  | nil=>simp
  | cons k l ih=>
    intro e he
    by_cases hk:a k.1=b k.2
    · simp [hits,hk] at h
    · simp [hits,hk] at h
      rcases List.mem_cons.mp he with rfl|hel
      · exact hk
      · exact ih h _ hel
theorem four_colors (p q r s x:O) (h1:p≠q)(h2:p≠r)(h3:p≠s)(h4:q≠r)(h5:q≠s)(h6:r≠s):
  x=p ∨ x=q ∨ x=r ∨ x=s:=by
  revert p q r s x
  decide +kernel

theorem noPerfect (a b:I→O) (hp:∀e∈pos,a e.1=b e.2) (hn:∀e∈neg,a e.1≠b e.2):False:=by
  have s1:a 0=b 1:=hp (0,1) (by decide)
  have s2:a 1=b 2:=hp (1,2) (by decide)
  have s3:a 2=b 3:=hp (2,3) (by decide)
  have s7:a 5=b 5:=hp (5,5) (by decide)
  have s11:a 8=b 7:=hp (8,7) (by decide)
  have s13:a 9=b 9:=hp (9,9) (by decide)
  have h0_2:b 0≠a 1:=Ne.symm (hn (1,0) (by decide))
  have h0_5:b 0≠a 3:=Ne.symm (hn (3,0) (by decide))
  have h0_8:b 0≠a 6:=Ne.symm (hn (6,0) (by decide))
  have h0_11:b 0≠a 8:=Ne.symm (hn (8,0) (by decide))
  have h0_13:b 0≠a 9:=Ne.symm (hn (9,0) (by decide))
  have h1_3:a 0≠a 2:=(show a 0≠a 2 from fun h=>(hn (0,3) (by decide)) (h.trans s3))
  have h1_4:a 0≠b 4:=hn (0,4) (by decide)
  have h1_8:a 0≠a 6:=Ne.symm ((show a 6≠a 0 from fun h=>(hn (6,1) (by decide)) (h.trans s1)))
  have h1_12:a 0≠b 8:=hn (0,8) (by decide)
  have h1_13:a 0≠a 9:=Ne.symm ((show a 9≠a 0 from fun h=>(hn (9,1) (by decide)) (h.trans s1)))
  have h2_7:a 1≠a 5:=Ne.symm ((show a 5≠a 1 from fun h=>(hn (5,2) (by decide)) (h.trans s2)))
  have h2_8:a 1≠a 6:=Ne.symm ((show a 6≠a 1 from fun h=>(hn (6,2) (by decide)) (h.trans s2)))
  have h2_9:a 1≠a 7:=Ne.symm ((show a 7≠a 1 from fun h=>(hn (7,2) (by decide)) (h.trans s2)))
  have h2_13:a 1≠a 9:=(show a 1≠a 9 from fun h=>(hn (1,9) (by decide)) (h.trans s13))
  have h3_6:a 2≠a 4:=Ne.symm ((show a 4≠a 2 from fun h=>(hn (4,3) (by decide)) (h.trans s3)))
  have h3_8:a 2≠a 6:=Ne.symm ((show a 6≠a 2 from fun h=>(hn (6,3) (by decide)) (h.trans s3)))
  have h3_10:a 2≠b 6:=hn (2,6) (by decide)
  have h3_13:a 2≠a 9:=(show a 2≠a 9 from fun h=>(hn (2,9) (by decide)) (h.trans s13))
  have h4_9:b 4≠a 7:=Ne.symm (hn (7,4) (by decide))
  have h4_11:b 4≠a 8:=Ne.symm (hn (8,4) (by decide))
  have h4_13:b 4≠a 9:=Ne.symm (hn (9,4) (by decide))
  have h5_10:a 3≠b 6:=hn (3,6) (by decide)
  have h5_11:a 3≠a 8:=(show a 3≠a 8 from fun h=>(hn (3,7) (by decide)) (h.trans s11))
  have h5_12:a 3≠b 8:=hn (3,8) (by decide)
  have h5_13:a 3≠a 9:=(show a 3≠a 9 from fun h=>(hn (3,9) (by decide)) (h.trans s13))
  have h6_7:a 4≠a 5:=(show a 4≠a 5 from fun h=>(hn (4,5) (by decide)) (h.trans s7))
  have h6_11:a 4≠a 8:=(show a 4≠a 8 from fun h=>(hn (4,7) (by decide)) (h.trans s11))
  have h6_13:a 4≠a 9:=(show a 4≠a 9 from fun h=>(hn (4,9) (by decide)) (h.trans s13))
  have h7_12:a 5≠b 8:=hn (5,8) (by decide)
  have h7_13:a 5≠a 9:=(show a 5≠a 9 from fun h=>(hn (5,9) (by decide)) (h.trans s13))
  have h8_13:a 6≠a 9:=(show a 6≠a 9 from fun h=>(hn (6,9) (by decide)) (h.trans s13))
  have h9_10:a 7≠b 6:=hn (7,6) (by decide)
  have h9_13:a 7≠a 9:=(show a 7≠a 9 from fun h=>(hn (7,9) (by decide)) (h.trans s13))
  have h10_13:b 6≠a 9:=Ne.symm (hn (9,6) (by decide))
  have h11_13:a 8≠a 9:=(show a 8≠a 9 from fun h=>(hn (8,9) (by decide)) (h.trans s13))
  have h12_13:b 8≠a 9:=Ne.symm (hn (9,8) (by decide))
  have cf (t:O):t=b 0 ∨ t=a 1 ∨ t=a 6 ∨ t=a 9:=four_colors (b 0) (a 1) (a 6) (a 9) t h0_2 h0_8 h0_13 h2_8 h2_13 h8_13
  rcases cf (a 8) with t11|t11|t11|t11
  · exact (Ne.symm h0_11) t11
  · rcases cf (a 3) with t5|t5|t5|t5
    · exact (Ne.symm h0_5) t5
    · exact h5_11 (t5.trans t11.symm)
    · rcases cf (a 2) with t3|t3|t3|t3
      · rcases cf (a 0) with t1|t1|t1|t1
        · exact h1_3 (t1.trans t3.symm)
        · rcases cf (b 8) with t12|t12|t12|t12
          · rcases cf (b 6) with t10|t10|t10|t10
            · exact (Ne.symm h3_10) (t10.trans t3.symm)
            · rcases cf (a 5) with t7|t7|t7|t7
              · exact h7_12 (t7.trans t12.symm)
              · exact (Ne.symm h2_7) t7
              · rcases cf (a 4) with t6|t6|t6|t6
                · exact (Ne.symm h3_6) (t6.trans t3.symm)
                · exact h6_11 (t6.trans t11.symm)
                · exact h6_7 (t6.trans t7.symm)
                · exact h6_13 t6
              · exact h7_13 t7
            · exact (Ne.symm h5_10) (t10.trans t5.symm)
            · exact h10_13 t10
          · exact (Ne.symm h1_12) (t12.trans t1.symm)
          · exact (Ne.symm h5_12) (t12.trans t5.symm)
          · exact h12_13 t12
        · exact h1_8 t1
        · exact h1_13 t1
      · rcases cf (a 0) with t1|t1|t1|t1
        · rcases cf (b 8) with t12|t12|t12|t12
          · exact (Ne.symm h1_12) (t12.trans t1.symm)
          · rcases cf (b 6) with t10|t10|t10|t10
            · rcases cf (a 7) with t9|t9|t9|t9
              · exact h9_10 (t9.trans t10.symm)
              · exact (Ne.symm h2_9) t9
              · rcases cf (b 4) with t4|t4|t4|t4
                · exact (Ne.symm h1_4) (t4.trans t1.symm)
                · exact h4_11 (t4.trans t11.symm)
                · exact h4_9 (t4.trans t9.symm)
                · exact h4_13 t4
              · exact h9_13 t9
            · exact (Ne.symm h3_10) (t10.trans t3.symm)
            · exact (Ne.symm h5_10) (t10.trans t5.symm)
            · exact h10_13 t10
          · exact (Ne.symm h5_12) (t12.trans t5.symm)
          · exact h12_13 t12
        · exact h1_3 (t1.trans t3.symm)
        · exact h1_8 t1
        · exact h1_13 t1
      · exact h3_8 t3
      · exact h3_13 t3
    · exact h5_13 t5
  · rcases cf (a 3) with t5|t5|t5|t5
    · exact (Ne.symm h0_5) t5
    · rcases cf (a 2) with t3|t3|t3|t3
      · rcases cf (a 0) with t1|t1|t1|t1
        · exact h1_3 (t1.trans t3.symm)
        · rcases cf (b 6) with t10|t10|t10|t10
          · exact (Ne.symm h3_10) (t10.trans t3.symm)
          · exact (Ne.symm h5_10) (t10.trans t5.symm)
          · rcases cf (a 7) with t9|t9|t9|t9
            · rcases cf (b 4) with t4|t4|t4|t4
              · exact h4_9 (t4.trans t9.symm)
              · exact (Ne.symm h1_4) (t4.trans t1.symm)
              · exact h4_11 (t4.trans t11.symm)
              · exact h4_13 t4
            · exact (Ne.symm h2_9) t9
            · exact h9_10 (t9.trans t10.symm)
            · exact h9_13 t9
          · exact h10_13 t10
        · exact h1_8 t1
        · exact h1_13 t1
      · rcases cf (a 0) with t1|t1|t1|t1
        · rcases cf (b 8) with t12|t12|t12|t12
          · exact (Ne.symm h1_12) (t12.trans t1.symm)
          · exact (Ne.symm h5_12) (t12.trans t5.symm)
          · rcases cf (a 5) with t7|t7|t7|t7
            · rcases cf (a 4) with t6|t6|t6|t6
              · exact h6_7 (t6.trans t7.symm)
              · exact (Ne.symm h3_6) (t6.trans t3.symm)
              · exact h6_11 (t6.trans t11.symm)
              · exact h6_13 t6
            · exact (Ne.symm h2_7) t7
            · exact h7_12 (t7.trans t12.symm)
            · exact h7_13 t7
          · exact h12_13 t12
        · exact h1_3 (t1.trans t3.symm)
        · exact h1_8 t1
        · exact h1_13 t1
      · exact h3_8 t3
      · exact h3_13 t3
    · exact h5_11 (t5.trans t11.symm)
    · exact h5_13 t5
  · exact h11_13 t11

theorem classical_bound (a b:I→O):score (det a b)≤5:=by
  have h:loss a b≠0:=by
    intro h
    have hp:miss a b pos=0:=by unfold loss at h;omega
    have hn:hits a b neg=0:=by unfold loss at h;omega
    exact noPerfect a b (miss0 _ _ _ hp) (hit0 _ _ _ hn)
  have hh:1≤loss a b:=by omega
  have hh':(1:ℝ)≤(loss a b:ℝ):=by exact_mod_cast hh
  rw [score_det];linarith
theorem upper (z:I→I→ℝ)(hz:∀i j,0≤z i j)(ho:∀i j,z i j≤1):score z≤6:=by
  have pr (T:List Cell):(T.map (fun e=>z e.1 e.2)).sum≤(T.length:ℝ):=by
    induction T with
    | nil=>simp
    | cons e l h=>simp;linarith [ho e.1 e.2]
  have nr (T:List Cell):0≤(T.map (fun e=>z e.1 e.2)).sum:=by
    induction T with
    | nil=>simp
    | cons e l h=>simp;linarith [hz e.1 e.2]
  have h:=pr pos;have o:=nr neg;have len:pos.length=6:=by decide
  rw[len] at h;norm_num at h
  unfold score;linarith
#print axioms classical_bound
#print axioms upper
end HLSmells
