module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section

set_option linter.unusedSectionVars false
open Finset
namespace GridCayley
universe u
abbrev Point := ℤ×ℤ

def grid (r : ℕ) : Finset Point := (Finset.Ico (0:ℤ) (r:ℤ)).product (Finset.Ico 0 (r:ℤ))

def Adj (u v : Point) : Prop :=
  (v.1=u.1+1 ∧ v.2=u.2) ∨ (v.1=u.1-1 ∧ v.2=u.2) ∨
  (v.1=u.1 ∧ v.2=u.2+1) ∨ (v.1=u.1 ∧ v.2=u.2-1)

def Inner (r : ℕ) (v : Point) : Prop :=
  0<v.1 ∧ v.1+1<(r:ℤ) ∧ 0<v.2 ∧ v.2+1<(r:ℤ)

def around (v : Point) (i : Fin 4) : Point :=
  match i with
  | 0 => (v.1+1,v.2)
  | 1 => (v.1-1,v.2)
  | 2 => (v.1,v.2+1)
  | 3 => (v.1,v.2-1)

def opp (i:Fin 4) : Fin 4 :=
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

theorem mem_grid {r:ℕ} {v:Point} :
    v∈grid r ↔ 0≤v.1 ∧ v.1<(r:ℤ) ∧ 0≤v.2 ∧ v.2<(r:ℤ) := by
  simp [grid,Finset.mem_product,Finset.mem_Ico,and_assoc]

theorem card_grid (r:ℕ) : (grid r).card=r*r := by
  simp [grid,Int.card_Ico]

theorem inner_mem {r:ℕ} {v:Point} (hv:Inner r v) : v∈grid r := by
  rw [mem_grid]
  unfold Inner at hv
  omega

theorem around_mem {r:ℕ} {v:Point} (hv:Inner r v) (i:Fin 4) : around v i∈grid r := by
  rw [mem_grid]
  unfold Inner at hv
  fin_cases i <;> simp [around] <;> omega

theorem around_adj (v:Point) (i:Fin 4) : Adj v (around v i) := by
  fin_cases i <;> simp [Adj,around]

theorem around_inj (v:Point) : Function.Injective (around v) := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp [around,Prod.mk.injEq] at he ⊢ <;> omega

theorem opp_ne (i:Fin 4) : opp i≠i := by fin_cases i <;> decide

theorem around_opp_common (v p:Point) (i:Fin 4)
    (h₁:Adj (around v i) p) (h₂:Adj (around v (opp i)) p) : p=v := by
  fin_cases i <;> simp [around,opp,Adj,Prod.ext_iff] at h₁ h₂ ⊢ <;> omega

theorem around_common_unique (v p q:Point) (i j:Fin 4) (hij:i≠j)
    (hp₁:Adj (around v i) p) (hp₂:Adj (around v j) p)
    (hq₁:Adj (around v i) q) (hq₂:Adj (around v j) q)
    (hp:p≠v) (hq:q≠v) : p=q := by
  fin_cases i <;> fin_cases j <;>
    simp [around,Adj,Prod.ext_iff] at hij hp₁ hp₂ hq₁ hq₂ hp hq ⊢ <;> omega

theorem center_inner {r:ℕ} (hr:5≤r) : Inner r (2,2) := by unfold Inner; norm_num; omega

theorem center_around_inner {r:ℕ} (hr:5≤r) (i:Fin 4) : Inner r (around (2,2) i) := by
  fin_cases i <;> simp [around,Inner] <;> omega

theorem adj_symm {u v:Point} (h:Adj u v) : Adj v u := by
  unfold Adj at *
  omega

theorem adj_ne {u v:Point} (h:Adj u v) : u≠v := by
  intro he
  subst v
  unfold Adj at h
  omega

variable {Γ:Type u} [hGroup:AddCommGroup Γ] [hEq:DecidableEq Γ]

structure Embeds (r:ℕ) (S:Finset Γ) (f:Point→Γ) : Prop where
  inj : Set.InjOn f ↑(grid r)
  adj : ∀ u∈grid r, ∀ v∈grid r, f v-f u∈S ↔ Adj u v
  sym : ∀ s∈S, -s∈S
  zero : 0 ∉ S

theorem label_around_inj {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    {v:Point} (hv:Inner r v) :
    Function.Injective (fun i:Fin 4 => f (around v i)-f v) := by
  intro i j h
  apply around_inj v
  apply E.inj (around_mem hv i) (around_mem hv j)
  exact sub_left_inj.mp h

theorem label_around_mem {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    {v:Point} (hv:Inner r v) (i:Fin 4) : f (around v i)-f v∈S :=
  (E.adj v (inner_mem hv) _ (around_mem hv i)).mpr (around_adj v i)

theorem degree_at_least_four {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    {v:Point} (hv:Inner r v) : 4≤S.card := by
  let T := Finset.univ.image (fun i:Fin 4 => f (around v i)-f v)
  have hc : T.card=4 := by rw [Finset.card_image_of_injective _ (label_around_inj E hv)]; simp
  have hTS : T⊆S := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact label_around_mem E hv i
  rw [←hc]
  exact Finset.card_le_card hTS

theorem saturated {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hd:S.card=4) {v:Point} (hv:Inner r v) (s:Γ) (hs:s∈S) :
    ∃ i:Fin 4, f (around v i)-f v=s := by
  let T := Finset.univ.image (fun i:Fin 4 => f (around v i)-f v)
  have hc : T.card=4 := by rw [Finset.card_image_of_injective _ (label_around_inj E hv)]; simp
  have hTS : T⊆S := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact label_around_mem E hv i
  have he : T=S := Finset.eq_of_subset_of_card_le hTS (by omega)
  have hmem : s∈T := by rwa [he]
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i,hi⟩

end GridCayley

