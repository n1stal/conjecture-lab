module
public import FSSDiameterFinsets

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped BigOperators Classical
variable {α:Type*} [DecidableEq α]

def sxor (A B:Finset α):Finset α:=(A\B)∪(B\A)

@[simp] theorem mem_sxor {A B:Finset α} {x:α} :
    x∈sxor A B ↔ (x∈A∧x∉B)∨(x∈B∧x∉A) := by simp [sxor]

theorem sxor_comm (A B:Finset α) : sxor A B=sxor B A := by
  ext x; simp only [mem_sxor]; tauto

theorem sxor_cancel (A B:Finset α) : sxor A (sxor A B)=B := by
  ext x; simp only [mem_sxor]; tauto

theorem sxor_both (C A B:Finset α) : sxor (sxor C A) (sxor C B)=sxor A B := by
  ext x; simp only [mem_sxor]; tauto

theorem sxor_assoc (A B C:Finset α) : sxor (sxor A B) C=sxor A (sxor B C) := by
  ext x; simp only [mem_sxor]; tauto

theorem sxor_subset {A B S:Finset α}(hA:A⊆S)(hB:B⊆S):sxor A B⊆S := by
  intro x hx
  rcases mem_sxor.mp hx with h|h
  · exact hA h.1
  · exact hB h.1

theorem sdist_eq_card (A B:Finset α):SDist A B=(sxor A B).card:=rfl

theorem sdist_comm (A B:Finset α):SDist A B=SDist B A:=by
  simp only [sdist_eq_card,sxor_comm A B]

theorem sdist_translate (C A B:Finset α):
    SDist (sxor C A) (sxor C B)=SDist A B:=by rw [sdist_eq_card,sxor_both,sdist_eq_card]

@[simp] theorem sxor_self (A:Finset α):sxor A A=∅:=by ext x; simp
@[simp] theorem sxor_empty (A:Finset α):sxor A ∅=A:=by ext x; simp
@[simp] theorem sxor_empty_left (A:Finset α):sxor (∅:Finset α) A=A:=by rw [sxor_comm,sxor_empty]

@[simp] theorem sdist_empty (A:Finset α):SDist A ∅=A.card:=by simp [sdist_eq_card]
@[simp] theorem sdist_self (A:Finset α):SDist A A=0:=by simp [sdist_eq_card]

theorem sdist_disjoint {A B:Finset α}(h:Disjoint A B):SDist A B=A.card+B.card:=by
  have he:sxor A B=A∪B:=by
    ext x
    simp only [mem_sxor,mem_union]
    have hn : ¬(x∈A∧x∈B):=fun hx=>disjoint_left.mp h hx.1 hx.2
    tauto
  rw [sdist_eq_card,he,card_union_of_disjoint h]

theorem sdist_card_formula (A B:Finset α):
    SDist A B+2*(A∩B).card=A.card+B.card:=by
  have h1:Disjoint (A\B) (B\A):=disjoint_left.mpr (fun x hA hB=>(mem_sdiff.mp hA).2 (mem_sdiff.mp hB).1)
  have h2:Disjoint (A\B) (A∩B):=disjoint_left.mpr (fun x hA hB=>(mem_sdiff.mp hA).2 (mem_inter.mp hB).2)
  have h3:Disjoint (B\A) (A∩B):=disjoint_left.mpr (fun x hA hB=>(mem_sdiff.mp hA).2 (mem_inter.mp hB).1)
  have e2:(A\B)∪(A∩B)=A:=by ext x; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have e3:(B\A)∪(A∩B)=B:=by ext x; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have p2:=card_union_of_disjoint h2
  have p3:=card_union_of_disjoint h3
  rw [e2] at p2
  rw [e3] at p3
  rw [SDist,card_union_of_disjoint h1]
  omega

theorem sdist_split (z:α)(A B:Finset α):
    SDist A B=SDist (A.erase z) (B.erase z)+
      (if (z∈A ↔ z∈B) then 0 else 1) := by
  classical
  have he:sxor (A.erase z) (B.erase z)=(sxor A B).erase z:=by
    ext x
    simp only [mem_sxor,mem_erase]
    tauto
  rw [sdist_eq_card,sdist_eq_card,he]
  by_cases h:z∈A↔z∈B
  · have hn:z∉sxor A B:=by simp only [mem_sxor]; tauto
    simp [h]
  · have hm:z∈sxor A B:=by simp only [mem_sxor]; tauto
    have hp:0<(sxor A B).card:=card_pos.mpr ⟨z,hm⟩
    rw [ite_eq_right h,card_erase_of_mem hm]
    omega

def Ball (S:Finset α)(r:ℕ)(C:Finset α):Finset (Finset α):=
  S.powerset.filter (fun A=> SDist A C≤r)

@[simp] theorem mem_ball {S C A:Finset α}{r:ℕ} :
    A∈Ball S r C↔A⊆S∧SDist A C≤r:=by simp [Ball]

theorem ball_translate {S C:Finset α}(hC:C⊆S)(r:ℕ):
    Ball S r C=(LowBall S r).image (sxor C) := by
  ext A
  constructor
  · intro hA
    obtain ⟨hS,hr⟩:=mem_ball.mp hA
    refine mem_image.mpr ⟨sxor C A,mem_lowBall.mpr ⟨sxor_subset hC hS,?_⟩,sxor_cancel _ _⟩
    rw [←sdist_eq_card,sdist_comm]
    exact hr
  · intro h
    obtain ⟨B,hB,rfl⟩:=mem_image.mp h
    obtain ⟨hS,hc⟩:=mem_lowBall.mp hB
    refine mem_ball.mpr ⟨sxor_subset hC hS,?_⟩
    calc
      SDist (sxor C B) C=SDist (sxor C B) (sxor C ∅):=by rw [sxor_empty]
      _=B.card:=by rw [sdist_translate,sdist_empty]
      _≤r:=hc

theorem ball_card {S C:Finset α}(hC:C⊆S)(r:ℕ):
    (Ball S r C).card=(LowBall S r).card:=by
  rw [ball_translate hC,card_image_of_injOn]
  intro A hA B hB e
  have he:=congrArg (sxor C) e
  simpa only [sxor_cancel] using he

theorem ball_zero (S:Finset α)(r:ℕ):Ball S r ∅=LowBall S r:=by ext A; simp

/-- The native distance-preserving Boolean-word-to-finset equivalence. -/
noncomputable def ones {α:Type*}[Fintype α](a:α→Bool):Finset α :=
  univ.filter (fun x=>a x=true)

@[simp] theorem mem_ones {α:Type*}[Fintype α][DecidableEq α] {a:α→Bool}{x:α}:
    x∈ones a ↔ a x=true:=by simp [ones]

theorem ones_injective {α:Type*}[Fintype α][DecidableEq α]:Function.Injective (ones (α:=α)):=by
  intro a b h
  funext x
  have he:=congrArg (fun A:Finset α=>x∈A) h
  simp only [mem_ones] at he
  cases ha:a x <;> cases hb:b x <;> simp_all

noncomputable def indicator (A:Finset α):α→Bool:=fun x=>decide (x∈A)

@[simp] theorem ones_indicator [Fintype α](A:Finset α):ones (indicator A)=A:=by
  ext x; simp [indicator]

theorem indicator_ones [Fintype α](a:α→Bool):indicator (ones a)=a:=by
  apply ones_injective
  simp

end FSS1986.DiameterProof

namespace FSS1986
open Finset
open scoped BigOperators Classical

noncomputable def cubeDist {l:ℕ}(a b:Fin l→Bool):ℕ:=
  (univ.filter (fun i=>a i≠b i)).card

def CubeDiam {l:ℕ}(s:ℕ)(A:Finset (Fin l→Bool)):Prop :=
  ∀a∈A,∀b∈A,cubeDist a b≤s

def diamBallCard (l r:ℕ):ℕ:=∑i∈range (r+1),l.choose i

theorem cubeDist_ones {l:ℕ}(a b:Fin l→Bool):
    cubeDist a b=DiameterProof.SDist (DiameterProof.ones a) (DiameterProof.ones b):=by
  rw [cubeDist,DiameterProof.sdist_eq_card]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,DiameterProof.mem_sxor,DiameterProof.mem_ones]
  cases a i <;> cases b i <;> simp

theorem cube_ball_card {l:ℕ}(r:ℕ)(c:Fin l→Bool):
    (univ.filter (fun a:Fin l→Bool=>cubeDist a c≤r)).card=diamBallCard l r:=by
  classical
  let F:=univ.filter (fun a:Fin l→Bool=>cubeDist a c≤r)
  have he:F.image DiameterProof.ones=DiameterProof.Ball univ r (DiameterProof.ones c):=by
    ext A
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩:=mem_image.mp h
      exact DiameterProof.mem_ball.mpr ⟨subset_univ _,by rw [←cubeDist_ones]; exact (mem_filter.mp ha).2⟩
    · intro h
      refine mem_image.mpr ⟨DiameterProof.indicator A,mem_filter.mpr ⟨mem_univ _,?_⟩,
        DiameterProof.ones_indicator A⟩
      rw [cubeDist_ones,DiameterProof.ones_indicator]
      exact (DiameterProof.mem_ball.mp h).2
  change F.card=_
  rw [show F.card=(F.image DiameterProof.ones).card by
      symm; exact card_image_of_injective _ DiameterProof.ones_injective,
    he,DiameterProof.ball_card (subset_univ _),DiameterProof.lowBall_card]
  simp [diamBallCard]

end FSS1986
