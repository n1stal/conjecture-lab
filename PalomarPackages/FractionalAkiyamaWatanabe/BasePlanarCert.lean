module
public import BaseModel
public import PlanarGeom
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace FractionalForest
namespace BaseDrawing

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

abbrev IPoint := ℤ × ℤ

def coords : BaseVertex → IPoint :=
 ![(242945,62555),(242871,62240),(999976,18),(243227,62320),
   (246304,63139),(254709,53692),(239048,61316),(260379,64772),
   (244786,74448),(243255,62040),(433382,77204),(-7,-33)]

def orientZ (a b c : BaseVertex) : ℤ :=
  ((coords b).1-(coords a).1)*((coords c).2-(coords a).2) -
  ((coords b).2-(coords a).2)*((coords c).1-(coords a).1)

def realCoords (v : BaseVertex) : RPoint := ((coords v).1,(coords v).2)

theorem orient_cast (a b c : BaseVertex) :
    rOrient (realCoords a) (realCoords b) (realCoords c) = (orientZ a b c : ℝ) := by
  simp [rOrient, orientZ, realCoords]

theorem orientZ_swap (a b c : BaseVertex) : orientZ b a c = - orientZ a b c := by
  unfold orientZ
  ring

theorem coords_inj_cert : ∀ a b : BaseVertex, coords a = coords b → a=b := by decide +kernel

def vertTest (e : BaseVertex×BaseVertex) (c : BaseVertex) : Bool :=
  decide (c=e.1 ∨ c=e.2 ∨ orientZ e.1 e.2 c ≠ 0)

def pairTest (e f : BaseVertex×BaseVertex) : Bool :=
  decide (f.1=e.1 ∨ f.1=e.2 ∨ f.2=e.1 ∨ f.2=e.2 ∨
    0 < orientZ e.1 e.2 f.1 * orientZ e.1 e.2 f.2 ∨
    0 < orientZ f.1 f.2 e.1 * orientZ f.1 f.2 e.2)

def allVerts : List BaseVertex := List.ofFn id

theorem vert_cert : baseEdges.all (fun e=>allVerts.all (vertTest e))=true := by decide +kernel
theorem pair_cert : baseEdges.all (fun e=>baseEdges.all (pairTest e))=true := by decide +kernel

theorem allVerts_mem (v : BaseVertex) : v ∈ allVerts := by
  unfold allVerts
  exact List.mem_ofFn.mpr ⟨v,rfl⟩

theorem oriented_vert {a b c : BaseVertex} (h : (a,b)∈baseEdges)
    (ha:c≠a) (hb:c≠b) : orientZ a b c ≠ 0 := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp vert_cert _ h) c (allVerts_mem c)
  change decide (c=a ∨ c=b ∨ orientZ a b c ≠ 0)=true at hh
  exact ((of_decide_eq_true hh).resolve_left ha).resolve_left hb

theorem oriented_pair {a b c d : BaseVertex} (hab : (a,b)∈baseEdges) (hcd : (c,d)∈baseEdges)
    (ha:c≠a) (hb:c≠b) (hc:d≠a) (hd:d≠b) :
    0 < orientZ a b c * orientZ a b d ∨
    0 < orientZ c d a * orientZ c d b := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp pair_cert _ hab) _ hcd
  change decide (c=a ∨ c=b ∨ d=a ∨ d=b ∨
    0 < orientZ a b c * orientZ a b d ∨ 0 < orientZ c d a * orientZ c d b)=true at hh
  exact ((((of_decide_eq_true hh).resolve_left ha).resolve_left hb).resolve_left hc).resolve_left hd

theorem vert_separation_Z (a b c:BaseVertex) (hab:baseGraph.Adj a b) (ha:c≠a) (hb:c≠b) :
    orientZ a b c≠0 := by
  change a≠b ∧ ((a,b)∈baseEdges ∨ (b,a)∈baseEdges) at hab
  rcases hab.2 with hab|hba
  · exact oriented_vert hab ha hb
  · rw [orientZ_swap b a c]
    exact neg_ne_zero.mpr (oriented_vert hba hb ha)

theorem edge_separation_Z (a b c d:BaseVertex) (hab:baseGraph.Adj a b) (hcd:baseGraph.Adj c d)
    (ha:c≠a) (hb:c≠b) (hc:d≠a) (hd:d≠b) :
    0 < orientZ a b c * orientZ a b d ∨
    0 < orientZ c d a * orientZ c d b := by
  change a≠b ∧ ((a,b)∈baseEdges ∨ (b,a)∈baseEdges) at hab
  change c≠d ∧ ((c,d)∈baseEdges ∨ (d,c)∈baseEdges) at hcd
  rcases hab.2 with hab|hba <;> rcases hcd.2 with hcd|hdc
  · exact oriented_pair hab hcd ha hb hc hd
  · have h:=oriented_pair hab hdc hc hd ha hb
    rcases h with h|h
    · left; simpa [mul_comm] using h
    · right; rw [orientZ_swap c d a,orientZ_swap c d b,neg_mul_neg] at h
      exact h
  · have h:=oriented_pair hba hcd hb ha hd hc
    rcases h with h|h
    · left; rw [orientZ_swap a b c,orientZ_swap a b d,neg_mul_neg] at h
      exact h
    · right; simpa [mul_comm] using h
  · have h:=oriented_pair hba hdc hd hc hb ha
    rcases h with h|h
    · left; rw [orientZ_swap a b c,orientZ_swap a b d,neg_mul_neg] at h
      simpa [mul_comm] using h
    · right; rw [orientZ_swap c d a,orientZ_swap c d b,neg_mul_neg] at h
      simpa [mul_comm] using h

theorem baseGraph_planar : StraightLinePlanar baseGraph := by
  apply planar_of_orient baseGraph realCoords
  · intro a b h
    apply coords_inj_cert
    apply Prod.ext
    · have hh := congrArg Prod.fst h
      change ((coords a).1 : ℝ) = ((coords b).1 : ℝ) at hh
      exact_mod_cast hh
    · have hh := congrArg Prod.snd h
      change ((coords a).2 : ℝ) = ((coords b).2 : ℝ) at hh
      exact_mod_cast hh
  · intro a b c hab ha hb
    rw [orient_cast]
    exact_mod_cast vert_separation_Z a b c hab ha hb
  · intro a b c d hab hcd ha hb hc hd
    simp only [orient_cast]
    rcases edge_separation_Z a b c d hab hcd ha hb hc hd with h|h
    · left; exact_mod_cast h
    · right; exact_mod_cast h

end BaseDrawing

theorem baseGraph_planar : StraightLinePlanar baseGraph := BaseDrawing.baseGraph_planar
#print axioms baseGraph_planar
end FractionalForest
