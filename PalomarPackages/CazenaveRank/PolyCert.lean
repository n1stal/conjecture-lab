module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Basic
@[expose] public section

namespace CazenaveRank.PolyCert
def K : ℕ := 100000
def S : ℕ := 10000000
def lower : Array ℕ := #[0, 100000, 70710, 57735, 50000, 44721, 40824, 37796, 35355, 33333, 31622, 30151, 28867, 27735, 26726, 25819, 25000, 24253, 23570, 22941, 22360, 21821, 21320, 20851, 20412, 20000, 19611, 19245, 18898, 18569, 18257, 17960, 17677, 17407, 17149, 16903, 16666, 16439, 16222, 16012, 15811, 15617, 15430, 15249, 15075, 14907, 14744, 14586, 14433, 14285, 14142, 14002, 13867, 13736, 13608]
def hub : Array ℕ := #[0, 100000, 95710, 91068, 87500, 84721, 82490, 80653, 79105, 77777, 76622, 75605, 74700, 73888, 73154, 72485, 71875, 71311, 70792, 70309, 69860, 69440, 69047, 68677, 68328, 68000, 67687, 67393, 67112, 66844, 66590, 66347, 66114, 65891, 65678, 65474, 65277, 65087, 64906, 64729, 64561, 64397, 64239, 64086, 63938, 63795, 63657, 63522, 63391, 63264, 63142, 63021, 62905, 62792, 62682]
def bound : Array ℕ := #[0, 99990, 95322, 89803, 85268, 81555, 78453, 75812, 73522, 71510, 69719, 68112, 66656, 65328, 64108, 62981, 61939, 60966, 60057, 59204, 58401, 57644, 56929, 56249, 55603, 54990, 54402, 53843, 53307, 52792, 52299, 51825, 51369, 50930, 50506, 50099, 49703, 49320, 48952, 48593, 48246, 47909, 47582, 47264, 46956, 46656, 46363, 46078, 45800, 45530, 45267, 45009, 44758, 44513, 44273]
def root : Array ℕ := #[0, 9999500, 11809675, 12944632, 13786833, 14462423, 15029449, 15519916, 15953040, 16341891, 16695020, 17018814, 17318537, 17597149, 17857997, 18103453, 18335076, 18554818, 18763360, 18962563, 19152739, 19335146, 19509967, 19678339, 19840314, 19996923, 20148117, 20294271, 20436253, 20573648, 20707087, 20836918, 20963279, 21086363, 21206064, 21322691, 21436943, 21548141, 21656705, 21763524, 21867155, 21968938, 22068658, 22166953, 22262774, 22356365, 22448440, 22539277, 22628304, 22715803, 22801185, 22886273, 22968984, 23050178, 23130774]

def rowsOK (D : ℕ) : Bool :=
  let a := lower[D]!
  let b := bound[D]!
  let t := root[D]!
  let p : ℤ := (a:ℤ)*t^3-(b:ℤ)*t^2*S-(a:ℤ)*t*S^2+(K:ℤ)*S^3
  let q : ℤ := 3*(a:ℤ)*t^2-2*(b:ℤ)*t*S-(a:ℤ)*S^2
  (a^2*D ≤ K^2) && (t≤25*S) &&
  (2*a*t≥b*S) && (25*(S:ℤ)*q≤p) && (-25*(S:ℤ)*q≤p) &&
  (2*D*hub[D]!≤(D-1)*K+2*D*a) && (bound[D]!≤hub[D]!)
def upper : Array ℕ := #[1, 100001, 141422, 173206, 200001, 223607, 244949, 264576, 282843, 300001, 316228, 331663, 346411, 360556, 374166, 387299, 400001, 412311, 424265, 435890, 447214, 458258, 469042, 479584, 489898, 500001, 509902, 519616, 529151, 538517, 547723, 556777, 565686, 574457, 583096, 591608, 600001, 608277, 616442, 624500, 632456, 640313, 648075, 655744, 663325, 670821, 678233, 685566, 692821, 700001, 707107, 714143, 721111, 728011, 734847]
def threshold (r : ℕ) : ℕ := 3*(upper[r]!)+2*K-3*141421
def base (r n D : ℕ) : ℕ := r*bound[D]!+(n-r)*lower[D]!
def gain (r n D : ℕ) : ℕ :=
  if n=r then 2*(hub[D]!-bound[D]!)
  else min (2*(hub[D]!-bound[D]!)) (K-lower[D]!)
def safe (r n : ℕ) : Bool :=
  ((base r n (n-2) ≥ threshold r) &&
    ((base r n (n-1) + gain r n (n-1) ≥ threshold r) ||
      (r=n && r≤9)))
def scalarOK (r : ℕ) : Bool :=
  (List.range (55-max 3 r)).all (fun i => safe r (max 3 r+i))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows_verified : (List.range 54).all (fun i => rowsOK (i+1)) = true := by decide
#print axioms rows_verified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper_verified : (List.range 55).all (fun i => upper[i]!^2 ≥ K^2*i) = true := by decide
#print axioms upper_verified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_verified : (List.range 53).all (fun i => scalarOK (i+2)) = true := by decide
#print axioms scalar_verified
theorem rowOK (D : ℕ) (h1 : 1≤D) (h2 : D≤54) : rowsOK D = true := by
  have hm : D-1 ∈ List.range 54 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp rows_verified (D-1) hm
  simpa [Nat.sub_add_cancel h1] using h

theorem upOK (r : ℕ) (hr : r≤54) : upper[r]!^2 ≥ K^2*r := by
  have hmem : r∈List.range 55 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp upper_verified r hmem
  exact of_decide_eq_true h

theorem safeOK (r n : ℕ) (hr2 : 2≤r) (hrn : r≤n) (hn3 : 3≤n) (hn54 : n≤54) :
    safe r n = true := by
  have hm : r-2∈List.range 53 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp scalar_verified (r-2) hm
  have hr : r-2+2=r := Nat.sub_add_cancel hr2
  rw [hr] at h
  have hm' : n-max 3 r ∈ List.range (55-max 3 r) := List.mem_range.mpr (by omega)
  have h' := List.all_eq_true.mp h (n-max 3 r) hm'
  have he : max 3 r + (n-max 3 r)=n := by omega
  simpa [he] using h'
end CazenaveRank.PolyCert

