import Conjectures.Erdos.P20.Compare
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.LinearAlgebraSpectralBooks
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-
SPDX-License-Identifier: Apache-2.0
See https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: selected the indicated source lemmas and grouped them, narrowed
dependencies, and ported to 4.36. The planar spectrum is constructed here
from the arithmetic tensor geometry theorem, not from the circuit route.
-/

-- OAI.Combinatorics.Sunflower.Planar
section
noncomputable section
open scoped Classical Pointwise
open OAI.LinearAlgebra.SpectralBooks

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Planar

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] theorem xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_one (x y : ℝ) : xy x y 1 = y := rfl

@[simp] theorem xy_eq_iff {x y x' y' : ℝ} : xy x y = xy x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : Plane ↦ p 0) h, congrArg (fun p : Plane ↦ p 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem xy_add (x y u v : ℝ) : xy x y + xy u v = xy (x+u) (y+v) := by
  ext i
  fin_cases i <;> rfl

theorem dist_xy (x y u v : ℝ) :
    dist (xy x y) (xy u v) = Real.sqrt ((x-u)^2 + (y-v)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

@[simp] theorem dist_xy_horiz (x u y : ℝ) : dist (xy x y) (xy u y) = |x-u| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

@[simp] theorem dist_xy_vert (x y v : ℝ) : dist (xy x y) (xy x v) = |y-v| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

def rectangle (a b c d : ℝ) : Finset Plane := {xy a c, xy a d, xy b c, xy b d}

theorem rectangle_nonempty (a b c d : ℝ) : (rectangle a b c d).Nonempty :=
  Finset.insert_nonempty _ _

theorem meanWidth_congr {S T : Finset Plane} (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth S hS = meanWidth T hT := by subst T; rfl

theorem meanWidth_rectangle (a b c d : ℝ) :
    meanWidth (rectangle a b c d) (rectangle_nonempty ..) = |a-b| + |c-d| := by
  let : DecidableEq Plane := Classical.decEq _
  let H : Finset Plane := {xy a 0,xy b 0}
  let V : Finset Plane := {xy 0 c,xy 0 d}
  have he : H + V = rectangle a b c d := by
    ext z
    simp only [H,V,rectangle,Finset.mem_add,Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, (rfl|rfl), y, (rfl|rfl), rfl⟩ <;> simp [xy_add]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨_,Or.inl rfl,_,Or.inl rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inl rfl,_,Or.inr rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inr rfl,_,Or.inl rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inr rfl,_,Or.inr rfl, by simp [xy_add]⟩
  have h := meanWidth_add H V (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
  have hH : H.Nonempty := Finset.insert_nonempty _ _
  have hV : V.Nonempty := Finset.insert_nonempty _ _
  refine (meanWidth_congr he.symm _ (hH.add hV)).trans ?_
  simpa only [H,V,meanWidth_pair,dist_xy_horiz,dist_xy_vert] using h

private theorem vertical_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {x a y b : ℝ}
    (ha : a ≤ y) (hb : y ≤ b) (h1 : xy x a ∈ C) (h2 : xy x b ∈ C) : xy x y ∈ C := by
  have hseg : y ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨s,t,hs,ht,hst,hy⟩ := hseg
  have h := hC h1 h2 hs ht hst
  have he : s • xy x a + t • xy x b = xy x y := by
    ext i
    fin_cases i
    · change s*x+t*x = x
      rw [← add_mul,hst,one_mul]
    · exact hy
  rwa [he] at h

private theorem horizontal_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {a x b y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (h1 : xy a y ∈ C) (h2 : xy b y ∈ C) : xy x y ∈ C := by
  have hseg : x ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hseg
  have h := hC h1 h2 hs ht hst
  have he : s • xy a y + t • xy b y = xy x y := by
    ext i
    fin_cases i
    · exact hx
    · change s*y+t*y = y
      rw [← add_mul,hst,one_mul]
  rwa [he] at h

theorem xy_mem_hull_vpair (x : ℝ) {a y b : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy x a, xy x b} : Finset Plane) : Set Plane) :=
  vertical_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

theorem xy_mem_hull_hpair {a x b : ℝ} (y : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy a y, xy b y} : Finset Plane) : Set Plane) :=
  horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

theorem xy_mem_hull_rectangle {a x b c y d : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    xy x y ∈ convexHull ℝ (rectangle a b c d : Set Plane) := by
  apply horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
  all_goals
    apply vertical_mem_of_convex (convex_convexHull ℝ _) hc hd <;>
      apply subset_convexHull ℝ _ <;> simp [rectangle]

private theorem vertical_offset_cost {y t h : ℝ} (hy : y ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hh : t ≤ |h|) :
    y + t^2/4 ≤ Real.sqrt (h^2 + y^2) := by
  apply Real.le_sqrt_of_sq_le
  have hth : t^2 ≤ h^2 := by simpa only [sq_abs] using (sq_le_sq₀ ht0 (abs_nonneg h)).2 hh
  have htt : t^2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr htt)]

theorem meanWidth_triangle_vertical_lower {a z y t : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : t ≤ |a-z|) :
    1+t^2/4 ≤ meanWidth {xy a 0,xy a 1,xy z y} (Finset.insert_nonempty _ _) := by
  rw [meanWidth_triangle, dist_xy_vert, dist_xy, dist_comm (xy z y), dist_xy]
  have h₁ := vertical_offset_cost (h := a-z) (y := 1-y) (by linarith) ht0 ht1 hz
  have h₂ := vertical_offset_cost (h := a-z) hy1 ht0 ht1 hz
  simp only [zero_sub, neg_sq, abs_neg, abs_one]
  linarith

end Planar
end Sunflower
end Combinatorics
end OAI
end
end

-- OAI.Combinatorics.Sunflower.Placement
section
noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.Combinatorics.Sunflower.Planar

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ}

def offset (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ)+1))

def spanX (n : ℕ) : ℝ := 1 + (offset n)^2/8

def height (j : Fin (n+2)) : ℝ := (j.val : ℝ) / ((n : ℝ)+1)

@[simp] theorem height_zero : height (0 : Fin (n+2)) = 0 := by simp [height]

@[simp] theorem height_top : height (Fin.last (n+1)) = 1 := by
  simp [height, show (n : ℝ) + 1 ≠ 0 by positivity]

theorem height_nonneg (j : Fin (n+2)) : 0 ≤ height j := by unfold height; positivity

theorem height_le_one (j : Fin (n+2)) : height j ≤ 1 := by
  rw [height, div_le_one (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ j.isLt

theorem height_injective : Function.Injective (@height n) := by
  intro i j h
  apply Fin.ext
  have h' := (div_left_inj' (by positivity : (n : ℝ)+1 ≠ 0)).mp h
  exact_mod_cast h'

theorem interior_injective : Function.Injective (@interior n) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [interior] using this

theorem offset_pos (n : ℕ) : 0 < offset n := by unfold offset; positivity

theorem offset_le_quarter (n : ℕ) : offset n ≤ 1/4 := by
  rw [offset, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hn : (0:ℝ) ≤ n := by positivity
  linarith

theorem one_lt_spanX (n : ℕ) : 1 < spanX n := by
  have h := sq_pos_of_pos (offset_pos n)
  unfold spanX
  linarith

theorem offset_lt_spanX (n : ℕ) : offset n < spanX n := by
  linarith [offset_le_quarter n, one_lt_spanX n]

theorem row_spacing {i j : Fin n} (hij : i < j) :
    offset n < height (interior j) - height (interior i) := by
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  simp only [offset, height, interior, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have d : 0 < (n:ℝ)+1 := by positivity
  field_simp
  linarith

def position : Site n → Plane
  | .inl j => xy 0 (height j)
  | .inr (.inl j) => xy (spanX n) (height j)
  | .inr (.inr i) => xy (offset n) (height (interior i))

@[simp] theorem position_a (j : Fin (n+2)) : position (a j) = xy 0 (height j) := rfl
@[simp] theorem position_b (j : Fin (n+2)) : position (b j) = xy (spanX n) (height j) := rfl
@[simp] theorem position_z (i : Fin n) : position (z i) = xy (offset n) (height (interior i)) := rfl

set_option maxHeartbeats 800000 in
theorem position_injective : Function.Injective (@position n) := by
  have hs : spanX n ≠ 0 := ne_of_gt (by linarith [one_lt_spanX n])
  have ht := (offset_pos n).ne'
  have hts := (offset_lt_spanX n).ne
  rintro (j|j|i) (k|k|l) h <;> simp only [position, xy_eq_iff] at h
  · exact congrArg (@a n) (height_injective h.2)
  · exact (hs h.1.symm).elim
  · exact (ht h.1.symm).elim
  · exact (hs h.1).elim
  · exact congrArg (@b n) (height_injective h.2)
  · exact (hts h.1.symm).elim
  · exact (ht h.1).elim
  · exact (hts h.1).elim
  · exact congrArg (@z n) (interior_injective (height_injective h.2))

def embedding (n : ℕ) : Site n ↪ Plane := ⟨position, position_injective⟩

@[simp] theorem coe_embedding (n : ℕ) : ⇑(embedding n) = position := rfl

def width (S : Finset (Site n)) : ℝ :=
  if h : S.Nonempty then meanWidth (S.map (embedding n)) h.map else 0

theorem width_eq (S : Finset (Site n)) (h : S.Nonempty) :
    width S = meanWidth (S.map (embedding n)) h.map := by simp [width, h]

private theorem width_of_hull {S : Finset (Site n)} {V : Finset Plane} (hV : V.Nonempty)
    (hVS : V ⊆ S.map (embedding n))
    (hh : (↑(S.map (embedding n)) : Set Plane) ⊆ convexHull ℝ (V : Set Plane)) :
    width S = meanWidth V hV := by
  have hs : S.Nonempty := Finset.map_nonempty.mp (hV.mono hVS)
  rw [width_eq _ hs]
  have h := meanWidth_union_of_subset_convexHull hV hh
  refine (meanWidth_congr ?_ _ _).trans h
  ext p
  simp only [Finset.mem_union]
  exact ⟨Or.inr, fun hp ↦ hp.elim (fun hv ↦ hVS hv) id⟩

def endsA (n : ℕ) : Finset (Site n) := {a 0, a (Fin.last (n+1))}
def endsB (n : ℕ) : Finset (Site n) := {b 0, b (Fin.last (n+1))}
def triA (i : Fin n) : Finset (Site n) := insert (z i) (endsA n)
def triB (i : Fin n) : Finset (Site n) := insert (z i) (endsB n)
def bracket (i : Fin n) : Finset (Site n) := {a (interior i), b (interior i)}
def satPair (i j : Fin n) : Finset (Site n) := {z i, z j}
def matchPair (i j : Fin n) : Finset (Site n) := {a (interior i), a (interior j)}

@[simp] theorem image_endsA (n : ℕ) : (endsA n).map (embedding n) = {xy 0 0, xy 0 1} := by
  simp [endsA]
@[simp] theorem image_endsB (n : ℕ) :
    (endsB n).map (embedding n) = {xy (spanX n) 0, xy (spanX n) 1} := by simp [endsB]

@[simp] theorem width_endsA (n : ℕ) : width (endsA n) = 1 := by
  rw [width_eq (endsA n) (Finset.insert_nonempty _ _)]
  simp [meanWidth_pair]
@[simp] theorem width_endsB (n : ℕ) : width (endsB n) = 1 := by
  rw [width_eq (endsB n) (Finset.insert_nonempty _ _)]
  simp [meanWidth_pair]

set_option maxHeartbeats 800000 in
private theorem position_in_rect (s : Site n) :
    position s ∈ convexHull ℝ (rectangle 0 (spanX n) 0 1 : Set Plane) := by
  have h := (offset_lt_spanX n).le
  have h' := (offset_pos n).le
  have hspan := h'.trans h
  rcases s with j | j | i
  · exact xy_mem_hull_rectangle le_rfl hspan (height_nonneg j) (height_le_one j)
  · exact xy_mem_hull_rectangle hspan le_rfl (height_nonneg j) (height_le_one j)
  · exact xy_mem_hull_rectangle h' h (height_nonneg (interior i)) (height_le_one (interior i))

private theorem rectangle_eq_ends (n : ℕ) :
    rectangle 0 (spanX n) 0 1 = ((endsA n ∪ endsB n).map (embedding n)) := by
  ext p
  simp only [rectangle, Finset.map_union, image_endsA, image_endsB, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  tauto

theorem width_of_corners {S : Finset (Site n)} (h : endsA n ∪ endsB n ⊆ S) :
    width S = 1 + spanX n := by
  have hsub : rectangle 0 (spanX n) 0 1 ⊆ S.map (embedding n) := by
    rw [rectangle_eq_ends]
    exact Finset.map_subset_map.mpr h
  have hh : (↑(S.map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (rectangle 0 (spanX n) 0 1 : Set Plane) := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hp
    exact position_in_rect s
  rw [width_of_hull (rectangle_nonempty ..) hsub hh, meanWidth_rectangle]
  simp [abs_of_pos (by linarith [one_lt_spanX n] : 0 < spanX n), add_comm]

@[simp] theorem width_univ (n : ℕ) : width (Finset.univ : Finset (Site n)) = 1 + spanX n :=
  width_of_corners (Finset.subset_univ _)

private theorem width_fiber_of_anchor (u : Fin (n+2) → Site n) (x : ℝ)
    (hu : ∀ j, position (u j) = xy x (height j)) :
    width (Finset.univ.image u) = 1 := by
  have he (j : Fin (n+2)) : xy x (height j) ∈ (Finset.univ.image u).map (embedding n) :=
    Finset.mem_map.mpr ⟨u j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hu _⟩
  have hsub : {xy x 0,xy x 1} ⊆ (Finset.univ.image u).map (embedding n) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [height_zero] using he 0
    · obtain rfl := Finset.mem_singleton.mp hp
      simpa only [height_top] using he (Fin.last (n+1))
  have hh : (↑((Finset.univ.image u).map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (↑({xy x 0,xy x 1} : Finset Plane) : Set Plane) := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
    change position (u j) ∈ _
    rw [hu]
    exact xy_mem_hull_vpair x (height_nonneg _) (height_le_one _)
  rw [width_of_hull (Finset.insert_nonempty _ _) hsub hh, meanWidth_pair]
  simp

@[simp] theorem width_fiber_zero (n : ℕ) : width (fiber (0 : Fin (n+2))) = 1 := by
  rw [fiber_zero]
  exact width_fiber_of_anchor a 0 position_a

@[simp] theorem width_fiber_one (n : ℕ) : width (fiber (1 : Fin (n+2))) = 1 := by
  rw [fiber_one]
  exact width_fiber_of_anchor b (spanX n) position_b

@[simp] theorem width_singleton (s : Site n) : width {s} = 0 := by
  rw [width_eq _ (Finset.singleton_nonempty _)]
  simpa using meanWidth_pair (position s) (position s)

theorem width_groups_sum (n : ℕ) : ∑ g : Fin (n+2), width (fiber g) = 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num

theorem deficit_pos (n : ℕ) :
    0 < width (Finset.univ : Finset (Site n)) - ∑ g : Fin (n+2), width (fiber g) := by
  rw [width_univ, width_groups_sum]
  linarith [one_lt_spanX n]

theorem bracket_copy (i : Fin n) :
    width (bracket i ∪ {z i}) = width (bracket i) := by
  let V := (bracket i).map (embedding n)
  have hb : (bracket i).Nonempty := Finset.insert_nonempty _ _
  have hV : V.Nonempty := hb.map
  have hV' : V =
      {xy 0 (height (interior i)), xy (spanX n) (height (interior i))} := by simp [V,bracket]
  have hh : (↑(({z i} : Finset _).map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (V : Set Plane) := by
    intro p hp
    have hp' : p = position (z i) := by simpa using hp
    rw [hp', position_z, hV']
    exact xy_mem_hull_hpair _ (offset_pos n).le (offset_lt_spanX n).le
  have hh' := meanWidth_union_of_subset_convexHull hV hh
  rw [width_eq _ (hb.mono Finset.subset_union_left), width_eq _ hb]
  refine (meanWidth_congr ?_ _ _).trans hh'
  ext p
  simp [V]

private theorem triangle_bound (u : Fin (n+2) → Site n) (x : ℝ) (i : Fin n)
    (hu : ∀ j, position (u j) = xy x (height j)) (hx : offset n ≤ |x-offset n|) :
    1 + (offset n)^2/4 ≤ width {z i, u 0, u (Fin.last (n+1))} := by
  rw [width_eq _ (Finset.insert_nonempty _ _)]
  have h := meanWidth_triangle_vertical_lower (a := x) (z := offset n)
    (height_nonneg (interior i)) (height_le_one _)
    (offset_pos n).le (by linarith [offset_le_quarter n]) hx
  refine h.trans_eq (meanWidth_congr ?_ _ _)
  ext p
  simp only [Finset.map_insert,Finset.map_singleton,coe_embedding,hu,height_zero,height_top,
    position_z,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem gap_left (i : Fin n) :
    0 < width (triA i) + width (endsB n) - width (triA i ∪ endsB n) := by
  have hh : endsA n ∪ endsB n ⊆ triA i ∪ endsB n :=
    Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [width_of_corners hh, width_endsB]
  have h := triangle_bound a 0 i position_a (by simpa using (le_abs_self (offset n)))
  change 1 + (offset n)^2/4 ≤ width (triA i) at h
  unfold spanX
  nlinarith [sq_pos_of_pos (offset_pos n)]

theorem gap_right (i : Fin n) :
    0 < width (triB i) + width (endsA n) - width (triB i ∪ endsA n) := by
  have hh : endsA n ∪ endsB n ⊆ triB i ∪ endsA n := by
    rw [Finset.union_comm]
    exact Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [width_of_corners hh, width_endsA]
  have hx : offset n ≤ |spanX n - offset n| := by
    rw [abs_of_pos (sub_pos.mpr (offset_lt_spanX n))]
    linarith [one_lt_spanX n, offset_le_quarter n]
  have h := triangle_bound b (spanX n) i position_b hx
  change 1 + (offset n)^2/4 ≤ width (triB i) at h
  unfold spanX
  nlinarith [sq_pos_of_pos (offset_pos n)]

theorem gap_satellites {i j : Fin n} (hij : i < j) :
    0 < width (satPair i j) + width (matchPair i j) -
      width (satPair i j ∪ matchPair i j) := by
  have S : (satPair i j).Nonempty := Finset.insert_nonempty _ _
  have M : (matchPair i j).Nonempty := Finset.insert_nonempty _ _
  have hrect : (satPair i j ∪ matchPair i j).map (embedding n) =
      rectangle (offset n) 0 (height (interior i)) (height (interior j)) := by
    ext p
    simp only [satPair,matchPair,rectangle,Finset.map_union,Finset.map_insert,Finset.map_singleton,
      coe_embedding,position_z,position_a,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [width_eq _ S, width_eq _ M, width_eq _ (S.mono Finset.subset_union_left)]
  have he := meanWidth_rectangle (offset n) 0 (height (interior i)) (height (interior j))
  rw [(meanWidth_congr hrect _ (rectangle_nonempty ..)).trans he]
  simp only [satPair,matchPair,Finset.map_insert,Finset.map_singleton,
    coe_embedding,position_z,position_a,meanWidth_pair,dist_xy_vert,
    sub_zero,abs_of_pos (offset_pos n)]
  rw [abs_of_neg (by linarith [row_spacing hij,offset_pos n] :
    height (interior i) - height (interior j) < 0)]
  linarith [row_spacing hij]

end Placement
end Sunflower
end Combinatorics
end OAI
end
end
