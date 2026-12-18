import Mathlib
import Conjectures.ArxivProblems.OrderedTriples.Stack
-- Adapted from Aydin Heugh, 2026-12-06, lts/LohLTS.lean.
-- https://doi.org/10.5281/zenodo.24913374 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/)
-- Port to version 4.36.0, omit TWY corollaries and specialize to the finite list inequality.

-- ===== M4Hinge =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- **Coefficient identities** (§5.2). With `d = Δf − K Δx Δy > 0`, `A = K Δy`, `B = K Δx`,
`K' = K + AB/d`: `1/K' = 1/K − ΔxΔy/Δf`, `K'·(d/A) = Δf/Δy`, `K'·(d/B) = Δf/Δx`.
Informal: `K' = K Δf / d`; clear denominators (`field_simp; ring`). -/
theorem hinge_algebra (K dx dy df : ℝ) (hK : 0 < K) (hdx : 0 < dx) (hdy : 0 < dy)
    (hd : 0 < df - K * dx * dy) :
    1 / (K + (K * dy) * (K * dx) / (df - K * dx * dy)) = 1 / K - dx * dy / df ∧
    (K + (K * dy) * (K * dx) / (df - K * dx * dy)) * ((df - K * dx * dy) / (K * dy)) = df / dy ∧
    (K + (K * dy) * (K * dx) / (df - K * dx * dy)) * ((df - K * dx * dy) / (K * dx)) = df / dx := by
  have hK0 := hK.ne'
  have hdx0 := hdx.ne'
  have hdy0 := hdy.ne'
  have hd0 := hd.ne'
  have hdf : 0 < df := by nlinarith [mul_pos (mul_pos hK hdx) hdy]
  have hdf0 := hdf.ne'
  have hKp : K + (K * dy) * (K * dx) / (df - K * dx * dy) = K * df / (df - K * dx * dy) := by
    rw [eq_div_iff hd0, add_mul, div_mul_cancel₀ _ hd0]
    ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [hKp] <;> field_simp

/-- The hinge comparison function `L(x,y) = r x y + Σ C_i (X_i − x)_+ (Y_i − y)_+`. -/
def hingeL (r : ℝ) (Cs Xs Ys : List ℝ) (x y : ℝ) : ℝ :=
  r * x * y + ((List.zip Cs (List.zip Xs Ys)).map
    (fun t => t.1 * max (t.2.1 - x) 0 * max (t.2.2 - y) 0)).sum

/-- The anchor-cancellation sum `Σ C_i (Y_i − q)` is nonnegative when all `C_i > 0` and `Y_i > q`. -/
lemma hinge_cancel_nonneg (q : ℝ) (Cs : List ℝ) : ∀ (Ys : List ℝ), (∀ c ∈ Cs, 0 < c) →
    (∀ Y ∈ Ys, q < Y) → 0 ≤ ((List.zip Cs Ys).map (fun t => t.1 * (t.2 - q))).sum := by
  induction Cs with
  | nil => intro Ys _ _; simp
  | cons c Cs ih =>
    intro Ys hC hY
    cases Ys with
    | nil => simp
    | cons Y Ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      have h1 : 0 < c := hC c (by simp)
      have h2 : q < Y := hY Y (by simp)
      have h3 := ih Ys (fun c' hc' => hC c' (List.mem_cons_of_mem _ hc'))
        (fun Y' hY' => hY Y' (List.mem_cons_of_mem _ hY'))
      have h4 : 0 ≤ c * (Y - q) := mul_nonneg h1.le (by linarith)
      linarith

/-- Termwise slope bound for the hinge sum: moving `x` to `x'` lowers it by at most
`(x' − x) Σ C_i (Y_i − q)`. -/
lemma hinge_diff (q x x' y : ℝ) (hxx : x < x') (hy : q < y) (Cs : List ℝ) : ∀ (Xs Ys : List ℝ),
    (∀ c ∈ Cs, 0 < c) → (∀ Y ∈ Ys, q < Y) →
    -((x' - x) * ((List.zip Cs Ys).map (fun t => t.1 * (t.2 - q))).sum) ≤
      ((List.zip Cs (List.zip Xs Ys)).map (fun t => t.1 * max (t.2.1 - x') 0 * max (t.2.2 - y) 0)).sum -
      ((List.zip Cs (List.zip Xs Ys)).map (fun t => t.1 * max (t.2.1 - x) 0 * max (t.2.2 - y) 0)).sum := by
  induction Cs with
  | nil => intro Xs Ys _ _; simp
  | cons c Cs ih =>
    intro Xs Ys hC hY
    have hCs : ∀ c' ∈ Cs, 0 < c' := fun c' hc' => hC c' (List.mem_cons_of_mem _ hc')
    cases Xs with
    | nil =>
      have h0 := hinge_cancel_nonneg q (c :: Cs) Ys hC hY
      simp only [List.zip_nil_left, List.zip_nil_right, List.map_nil, List.sum_nil, sub_self]
      nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr hxx)) h0]
    | cons X Xs =>
      cases Ys with
      | nil => simp
      | cons Y Ys =>
        have hYs : ∀ Y' ∈ Ys, q < Y' := fun Y' hY' => hY Y' (List.mem_cons_of_mem _ hY')
        have ih' := ih Xs Ys hCs hYs
        have hc : 0 < c := hC c (by simp)
        have hYq : q < Y := hY Y (by simp)
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        have hA : max (X - x) 0 ≤ max (X - x') 0 + (x' - x) :=
          max_le (by linarith [le_max_left (X - x') 0]) (by linarith [le_max_right (X - x') 0])
        have hD0 : 0 ≤ max (Y - y) 0 := le_max_right _ _
        have hDY : max (Y - y) 0 ≤ Y - q := max_le (by linarith) (by linarith)
        have h1 : c * max (Y - y) 0 * max (X - x) 0 ≤ c * max (Y - y) 0 * (max (X - x') 0 + (x' - x)) :=
          mul_le_mul_of_nonneg_left hA (mul_nonneg hc.le hD0)
        have h2 : c * max (Y - y) 0 * (x' - x) ≤ c * (Y - q) * (x' - x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDY hc.le) (by linarith)
        nlinarith [h1, h2, ih']

/-- **Strict slope bound** (Appendix A.2). If all thresholds exceed the anchor `(p,q)` and both coordinate
derivatives vanish there (anchor cancellation `Σ C_i (Y_i − q) = r q`), then for `x' > x ≥ p` and `y > q`
the difference quotient in `x` is at least `r (y − q)`.
Informal: each one-sided `x`-derivative is `r y − Σ_{active} C_i (Y_i − y)_+ ≥ r y − r q`. -/
theorem hinge_slope (r p q : ℝ) (Cs Xs Ys : List ℝ) (_hr : 0 < r) (hC : ∀ c ∈ Cs, 0 < c)
    (_hX : ∀ X ∈ Xs, p < X) (hY : ∀ Y ∈ Ys, q < Y)
    (hcancel : ((List.zip Cs Ys).map (fun t => t.1 * (t.2 - q))).sum = r * q)
    (x x' y : ℝ) (_hx : p ≤ x) (hxx : x < x') (hy : q < y) :
    r * (y - q) * (x' - x) ≤ hingeL r Cs Xs Ys x' y - hingeL r Cs Xs Ys x y := by
  have h := hinge_diff q x x' y hxx hy Cs Xs Ys hC hY
  rw [hcancel] at h
  unfold hingeL
  nlinarith [h]



/-- The hinge part `Σ C (X−x)₊ (Y−y)₊` of a list of hinges `(C, X, Y)`. -/
def hkS (hs : List (ℝ × ℝ × ℝ)) (x y : ℝ) : ℝ :=
  (hs.map fun h => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0).sum
/-- `Σ C`. -/
def hkC (hs : List (ℝ × ℝ × ℝ)) : ℝ := (hs.map fun h => h.1).sum
/-- `Σ C (Y − q)`. -/
def hkY (hs : List (ℝ × ℝ × ℝ)) (q : ℝ) : ℝ := (hs.map fun h => h.1 * (h.2.2 - q)).sum
/-- `Σ C (X − p)`. -/
def hkX (hs : List (ℝ × ℝ × ℝ)) (p : ℝ) : ℝ := (hs.map fun h => h.1 * (h.2.1 - p)).sum
/-- The comparison function `L(x,y) = r (x−x₀)(y−y₀) + Σ C (X−x)₊ (Y−y)₊`. -/
def hkL (r x0 y0 : ℝ) (hs : List (ℝ × ℝ × ℝ)) (x y : ℝ) : ℝ := r * (x - x0) * (y - y0) + hkS hs x y

lemma hkS_cons (h : ℝ × ℝ × ℝ) (hs : List (ℝ × ℝ × ℝ)) (x y : ℝ) :
    hkS (h :: hs) x y = h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0 + hkS hs x y := by
  simp [hkS]
lemma hkC_cons (h : ℝ × ℝ × ℝ) (hs : List (ℝ × ℝ × ℝ)) : hkC (h :: hs) = h.1 + hkC hs := by
  simp [hkC]
lemma hkY_cons (h : ℝ × ℝ × ℝ) (hs : List (ℝ × ℝ × ℝ)) (q : ℝ) :
    hkY (h :: hs) q = h.1 * (h.2.2 - q) + hkY hs q := by
  simp [hkY]
lemma hkX_cons (h : ℝ × ℝ × ℝ) (hs : List (ℝ × ℝ × ℝ)) (p : ℝ) :
    hkX (h :: hs) p = h.1 * (h.2.1 - p) + hkX hs p := by
  simp [hkX]

lemma max_sub_split (a s : ℝ) : max (a - s) 0 = a - s + max (s - a) 0 := by
  rcases le_total s a with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- Bilinear formula inside the nearest thresholds. -/
lemma hkS_exact (p q s t : ℝ) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, s ≤ h.2.1 - p ∧ t ≤ h.2.2 - q) →
    hkS hs (p + s) (q + t) = hkS hs p q - s * hkY hs q - t * hkX hs p + s * t * hkC hs := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY, hkX, hkC]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    rw [hkS_cons, hkS_cons, hkY_cons, hkX_cons, hkC_cons,
      ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))]
    rw [max_eq_left (show (0 : ℝ) ≤ h.2.1 - (p + s) by linarith [hh.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - (q + t) by linarith [hh.2]),
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2])]
    ring

/-- Lower bound by the bilinear formula when only the `x`-offset is inside every threshold. -/
lemma hkS_lower (p q s t : ℝ) (hs0 : 0 ≤ s) (_ht0 : 0 ≤ t) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, 0 ≤ h.1 ∧ s ≤ h.2.1 - p ∧ 0 ≤ h.2.2 - q) →
    hkS hs p q - s * hkY hs q - t * hkX hs p + s * t * hkC hs ≤ hkS hs (p + s) (q + t) := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY, hkX, hkC]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    have ih' := ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))
    rw [hkS_cons, hkS_cons, hkY_cons, hkX_cons, hkC_cons]
    rw [max_eq_left (show (0 : ℝ) ≤ h.2.1 - (p + s) by linarith [hh.2.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.2.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2.2])]
    have hm := le_max_left (h.2.2 - (q + t)) 0
    have hc : 0 ≤ h.1 * (h.2.1 - (p + s)) := mul_nonneg hh.1 (by linarith [hh.2.1])
    have := mul_le_mul_of_nonneg_left hm hc
    nlinarith [this, ih']

/-- Moving `x` to the right lowers the hinge part by at most `(x'−x) Σ C (Y−q)` (for `y ≥ q`). -/
lemma hkS_slope_x (x x' y q : ℝ) (hxx : x ≤ x') (hyq : q ≤ y) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, 0 ≤ h.1 ∧ q ≤ h.2.2) → -((x' - x) * hkY hs q) ≤ hkS hs x' y - hkS hs x y := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    have ih' := ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))
    rw [hkS_cons, hkS_cons, hkY_cons]
    have hA : max (h.2.1 - x) 0 ≤ max (h.2.1 - x') 0 + (x' - x) :=
      max_le (by linarith [le_max_left (h.2.1 - x') 0]) (by linarith [le_max_right (h.2.1 - x') 0])
    have hD0 : 0 ≤ max (h.2.2 - y) 0 := le_max_right _ _
    have hDY : max (h.2.2 - y) 0 ≤ h.2.2 - q := max_le (by linarith) (by linarith [hh.2])
    have h1 : h.1 * max (h.2.2 - y) 0 * max (h.2.1 - x) 0 ≤
        h.1 * max (h.2.2 - y) 0 * (max (h.2.1 - x') 0 + (x' - x)) :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg hh.1 hD0)
    have h2 : h.1 * max (h.2.2 - y) 0 * (x' - x) ≤ h.1 * (h.2.2 - q) * (x' - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDY hh.1) (by linarith)
    nlinarith [h1, h2, ih']

/-- Moving `y` up lowers the hinge part by at most `(y'−y) Σ C (X−p)` (for `x ≥ p`). -/
lemma hkS_slope_y (y y' x p : ℝ) (hyy : y ≤ y') (hxp : p ≤ x) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, 0 ≤ h.1 ∧ p ≤ h.2.1) → -((y' - y) * hkX hs p) ≤ hkS hs x y' - hkS hs x y := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkX]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    have ih' := ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))
    rw [hkS_cons, hkS_cons, hkX_cons]
    have hA : max (h.2.2 - y) 0 ≤ max (h.2.2 - y') 0 + (y' - y) :=
      max_le (by linarith [le_max_left (h.2.2 - y') 0]) (by linarith [le_max_right (h.2.2 - y') 0])
    have hD0 : 0 ≤ max (h.2.1 - x) 0 := le_max_right _ _
    have hDX : max (h.2.1 - x) 0 ≤ h.2.1 - p := max_le (by linarith) (by linarith [hh.2])
    have h1 : h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0 ≤
        h.1 * max (h.2.1 - x) 0 * (max (h.2.2 - y') 0 + (y' - y)) :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg hh.1 hD0)
    have h2 : h.1 * max (h.2.1 - x) 0 * (y' - y) ≤ h.1 * (h.2.1 - p) * (y' - y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDX hh.1) (by linarith)
    nlinarith [h1, h2, ih']

/-- Along the anchor row `y = q`, the hinge part picks up `Σ C (Y−q) (s − (X−p))₊`. -/
lemma hkS_edge_x (p q s : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, p ≤ h.2.1 ∧ q ≤ h.2.2) →
    hkS hs (p + s) q = hkS hs p q - s * hkY hs q +
      (hs.map fun h => h.1 * (h.2.2 - q) * max (s - (h.2.1 - p)) 0).sum := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    rw [hkS_cons, hkS_cons, hkY_cons, ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh')),
      List.map_cons, List.sum_cons]
    rw [show h.2.1 - (p + s) = (h.2.1 - p) - s by ring, max_sub_split (h.2.1 - p) s,
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2])]
    ring

/-- Along the anchor column `x = p`, the hinge part picks up `Σ C (X−p) (t − (Y−q))₊`. -/
lemma hkS_edge_y (p q t : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, p ≤ h.2.1 ∧ q ≤ h.2.2) →
    hkS hs p (q + t) = hkS hs p q - t * hkX hs p +
      (hs.map fun h => h.1 * (h.2.1 - p) * max (t - (h.2.2 - q)) 0).sum := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkX]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    rw [hkS_cons, hkS_cons, hkX_cons, ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh')),
      List.map_cons, List.sum_cons]
    rw [show h.2.2 - (q + t) = (h.2.2 - q) - t by ring, max_sub_split (h.2.2 - q) t,
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2])]
    ring

/-- Every hinge vanishes at a far corner beyond one of its thresholds. -/
lemma hkS_far (P Q : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, h.2.1 ≤ P ∨ h.2.2 ≤ Q) → hkS hs P Q = 0 := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS]
  | cons h hs ih =>
    intro hall
    rw [hkS_cons, ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))]
    rcases hall h List.mem_cons_self with hX | hY
    · rw [max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (show h.2.2 - Q ≤ 0 by linarith)]
      ring

lemma hk_max_convex (X : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => max (X - x) 0) := by
  refine ⟨convex_univ, fun a _ b _ μ ν hμ hν hμν => ?_⟩
  simp only [smul_eq_mul]
  have h1 := le_max_left (X - a) 0
  have h2 := le_max_right (X - a) 0
  have h3 := le_max_left (X - b) 0
  have h4 := le_max_right (X - b) 0
  refine max_le ?_ ?_
  · have e : X - (μ * a + ν * b) = μ * (X - a) + ν * (X - b) := by
      linear_combination (-X) * hμν
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 hμ, mul_le_mul_of_nonneg_left h3 hν]
  · nlinarith [mul_nonneg hμ h2, mul_nonneg hν h4]

lemma hk_affine_convex (c d : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => c * x + d) := by
  refine ⟨convex_univ, fun a _ b _ μ ν hμ hν hμν => ?_⟩
  simp only [smul_eq_mul]
  apply le_of_eq
  linear_combination (-d) * hμν

lemma hkS_convex_x (y : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, 0 ≤ h.1) →
    ConvexOn ℝ Set.univ (fun x => hkS hs x y) := by
  intro hs
  induction hs with
  | nil =>
    intro _
    simpa [hkS] using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  | cons h hs ih =>
    intro hall
    have hc : 0 ≤ h.1 * max (h.2.2 - y) 0 := mul_nonneg (hall h List.mem_cons_self) (le_max_right _ _)
    have hterm : ConvexOn ℝ Set.univ (fun x => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0) := by
      have e : (fun x => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0) =
          fun x => (h.1 * max (h.2.2 - y) 0) • max (h.2.1 - x) 0 := by
        funext x
        simp only [smul_eq_mul]
        ring
      rw [e]
      exact (hk_max_convex h.2.1).smul hc
    have := hterm.add (ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh')))
    refine this.congr fun z _ => ?_
    simp only [Pi.add_apply, hkS_cons]

lemma hkS_convex_y (x : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, 0 ≤ h.1) →
    ConvexOn ℝ Set.univ (fun y => hkS hs x y) := by
  intro hs
  induction hs with
  | nil =>
    intro _
    simpa [hkS] using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  | cons h hs ih =>
    intro hall
    have hc : 0 ≤ h.1 * max (h.2.1 - x) 0 := mul_nonneg (hall h List.mem_cons_self) (le_max_right _ _)
    have hterm : ConvexOn ℝ Set.univ (fun y => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0) := by
      have e : (fun y => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0) =
          fun y => (h.1 * max (h.2.1 - x) 0) • max (h.2.2 - y) 0 := by
        funext y
        simp only [smul_eq_mul]
      rw [e]
      exact (hk_max_convex h.2.2).smul hc
    have := hterm.add (ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh')))
    refine this.congr fun z _ => ?_
    simp only [Pi.add_apply, hkS_cons]

lemma hkL_convex_x (r x0 y0 : ℝ) (hs : List (ℝ × ℝ × ℝ)) (hC : ∀ h ∈ hs, 0 ≤ h.1) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun x => hkL r x0 y0 hs x y) := by
  have h1 := hk_affine_convex (r * (y - y0)) (-(r * x0 * (y - y0)))
  have h2 := hkS_convex_x y hs hC
  have := h1.add h2
  refine this.congr fun x _ => ?_
  simp only [hkL, Pi.add_apply]
  ring

lemma hkL_convex_y (r x0 y0 : ℝ) (hs : List (ℝ × ℝ × ℝ)) (hC : ∀ h ∈ hs, 0 ≤ h.1) (x : ℝ) :
    ConvexOn ℝ Set.univ (fun y => hkL r x0 y0 hs x y) := by
  have h1 := hk_affine_convex (r * (x - x0)) (-(r * (x - x0) * y0))
  have h2 := hkS_convex_y x hs hC
  have := h1.add h2
  refine this.congr fun y _ => ?_
  simp only [hkL, Pi.add_apply]
  ring

/-- A convex function sampled at the vertex `x`-coordinates has nonnegative second differences. -/
lemma d2_convex_X (G : Grid) (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (i0 s : ℕ) (hs : 0 < s)
    (hR : i0 + s < G.R) : 0 ≤ d2 (fun k => g (G.X (i0 + k))) (fun a => G.hxs (i0 + a)) s := by
  have hR1 : i0 + s - 1 < G.R := by omega
  have h1 := X_succ G (i0 + s) hR
  have h2 := X_succ G (i0 + s - 1) hR1
  rw [show i0 + s - 1 + 1 = i0 + s by omega] at h2
  have e1 : i0 + (s - 1) = i0 + s - 1 := by omega
  have e2 : i0 + (s + 1) = i0 + s + 1 := by omega
  unfold d2
  simp only [Grid.hxs, e1, e2, dif_pos hR, dif_pos hR1]
  rw [← h1, ← h2]
  have hlt1 : G.X (i0 + s - 1) < G.X (i0 + s) := by linarith [G.dx_pos ⟨i0 + s - 1, hR1⟩]
  have hlt2 : G.X (i0 + s) < G.X (i0 + s + 1) := by linarith [G.dx_pos ⟨i0 + s, hR⟩]
  have := hg.slope_mono_adjacent (Set.mem_univ (G.X (i0 + s - 1))) (Set.mem_univ (G.X (i0 + s + 1)))
    hlt1 hlt2
  linarith

/-- A convex function sampled at the vertex `y`-coordinates has nonnegative second differences. -/
lemma d2_convex_Y (G : Grid) (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (j0 s : ℕ) (hs : 0 < s)
    (hC : j0 + s < G.C) : 0 ≤ d2 (fun k => g (G.Y (j0 + k))) (fun a => G.hys (j0 + a)) s := by
  have hC1 : j0 + s - 1 < G.C := by omega
  have h1 := Y_succ G (j0 + s) hC
  have h2 := Y_succ G (j0 + s - 1) hC1
  rw [show j0 + s - 1 + 1 = j0 + s by omega] at h2
  have e1 : j0 + (s - 1) = j0 + s - 1 := by omega
  have e2 : j0 + (s + 1) = j0 + s + 1 := by omega
  unfold d2
  simp only [Grid.hys, e1, e2, dif_pos hC, dif_pos hC1]
  rw [← h1, ← h2]
  have hlt1 : G.Y (j0 + s - 1) < G.Y (j0 + s) := by linarith [G.dy_pos ⟨j0 + s - 1, hC1⟩]
  have hlt2 : G.Y (j0 + s) < G.Y (j0 + s + 1) := by linarith [G.dy_pos ⟨j0 + s, hC⟩]
  have := hg.slope_mono_adjacent (Set.mem_univ (G.Y (j0 + s - 1))) (Set.mem_univ (G.Y (j0 + s + 1)))
    hlt1 hlt2
  linarith

/-- Chord step: a convex `g` below `F` at both ends of `[Y ja, Y je]`, with `F` above its chord, stays below. -/
lemma convex_below_chord (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (y0 y1 y f0 f1 fy : ℝ) (hy01 : y0 < y1)
    (hy : y0 ≤ y) (hy' : y ≤ y1) (h0 : g y0 ≤ f0) (h1 : g y1 ≤ f1)
    (hch : (f1 - f0) * (y - y0) ≤ (fy - f0) * (y1 - y0)) : g y ≤ fy := by
  have hci := convex_interp hy01 (hg.subset (Set.subset_univ _) (convex_Icc y0 y1)) ⟨hy, hy'⟩
  have hD : 0 < y1 - y0 := by linarith
  have hN : (y1 - y) * g y0 + (y - y0) * g y1 ≤ fy * (y1 - y0) := by
    have a1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ y1 - y by linarith)
    have a2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ y - y0 by linarith)
    nlinarith
  calc g y ≤ ((y1 - y) * g y0 + (y - y0) * g y1) / (y1 - y0) := hci
    _ ≤ fy := by rw [div_le_iff₀ hD]; exact hN

/-- **Comparison on a sub-rectangle of a window** (M3 comparison plus far-edge concavity). Let `(ie, je)`
be the cutoff after birth `b`. A separately convex `L` below `F − C₀` on the two near edges of
`[ia, ie] × [ja, je]` and at the far corner is below `F − C₀` at every vertex of the rectangle. -/
lemma rect_comparison (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b : ℕ) (hb : b < K) (ia ja : ℕ)
    (hia : ia < (cut (b + 1)).1) (hja : ja < (cut (b + 1)).2) (C0 : ℝ) (L : ℝ → ℝ → ℝ)
    (hLx : ∀ y, ConvexOn ℝ Set.univ (fun x => L x y)) (hLy : ∀ x, ConvexOn ℝ Set.univ (fun y => L x y))
    (hnear : ∀ i j, ia ≤ i → i ≤ (cut (b + 1)).1 → ja ≤ j → j ≤ (cut (b + 1)).2 → (i = ia ∨ j = ja) →
      L (G.X i) (G.Y j) ≤ G.cum i j - C0)
    (hcorner : L (G.X (cut (b + 1)).1) (G.Y (cut (b + 1)).2) ≤
      G.cum (cut (b + 1)).1 (cut (b + 1)).2 - C0) :
    ∀ i j, ia ≤ i → i ≤ (cut (b + 1)).1 → ja ≤ j → j ≤ (cut (b + 1)).2 →
      L (G.X i) (G.Y j) ≤ G.cum i j - C0 := by
  obtain ⟨-, -, hRx, hCy⟩ := next_cut_bounds G π hM K cut cell hS b hb
  have hcol := fun j j' hjj hj' => far_col_slope G π hm hP hM K cut cell hS b hb j j' hjj hj'
  have hrow := fun i i' hii hi' => far_row_slope G π hm hP hM K cut cell hS b hb i i' hii hi'
  generalize hie : (cut (b + 1)).1 = ie at hia hRx hnear hcorner hcol hrow ⊢
  generalize hje : (cut (b + 1)).2 = je at hja hCy hnear hcorner hcol hrow ⊢
  -- far column edge `i = ie`
  have hfarcol : ∀ t, t ≤ je - ja → L (G.X ie) (G.Y (ja + t)) ≤ G.cum ie (ja + t) - C0 := by
    intro t ht
    have hslope : ∀ b' (hb' : ja + b' < G.C),
        (G.cum ie (ja + (b' + 1)) - C0 - (G.cum ie (ja + b') - C0)) / (G.Y (ja + (b' + 1)) - G.Y (ja + b')) =
        (∑ r : Fin G.R, if r.val < ie then G.a r ⟨ja + b', hb'⟩ else 0) / G.dy ⟨ja + b', hb'⟩ := by
      intro b' hb'
      have h1 := cum_col_diff G ie ⟨ja + b', hb'⟩
      have h2 := Y_succ G (ja + b') hb'
      rw [show ja + (b' + 1) = ja + b' + 1 by omega, sub_sub_sub_cancel_right, h2]
      exact congrArg (· / G.dy ⟨ja + b', hb'⟩) h1
    have hY : ∀ b' < je - ja, G.Y (ja + b') < G.Y (ja + (b' + 1)) := by
      intro b' hb'
      have h2 := Y_succ G (ja + b') (by omega)
      have hd := G.dy_pos ⟨ja + b', by omega⟩
      rw [show ja + (b' + 1) = ja + b' + 1 by omega]
      linarith
    have hch := chord_below (fun b' => G.cum ie (ja + b') - C0) (fun b' => G.Y (ja + b')) (je - ja) hY
      (fun b' hb' => by
        show (G.cum ie (ja + (b' + 1 + 1)) - C0 - (G.cum ie (ja + (b' + 1)) - C0)) /
            (G.Y (ja + (b' + 1 + 1)) - G.Y (ja + (b' + 1))) ≤
          (G.cum ie (ja + (b' + 1)) - C0 - (G.cum ie (ja + b') - C0)) / (G.Y (ja + (b' + 1)) - G.Y (ja + b'))
        rw [hslope (b' + 1) (by omega), hslope b' (by omega)]
        exact hcol ⟨ja + b', by omega⟩ ⟨ja + (b' + 1), by omega⟩
          (Fin.le_iff_val_le_val.mpr (show ja + b' ≤ ja + (b' + 1) by omega))
          (show ja + (b' + 1) < je by omega)) t ht
    have hch' : (G.cum ie (ja + (je - ja)) - C0 - (G.cum ie (ja + 0) - C0)) * (G.Y (ja + t) - G.Y (ja + 0)) ≤
        (G.cum ie (ja + t) - C0 - (G.cum ie (ja + 0) - C0)) * (G.Y (ja + (je - ja)) - G.Y (ja + 0)) := hch
    rw [Nat.add_zero, show ja + (je - ja) = je by omega] at hch'
    have hmono : G.Y (ja + t) ≤ G.Y je := by
      have := hY
      rcases eq_or_lt_of_le ht with h | h
      · rw [h, show ja + (je - ja) = je by omega]
      · unfold Grid.Y
        refine Finset.sum_le_sum fun q _ => ?_
        have := (G.dy_pos q).le
        split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
    have hlo : G.Y ja ≤ G.Y (ja + t) := by
      unfold Grid.Y
      refine Finset.sum_le_sum fun q _ => ?_
      have := (G.dy_pos q).le
      split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
    have hlt : G.Y ja < G.Y je := by
      have h2 := Y_succ G ja (by omega)
      have hd := G.dy_pos ⟨ja, by omega⟩
      have : G.Y (ja + 1) ≤ G.Y je := by
        unfold Grid.Y
        refine Finset.sum_le_sum fun q _ => ?_
        have := (G.dy_pos q).le
        split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
      linarith
    exact convex_below_chord (fun y => L (G.X ie) y) (hLy _) (G.Y ja) (G.Y je) (G.Y (ja + t))
      (G.cum ie ja - C0) (G.cum ie je - C0) (G.cum ie (ja + t) - C0) hlt hlo hmono
      (hnear ie ja hia.le le_rfl le_rfl hja.le (Or.inr rfl)) hcorner (by linarith [hch'])
  -- far row edge `j = je`
  have hfarrow : ∀ s, s ≤ ie - ia → L (G.X (ia + s)) (G.Y je) ≤ G.cum (ia + s) je - C0 := by
    intro s hs
    have hslope : ∀ b' (hb' : ia + b' < G.R),
        (G.cum (ia + (b' + 1)) je - C0 - (G.cum (ia + b') je - C0)) / (G.X (ia + (b' + 1)) - G.X (ia + b')) =
        (∑ q : Fin G.C, if q.val < je then G.a ⟨ia + b', hb'⟩ q else 0) / G.dx ⟨ia + b', hb'⟩ := by
      intro b' hb'
      have h1 := cum_row_diff G ⟨ia + b', hb'⟩ je
      have h2 := X_succ G (ia + b') hb'
      rw [show ia + (b' + 1) = ia + b' + 1 by omega, sub_sub_sub_cancel_right, h2]
      exact congrArg (· / G.dx ⟨ia + b', hb'⟩) h1
    have hX : ∀ b' < ie - ia, G.X (ia + b') < G.X (ia + (b' + 1)) := by
      intro b' hb'
      have h2 := X_succ G (ia + b') (by omega)
      have hd := G.dx_pos ⟨ia + b', by omega⟩
      rw [show ia + (b' + 1) = ia + b' + 1 by omega]
      linarith
    have hch := chord_below (fun b' => G.cum (ia + b') je - C0) (fun b' => G.X (ia + b')) (ie - ia) hX
      (fun b' hb' => by
        show (G.cum (ia + (b' + 1 + 1)) je - C0 - (G.cum (ia + (b' + 1)) je - C0)) /
            (G.X (ia + (b' + 1 + 1)) - G.X (ia + (b' + 1))) ≤
          (G.cum (ia + (b' + 1)) je - C0 - (G.cum (ia + b') je - C0)) / (G.X (ia + (b' + 1)) - G.X (ia + b'))
        rw [hslope (b' + 1) (by omega), hslope b' (by omega)]
        exact hrow ⟨ia + b', by omega⟩ ⟨ia + (b' + 1), by omega⟩
          (Fin.le_iff_val_le_val.mpr (show ia + b' ≤ ia + (b' + 1) by omega))
          (show ia + (b' + 1) < ie by omega)) s hs
    have hch' : (G.cum (ia + (ie - ia)) je - C0 - (G.cum (ia + 0) je - C0)) * (G.X (ia + s) - G.X (ia + 0)) ≤
        (G.cum (ia + s) je - C0 - (G.cum (ia + 0) je - C0)) * (G.X (ia + (ie - ia)) - G.X (ia + 0)) := hch
    rw [Nat.add_zero, show ia + (ie - ia) = ie by omega] at hch'
    have hmono : G.X (ia + s) ≤ G.X ie := by
      unfold Grid.X
      refine Finset.sum_le_sum fun q _ => ?_
      have := (G.dx_pos q).le
      split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
    have hlo : G.X ia ≤ G.X (ia + s) := by
      unfold Grid.X
      refine Finset.sum_le_sum fun q _ => ?_
      have := (G.dx_pos q).le
      split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
    have hlt : G.X ia < G.X ie := by
      have h2 := X_succ G ia (by omega)
      have hd := G.dx_pos ⟨ia, by omega⟩
      have : G.X (ia + 1) ≤ G.X ie := by
        unfold Grid.X
        refine Finset.sum_le_sum fun q _ => ?_
        have := (G.dx_pos q).le
        split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
      linarith
    exact convex_below_chord (fun x => L x (G.Y je)) (hLx _) (G.X ia) (G.X ie) (G.X (ia + s))
      (G.cum ia je - C0) (G.cum ie je - C0) (G.cum (ia + s) je - C0) hlt hlo hmono
      (hnear ia je le_rfl hia.le hja.le le_rfl (Or.inl rfl)) hcorner (by linarith [hch'])
  have hxpos : ∀ a, 0 < G.hxs (ia + a) := fun a => by
    unfold Grid.hxs
    split_ifs
    · exact G.dx_pos _
    · exact one_pos
  have hypos : ∀ a, 0 < G.hys (ja + a) := fun a => by
    unfold Grid.hys
    split_ifs
    · exact G.dy_pos _
    · exact one_pos
  have hbd : ∀ s t, s ≤ ie - ia → t ≤ je - ja → (s = 0 ∨ s = ie - ia ∨ t = 0 ∨ t = je - ja) →
      L (G.X (ia + s)) (G.Y (ja + t)) ≤ G.cum (ia + s) (ja + t) - C0 := by
    intro s t hs ht hcase
    rcases hcase with h | h | h | h
    · subst h
      exact hnear _ _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    · subst h
      rw [show ia + (ie - ia) = ie by omega]
      exact hfarcol t ht
    · subst h
      exact hnear _ _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    · subst h
      rw [show ja + (je - ja) = je by omega]
      exact hfarrow s hs
  have hG : ∀ s t, 0 < s → s < ie - ia → 0 < t → t < je - ja →
      d2 (fun k => G.cum (ia + k) (ja + t) - C0) (fun a => G.hxs (ia + a)) s ≤ 0 ∨
      d2 (fun k => G.cum (ia + s) (ja + k) - C0) (fun a => G.hys (ja + a)) t ≤ 0 := by
    intro s t hs hsm ht htn
    have e1 : d2 (fun k => G.cum (ia + k) (ja + t) - C0) (fun a => G.hxs (ia + a)) s =
        d2 (fun k => G.cum k (ja + t)) G.hxs (ia + s) := d2_shift (fun k => G.cum k (ja + t)) G.hxs _ ia s hs
    have e2 : d2 (fun k => G.cum (ia + s) (ja + k) - C0) (fun a => G.hys (ja + a)) t =
        d2 (fun k => G.cum (ia + s) k) G.hys (ja + t) := d2_shift (fun k => G.cum (ia + s) k) G.hys _ ja t ht
    rw [e1, e2]
    exact cum_second_diff_sign G π hm hP hM (ia + s) (ja + t) (by omega) (by omega) (by omega) (by omega)
  have hL : ∀ s t, 0 < s → s < ie - ia → 0 < t → t < je - ja →
      0 ≤ d2 (fun k => L (G.X (ia + k)) (G.Y (ja + t))) (fun a => G.hxs (ia + a)) s ∧
      0 ≤ d2 (fun k => L (G.X (ia + s)) (G.Y (ja + k))) (fun a => G.hys (ja + a)) t := by
    intro s t hs hsm ht htn
    exact ⟨d2_convex_X G (fun x => L x (G.Y (ja + t))) (hLx _) ia s hs (by omega),
      d2_convex_Y G (fun y => L (G.X (ia + s)) y) (hLy _) ja t ht (by omega)⟩
  have key := vertex_comparison (ie - ia) (je - ja)
    (fun s t => G.cum (ia + s) (ja + t) - C0) (fun s t => L (G.X (ia + s)) (G.Y (ja + t)))
    (fun a => G.hxs (ia + a)) (fun a => G.hys (ja + a)) hxpos hypos hbd hG hL
  intro i j hi hi' hj hj'
  have := key (i - ia) (j - ja) (by omega) (by omega)
  rw [show ia + (i - ia) = i by omega, show ja + (j - ja) = j by omega] at this
  exact this

lemma hkC_nonneg (hs : List (ℝ × ℝ × ℝ)) (hall : ∀ h ∈ hs, 0 ≤ h.1) : 0 ≤ hkC hs := by
  unfold hkC
  exact List.sum_nonneg fun x hx => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
    exact hall h hh

lemma hkY_shift (q t : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), hkY hs (q + t) = hkY hs q - t * hkC hs := by
  intro hs
  induction hs with
  | nil => simp [hkY, hkC]
  | cons h hs ih =>
    rw [hkY_cons, hkY_cons, hkC_cons, ih]
    ring

lemma hkX_shift (p s : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), hkX hs (p + s) = hkX hs p - s * hkC hs := by
  intro hs
  induction hs with
  | nil => simp [hkX, hkC]
  | cons h hs ih =>
    rw [hkX_cons, hkX_cons, hkC_cons, ih]
    ring

/-- Lower bound by the bilinear formula when only the `y`-offset is inside every threshold. -/
lemma hkS_lower_y (p q s t : ℝ) (_hs0 : 0 ≤ s) (ht0 : 0 ≤ t) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, 0 ≤ h.1 ∧ t ≤ h.2.2 - q ∧ 0 ≤ h.2.1 - p) →
    hkS hs p q - s * hkY hs q - t * hkX hs p + s * t * hkC hs ≤ hkS hs (p + s) (q + t) := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY, hkX, hkC]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    have ih' := ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))
    rw [hkS_cons, hkS_cons, hkY_cons, hkX_cons, hkC_cons]
    rw [max_eq_left (show (0 : ℝ) ≤ h.2.2 - (q + t) by linarith [hh.2.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.2.2]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2.1])]
    have hm := le_max_left (h.2.1 - (p + s)) 0
    have hc : 0 ≤ h.1 * (h.2.2 - (q + t)) := mul_nonneg hh.1 (by linarith [hh.2.1])
    have := mul_le_mul_of_nonneg_left hm hc
    nlinarith [this, ih']

lemma hk_X_mono (G : Grid) {m n : ℕ} (h : m ≤ n) : G.X m ≤ G.X n := by
  unfold Grid.X
  refine Finset.sum_le_sum fun r _ => ?_
  have := (G.dx_pos r).le
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

lemma hk_Y_mono (G : Grid) {m n : ℕ} (h : m ≤ n) : G.Y m ≤ G.Y n := by
  unfold Grid.Y
  refine Finset.sum_le_sum fun r _ => ?_
  have := (G.dy_pos r).le
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

/-- The near arms of a birth cell are empty. -/
lemma birth_arm_row_zero (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) (q : Fin G.C) (hq : q.val < c.2.val) : G.a c.1 q = 0 := by
  by_contra hne
  have hocc : G.Occ (c.1, q) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
  have hne' : (c.1, q) ≠ c := by
    intro h
    apply absurd hq
    rw [← h]
    exact lt_irrefl _
  have h1 := hP (c.1, q) c hocc hc.1 hne' le_rfl (Fin.le_iff_val_le_val.mpr hq.le)
  have h2 := hc.2.1 q hocc
  omega

lemma birth_arm_col_zero (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) (r : Fin G.R) (hr : r.val < c.1.val) : G.a r c.2 = 0 := by
  by_contra hne
  have hocc : G.Occ (r, c.2) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
  have hne' : (r, c.2) ≠ c := by
    intro h
    apply absurd hr
    rw [← h]
    exact lt_irrefl _
  have h1 := hP (r, c.2) c hocc hc.1 hne' (Fin.le_iff_val_le_val.mpr hr.le) le_rfl
  have h2 := hc.2.2 r hocc
  omega

lemma birth_cum_row (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) : G.cum (c.1.val + 1) c.2.val = G.cum c.1.val c.2.val := by
  have h1 := cum_row_diff G c.1 c.2.val
  have h0 : (∑ q : Fin G.C, if q.val < c.2.val then G.a c.1 q else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      split_ifs with h
      · exact birth_arm_row_zero G π hP c hc q h
      · rfl
  linarith

lemma birth_cum_col (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) : G.cum c.1.val (c.2.val + 1) = G.cum c.1.val c.2.val := by
  have h1 := cum_col_diff G c.1.val c.2
  have h0 : (∑ r : Fin G.R, if r.val < c.1.val then G.a r c.2 else 0) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      split_ifs with h
      · exact birth_arm_col_zero G π hP c hc r h
      · rfl
  linarith

lemma birth_cum_cell (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) : G.cum (c.1.val + 1) (c.2.val + 1) = G.cum c.1.val c.2.val + G.a c.1 c.2 := by
  have h1 := cum_row_diff G c.1 (c.2.val + 1)
  have h2 := birth_cum_col G π hP c hc
  have h3 : (∑ q : Fin G.C, if q.val < c.2.val + 1 then G.a c.1 q else 0) = G.a c.1 c.2 := by
    rw [Finset.sum_eq_single c.2]
    · rw [if_pos (Nat.lt_succ_self _)]
    · intro q _ hq
      split_ifs with hlt
      · exact birth_arm_row_zero G π hP c hc q
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun h => hq (Fin.ext h)))
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  linarith

lemma seg_tele (f : ℕ → ℝ) (a : ℕ) : ∀ c, a ≤ c → ∑ k ∈ Finset.Ico a c, (f (k + 1) - f k) = f c - f a := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    rw [Finset.sum_Ico_succ_top hac, ih]
    ring

lemma segs_eq (G : Grid) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C) (a c : ℕ) (h : a ≤ c) :
    segDx (gridIval G cut cell) (a, c) = G.X (cut c).1 - G.X (cut a).1 ∧
    segDy (gridIval G cut cell) (a, c) = G.Y (cut c).2 - G.Y (cut a).2 ∧
    segDf (gridIval G cut cell) (a, c) = G.cum (cut c).1 (cut c).2 - G.cum (cut a).1 (cut a).2 :=
  ⟨seg_tele (fun k => G.X (cut k).1) a c h, seg_tele (fun k => G.Y (cut k).2) a c h,
    seg_tele (fun k => G.cum (cut k).1 (cut k).2) a c h⟩

lemma segs_pos (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence) (hM : π.Progress)
    (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C) (hS : Selected G π K cut cell)
    (a c : ℕ) (h : a < c) (hc : c ≤ K) :
    0 < segDx (gridIval G cut cell) (a, c) ∧ 0 < segDy (gridIval G cut cell) (a, c) ∧
    0 < segDf (gridIval G cut cell) (a, c) := by
  have hpos := (cutoffs_increasing G π hm hP hM K cut cell hS).2
  have hne : (Finset.Ico a c).Nonempty := ⟨a, Finset.mem_Ico.2 ⟨le_rfl, h⟩⟩
  refine ⟨Finset.sum_pos (fun k hk => (hpos k (by rw [Finset.mem_Ico] at hk; omega)).1) hne,
    Finset.sum_pos (fun k hk => (hpos k (by rw [Finset.mem_Ico] at hk; omega)).2.1) hne,
    Finset.sum_pos (fun k hk => (hpos k (by rw [Finset.mem_Ico] at hk; omega)).2.2) hne⟩

/-- **Invariant of the hinge construction** at the processed cutoff `cut c` (§5.2): the comparison
`L = hkL r x₀ y₀ hs` (origin `cut lo`) has positive coefficients and thresholds beyond the anchor, both
coordinate derivatives vanish at the anchor (cancellations), it matches `G` there, it lies below `G` on the
remaining rectangle up to `cut (b+1)`, its reciprocal coefficient is `1/r − acc`, every hinge vanishes at the far
corner, and the nearest thresholds dominate the last pool's means `(mX, mY)`. -/
structure HState (G : Grid) (cut : ℕ → ℕ × ℕ) (b lo : ℕ) (r : ℝ) (c : ℕ) (hs : List (ℝ × ℝ × ℝ))
    (acc mX mY : ℝ) : Prop where
  pos : ∀ h ∈ hs, 0 < h.1 ∧ G.X (cut c).1 < h.2.1 ∧ G.Y (cut c).2 < h.2.2
  cancY : hkY hs (G.Y (cut c).2) = r * (G.Y (cut c).2 - G.Y (cut lo).2)
  cancX : hkX hs (G.X (cut c).1) = r * (G.X (cut c).1 - G.X (cut lo).1)
  anchor : hkL r (G.X (cut lo).1) (G.Y (cut lo).2) hs (G.X (cut c).1) (G.Y (cut c).2) =
    G.cum (cut c).1 (cut c).2 - G.cum (cut lo).1 (cut lo).2
  below : ∀ i j, (cut c).1 ≤ i → i ≤ (cut (b + 1)).1 → (cut c).2 ≤ j → j ≤ (cut (b + 1)).2 →
    hkL r (G.X (cut lo).1) (G.Y (cut lo).2) hs (G.X i) (G.Y j) ≤ G.cum i j - G.cum (cut lo).1 (cut lo).2
  recip : 1 / (r + hkC hs) = 1 / r - acc
  far : ∀ h ∈ hs, h.2.1 ≤ G.X (cut (b + 1)).1 ∨ h.2.2 ≤ G.Y (cut (b + 1)).2
  means : ∀ h ∈ hs, mY ≤ (r + hkC hs) * (h.2.1 - G.X (cut c).1) ∧ mX ≤ (r + hkC hs) * (h.2.2 - G.Y (cut c).2)
  start : hs = [] → c = lo

/-- The window rate `r = T/(PQ)` makes `r P Q = T`. -/
lemma rate_mul (T P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) : T / (P * Q) * P * Q = T := by
  field_simp

/-- **Initial state**: `L = r x y` with `r = T/(PQ)` lies below `G` on the whole window. -/
lemma hstate_init (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b lo : ℕ) (hb : b < K) (hlo : lo ≤ b) (mX mY : ℝ) :
    HState G cut b lo ((G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
      ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2))) lo [] 0 mX mY := by
  obtain ⟨ex, ey, ef⟩ := segs_eq G cut cell lo (b + 1) (by omega)
  obtain ⟨px, py, pf⟩ := segs_pos G π hm hP hM K cut cell hS lo (b + 1) (by omega) (by omega)
  rw [ex] at px
  rw [ey] at py
  have hia : (cut lo).1 < (cut (b + 1)).1 := by
    by_contra hc
    push Not at hc
    have := hk_X_mono G hc
    linarith
  have hja : (cut lo).2 < (cut (b + 1)).2 := by
    by_contra hc
    push Not at hc
    have := hk_Y_mono G hc
    linarith
  refine ⟨fun h hh => by simp at hh, by simp [hkY], by simp [hkX], by simp [hkL, hkS], ?_,
    by simp [hkC], fun h hh => by simp at hh, fun h hh => by simp at hh, fun _ => rfl⟩
  apply rect_comparison G π hm hP hM K cut cell hS b hb _ _ hia hja
  · intro y
    exact hkL_convex_x _ _ _ [] (fun h hh => by simp at hh) y
  · intro x
    exact hkL_convex_y _ _ _ [] (fun h hh => by simp at hh) x
  · intro i j hi _ hj _ hij
    have hc := cum_mono G hi hj
    rcases hij with h | h <;> subst h <;> simp [hkL, hkS] <;> linarith
  · simp only [hkL, hkS, List.map_nil, List.sum_nil, add_zero]
    rw [rate_mul _ _ _ px py]

/-- **Final step** (§5.2, the marked cell): at the last cutoff `cut b`, the birth cell has density at least
the current coefficient `K = r + Σ C`, so its inverse density is at most `1/r − acc`. -/
lemma hstate_final (G : Grid) (π : Processing G) (_hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b lo : ℕ) (hb : b < K) (r : ℝ) (hr : 0 < r)
    (hs : List (ℝ × ℝ × ℝ)) (acc mX mY : ℝ) (st : HState G cut b lo r b hs acc mX mY) :
    (gridIval G cut cell b).ρ ≤ 1 / r - acc := by
  have hc := hS.birth b hb
  have hcut := hS.cut_eq b hb
  obtain ⟨hnx, hny, -, -⟩ := next_cut_bounds G π hM K cut cell hS b hb
  have e1 : (cut b).1 = (cell b).1.val := by rw [hcut]
  have e2 : (cut b).2 = (cell b).2.val := by rw [hcut]
  obtain ⟨hpos, hcY, hcX, hanc, hbelow, hrec, -, -, -⟩ := st
  simp only [e1, e2] at hpos hcY hcX hanc hbelow
  have hK : 0 < r + hkC hs := add_pos_of_pos_of_nonneg hr (hkC_nonneg hs fun h hh => (hpos h hh).1.le)
  have hX1 : G.X ((cell b).1.val + 1) - G.X (cell b).1.val = G.dx (cell b).1 := X_succ G _ (cell b).1.isLt
  have hY1 : G.Y ((cell b).2.val + 1) - G.Y (cell b).2.val = G.dy (cell b).2 := Y_succ G _ (cell b).2.isLt
  have hdxp := G.dx_pos (cell b).1
  have hdyp := G.dy_pos (cell b).2
  have harmR := birth_cum_row G π hP (cell b) hc
  have harmC := birth_cum_col G π hP (cell b) hc
  have hcell := birth_cum_cell G π hP (cell b) hc
  have hXY : ∀ h ∈ hs, G.X (cell b).1.val ≤ h.2.1 ∧ G.Y (cell b).2.val ≤ h.2.2 :=
    fun h hh => ⟨(hpos h hh).2.1.le, (hpos h hh).2.2.le⟩
  -- the birth cell lies inside every threshold
  have hdx : ∀ h ∈ hs, G.dx (cell b).1 ≤ h.2.1 - G.X (cell b).1.val := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hlt⟩ := hcon
    have hedge := hkS_edge_x (G.X (cell b).1.val) (G.Y (cell b).2.val) (G.dx (cell b).1) hs hXY
    have hsum := List.single_le_sum (l := hs.map fun h => h.1 * (h.2.2 - G.Y (cell b).2.val) *
        max (G.dx (cell b).1 - (h.2.1 - G.X (cell b).1.val)) 0)
      (fun x hx => by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (mul_nonneg (hpos h hh).1.le (by linarith [(hpos h hh).2.2])) (le_max_right _ _))
      _ (List.mem_map.2 ⟨h0, hh0, rfl⟩)
    have hpos0 : 0 < h0.1 * (h0.2.2 - G.Y (cell b).2.val) *
        max (G.dx (cell b).1 - (h0.2.1 - G.X (cell b).1.val)) 0 :=
      mul_pos (mul_pos (hpos h0 hh0).1 (by linarith [(hpos h0 hh0).2.2])) (lt_max_of_lt_left (by linarith))
    have hv := hbelow ((cell b).1.val + 1) (cell b).2.val (by omega) hnx le_rfl hny.le
    unfold hkL at hv hanc
    rw [show G.X ((cell b).1.val + 1) = G.X (cell b).1.val + G.dx (cell b).1 by linarith, hedge, hcY,
      harmR] at hv
    nlinarith
  have hdy : ∀ h ∈ hs, G.dy (cell b).2 ≤ h.2.2 - G.Y (cell b).2.val := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hlt⟩ := hcon
    have hedge := hkS_edge_y (G.X (cell b).1.val) (G.Y (cell b).2.val) (G.dy (cell b).2) hs hXY
    have hsum := List.single_le_sum (l := hs.map fun h => h.1 * (h.2.1 - G.X (cell b).1.val) *
        max (G.dy (cell b).2 - (h.2.2 - G.Y (cell b).2.val)) 0)
      (fun x hx => by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (mul_nonneg (hpos h hh).1.le (by linarith [(hpos h hh).2.1])) (le_max_right _ _))
      _ (List.mem_map.2 ⟨h0, hh0, rfl⟩)
    have hpos0 : 0 < h0.1 * (h0.2.1 - G.X (cell b).1.val) *
        max (G.dy (cell b).2 - (h0.2.2 - G.Y (cell b).2.val)) 0 :=
      mul_pos (mul_pos (hpos h0 hh0).1 (by linarith [(hpos h0 hh0).2.1])) (lt_max_of_lt_left (by linarith))
    have hv := hbelow (cell b).1.val ((cell b).2.val + 1) le_rfl hnx.le (by omega) hny
    unfold hkL at hv hanc
    rw [show G.Y ((cell b).2.val + 1) = G.Y (cell b).2.val + G.dy (cell b).2 by linarith, hedge, hcX,
      harmC] at hv
    nlinarith
  -- the bilinear formula on the closed birth cell
  have hex := hkS_exact (G.X (cell b).1.val) (G.Y (cell b).2.val) (G.dx (cell b).1) (G.dy (cell b).2)
    hdxp.le hdyp.le hs (fun h hh => ⟨hdx h hh, hdy h hh⟩)
  have hv := hbelow ((cell b).1.val + 1) ((cell b).2.val + 1) (by omega) hnx (by omega) hny
  unfold hkL at hv hanc
  rw [show G.X ((cell b).1.val + 1) = G.X (cell b).1.val + G.dx (cell b).1 by linarith,
    show G.Y ((cell b).2.val + 1) = G.Y (cell b).2.val + G.dy (cell b).2 by linarith, hex, hcY, hcX,
    hcell] at hv
  have hKa : (r + hkC hs) * (G.dx (cell b).1 * G.dy (cell b).2) ≤ G.a (cell b).1 (cell b).2 := by nlinarith
  have ha : 0 < G.a (cell b).1 (cell b).2 := hc.1
  rw [← hrec]
  simp only [gridIval, Grid.invDensity]
  rw [div_le_div_iff₀ ha hK]
  linarith

/-- Arithmetic core of 'the next cutoff lies inside the old `x`-thresholds'. -/
lemma ar_inside_x (r p p' q q' x0 y0 S0 Sm Sp hC F F' C0 Xm : ℝ)
    (hlow : S0 - (Xm - p) * (r * (q - y0)) - (q' - q) * (r * (p - x0)) + (Xm - p) * (q' - q) * hC ≤ Sm)
    (hsl : -((p' - Xm) * (r * (q - y0))) ≤ Sp - Sm)
    (hbnd : F' - F ≤ (r + hC) * (Xm - p) * (q' - q))
    (hv : r * (p' - x0) * (q' - y0) + Sp ≤ F' - C0)
    (hanc : r * (p - x0) * (q - y0) + S0 = F - C0)
    (hpp : 0 < r * (p' - Xm) * (q' - q)) : False := by
  nlinarith

/-- Arithmetic core of 'the next cutoff lies inside the old `y`-thresholds'. -/
lemma ar_inside_y (r p p' q q' x0 y0 S0 Sm Sp hC F F' C0 Ym : ℝ)
    (hlow : S0 - (p' - p) * (r * (q - y0)) - (Ym - q) * (r * (p - x0)) + (p' - p) * (Ym - q) * hC ≤ Sm)
    (hsl : -((q' - Ym) * (r * (p - x0))) ≤ Sp - Sm)
    (hbnd : F' - F ≤ (r + hC) * (Ym - q) * (p' - p))
    (hv : r * (p' - x0) * (q' - y0) + Sp ≤ F' - C0)
    (hanc : r * (p - x0) * (q - y0) + S0 = F - C0)
    (hpp : 0 < r * (q' - Ym) * (p' - p)) : False := by
  nlinarith

/-- Arithmetic core of 'the gap `d` is positive'. -/
lemma ar_gap (r p p' q q' x0 y0 Sp Sn hC F F' C0 Xn : ℝ)
    (hsl : -((Xn - p') * (r * (q - y0))) ≤ Sn - Sp)
    (hvR : r * (Xn - x0) * (q' - y0) + Sn ≤ F' - C0)
    (hLz : r * (p' - x0) * (q' - y0) + Sp = F - C0 + (r + hC) * (p' - p) * (q' - q))
    (hcon : F' - F - (r + hC) * (p' - p) * (q' - q) ≤ 0)
    (hpp : 0 < r * (Xn - p') * (q' - q)) : False := by
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **One update** (§5.2–5.3): from the state at `cut c`, process the old pool `[c, c')` and add the
product hinge with coefficient `AB/d`; the state moves to `cut c'` and the reciprocal drops by the pool's
charge. `hmean`: the pool's means are below the previous pool's; `hdom`: at the first update, the pool is
dominated by the merged window on one mean axis. -/
lemma hstate_step (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b lo : ℕ) (hb : b < K) (r : ℝ) (hr : 0 < r)
    (hrdef : r = (G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
      ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2)))
    (hlo : lo ≤ b) (c c' : ℕ) (hcc : c < c') (hc'b : c' ≤ b) (hs : List (ℝ × ℝ × ℝ)) (acc mX mY : ℝ)
    (st : HState G cut b lo r c hs acc mX mY)
    (hmean : hs ≠ [] → meanX (gridIval G cut cell) (c, c') ≤ mX ∧ meanY (gridIval G cut cell) (c, c') ≤ mY)
    (hdom : hs = [] → meanX (gridIval G cut cell) (c, c') ≤ meanX (gridIval G cut cell) (lo, b + 1) ∨
      meanY (gridIval G cut cell) (c, c') ≤ meanY (gridIval G cut cell) (lo, b + 1)) :
    ∃ h' : ℝ × ℝ × ℝ, HState G cut b lo r c' (h' :: hs) (acc + charge (gridIval G cut cell) (c, c'))
      (meanX (gridIval G cut cell) (c, c')) (meanY (gridIval G cut cell) (c, c')) := by
  -- facts from the grid
  obtain ⟨ex, ey, ef⟩ := segs_eq G cut cell c c' hcc.le
  obtain ⟨px, py, pf⟩ := segs_pos G π hm hP hM K cut cell hS c c' hcc (by omega)
  obtain ⟨ex2, ey2, ef2⟩ := segs_eq G cut cell c' (b + 1) (by omega)
  obtain ⟨px2, py2, pf2⟩ := segs_pos G π hm hP hM K cut cell hS c' (b + 1) (by omega) (by omega)
  obtain ⟨exW, eyW, efW⟩ := segs_eq G cut cell lo (b + 1) (by omega)
  obtain ⟨pxW, pyW, pfW⟩ := segs_pos G π hm hP hM K cut cell hS lo (b + 1) (by omega) (by omega)
  have hmX : meanX (gridIval G cut cell) (c, c') = (G.cum (cut c').1 (cut c').2 - G.cum (cut c).1 (cut c).2) /
      (G.X (cut c').1 - G.X (cut c).1) := by unfold meanX; rw [ex, ef]
  have hmY : meanY (gridIval G cut cell) (c, c') = (G.cum (cut c').1 (cut c').2 - G.cum (cut c).1 (cut c).2) /
      (G.Y (cut c').2 - G.Y (cut c).2) := by unfold meanY; rw [ey, ef]
  have hch : charge (gridIval G cut cell) (c, c') = (G.X (cut c').1 - G.X (cut c).1) *
      (G.Y (cut c').2 - G.Y (cut c).2) / (G.cum (cut c').1 (cut c').2 - G.cum (cut c).1 (cut c).2) := by
    unfold charge; rw [ex, ey, ef]
  have hmXW : meanX (gridIval G cut cell) (lo, b + 1) = (G.cum (cut (b + 1)).1 (cut (b + 1)).2 -
      G.cum (cut lo).1 (cut lo).2) / (G.X (cut (b + 1)).1 - G.X (cut lo).1) := by unfold meanX; rw [exW, efW]
  have hmYW : meanY (gridIval G cut cell) (lo, b + 1) = (G.cum (cut (b + 1)).1 (cut (b + 1)).2 -
      G.cum (cut lo).1 (cut lo).2) / (G.Y (cut (b + 1)).2 - G.Y (cut lo).2) := by unfold meanY; rw [eyW, efW]
  rw [ex] at px
  rw [ey] at py
  rw [ef] at pf
  rw [ex2] at px2
  rw [ey2] at py2
  rw [ef2] at pf2
  rw [exW] at pxW
  rw [eyW] at pyW
  rw [efW] at pfW
  rw [hmX, hmY, hch]
  rw [hmX, hmY] at hmean
  rw [hmX, hmY, hmXW, hmYW] at hdom
  -- index facts
  have hi1 : (cut c).1 < (cut c').1 := by
    by_contra hcon; push Not at hcon; have := hk_X_mono G hcon; linarith
  have hj1 : (cut c).2 < (cut c').2 := by
    by_contra hcon; push Not at hcon; have := hk_Y_mono G hcon; linarith
  have hi2 : (cut c').1 < (cut (b + 1)).1 := by
    by_contra hcon; push Not at hcon; have := hk_X_mono G hcon; linarith
  have hj2 : (cut c').2 < (cut (b + 1)).2 := by
    by_contra hcon; push Not at hcon; have := hk_Y_mono G hcon; linarith
  obtain ⟨-, -, hRx, hCy⟩ := next_cut_bounds G π hM K cut cell hS b hb
  -- the birth at `cut c'`
  have hc'K : c' < K := by omega
  have hbir := hS.birth c' hc'K
  have hcut' := hS.cut_eq c' hc'K
  have e1' : (cut c').1 = (cell c').1.val := by rw [hcut']
  have e2' : (cut c').2 = (cell c').2.val := by rw [hcut']
  have harmR := birth_cum_row G π hP (cell c') hbir
  have harmC := birth_cum_col G π hP (cell c') hbir
  rw [← e1', ← e2'] at harmR harmC
  have hXs := X_succ G (cut c').1 (by omega)
  have hYs := Y_succ G (cut c').2 (by omega)
  have hdx' := G.dx_pos ⟨(cut c').1, by omega⟩
  have hdy' := G.dy_pos ⟨(cut c').2, by omega⟩
  obtain ⟨hpos, hcY, hcX, hanc, hbelow, hrec, hfar, hmeans, hstart⟩ := st
  have hv := hbelow (cut c').1 (cut c').2 hi1.le hi2.le hj1.le hj2.le
  have hvR := hbelow ((cut c').1 + 1) (cut c').2 (by omega) (by omega) hj1.le hj2.le
  have hvC := hbelow (cut c').1 ((cut c').2 + 1) hi1.le hi2.le (by omega) (by omega)
  -- abbreviations
  set x0 := G.X (cut lo).1 with hx0
  set y0 := G.Y (cut lo).2 with hy0
  set C0 := G.cum (cut lo).1 (cut lo).2 with hC0
  set p := G.X (cut c).1 with hp
  set q := G.Y (cut c).2 with hq
  set p' := G.X (cut c').1 with hp'
  set q' := G.Y (cut c').2 with hq'
  set F := G.cum (cut c).1 (cut c).2 with hF
  set F' := G.cum (cut c').1 (cut c').2 with hF'
  set PX := G.X (cut (b + 1)).1 with hPX
  set QY := G.Y (cut (b + 1)).2 with hQY
  set T := G.cum (cut (b + 1)).1 (cut (b + 1)).2 with hT
  have hCnn : ∀ h ∈ hs, 0 ≤ h.1 := fun h hh => (hpos h hh).1.le
  have hk0pos : 0 < r + hkC hs := add_pos_of_pos_of_nonneg hr (hkC_nonneg hs hCnn)
  have hXY : ∀ h ∈ hs, p ≤ h.2.1 ∧ q ≤ h.2.2 := fun h hh => ⟨(hpos h hh).2.1.le, (hpos h hh).2.2.le⟩
  -- mean bounds against the old thresholds
  have hbX : ∀ h ∈ hs, F' - F ≤ (r + hkC hs) * (h.2.1 - p) * (q' - q) := by
    intro h hh
    have h1 := (hmean (List.ne_nil_of_mem hh)).2
    have h2 := (hmeans h hh).1
    rw [div_le_iff₀ py] at h1
    calc F' - F ≤ mY * (q' - q) := h1
      _ ≤ (r + hkC hs) * (h.2.1 - p) * (q' - q) := mul_le_mul_of_nonneg_right h2 py.le
  have hbY : ∀ h ∈ hs, F' - F ≤ (r + hkC hs) * (h.2.2 - q) * (p' - p) := by
    intro h hh
    have h1 := (hmean (List.ne_nil_of_mem hh)).1
    have h2 := (hmeans h hh).2
    rw [div_le_iff₀ px] at h1
    calc F' - F ≤ mX * (p' - p) := h1
      _ ≤ (r + hkC hs) * (h.2.2 - q) * (p' - p) := mul_le_mul_of_nonneg_right h2 px.le
  -- (i) the next cutoff lies inside the old `x`-thresholds
  have hdx : ∀ h ∈ hs, p' - p ≤ h.2.1 - p := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hlt⟩ := hcon
    obtain ⟨hmn, hmnmem, hmnle⟩ := hs.toFinset.exists_min_image (fun h => h.2.1)
      ⟨h0, List.mem_toFinset.2 hh0⟩
    have hmn' := List.mem_toFinset.1 hmnmem
    have hmle : ∀ h ∈ hs, hmn.2.1 ≤ h.2.1 := fun h hh => hmnle h (List.mem_toFinset.2 hh)
    have hu0 : 0 ≤ hmn.2.1 - p := by linarith [(hpos hmn hmn').2.1]
    have hult : hmn.2.1 < p' := by linarith [hmle h0 hh0]
    have hlow := hkS_lower p q (hmn.2.1 - p) (q' - q) hu0 py.le hs (fun h hh => ⟨hCnn h hh,
      by linarith [hmle h hh], by linarith [(hXY h hh).2]⟩)
    rw [show p + (hmn.2.1 - p) = hmn.2.1 by ring, show q + (q' - q) = q' by ring] at hlow
    have hsl := hkS_slope_x hmn.2.1 p' q' q hult.le (by linarith) hs (fun h hh => ⟨hCnn h hh, (hXY h hh).2⟩)
    have hbnd := hbX hmn hmn'
    have hpp := mul_pos (mul_pos hr (sub_pos.2 hult)) py
    unfold hkL at hv hanc
    rw [hcY, hcX] at hlow
    rw [hcY] at hsl
    exact ar_inside_x r p p' q q' x0 y0 _ _ _ (hkC hs) F F' C0 hmn.2.1 hlow hsl hbnd hv hanc hpp
  -- (ii) and inside the old `y`-thresholds
  have hdy : ∀ h ∈ hs, q' - q ≤ h.2.2 - q := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hlt⟩ := hcon
    obtain ⟨hmn, hmnmem, hmnle⟩ := hs.toFinset.exists_min_image (fun h => h.2.2)
      ⟨h0, List.mem_toFinset.2 hh0⟩
    have hmn' := List.mem_toFinset.1 hmnmem
    have hmle : ∀ h ∈ hs, hmn.2.2 ≤ h.2.2 := fun h hh => hmnle h (List.mem_toFinset.2 hh)
    have hu0 : 0 ≤ hmn.2.2 - q := by linarith [(hpos hmn hmn').2.2]
    have hult : hmn.2.2 < q' := by linarith [hmle h0 hh0]
    have hlow := hkS_lower_y p q (p' - p) (hmn.2.2 - q) px.le hu0 hs (fun h hh => ⟨hCnn h hh,
      by linarith [hmle h hh], by linarith [(hXY h hh).1]⟩)
    rw [show p + (p' - p) = p' by ring, show q + (hmn.2.2 - q) = hmn.2.2 by ring] at hlow
    have hsl := hkS_slope_y hmn.2.2 q' p' p hult.le (by linarith) hs (fun h hh => ⟨hCnn h hh, (hXY h hh).1⟩)
    have hbnd := hbY hmn hmn'
    have hpp := mul_pos (mul_pos hr (sub_pos.2 hult)) px
    unfold hkL at hv hanc
    rw [hcY, hcX] at hlow
    rw [hcX] at hsl
    exact ar_inside_y r p p' q q' x0 y0 _ _ _ (hkC hs) F F' C0 hmn.2.2 hlow hsl hbnd hv hanc hpp
  -- (iii) the bilinear formula at the next cutoff
  have hex := hkS_exact p q (p' - p) (q' - q) px.le py.le hs (fun h hh => ⟨hdx h hh, hdy h hh⟩)
  rw [show p + (p' - p) = p' by ring, show q + (q' - q) = q' by ring] at hex
  have hLz : hkL r x0 y0 hs p' q' = F - C0 + (r + hkC hs) * (p' - p) * (q' - q) := by
    unfold hkL at hanc ⊢
    rw [hex, hcY, hcX]
    linear_combination hanc
  -- (iv) the gap `d = Δf − K Δx Δy` is positive (empty arm of the new birth)
  have hdpos : 0 < F' - F - (r + hkC hs) * (p' - p) * (q' - q) := by
    by_contra hcon
    push Not at hcon
    have hsl := hkS_slope_x p' (G.X ((cut c').1 + 1)) q' q (by linarith) (by linarith) hs
      (fun h hh => ⟨hCnn h hh, (hXY h hh).2⟩)
    rw [hcY] at hsl
    have hpp : 0 < r * (G.X ((cut c').1 + 1) - p') * (q' - q) := by
      rw [hXs]
      exact mul_pos (mul_pos hr hdx') py
    unfold hkL at hvR hLz
    rw [harmR] at hvR
    exact ar_gap r p p' q q' x0 y0 _ _ (hkC hs) F F' C0 _ hsl hvR hLz hcon hpp
  set d := F' - F - (r + hkC hs) * (p' - p) * (q' - q) with hd
  set A := (r + hkC hs) * (q' - q) with hA
  set B := (r + hkC hs) * (p' - p) with hB
  have hApos : 0 < A := mul_pos hk0pos py
  have hBpos : 0 < B := mul_pos hk0pos px
  have hdA : 0 < d / A := div_pos hdpos hApos
  have hdB : 0 < d / B := div_pos hdpos hBpos
  have hC' : 0 < A * B / d := div_pos (mul_pos hApos hBpos) hdpos
  have hga := hinge_algebra (r + hkC hs) (p' - p) (q' - q) (F' - F) hk0pos px py hdpos
  have hXid : p' + d / A = p + (F' - F) / A := by
    rw [hd, hA]
    field_simp
    ring
  have hYid : q' + d / B = q + (F' - F) / B := by
    rw [hd, hB]
    field_simp
    ring
  have hX'le : ∀ h ∈ hs, p' + d / A ≤ h.2.1 := by
    intro h hh
    rw [hXid]
    have : (F' - F) / A ≤ h.2.1 - p := by
      rw [div_le_iff₀ hApos, hA]
      calc F' - F ≤ (r + hkC hs) * (h.2.1 - p) * (q' - q) := hbX h hh
        _ = (h.2.1 - p) * ((r + hkC hs) * (q' - q)) := by ring
    linarith
  have hY'le : ∀ h ∈ hs, q' + d / B ≤ h.2.2 := by
    intro h hh
    rw [hYid]
    have : (F' - F) / B ≤ h.2.2 - q := by
      rw [div_le_iff₀ hBpos, hB]
      calc F' - F ≤ (r + hkC hs) * (h.2.2 - q) * (p' - p) := hbY h hh
        _ = (h.2.2 - q) * ((r + hkC hs) * (p' - p)) := by ring
    linarith
  have hBA : A * B / d * (d / A) = B := by field_simp
  have hAB : A * B / d * (d / B) = A := by field_simp
  have hprod : A * B / d * (d / A) * (d / B) = d := by rw [hBA]; field_simp
  have hK'pos : 0 < r + (A * B / d + hkC hs) := by linarith
  -- far corner: every hinge vanishes there
  have hfar' : ∀ h ∈ (A * B / d, p' + d / A, q' + d / B) :: hs, h.2.1 ≤ PX ∨ h.2.2 ≤ QY := by
    intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · by_cases hne : hs = []
      · have hcl := hstart hne
        subst hne
        have hpx : p = x0 := by rw [hp, hx0, hcl]
        have hqy : q = y0 := by rw [hq, hy0, hcl]
        have hFC : F = C0 := by rw [hF, hC0, hcl]
        have hC0' : hkC ([] : List (ℝ × ℝ × ℝ)) = 0 := by simp [hkC]
        have hrr : r * (PX - x0) * (QY - y0) = T - C0 := by rw [hrdef]; exact rate_mul _ _ _ pxW pyW
        rcases hdom rfl with hdm | hdm
        · right
          show q' + d / B ≤ QY
          rw [hYid]
          rw [div_le_div_iff₀ px pxW] at hdm
          have : (F' - F) / B ≤ QY - y0 := by
            rw [div_le_iff₀ hBpos, hB, hC0']
            have h3 : (F' - F) * (PX - x0) ≤ ((QY - y0) * ((r + 0) * (p' - p))) * (PX - x0) := by
              calc (F' - F) * (PX - x0) ≤ (T - C0) * (p' - p) := hdm
                _ = _ := by rw [← hrr]; ring
            exact le_of_mul_le_mul_right h3 pxW
          linarith
        · left
          show p' + d / A ≤ PX
          rw [hXid]
          rw [div_le_div_iff₀ py pyW] at hdm
          have : (F' - F) / A ≤ PX - x0 := by
            rw [div_le_iff₀ hApos, hA, hC0']
            have h3 : (F' - F) * (QY - y0) ≤ ((PX - x0) * ((r + 0) * (q' - q))) * (QY - y0) := by
              calc (F' - F) * (QY - y0) ≤ (T - C0) * (q' - q) := hdm
                _ = _ := by rw [← hrr]; ring
            exact le_of_mul_le_mul_right h3 pyW
          linarith
      · obtain ⟨h0, hh0⟩ := List.exists_mem_of_ne_nil hs hne
        rcases hfar h0 hh0 with h1 | h1
        · left
          show p' + d / A ≤ PX
          linarith [hX'le h0 hh0]
        · right
          show q' + d / B ≤ QY
          linarith [hY'le h0 hh0]
    · exact hfar h hh
  refine ⟨(A * B / d, p' + d / A, q' + d / B), ⟨?_, ?_, ?_, ?_, ?_, ?_, hfar', ?_, ?_⟩⟩
  · -- pos
    intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact ⟨hC', by linarith, by linarith⟩
    · exact ⟨(hpos h hh).1, by linarith [hX'le h hh], by linarith [hY'le h hh]⟩
  · -- cancY
    rw [hkY_cons]
    dsimp only
    have hsh := hkY_shift q (q' - q) hs
    rw [show q + (q' - q) = q' by ring] at hsh
    rw [hsh, hcY, show q' + d / B - q' = d / B by ring, hAB, hA]
    ring
  · -- cancX
    rw [hkX_cons]
    dsimp only
    have hsh := hkX_shift p (p' - p) hs
    rw [show p + (p' - p) = p' by ring] at hsh
    rw [hsh, hcX, show p' + d / A - p' = d / A by ring, hBA, hB]
    ring
  · -- anchor
    unfold hkL at hLz ⊢
    rw [hkS_cons]
    dsimp only
    rw [show p' + d / A - p' = d / A by ring, show q' + d / B - q' = d / B by ring,
      max_eq_left hdA.le, max_eq_left hdB.le, hprod]
    linear_combination hLz + hd
  · -- below
    have hCnn' : ∀ h ∈ (A * B / d, p' + d / A, q' + d / B) :: hs, 0 ≤ h.1 := by
      intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · exact hC'.le
      · exact hCnn h hh
    apply rect_comparison G π hm hP hM K cut cell hS b hb _ _ hi2 hj2
    · exact fun y => hkL_convex_x _ _ _ _ hCnn' y
    · exact fun x => hkL_convex_y _ _ _ _ hCnn' x
    · intro i j hi hi' hj hj' hij
      rcases hij with rfl | rfl
      · -- near column edge `x = p'`
        show hkL r x0 y0 _ p' (G.Y j) ≤ G.cum (cut c').1 j - C0
        have hYj : q' ≤ G.Y j := hk_Y_mono G hj
        have hmono := cum_mono G (le_refl (cut c').1) hj
        by_cases hyY : G.Y j ≤ q' + d / B
        · have hex2 := hkS_exact p q (p' - p) (G.Y j - q) px.le (by linarith) hs
            (fun h hh => ⟨hdx h hh, by linarith [hY'le h hh]⟩)
          rw [show p + (p' - p) = p' by ring, show q + (G.Y j - q) = G.Y j by ring] at hex2
          unfold hkL at hanc ⊢
          rw [hkS_cons]
          dsimp only
          rw [show p' + d / A - p' = d / A by ring, max_eq_left hdA.le, max_eq_left (by linarith : 0 ≤ q' + d / B - G.Y j),
            hex2, hcY, hcX]
          have e : A * B / d * (d / A) * (q' + d / B - G.Y j) = B * (q' - G.Y j) + d := by
            rw [hBA]
            field_simp
            ring
          have : r * (p' - x0) * (G.Y j - y0) + (A * B / d * (d / A) * (q' + d / B - G.Y j) +
              (hkS hs p q - (p' - p) * (r * (q - y0)) - (G.Y j - q) * (r * (p - x0)) +
                (p' - p) * (G.Y j - q) * hkC hs)) = F' - C0 := by
            rw [e]
            linear_combination hanc + hd + hB
          rw [this]
          linarith
        · have hz : max (q' + d / B - G.Y j) 0 = 0 := max_eq_right (by linarith)
          have hold := hbelow (cut c').1 j hi1.le hi2.le (le_trans hj1.le hj) hj'
          unfold hkL at hold ⊢
          rw [hkS_cons]
          dsimp only
          rw [hz, mul_zero, zero_add]
          exact hold
      · -- near row edge `y = q'`
        show hkL r x0 y0 _ (G.X i) q' ≤ G.cum i (cut c').2 - C0
        have hXi : p' ≤ G.X i := hk_X_mono G hi
        have hmono := cum_mono G hi (le_refl (cut c').2)
        by_cases hxX : G.X i ≤ p' + d / A
        · have hex2 := hkS_exact p q (G.X i - p) (q' - q) (by linarith) py.le hs
            (fun h hh => ⟨by linarith [hX'le h hh], hdy h hh⟩)
          rw [show p + (G.X i - p) = G.X i by ring, show q + (q' - q) = q' by ring] at hex2
          unfold hkL at hanc ⊢
          rw [hkS_cons]
          dsimp only
          rw [show q' + d / B - q' = d / B by ring, max_eq_left hdB.le,
            max_eq_left (by linarith : 0 ≤ p' + d / A - G.X i), hex2, hcY, hcX]
          have e : A * B / d * (p' + d / A - G.X i) * (d / B) = A * (p' - G.X i) + d := by
            rw [mul_right_comm, hAB]
            field_simp
            ring
          have : r * (G.X i - x0) * (q' - y0) + (A * B / d * (p' + d / A - G.X i) * (d / B) +
              (hkS hs p q - (G.X i - p) * (r * (q - y0)) - (q' - q) * (r * (p - x0)) +
                (G.X i - p) * (q' - q) * hkC hs)) = F' - C0 := by
            rw [e]
            linear_combination hanc + hd + hA
          rw [this]
          linarith
        · have hz : max (p' + d / A - G.X i) 0 = 0 := max_eq_right (by linarith)
          have hold := hbelow i (cut c').2 (le_trans hi1.le hi) hi' hj1.le hj2.le
          unfold hkL at hold ⊢
          rw [hkS_cons]
          dsimp only
          rw [hz, mul_zero, zero_mul, zero_add]
          exact hold
    · -- far corner
      show hkL r x0 y0 _ PX QY ≤ T - C0
      unfold hkL
      rw [hkS_far PX QY _ hfar', add_zero, hrdef]
      exact le_of_eq (rate_mul _ _ _ pxW pyW)
  · -- recip
    rw [hkC_cons]
    dsimp only
    have h1 : 1 / (r + (A * B / d + hkC hs)) = 1 / (r + hkC hs) - (p' - p) * (q' - q) / (F' - F) := by
      rw [show r + (A * B / d + hkC hs) = (r + hkC hs) + A * B / d by ring]
      exact hga.1
    rw [h1, hrec]
    ring
  · -- means
    intro h hh
    rw [hkC_cons]
    dsimp only
    have hK' : r + (A * B / d + hkC hs) = (r + hkC hs) + A * B / d := by ring
    have hmY' : (r + (A * B / d + hkC hs)) * (d / A) = (F' - F) / (q' - q) := by rw [hK']; exact hga.2.1
    have hmX' : (r + (A * B / d + hkC hs)) * (d / B) = (F' - F) / (p' - p) := by rw [hK']; exact hga.2.2
    rcases List.mem_cons.1 hh with rfl | hh
    · dsimp only
      rw [show p' + d / A - p' = d / A by ring, show q' + d / B - q' = d / B by ring, hmY', hmX']
      exact ⟨le_refl _, le_refl _⟩
    · constructor
      · rw [← hmY']
        exact mul_le_mul_of_nonneg_left (by linarith [hX'le h hh]) hK'pos.le
      · rw [← hmX']
        exact mul_le_mul_of_nonneg_left (by linarith [hY'le h hh]) hK'pos.le
  · -- start
    intro hnil
    exact absurd hnil (List.cons_ne_nil _ _)

lemma chain_head_le_last : ∀ (l : List ℕ) (a b : ℕ), (a :: l).IsChain (· < ·) → (a :: l).getLast? = some b →
    a ≤ b := by
  intro l
  induction l with
  | nil =>
    intro a b _ h
    simp at h
    omega
  | cons x l ih =>
    intro a b hc h
    have hc' := List.isChain_cons_cons.1 hc
    have h' : (x :: l).getLast? = some b := h
    have := ih x b hc'.2 h'
    have : a < x := hc'.1
    omega

/-- **The pooling run** (§5.4): process the old pools left to right from any valid state. -/
lemma hstate_run (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b lo : ℕ) (hb : b < K) (r : ℝ) (hr : 0 < r)
    (hrdef : r = (G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
      ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2)))
    (hlo : lo ≤ b) :
    ∀ (rest : List ℕ) (c : ℕ) (hs : List (ℝ × ℝ × ℝ)) (acc mX mY : ℝ),
      HState G cut b lo r c hs acc mX mY → lo ≤ c →
      (c :: rest).IsChain (· < ·) → (c :: rest).getLast? = some b →
      (∀ c', rest.head? = some c' → hs ≠ [] →
        meanX (gridIval G cut cell) (c, c') ≤ mX ∧ meanY (gridIval G cut cell) (c, c') ≤ mY) →
      (blocksOf (c :: rest)).IsChain (fun P Q => meanX (gridIval G cut cell) Q ≤ meanX (gridIval G cut cell) P ∧
        meanY (gridIval G cut cell) Q ≤ meanY (gridIval G cut cell) P) →
      (hs = [] → ∀ c', rest.head? = some c' →
        meanX (gridIval G cut cell) (c, c') ≤ meanX (gridIval G cut cell) (lo, b + 1) ∨
        meanY (gridIval G cut cell) (c, c') ≤ meanY (gridIval G cut cell) (lo, b + 1)) →
      (gridIval G cut cell b).ρ ≤ 1 / r - (acc + ((blocksOf (c :: rest)).map (charge (gridIval G cut cell))).sum) := by
  intro rest
  induction rest with
  | nil =>
    intro c hs acc mX mY st _ _ hlast _ _ _
    have hcb : c = b := by simpa using hlast
    subst hcb
    have := hstate_final G π hm hP hM K cut cell hS c lo hb r hr hs acc mX mY st
    simpa [blocksOf] using this
  | cons c' rest' ih =>
    intro c hs acc mX mY st hloc hchain hlast hmean hblocks hdom
    have hc2 := List.isChain_cons_cons.1 hchain
    have hlast' : (c' :: rest').getLast? = some b := hlast
    have hc'b := chain_head_le_last rest' c' b hc2.2 hlast'
    obtain ⟨h', st'⟩ := hstate_step G π hm hP hM K cut cell hS b lo hb r hr hrdef hlo c c' hc2.1 hc'b hs acc
      mX mY st (fun hne => hmean c' rfl hne) (fun hnil => hdom hnil c' rfl)
    have hbl : blocksOf (c :: c' :: rest') = (c, c') :: blocksOf (c' :: rest') := rfl
    rw [hbl] at hblocks ⊢
    have hmean' : ∀ c'', rest'.head? = some c'' → h' :: hs ≠ [] →
        meanX (gridIval G cut cell) (c', c'') ≤ meanX (gridIval G cut cell) (c, c') ∧
        meanY (gridIval G cut cell) (c', c'') ≤ meanY (gridIval G cut cell) (c, c') := by
      intro c'' hhd _
      obtain ⟨tl, rfl⟩ := exists_cons_of_head? hhd
      have hbl2 : blocksOf (c' :: c'' :: tl) = (c', c'') :: blocksOf (c'' :: tl) := rfl
      rw [hbl2] at hblocks
      exact (List.isChain_cons_cons.1 hblocks).1
    have := ih c' (h' :: hs) (acc + charge (gridIval G cut cell) (c, c')) _ _ st' (by omega) hc2.2 hlast'
      hmean' hblocks.tail (fun hnil => absurd hnil (List.cons_ne_nil _ _))
    rw [List.map_cons, List.sum_cons]
    linarith

/-- **ChainHyp for grids** (§5.2–5.4): the input of the stack lemma.
Informal: in the merged window `[lo, b+1)`, start with `L = r x y` (`r = T/(PQ)`, valid by the window
bound) and process the old pools' endpoints left to right.
* Inside the thresholds (`hkS_lower` and `hkS_slope_x` at the nearest threshold, in `hstate_step`): the next cutoff
  lies strictly before the old thresholds. The empty arm excludes equality.
* Then the bilinear formula gives `d = Δf − KΔxΔy > 0`, and the new product with coefficient `AB/d` keeps
  `L ≤ G`: the near edges are `max(L_old, G(z'))` by slope cancellation; the far edges follow from
  convexity of `L`, concavity of `G` and the endpoint bounds; then the M3 comparison.
* The thresholds nest because the old pools' means decrease. The first product fits the dominated axis.
* The reciprocals decrease by exactly the old pools' charges (`hinge_algebra`), and the marked cell of
  the last birth has density `≥ K'` (its empty arm cannot pass the nearest threshold). -/
theorem hinge_chain (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) :
    ChainHyp (gridIval G cut cell) K := by
  intro cuts lo b hb hhead hlast hchain hmeans hdom
  obtain ⟨rest, rfl⟩ := exists_cons_of_head? hhead
  have hlo := chain_head_le_last rest lo b hchain hlast
  obtain ⟨exW, eyW, efW⟩ := segs_eq G cut cell lo (b + 1) (by omega)
  obtain ⟨pxW, pyW, pfW⟩ := segs_pos G π hm hP hM K cut cell hS lo (b + 1) (by omega) (by omega)
  have hcharge : charge (gridIval G cut cell) (lo, b + 1) =
      1 / ((G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
        ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2))) := by
    unfold charge
    rw [exW, eyW, efW, one_div_div]
  rw [exW] at pxW
  rw [eyW] at pyW
  rw [efW] at pfW
  have hr : 0 < (G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
      ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2)) :=
    div_pos pfW (mul_pos pxW pyW)
  have st0 := hstate_init G π hm hP hM K cut cell hS b lo hb hlo 0 0
  have hrun := hstate_run G π hm hP hM K cut cell hS b lo hb _ hr rfl hlo rest lo [] 0 0 0 st0 le_rfl
    hchain hlast (fun _ _ hne => absurd rfl hne) hmeans (fun _ c' hhd => by
      have hmem : (lo, c') ∈ blocksOf (lo :: rest) := by
        obtain ⟨tl, rfl⟩ := exists_cons_of_head? hhd
        show (lo, c') ∈ (lo, c') :: blocksOf (c' :: tl)
        exact List.mem_cons_self
      rcases hdom with h1 | h1
      · exact Or.inl (h1 _ hmem)
      · exact Or.inr (h1 _ hmem))
  rw [hcharge]
  linarith

end LohBlueprint

-- ===== M24Assembly =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- Scaling the masses by `c > 0` keeps optimisers (the objective and `E` scale by `c`). -/
lemma optimizer_scale {N : ℕ} (R : Fin N → Fin N → Prop) (p : Mass N) (u : Fin N → ℝ) (c : ℝ)
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hu : IsOptimizer R p u) :
    IsOptimizer R (fun i => c * p i) u := by
  obtain ⟨⟨hu0, hupos, huch⟩, huE⟩ := hu
  have hpos : ∀ i, 0 < c * p i ↔ 0 < p i := fun i => mul_pos_iff_of_pos_left hc
  have hfeas : ∀ d, Feasible R (fun i => c * p i) d ↔ Feasible R p d := fun d => by
    unfold Feasible
    simp only [hpos]
  have hobj : ∀ d, obj (fun i => c * p i) d = c * obj p d := fun d => by
    unfold obj
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcp : ∀ i, 0 ≤ c * p i := fun i => mul_nonneg hc.le (hp i)
  have hfu : Feasible R (fun i => c * p i) u := (hfeas u).mpr ⟨hu0, hupos, huch⟩
  refine ⟨hfu, le_antisymm ?_ (E_le_obj R _ hcp u hfu)⟩
  rw [hobj, huE]
  unfold E
  apply le_csInf ⟨obj (fun i => c * p i) u, Set.mem_image_of_mem _ hfu⟩
  rintro _ ⟨d, hd, rfl⟩
  rw [hobj]
  exact mul_le_mul_of_nonneg_left (E_le_obj R p hp d ((hfeas d).mp hd)) hc.le

/-- **Proposition 6.**
Informal: list all births in processing order as `cell 0, …, cell (K−1)` (the first processed cell is a
birth). Set `cut K = (R, C)` and apply `marks_le` with `hinge_chain`, `cutoffs_increasing` and
`prefix_bounds`. -/
theorem birth_lemma (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) : π.birthSum ≤ G.side := by
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin G.R × Fin G.C), B = univ.filter (fun c => π.IsBirth c) := ⟨_, rfl⟩
  have hside0 : 0 ≤ G.side := Finset.sum_nonneg fun i _ => (G.dx_pos i).le
  have hbs : π.birthSum = ∑ c ∈ B, G.invDensity c := by
    rw [hB]
    rfl
  rcases B.eq_empty_or_nonempty with hBe | ⟨c0, hc0⟩
  · rw [hbs, hBe, Finset.sum_empty]
    exact hside0
  obtain ⟨K, hK⟩ : ∃ K, K = B.card := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hK]
    exact Finset.card_pos.mpr ⟨c0, hc0⟩
  have hRcard : (B.image π.rank).card = K := by
    rw [hK]
    exact Finset.card_image_of_injective _ π.inj
  -- births listed by increasing rank
  obtain ⟨f, hfdef⟩ : ∃ f, f = (B.image π.rank).orderEmbOfFin hRcard := ⟨_, rfl⟩
  have hfmono : StrictMono f := by
    rw [hfdef]
    exact OrderEmbedding.strictMono _
  have hfmem : ∀ k : Fin K, ∃ c ∈ B, π.rank c = f k := fun k => by
    rw [hfdef]
    exact Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hRcard k)
  have hfrange : ∀ c ∈ B, ∃ k, f k = π.rank c := fun c hc => by
    have h1 : π.rank c ∈ Set.range f := by
      rw [hfdef, Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hc)
    exact h1
  obtain ⟨pick, hpick⟩ : ∃ pick : Fin K → Fin G.R × Fin G.C, ∀ k, pick k ∈ B ∧ π.rank (pick k) = f k :=
    ⟨fun k => Classical.choose (hfmem k), fun k => Classical.choose_spec (hfmem k)⟩
  obtain ⟨cell, hcell⟩ : ∃ cell : ℕ → Fin G.R × Fin G.C,
      cell = fun n => if h : n < K then pick ⟨n, h⟩ else c0 := ⟨_, rfl⟩
  have hcellB : ∀ n (h : n < K), cell n = pick ⟨n, h⟩ := fun n h => by
    rw [hcell]
    exact dif_pos h
  obtain ⟨cut, hcut⟩ : ∃ cut : ℕ → ℕ × ℕ,
      cut = fun n => if n < K then ((cell n).1.val, (cell n).2.val) else (G.R, G.C) := ⟨_, rfl⟩
  have hbirth : ∀ k < K, π.IsBirth (cell k) := fun k hk => by
    rw [hcellB k hk]
    have h1 := (hpick ⟨k, hk⟩).1
    rw [hB] at h1
    exact (Finset.mem_filter.mp h1).2
  have hS : Selected G π K cut cell :=
    { pos := hKpos
      birth := hbirth
      cut_eq := fun k hk => by
        rw [hcut]
        exact if_pos hk
      ordered := fun k hk => by
        rw [hcellB k (by omega), hcellB (k + 1) hk, (hpick _).2, (hpick _).2]
        exact hfmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      first := fun c hc => by
        obtain ⟨cs, hcs, hmin⟩ := Finset.exists_min_image (univ.filter (fun c => G.Occ c)) π.rank
          ⟨c, by simp [hc]⟩
        have hcsOcc := (Finset.mem_filter.mp hcs).2
        have hcsB : cs ∈ B := by
          rw [hB]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcsOcc, fun j hj => hmin _ (by simp [hj]),
            fun i hi => hmin _ (by simp [hi])⟩
        obtain ⟨j, hj⟩ := hfrange cs hcsB
        rw [hcellB 0 hKpos, (hpick _).2]
        calc f ⟨0, hKpos⟩ ≤ f j := hfmono.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
          _ = π.rank cs := hj
          _ ≤ π.rank c := hmin c (by simp [hc])
      last := by
        rw [hcut]
        exact if_neg (lt_irrefl K) }
  have hpb := prefix_bounds G π hm K cut cell hS hP hM
  have hmarks := marks_le (gridIval G cut cell) K G.side
    (cutoffs_increasing G π hm hP hM K cut cell hS).2 (hinge_chain G π hm hP hM K cut cell hS) hpb.1 hpb.2
  have hbij : ∑ k ∈ range K, (gridIval G cut cell k).ρ = ∑ c ∈ B, G.invDensity c := by
    refine Finset.sum_bij (fun k _ => cell k) (fun k hk => ?_) (fun a ha b hb hab => ?_)
      (fun c hc => ?_) (fun k _ => rfl)
    · have hk' := Finset.mem_range.mp hk
      rw [hcellB k hk']
      exact (hpick _).1
    · have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      rw [hcellB a ha', hcellB b hb'] at hab
      have h1 : f ⟨a, ha'⟩ = f ⟨b, hb'⟩ := by
        rw [← (hpick _).2, ← (hpick _).2, hab]
      have h2 := hfmono.injective h1
      exact Fin.mk.inj_iff.mp h2
    · obtain ⟨k, hk⟩ := hfrange c hc
      refine ⟨k.val, Finset.mem_range.mpr k.isLt, ?_⟩
      rw [hcellB k.val k.isLt]
      apply π.inj
      rw [(hpick _).2]
      exact hk
  rw [hbs, ← hbij]
  exact hmarks

/-- **Statement (3)**, proved from M2 and M4.
Informal: normalise to `total p = 1` (optimisers are unchanged by scaling `p`; both sides scale by `P`).
Then take the joint grid (`jointGrid_exists`). It satisfies precedence and progress (M2a, M2b), its birth sum
is the left side of (3) (M2c), and `birth_lemma` gives `≤ side = 1`. -/
theorem commonMinIneq (N : ℕ) : CommonMinIneq N := by
  intro A B hAB hA hB p u v hp hP hu hv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (total p)⁻¹ := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact inv_pos.mpr hP
  have hqu := optimizer_scale A.rel p u c hcpos hp hu
  have hqv := optimizer_scale B.rel p v c hcpos hp hv
  obtain ⟨q, hq⟩ : ∃ q : Mass N, q = fun i => c * p i := ⟨_, rfl⟩
  rw [← hq] at hqu hqv
  have hq0 : ∀ i, 0 ≤ q i := fun i => by
    rw [hq]
    exact mul_nonneg hcpos.le (hp i)
  have hqtot : total q = 1 := by
    rw [hq]
    unfold total
    rw [← Finset.mul_sum, hc]
    exact inv_mul_cancel₀ hP.ne'
  have hset : Setting A B q u v := ⟨hAB, hA, hB, hq0, hqtot, hqu, hqv⟩
  obtain ⟨J, hJm⟩ := jointGrid_exists A B q u v hset
  have h1 := birth_lemma J.G J.π hJm (JointGrid.precedence hset J) (JointGrid.progress hset J)
  rw [JointGrid.birthSum_eq hset J, J.side_one] at h1
  have hqpos : ∀ i, 0 < q i ↔ 0 < p i := fun i => by
    rw [hq]
    exact mul_pos_iff_of_pos_left hcpos
  have hCM : ∀ i, IsCommonMin A.rel B.rel q i ↔ IsCommonMin A.rel B.rel p i := fun i => by
    unfold IsCommonMin
    simp only [hqpos]
  have hsum : ∑ i ∈ univ.filter (fun i => IsCommonMin A.rel B.rel q i), q i / (u i * v i) =
      c * ∑ i ∈ univ.filter (fun i => IsCommonMin A.rel B.rel p i), p i / (u i * v i) := by
    rw [Finset.filter_congr (fun i _ => hCM i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq]
    ring
  rw [hsum, hc, inv_mul_le_iff₀ hP, mul_one] at h1
  exact h1

end LohBlueprint
