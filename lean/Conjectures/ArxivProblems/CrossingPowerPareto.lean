import Mathlib
import Conjectures.ArxivProblems.CrossingPower.CrossingPowerGeometry
import Conjectures.ArxivProblems.CrossingPower.CharPPlanePrice

/-!
# Sharp Planar Geometry Bounds for Naslund's Crossing Problem (`SharpGeometry`)

Upgrades the baseline `8√2 - 10 ≈ 1.3137` lower bound in `CrossingPowerGeometry`
all the way to the exact 2D two-relay Euclidean ceiling **without** modifying
`CharPPlanePrice` or any `Fp*` / `TensorPriceEngine` module:

1. **Master Rectangular Trade-off (`rect_crossing_dichotomy`)**:
   Places the four sites on the unit-circle inscribed rectangle `(±a, ±b)` with
   `a ≥ 0, b ≥ 0, a² + b² = 1`, width `≤ 2(a + b) ≤ 2√2`, and center-shrinking
   relays `(0, ±δ)` and `(±δ, 0)` at optimal scale `δ = 2^(1/4) / √(log₂ n)`.
   For every field `F` and every `n ≥ 3`:
   - either `log₂ (max r 1) ≥ 2 b · log₂ n - 2^(5/4) · √(log₂ n)`,
   - or     `log₂ (max s 1) ≥ 2 a · log₂ n - 2^(5/4) · √(log₂ n)`.

2. **Milestone 1 — Sharp `√2` Exponent (`crossing_sqrt2_bound`, `crossing_sqrt2_asymptotic`)**:
   Specializing `a = b = 1 / √2` yields, for every field `F` and every `n ≥ 3`:
   `r + s ≥ n ^ √2 · 2 ^ (-2^(5/4) · √(log₂ n))`,
   and in particular `∀ η > 0, ∀ᶠ n, n ^ (√2 - η) ≤ r + s`.

3. **Milestone 2 — Exact Circular `(r, s)` Pareto Frontier
   (`crossing_pareto_circle_exact`, `crossing_pareto_circle_asymptotic`)**:
   Optimizing `(a, b)` on the unit quarter-circle yields, for every field `F` and every `n ≥ 3`:
   `(log (max r 1) / log n + E n)² + (log (max s 1) / log n + E n)² ≥ 4`
   where `E n = 2^(5/4) / √(log₂ n)`, and asymptotically
   `∀ ε > 0, ∀ᶠ n, (log (max r 1) / log n)² + (log (max s 1) / log n)² ≥ 4 - ε`.
-/

noncomputable section
open scoped BigOperators Classical
open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace CharPTensorPrice.ParetoTask
open CharPTensorPrice

/-! ## 1. Unit-Circle Inscribed Rectangle & Parameterized Center-Shrinking Relays -/

/-- Four boundary sites at `(±a, ±b)` in `(i, j, k, l)` order:
`P₀ = (-a, -b)`, `P₁ = (a, -b)`, `P₂ = (-a, b)`, `P₃ = (a, b)`. -/
def rectSites (a b : ℝ) : Fin 4 → Tensor.Plane :=
  ![!₂[-a, -b], !₂[a, -b], !₂[-a, b], !₂[a, b]]

/-- Parameterized horizontal relays `(0, -δ)` and `(0, δ)`. -/
def rectHRelays (δ : ℝ) : Fin 2 → Tensor.Plane := ![!₂[0, -δ], !₂[0, δ]]

/-- Parameterized vertical relays `(-δ, 0)` and `(δ, 0)`. -/
def rectVRelays (δ : ℝ) : Fin 2 → Tensor.Plane := ![!₂[-δ, 0], !₂[δ, 0]]

@[simp] lemma rectSites_0 (a b : ℝ) : rectSites a b 0 = !₂[-a, -b] := rfl
@[simp] lemma rectSites_1 (a b : ℝ) : rectSites a b 1 = !₂[a, -b] := rfl
@[simp] lemma rectSites_2 (a b : ℝ) : rectSites a b 2 = !₂[-a, b] := rfl
@[simp] lemma rectSites_3 (a b : ℝ) : rectSites a b 3 = !₂[a, b] := rfl
@[simp] lemma rectHRelays_0 (δ : ℝ) : rectHRelays δ 0 = !₂[0, -δ] := rfl
@[simp] lemma rectHRelays_1 (δ : ℝ) : rectHRelays δ 1 = !₂[0, δ] := rfl
@[simp] lemma rectVRelays_0 (δ : ℝ) : rectVRelays δ 0 = !₂[-δ, 0] := rfl
@[simp] lemma rectVRelays_1 (δ : ℝ) : rectVRelays δ 1 = !₂[δ, 0] := rfl

/-! ## 2. Exact Euclidean Distances on the Inscribed Rectangle (`a² + b² = 1`) -/

lemma dist_rect_01 {a b : ℝ} (ha : 0 ≤ a) :
    dist (rectSites a b 0) (rectSites a b 1) = 2 * a := by
  rw [rectSites_0, rectSites_1, dist_plane]
  have h : (-a - a) ^ 2 + (-b - -b) ^ 2 = (2 * a) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]

lemma dist_rect_13 {a b : ℝ} (hb : 0 ≤ b) :
    dist (rectSites a b 1) (rectSites a b 3) = 2 * b := by
  rw [rectSites_1, rectSites_3, dist_plane]
  have h : (a - a) ^ 2 + (-b - b) ^ 2 = (2 * b) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]

lemma dist_rect_02 {a b : ℝ} (hb : 0 ≤ b) :
    dist (rectSites a b 0) (rectSites a b 2) = 2 * b := by
  rw [rectSites_0, rectSites_2, dist_plane]
  have h : (-a - -a) ^ 2 + (-b - b) ^ 2 = (2 * b) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]

lemma dist_rect_23 {a b : ℝ} (ha : 0 ≤ a) :
    dist (rectSites a b 2) (rectSites a b 3) = 2 * a := by
  rw [rectSites_2, rectSites_3, dist_plane]
  have h : (-a - a) ^ 2 + (b - b) ^ 2 = (2 * a) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]

lemma dist_rect_03 {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 0) (rectSites a b 3) = 2 := by
  rw [rectSites_0, rectSites_3, dist_plane]
  have h : (-a - a) ^ 2 + (-b - b) ^ 2 = 2 ^ 2 := by nlinarith [hab]
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_rect_30 {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 3) (rectSites a b 0) = 2 := by
  rw [dist_comm, dist_rect_03 hab]

lemma dist_rect_12 {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 1) (rectSites a b 2) = 2 := by
  rw [rectSites_1, rectSites_2, dist_plane]
  have h : (a - -a) ^ 2 + (-b - b) ^ 2 = 2 ^ 2 := by nlinarith [hab]
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_rect_0_H0 {a b δ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 0) (rectHRelays δ 0) = Real.sqrt (1 - 2 * b * δ + δ ^ 2) := by
  rw [rectSites_0, rectHRelays_0, dist_plane]
  congr 1; nlinarith [hab]

lemma dist_rect_1_H0 {a b δ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 1) (rectHRelays δ 0) = Real.sqrt (1 - 2 * b * δ + δ ^ 2) := by
  rw [rectSites_1, rectHRelays_0, dist_plane]
  congr 1; nlinarith [hab]

lemma dist_rect_2_H1 {a b δ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 2) (rectHRelays δ 1) = Real.sqrt (1 - 2 * b * δ + δ ^ 2) := by
  rw [rectSites_2, rectHRelays_1, dist_plane]
  congr 1; nlinarith [hab]

lemma dist_rect_3_H1 {a b δ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 3) (rectHRelays δ 1) = Real.sqrt (1 - 2 * b * δ + δ ^ 2) := by
  rw [rectSites_3, rectHRelays_1, dist_plane]
  congr 1; nlinarith [hab]

lemma dist_rect_H0_H1 {δ : ℝ} (hδ : 0 ≤ δ) :
    dist (rectHRelays δ 0) (rectHRelays δ 1) = 2 * δ := by
  rw [rectHRelays_0, rectHRelays_1, dist_plane]
  have h : ((0 : ℝ) - 0) ^ 2 + (-δ - δ) ^ 2 = (2 * δ) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]

lemma dist_rect_0_V0 {a b δ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 0) (rectVRelays δ 0) = Real.sqrt (1 - 2 * a * δ + δ ^ 2) := by
  rw [rectSites_0, rectVRelays_0, dist_plane]
  congr 1; nlinarith [hab]

lemma dist_rect_2_V0 {a b δ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 2) (rectVRelays δ 0) = Real.sqrt (1 - 2 * a * δ + δ ^ 2) := by
  rw [rectSites_2, rectVRelays_0, dist_plane]
  congr 1; nlinarith [hab]

lemma dist_rect_1_V1 {a b δ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 1) (rectVRelays δ 1) = Real.sqrt (1 - 2 * a * δ + δ ^ 2) := by
  rw [rectSites_1, rectVRelays_1, dist_plane]
  congr 1; nlinarith [hab]

lemma dist_rect_3_V1 {a b δ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (rectSites a b 3) (rectVRelays δ 1) = Real.sqrt (1 - 2 * a * δ + δ ^ 2) := by
  rw [rectSites_3, rectVRelays_1, dist_plane]
  congr 1; nlinarith [hab]

lemma dist_rect_V0_V1 {δ : ℝ} (hδ : 0 ≤ δ) :
    dist (rectVRelays δ 0) (rectVRelays δ 1) = 2 * δ := by
  rw [rectVRelays_0, rectVRelays_1, dist_plane]
  have h : (-δ - δ) ^ 2 + ((0 : ℝ) - 0) ^ 2 = (2 * δ) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]

/-! ## 3. Four-Site Width Bound (`width ≤ 2(a + b) ≤ 2√2`) -/

lemma rect_width_triangle_013 {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) :
    q.width (rectSites a b ∘ ![0, 1, 3]) ≤ a + b + 1 := by
  have htri := Triple.tri q (rectSites a b ∘ ![0, 1, 3])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hq] at htri
  rw [dist_rect_01 ha, dist_rect_13 hb, dist_rect_30 hab] at htri
  linarith

lemma rect_width_triangle_023 {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) :
    q.width (rectSites a b ∘ ![0, 2, 3]) ≤ a + b + 1 := by
  have htri := Triple.tri q (rectSites a b ∘ ![0, 2, 3])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hq] at htri
  rw [dist_rect_02 hb, dist_rect_23 ha, dist_rect_30 hab] at htri
  linarith

/-- Four-site width bound `q.width (rectSites a b) ≤ 2 * (a + b)` via submodularity. -/
theorem rectSites_width_le {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) :
    q.width (rectSites a b) ≤ 2 * (a + b) := by
  let r : Rates F Tensor.Plane := ⟨q.1, Full.rates q⟩
  let A : Finset (Fin 4) := {0, 1, 3}
  let B : Finset (Fin 4) := {0, 2, 3}
  have hsub := @Rates.wid_submodular _ _ _ _ labelCopyBound r (rectSites a b) A B
    ⟨0, (@Finset.mem_inter (Fin 4) (fun x y => Classical.propDecidable (x = y)) 0 A B).mpr
      ⟨by simp [A], by simp [B]⟩⟩
  have hwid_union : ∀ s : Finset (Fin 4), (∀ i, i ∈ s) →
      r.wid (rectSites a b) s = q.width (rectSites a b) := by
    intro s hs
    rw [r.wid_eq (rectSites a b) id (by ext i; simp [hs])]
    rfl
  have hwid_inter : ∀ s : Finset (Fin 4), (∀ i, i ∈ s ↔ i = 0 ∨ i = 3) →
      r.wid (rectSites a b) s = 2 := by
    intro s hs
    have hrange : Set.range (fun c : Bool => cond c (0 : Fin 4) 3) = ↑s := by
      ext i
      simp only [Set.mem_range, Finset.mem_coe, hs]
      constructor
      · rintro ⟨c, rfl⟩; cases c <;> simp
      · rintro (rfl | rfl)
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
    rw [r.wid_eq (rectSites a b) (fun c : Bool => cond c (0 : Fin 4) 3) hrange]
    have hcomp : rectSites a b ∘ (fun c : Bool => cond c (0 : Fin 4) 3) =
        fun c : Bool => cond c (rectSites a b 0) (rectSites a b 3) := by
      funext c; cases c <;> rfl
    change q.width (rectSites a b ∘ (fun c : Bool => cond c (0 : Fin 4) 3)) = _
    rw [hcomp, PlacementMetric.pair, hq, dist_rect_03 hab]
  have h_A : Set.range (![0, 1, 3] : Fin 3 → Fin 4) = ↑A := by
    ext i
    simp only [Set.mem_range, Finset.mem_coe, A, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have h_B : Set.range (![0, 2, 3] : Fin 3 → Fin 4) = ↑B := by
    ext i
    simp only [Set.mem_range, Finset.mem_coe, B, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hwid_A : r.wid (rectSites a b) A ≤ a + b + 1 := by
    rw [r.wid_eq (rectSites a b) ![0, 1, 3] h_A]
    exact rect_width_triangle_013 q hq ha hb hab
  have hwid_B : r.wid (rectSites a b) B ≤ a + b + 1 := by
    rw [r.wid_eq (rectSites a b) ![0, 2, 3] h_B]
    exact rect_width_triangle_023 q hq ha hb hab
  rw [hwid_union _ (fun i =>
        (@Finset.mem_union (Fin 4) (fun x y => Classical.propDecidable (x = y)) A B i).mpr (by
          simp only [A, B, Finset.mem_insert, Finset.mem_singleton]
          fin_cases i <;> simp)),
      hwid_inter _ (fun i =>
        (@Finset.mem_inter (Fin 4) (fun x y => Classical.propDecidable (x = y)) i A B).trans (by
          simp only [A, B, Finset.mem_insert, Finset.mem_singleton]
          fin_cases i <;> simp))] at hsub
  linarith

lemma add_le_sqrt_two {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : a + b ≤ Real.sqrt 2 := by
  have hsq : (a + b) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith [hab, sq_nonneg (a - b)]
  nlinarith [Real.sqrt_nonneg 2]

/-! ## 4. Non-Zero-Padded Cuts (`Fin (max r 1)` and `Fin (max s 1)`) -/

abbrev rectLayout (a b : ℝ) (n : ℕ) :
    Layout Tensor.Plane (Crossing.Quad (Fin n) (Fin n)) :=
  (Layout.wire (rectSites a b 0) (rectSites a b 3) (Fin n)).prod
    (Layout.wire (rectSites a b 1) (rectSites a b 2) (Fin n))

lemma rectLayout_supp (a b : ℝ) (n : ℕ) :
    (rectLayout a b n).supp ⊆ Set.range (rectSites a b) := by
  refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
  · refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨3, rfl⟩)
  · refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨1, rfl⟩)
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨2, rfl⟩)

/-- Exact price of the crossing tensor on `rectLayout a b n`: `4 * bits (Fin n)`. -/
lemma rect_crossing_price {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) {n : ℕ} (hn : 1 ≤ n) :
    q (Raw.of (rectLayout a b n) (tmul (wire (Fin n) F) (wire (Fin n) F))).obj =
      4 * bits (Fin n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change q ((Raw.edge F (rectSites a b 0) (rectSites a b 3) (Fin n)).prod
    (Raw.edge F (rectSites a b 1) (rectSites a b 2) (Fin n))).obj = _
  rw [Raw.prod_obj,
    q.mul (Raw.edge_ne F _ _ (Fin n)) (Raw.edge_ne F _ _ (Fin n)),
    q.edge, q.edge, hq, dist_rect_03 hab, dist_rect_12 hab]
  ring

/-- Horizontal cut on `Fin (max r 1)` (preserves `r` separately from `s`). -/
def hCutMax {F : Type} [Field F] {n r : ℕ}
    (a b : Fin r → Fin n → Fin n → F) :
    Crossing.Cut F (Fin n) (Fin n) (Fin (max r 1)) where
  left i j t := if ht : t.1 < r then a ⟨t.1, ht⟩ i j else 0
  right l k t := if ht : t.1 < r then b ⟨t.1, ht⟩ k l else 0

/-- Vertical cut on `Fin (max s 1)` (preserves `s` separately from `r`). -/
def vCutMax {F : Type} [Field F] {n s : ℕ}
    (u v : Fin s → Fin n → Fin n → F) :
    Crossing.Cut F (Fin n) (Fin n) (Fin (max s 1)) where
  left i k t := if ht : t.1 < s then u ⟨t.1, ht⟩ i k else 0
  right l j t := if ht : t.1 < s then v ⟨t.1, ht⟩ j l else 0

lemma hCutMax_eval {F : Type} [Field F] {n r : ℕ}
    (a b : Fin r → Fin n → Fin n → F) (i l j k : Fin n) :
    (hCutMax a b).eval ((i, l), (j, k)) = ∑ t : Fin r, a t i j * b t k l := by
  unfold Crossing.Cut.eval hCutMax
  dsimp only
  have hite : ∀ t : Fin (max r 1),
      (if ht : t.1 < r then a ⟨t.1, ht⟩ i j else 0) *
      (if ht : t.1 < r then b ⟨t.1, ht⟩ k l else 0) =
      if ht : t.1 < r then a ⟨t.1, ht⟩ i j * b ⟨t.1, ht⟩ k l else 0 := by
    intro t
    by_cases ht : t.1 < r <;> simp [ht]
  simp_rw [hite]
  exact padded_sum_eq_of_le (Nat.le_max_left r 1) (fun t => a t i j * b t k l)

lemma vCutMax_eval_rev {F : Type} [Field F] {n s : ℕ}
    (u v : Fin s → Fin n → Fin n → F) (i l j k : Fin n) :
    ((vCutMax u v).eval ∘ Crossing.rev) ((i, l), (j, k)) = ∑ t : Fin s, u t i k * v t j l := by
  unfold Function.comp Crossing.Cut.eval Crossing.rev vCutMax
  dsimp only [Prod.swap]
  have hite : ∀ t : Fin (max s 1),
      (if ht : t.1 < s then u ⟨t.1, ht⟩ i k else 0) *
      (if ht : t.1 < s then v ⟨t.1, ht⟩ j l else 0) =
      if ht : t.1 < s then u ⟨t.1, ht⟩ i k * v ⟨t.1, ht⟩ j l else 0 := by
    intro t
    by_cases ht : t.1 < s <;> simp [ht]
  simp_rw [hite]
  exact padded_sum_eq_of_le (Nat.le_max_left s 1) (fun t => u t i k * v t j l)

/-! ## 5. Elementary Square-Root Linearization & Optimal-Scale Dichotomy -/

/-- Exact square-root upper bound via `(1 - c δ + δ²/2)² - (1 - 2 c δ + δ²) = δ² (c - δ/2)² ≥ 0`. -/
lemma sqrt_wire_le {c δ : ℝ} (hc : c ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.sqrt (1 - 2 * c * δ + δ ^ 2) ≤ 1 - c * δ + δ ^ 2 / 2 := by
  have hrhs : 0 ≤ 1 - c * δ + δ ^ 2 / 2 := by nlinarith
  rw [Real.sqrt_le_left hrhs]
  have hdiff : (1 - c * δ + δ ^ 2 / 2) ^ 2 - (1 - 2 * c * δ + δ ^ 2) =
      δ ^ 2 * (c - δ / 2) ^ 2 := by ring
  nlinarith [sq_nonneg (δ * (c - δ / 2)), hdiff]

lemma bits_fin_ge_sqrt_two {n : ℕ} (hn : 3 ≤ n) : Real.sqrt 2 ≤ bits (Fin n) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) < (3 : ℝ) := by
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2 : ℝ)]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    have hsq : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hlt : Real.sqrt 2 * Real.log 2 < Real.log (n : ℝ) := by
    calc Real.sqrt 2 * Real.log 2
        < (3 / 2 : ℝ) * Real.log 2 := mul_lt_mul_of_pos_right hsqrt2_lt hlog2
      _ = Real.log ((2 : ℝ) ^ (3 / 2 : ℝ)) := by rw [Real.log_rpow (by norm_num)]
      _ < Real.log 3 := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) h2pow
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h3
  have hbits : bits (Fin n) = Real.log (n : ℝ) / Real.log 2 := by
    simp [bits, Real.logb]
  rw [hbits, le_div_iff₀ hlog2]
  exact hlt.le

/-- Optimal error constant `2^(5/4) ≈ 2.378414`. -/
def sharpErrConst : ℝ := 2 * (2 : ℝ) ^ ((1 : ℝ) / 4)

lemma sharpErrConst_pos : 0 < sharpErrConst := by
  unfold sharpErrConst
  positivity

/-- Master rectangular trade-off dichotomy for every field `F`, every `n ≥ 3`,
and every unit-circle direction `(a, b)` with `a ≥ 0, b ≥ 0, a² + b² = 1`. -/
theorem rect_crossing_dichotomy
    {F : Type} [Field F] (q : Price F Tensor.Plane) (hq : q.d = dist)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    {n r s : ℕ} (hn : 3 ≤ n)
    (af bf : Fin r → Fin n → Fin n → F)
    (uf vf : Fin s → Fin n → Fin n → F)
    (h : ∀ i j k l, (if i = l ∧ j = k then (1 : F) else 0) =
      (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) :
    2 * b * bits (Fin n) - sharpErrConst * Real.sqrt (bits (Fin n)) ≤
        bits (Fin (max r 1)) ∨
    2 * a * bits (Fin n) - sharpErrConst * Real.sqrt (bits (Fin n)) ≤
        bits (Fin (max s 1)) := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (max r 1)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (max s 1)) := ⟨⟨0, by omega⟩⟩
  have hL_ge : Real.sqrt 2 ≤ bits (Fin n) := bits_fin_ge_sqrt_two hn
  have hL_pos : 0 < bits (Fin n) := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hL_ge
  have ha1 : a ≤ 1 := by nlinarith [hab, sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [hab, sq_nonneg a]
  -- Optimal relay half-separation δ = 2^(1/4) / √(bits (Fin n)) ∈ (0, 1]
  let c4 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)
  have hc4_pos : 0 < c4 := Real.rpow_pos_of_pos (by norm_num) _
  have hc4_sq : c4 ^ 2 = Real.sqrt 2 := by
    dsimp [c4]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  let δ : ℝ := c4 / Real.sqrt (bits (Fin n))
  have hsqrtL_pos : 0 < Real.sqrt (bits (Fin n)) := Real.sqrt_pos.mpr hL_pos
  have hδ_pos : 0 < δ := div_pos hc4_pos hsqrtL_pos
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one hsqrtL_pos]
    have hsq : c4 ^ 2 ≤ (Real.sqrt (bits (Fin n))) ^ 2 := by
      rw [hc4_sq, Real.sq_sqrt hL_pos.le]
      exact hL_ge
    nlinarith [hc4_pos, hsqrtL_pos]
  have hbal : δ * bits (Fin n) + Real.sqrt 2 / δ =
      sharpErrConst * Real.sqrt (bits (Fin n)) := by
    have hsqL : Real.sqrt (bits (Fin n)) * Real.sqrt (bits (Fin n)) = bits (Fin n) :=
      Real.mul_self_sqrt hL_pos.le
    have h1 : δ * bits (Fin n) = c4 * Real.sqrt (bits (Fin n)) := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_eq_iff hsqrtL_pos.ne', mul_assoc, hsqL]
    have h2 : Real.sqrt 2 / δ = c4 * Real.sqrt (bits (Fin n)) := by
      dsimp [δ]
      rw [← hc4_sq]
      field_simp [hc4_pos.ne', hsqrtL_pos.ne']
    rw [h1, h2]
    unfold sharpErrConst
    ring
  -- Combine horizontal and vertical cuts via `q.summation`
  let fH := (hCutMax af bf).eval
  let fV := (vCutMax uf vf).eval ∘ Crossing.rev
  let t : Bool → Crossing.Quad (Fin n) (Fin n) → F := fun c => if c then fH else fV
  have hsum : (∑ c : Bool, t c) = tmul (wire (Fin n) F) (wire (Fin n) F) := by
    funext ⟨⟨i, l⟩, ⟨j, k⟩⟩
    simp only [Finset.sum_apply, Fintype.sum_bool, t, ↓reduceIte, Bool.false_eq_true,
      tmul_apply, wire, fH, fV]
    rw [hCutMax_eval, vCutMax_eval_rev, ← h i j k l]
    by_cases hil : i = l <;> by_cases hjk : j = k <;> simp [hil, hjk]
  obtain ⟨branch, hbranch⟩ :=
    q.summation (rectLayout a b n) t (rectSites a b) (rectLayout_supp a b n)
  rw [hsum, rect_crossing_price q hq hab hn1, bits_bool, mul_one] at hbranch
  have hwid : q.width (rectSites a b) ≤ 2 * Real.sqrt 2 :=
    (rectSites_width_le q hq ha hb hab).trans (by linarith [add_le_sqrt_two hab])
  cases branch
  · -- Vertical branch
    right
    have hcut := Crossing.cut_rev q (vCutMax uf vf)
      (rectSites a b 0) (rectSites a b 3) (rectSites a b 1) (rectSites a b 2)
      (rectVRelays δ 0) (rectVRelays δ 1)
    change q (Raw.of (rectLayout a b n) fV).obj ≤ _ at hcut
    simp only [t, Bool.false_eq_true, ↓reduceIte] at hbranch
    unfold Crossing.cost at hcut
    rw [hq, dist_rect_0_V0 hab, dist_rect_3_V1 hab, dist_rect_2_V0 hab,
      dist_rect_1_V1 hab, dist_rect_V0_V1 hδ_pos.le] at hcut
    have hlin := sqrt_wire_le ha1 hδ_pos.le hδ_le1
    have hmain : 4 * bits (Fin n) ≤
        4 * (1 - a * δ + δ ^ 2 / 2) * bits (Fin n) +
          2 * δ * bits (Fin (max s 1)) + 2 * Real.sqrt 2 := by
      nlinarith [hbranch, hcut, hwid, hlin, hL_pos]
    have h2δ : 0 < 2 * δ := by linarith
    have hdiv : 2 * a * bits (Fin n) - (δ * bits (Fin n) + Real.sqrt 2 / δ) ≤
        bits (Fin (max s 1)) := by
      have hmul : 2 * δ * (2 * a * bits (Fin n) - (δ * bits (Fin n) + Real.sqrt 2 / δ)) ≤
          2 * δ * bits (Fin (max s 1)) := by
        have hcancel : 2 * δ * (Real.sqrt 2 / δ) = 2 * Real.sqrt 2 := by
          field_simp [hδ_pos.ne']
        nlinarith [hmain, hcancel]
      exact le_of_mul_le_mul_left hmul h2δ
    rwa [hbal] at hdiv
  · -- Horizontal branch
    left
    have hcut := Crossing.cut q (hCutMax af bf)
      (rectSites a b 0) (rectSites a b 3) (rectSites a b 1) (rectSites a b 2)
      (rectHRelays δ 0) (rectHRelays δ 1)
    change q (Raw.of (rectLayout a b n) fH).obj ≤ _ at hcut
    simp only [t, ↓reduceIte] at hbranch
    unfold Crossing.cost at hcut
    rw [hq, dist_rect_0_H0 hab, dist_rect_3_H1 hab, dist_rect_1_H0 hab,
      dist_rect_2_H1 hab, dist_rect_H0_H1 hδ_pos.le] at hcut
    have hlin := sqrt_wire_le hb1 hδ_pos.le hδ_le1
    have hmain : 4 * bits (Fin n) ≤
        4 * (1 - b * δ + δ ^ 2 / 2) * bits (Fin n) +
          2 * δ * bits (Fin (max r 1)) + 2 * Real.sqrt 2 := by
      nlinarith [hbranch, hcut, hwid, hlin, hL_pos]
    have h2δ : 0 < 2 * δ := by linarith
    have hdiv : 2 * b * bits (Fin n) - (δ * bits (Fin n) + Real.sqrt 2 / δ) ≤
        bits (Fin (max r 1)) := by
      have hmul : 2 * δ * (2 * b * bits (Fin n) - (δ * bits (Fin n) + Real.sqrt 2 / δ)) ≤
          2 * δ * bits (Fin (max r 1)) := by
        have hcancel : 2 * δ * (Real.sqrt 2 / δ) = 2 * Real.sqrt 2 := by
          field_simp [hδ_pos.ne']
        nlinarith [hmain, hcancel]
      exact le_of_mul_le_mul_left hmul h2δ
    rwa [hbal] at hdiv

/-! ## 6. Milestone 1 — Sharp `√2` Exponent Lower Bound over All Fields -/

private lemma bits_fin_mono {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    bits (Fin m) ≤ bits (Fin k) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  simp only [bits, Real.logb, Nat.card_fin]
  exact div_le_div_of_nonneg_right (Real.log_le_log hmR hmkR) hlog2.le

/-- **Milestone 1 (explicit non-asymptotic bound, `∀ n ≥ 3`, arbitrary field `F`)**:
`n ^ √2 · 2 ^ (-2^(5/4) · √(log₂ n)) ≤ r + s`. -/
theorem crossing_sqrt2_bound
    (F : Type) [Field F] {n r s : ℕ} (hn : 3 ≤ n)
    (af bf : Fin r → Fin n → Fin n → F)
    (uf vf : Fin s → Fin n → Fin n → F)
    (h : ∀ i j k l, (if i = l ∧ j = k then (1 : F) else 0) =
      (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) :
    (n : ℝ) ^ (Real.sqrt 2) * (2 : ℝ) ^ (-(sharpErrConst * Real.sqrt (Real.logb 2 (n : ℝ)))) ≤
      (r : ℝ) + (s : ℝ) := by
  obtain ⟨q, hq⟩ := plane_all_fields F
  have hRpos : 0 < r + s := rank_sum_pos (by omega) af bf uf vf h
  have hR_ge_r : max r 1 ≤ r + s := by omega
  have hR_ge_s : max s 1 ≤ r + s := by omega
  let invS2 : ℝ := 1 / Real.sqrt 2
  have hinv_nn : 0 ≤ invS2 := by dsimp [invS2]; positivity
  have hinv_sq : invS2 ^ 2 + invS2 ^ 2 = 1 := by
    dsimp [invS2]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2inv : 2 * invS2 = Real.sqrt 2 := by
    dsimp [invS2]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    rw [Real.sq_sqrt (by norm_num)]
  have hdic := rect_crossing_dichotomy q hq hinv_nn hinv_nn hinv_sq hn af bf uf vf h
  rw [h2inv] at hdic
  have hbits : Real.sqrt 2 * bits (Fin n) - sharpErrConst * Real.sqrt (bits (Fin n)) ≤
      bits (Fin (r + s)) := by
    rcases hdic with hL | hR
    · exact hL.trans (bits_fin_mono (by omega) hR_ge_r)
    · exact hR.trans (bits_fin_mono (by omega) hR_ge_s)
  -- Convert base-2 log inequality to real power inequality
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hR_pos : (0 : ℝ) < ((r + s : ℕ) : ℝ) := by exact_mod_cast hRpos
  have hbits_n : bits (Fin n) = Real.logb 2 (n : ℝ) := by simp [bits]
  have hbits_R : bits (Fin (r + s)) = Real.logb 2 ((r + s : ℕ) : ℝ) := by simp [bits]
  rw [hbits_n, hbits_R] at hbits
  have hlog_ineq :
      Real.log ((n : ℝ) ^ Real.sqrt 2 *
        (2 : ℝ) ^ (-(sharpErrConst * Real.sqrt (Real.logb 2 (n : ℝ))))) ≤
      Real.log ((r + s : ℕ) : ℝ) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne'
        (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow hn_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_right hbits hlog2.le
    simp only [Real.logb] at hmul ⊢
    have hc1 : Real.log (n : ℝ) / Real.log 2 * Real.log 2 = Real.log (n : ℝ) :=
      div_mul_cancel₀ _ hlog2.ne'
    have hc2 : Real.log ((r + s : ℕ) : ℝ) / Real.log 2 * Real.log 2 =
        Real.log ((r + s : ℕ) : ℝ) :=
      div_mul_cancel₀ _ hlog2.ne'
    nlinarith [hmul, hc1, hc2]
  have hpow := (Real.log_le_log_iff (by positivity) hR_pos).mp hlog_ineq
  simpa only [Nat.cast_add] using hpow

/-- **Milestone 1 (asymptotic exponent `√2 - η`, arbitrary field `F`)**:
For every field `F` and every `η > 0`, eventually `n ^ (√2 - η) ≤ r + s`. -/
theorem crossing_sqrt2_asymptotic (F : Type) [Field F] :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ r s : ℕ, ∀ (af bf : Fin r → Fin n → Fin n → F) (uf vf : Fin s → Fin n → Fin n → F),
        (∀ i j k l, (if i = l ∧ j = k then (1 : F) else 0) =
          (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) →
        (n : ℝ) ^ (Real.sqrt 2 - η) ≤ (r : ℝ) + (s : ℝ) := by
  intro η hη
  let N₀ : ℕ := max 3 (Nat.ceil ((2 : ℝ) ^ ((sharpErrConst / η) ^ 2)))
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn r s af bf uf vf h
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hbase := crossing_sqrt2_bound F hn3 af bf uf vf h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_ge : (sharpErrConst / η) ^ 2 ≤ Real.logb 2 (n : ℝ) := by
    have hpow_le : (2 : ℝ) ^ ((sharpErrConst / η) ^ 2) ≤ (n : ℝ) := by
      have hceil : (Nat.ceil ((2 : ℝ) ^ ((sharpErrConst / η) ^ 2)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hn)
      exact (Nat.le_ceil _).trans hceil
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, le_div_iff₀ hlog2, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
  have hsqrt_ge : sharpErrConst / η ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
    have hnn : 0 ≤ sharpErrConst / η := div_nonneg sharpErrConst_pos.le hη.le
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hL_ge
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := by
    have h1 : Real.sqrt 2 ≤ bits (Fin n) := bits_fin_ge_sqrt_two hn3
    simp only [bits, Nat.card_fin] at h1
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) h1
  have herr_le : sharpErrConst * Real.sqrt (Real.logb 2 (n : ℝ)) ≤ η * Real.logb 2 (n : ℝ) := by
    have h1 : sharpErrConst ≤ Real.sqrt (Real.logb 2 (n : ℝ)) * η :=
      (div_le_iff₀ hη).mp hsqrt_ge
    calc sharpErrConst * Real.sqrt (Real.logb 2 (n : ℝ))
        ≤ (Real.sqrt (Real.logb 2 (n : ℝ)) * η) * Real.sqrt (Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = η * (Real.sqrt (Real.logb 2 (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ))) := by ring
      _ = η * Real.logb 2 (n : ℝ) := by rw [Real.mul_self_sqrt hL_pos.le]
  have hcomp : (n : ℝ) ^ (Real.sqrt 2 - η) ≤
      (n : ℝ) ^ Real.sqrt 2 * (2 : ℝ) ^ (-(sharpErrConst * Real.sqrt (Real.logb 2 (n : ℝ)))) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hn_pos _)
      (mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos (by norm_num) _))]
    rw [Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne'
        (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow hn_pos, Real.log_rpow hn_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_right herr_le hlog2.le
    have hcancel : Real.logb 2 (n : ℝ) * Real.log 2 = Real.log (n : ℝ) := by
      simp only [Real.logb]
      exact div_mul_cancel₀ _ hlog2.ne'
    nlinarith [hmul, hcancel]
  exact hcomp.trans hbase

/-! ## 7. Milestone 2 — Exact Circular `(r, s)` Pareto Frontier over All Fields -/

/-- **Milestone 2 (exact non-asymptotic circular Pareto frontier, `∀ n ≥ 3`, arbitrary field `F`)**:
With `ρ = log (max r 1) / log n`, `σ = log (max s 1) / log n`, and
`E = 2^(5/4) / √(log₂ n)`, every crossing decomposition satisfies
`(ρ + E)² + (σ + E)² ≥ 4`. -/
theorem crossing_pareto_circle_exact
    (F : Type) [Field F] {n r s : ℕ} (hn : 3 ≤ n)
    (af bf : Fin r → Fin n → Fin n → F)
    (uf vf : Fin s → Fin n → Fin n → F)
    (h : ∀ i j k l, (if i = l ∧ j = k then (1 : F) else 0) =
      (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) :
    let E : ℝ := sharpErrConst / Real.sqrt (Real.logb 2 (n : ℝ))
    (Real.log ((max r 1 : ℕ) : ℝ) / Real.log (n : ℝ) + E) ^ 2 +
    (Real.log ((max s 1 : ℕ) : ℝ) / Real.log (n : ℝ) + E) ^ 2 ≥ 4 := by
  intro E
  obtain ⟨q, hq⟩ := plane_all_fields F
  have hL_ge : Real.sqrt 2 ≤ bits (Fin n) := bits_fin_ge_sqrt_two hn
  have hL_pos : 0 < bits (Fin n) := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hL_ge
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbits_n : bits (Fin n) = Real.logb 2 (n : ℝ) := by simp [bits]
  have hE_pos : 0 < E := by
    dsimp [E]
    rw [← hbits_n]
    exact div_pos sharpErrConst_pos (Real.sqrt_pos.mpr hL_pos)
  let ρ : ℝ := Real.log ((max r 1 : ℕ) : ℝ) / Real.log (n : ℝ)
  let σ : ℝ := Real.log ((max s 1 : ℕ) : ℝ) / Real.log (n : ℝ)
  have hρ_nn : 0 ≤ ρ := div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_max_right r 1)) hlogn_pos.le
  have hσ_nn : 0 ≤ σ := div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_max_right s 1)) hlogn_pos.le
  have hρ_eq : ρ = bits (Fin (max r 1)) / bits (Fin n) := by
    dsimp [ρ]
    simp only [bits, Real.logb, Nat.card_fin]
    field_simp [hlog2.ne', hlogn_pos.ne']
  have hσ_eq : σ = bits (Fin (max s 1)) / bits (Fin n) := by
    dsimp [σ]
    simp only [bits, Real.logb, Nat.card_fin]
    field_simp [hlog2.ne', hlogn_pos.ne']
  let X : ℝ := ρ + E
  let Y : ℝ := σ + E
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  let R : ℝ := Real.sqrt (X ^ 2 + Y ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let a : ℝ := Y / R
  let b : ℝ := X / R
  have ha_nn : 0 ≤ a := div_nonneg hY_pos.le hR_pos.le
  have hb_nn : 0 ≤ b := div_nonneg hX_pos.le hR_pos.le
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b, R]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), add_comm,
      div_self (by positivity)]
  have hdic := rect_crossing_dichotomy q hq ha_nn hb_nn hab hn af bf uf vf h
  have hE_mul : sharpErrConst * Real.sqrt (bits (Fin n)) / bits (Fin n) = E := by
    dsimp [E]
    rw [← hbits_n]
    have hsq : Real.sqrt (bits (Fin n)) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    have hsqL : Real.sqrt (bits (Fin n)) * Real.sqrt (bits (Fin n)) = bits (Fin n) :=
      Real.mul_self_sqrt hL_pos.le
    rw [div_eq_div_iff hL_pos.ne' hsq, mul_assoc, hsqL]
  have hR_ge2 : 2 ≤ R := by
    rcases hdic with hH | hV
    · have h1 : 2 * b - E ≤ ρ := by
        have hdiv := div_le_div_of_nonneg_right hH hL_pos.le
        rw [sub_div, mul_div_cancel_right₀ _ hL_pos.ne', hE_mul, ← hρ_eq] at hdiv
        exact hdiv
      have h2 : 2 * X / R ≤ X := by
        dsimp [X, b] at h1 ⊢
        linarith [show 2 * (X / R) = 2 * X / R by ring]
      have h3 : 2 * X ≤ X * R := by
        have := mul_le_mul_of_nonneg_right h2 hR_pos.le
        rwa [div_mul_cancel₀ _ hR_pos.ne'] at this
      nlinarith
    · have h1 : 2 * a - E ≤ σ := by
        have hdiv := div_le_div_of_nonneg_right hV hL_pos.le
        rw [sub_div, mul_div_cancel_right₀ _ hL_pos.ne', hE_mul, ← hσ_eq] at hdiv
        exact hdiv
      have h2 : 2 * Y / R ≤ Y := by
        dsimp [Y, a] at h1 ⊢
        linarith [show 2 * (Y / R) = 2 * Y / R by ring]
      have h3 : 2 * Y ≤ Y * R := by
        have := mul_le_mul_of_nonneg_right h2 hR_pos.le
        rwa [div_mul_cancel₀ _ hR_pos.ne'] at this
      nlinarith
  have hsq : (2 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith
  rw [Real.sq_sqrt (by positivity)] at hsq
  change 4 ≤ X ^ 2 + Y ^ 2
  linarith

/-- **Milestone 2 (asymptotic circular Pareto frontier, arbitrary field `F`)**:
For every field `F` and every `ε > 0`, eventually
`(log (max r 1) / log n)² + (log (max s 1) / log n)² ≥ 4 - ε`. -/
theorem crossing_pareto_circle_asymptotic (F : Type) [Field F] :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ r s : ℕ, ∀ (af bf : Fin r → Fin n → Fin n → F) (uf vf : Fin s → Fin n → Fin n → F),
        (∀ i j k l, (if i = l ∧ j = k then (1 : F) else 0) =
          (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) →
        4 - ε ≤ (Real.log ((max r 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ^ 2 +
                (Real.log ((max s 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ^ 2 := by
  intro ε hε
  let M : ℝ := max 1 (10 * sharpErrConst / ε)
  let N₀ : ℕ := max 3 (Nat.ceil ((2 : ℝ) ^ (M ^ 2)))
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn r s af bf uf vf h
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let ρ : ℝ := Real.log ((max r 1 : ℕ) : ℝ) / Real.log (n : ℝ)
  let σ : ℝ := Real.log ((max s 1 : ℕ) : ℝ) / Real.log (n : ℝ)
  have hρ_nn : 0 ≤ ρ := div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_max_right r 1)) hlogn_pos.le
  have hσ_nn : 0 ≤ σ := div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_max_right s 1)) hlogn_pos.le
  by_cases hbig : 2 ≤ ρ ∨ 2 ≤ σ
  · rcases hbig with hρ2 | hσ2
    · nlinarith [sq_nonneg σ]
    · nlinarith [sq_nonneg ρ]
  · push Not at hbig
    obtain ⟨hρ2, hσ2⟩ := hbig
    have hexact := crossing_pareto_circle_exact F hn3 af bf uf vf h
    dsimp only at hexact
    let E : ℝ := sharpErrConst / Real.sqrt (Real.logb 2 (n : ℝ))
    have hL_ge : M ^ 2 ≤ Real.logb 2 (n : ℝ) := by
      have hpow_le : (2 : ℝ) ^ (M ^ 2) ≤ (n : ℝ) := by
        have hceil : (Nat.ceil ((2 : ℝ) ^ (M ^ 2)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_trans (le_max_right _ _) hn)
        exact (Nat.le_ceil _).trans hceil
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [Real.logb, le_div_iff₀ hlog2, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hsqrt_ge : M ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
      rw [← Real.sqrt_sq hM_pos.le]
      exact Real.sqrt_le_sqrt hL_ge
    have hE_le : E ≤ ε / 10 := by
      dsimp [E]
      have h1 : 10 * sharpErrConst / ε ≤ Real.sqrt (Real.logb 2 (n : ℝ)) :=
        (le_max_right _ _).trans hsqrt_ge
      have hsq_pos : 0 < Real.sqrt (Real.logb 2 (n : ℝ)) := lt_of_lt_of_le hM_pos hsqrt_ge
      rw [div_le_div_iff₀ hsq_pos (by norm_num)]
      have h2 : 10 * sharpErrConst ≤ Real.sqrt (Real.logb 2 (n : ℝ)) * ε :=
        (div_le_iff₀ hε).mp h1
      linarith
    have hE_nn : 0 ≤ E := div_nonneg sharpErrConst_pos.le (Real.sqrt_nonneg _)
    -- Note: if ε ≥ 4 then 4 - ε ≤ 0 ≤ ρ² + σ² trivially; if ε < 4 then E ≤ 0.4 so 2E² ≤ 0.8E
    by_cases hε4 : 4 ≤ ε
    · nlinarith [sq_nonneg ρ, sq_nonneg σ]
    · have hE1 : E ≤ 1 := by linarith
      have hexp : (ρ + E) ^ 2 + (σ + E) ^ 2 = ρ ^ 2 + σ ^ 2 + 2 * E * (ρ + σ) + 2 * E ^ 2 := by
        ring
      have hE2 : E ^ 2 ≤ E := by nlinarith
      change 4 ≤ (ρ + E) ^ 2 + (σ + E) ^ 2 at hexact
      nlinarith

end CharPTensorPrice.ParetoTask

theorem Conjectures.ArxivProblems.CrossingPowerPareto : (by
  classical
  exact
    ∀ (F : Type) [Field F] (n r s : ℕ), 3 ≤ n →
      ∀ (a b : Fin r → Fin n → Fin n → F) (u v : Fin s → Fin n → Fin n → F),
        (∀ i j k l, (if i=l ∧ j=k then (1 : F) else 0) =
          (∑ t, a t i j * b t k l) + ∑ t, u t i k * v t j l) →
        let E : ℝ := 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.logb 2 (n : ℝ))
        (Real.log ((max r 1 : ℕ) : ℝ) / Real.log (n : ℝ) + E) ^ 2 +
        (Real.log ((max s 1 : ℕ) : ℝ) / Real.log (n : ℝ) + E) ^ 2 ≥ 4) := by
  intro F _ n r s hn a b u v h
  simpa only [CharPTensorPrice.ParetoTask.sharpErrConst] using
    CharPTensorPrice.ParetoTask.crossing_pareto_circle_exact F hn a b u v h
