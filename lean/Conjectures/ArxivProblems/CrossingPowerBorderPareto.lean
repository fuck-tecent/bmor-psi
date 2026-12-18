import Mathlib
import Conjectures.ArxivProblems.CrossingPower.CrossingPowerGeometry
import Conjectures.ArxivProblems.CrossingPower.CharPPlanePrice

/-!
# Universal Border Circular Pareto Frontier (`CrossingPowerBorderPareto`)

Milestone 3A downstream proof for `L-arxiv-problems-crossing-power-border-pareto`,
reusing the cached `Conjectures.ArxivProblems.CrossingPower.*` engine.
-/

noncomputable section
open scoped BigOperators Classical
open Filter Polynomial
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace CharPTensorPrice.BorderParetoTask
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

/-! ## 1. Infinite Field Extension and Elementary Log Growth Bound -/

/-- `RatFunc F` is infinite for every field `F` (including finite fields `GF(p)`). -/
lemma infinite_ratFunc (F : Type) [Field F] : Infinite (RatFunc F) := by
  have hpoly : Infinite (Polynomial F) := by
    refine Infinite.of_injective (fun n : ℕ => (Polynomial.X : Polynomial F) ^ n) ?_
    intro a b hab
    have hdeg := congrArg Polynomial.natDegree hab
    simpa [Polynomial.natDegree_X_pow] using hdeg
  exact Infinite.of_injective (algebraMap (Polynomial F) (RatFunc F))
    (IsFractionRing.injective (Polynomial F) (RatFunc F))

/-- Elementary bound `log(m * D + 1) ≤ 2 * √(D + 1) * √m` for `m ≥ 1`. -/
lemma log_linear_le_sqrt (D : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m * D + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < ((m * D + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m * D + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
  have hlog_sqrt : Real.log (Real.sqrt ((m * D + 1 : ℕ) : ℝ)) ≤
      Real.sqrt ((m * D + 1 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  have hhalf : Real.log ((m * D + 1 : ℕ) : ℝ) =
      2 * Real.log (Real.sqrt ((m * D + 1 : ℕ) : ℝ)) := by
    rw [Real.log_sqrt hpos.le]
    ring
  have hle : ((m * D + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) * (m : ℝ) := by
    push_cast
    nlinarith
  have hsq : Real.sqrt ((m * D + 1 : ℕ) : ℝ) ≤
      Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hle
  linarith

/-- If `a ≤ b + c * logb 2 (m * D + 1) / m` for all `m ≥ 1` with `c ≥ 0`, then `a ≤ b`. -/
lemma le_of_forall_logb_div_nat {a b c : ℝ} (hc : 0 ≤ c) (D : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → a ≤ b + c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) / (m : ℝ)) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := a - b
  have hε : 0 < ε := sub_pos.mpr hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 2 * c * Real.sqrt ((D : ℝ) + 1) / Real.log 2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let m : ℕ := max 1 (Nat.ceil ((K / ε + 1) ^ 2))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hstep := h m hm1
  have hlog := log_linear_le_sqrt D hm1
  have hlogb : Real.logb 2 ((m * D + 1 : ℕ) : ℝ) ≤
      (2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hlog hlog2.le
  have hbound : c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) / (m : ℝ) ≤ K / Real.sqrt (m : ℝ) := by
    have h1 : c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) ≤
        c * ((2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogb hc
    have h2 : c * ((2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2) / (m : ℝ) =
        K / Real.sqrt (m : ℝ) := by
      dsimp [K]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hlog2.ne', hm_pos.ne', hsqrtm_pos.ne']
      nlinarith [hsq]
    exact (div_le_div_of_nonneg_right h1 hm_pos.le).trans_eq h2
  have hm_ge : (K / ε + 1) ^ 2 ≤ (m : ℝ) := by
    have hceil : (Nat.ceil ((K / ε + 1) ^ 2) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 (Nat.ceil ((K / ε + 1) ^ 2)))
    exact (Nat.le_ceil _).trans hceil
  have hsqrtm_gt : K / ε < Real.sqrt (m : ℝ) := by
    have hnn : 0 ≤ K / ε + 1 := by positivity
    have hge : K / ε + 1 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hm_ge
    linarith
  have hsmall : K / Real.sqrt (m : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrtm_pos]
    have := (div_lt_iff₀ hε).mp hsqrtm_gt
    linarith
  linarith

/-! ## 2. Strassen–Lagrange Degeneration Elimination for `Price` -/

/-- For a product of `m` polynomials `X^d * C(t_i) + X^(d+1) * e_i`, the coefficient of
`X^(m * d)` equals `∏ i, t_i`. -/
lemma coeff_prod_degeneration {K : Type*} [CommRing K] {m d : ℕ}
    (t : Fin m → K) (e : Fin m → Polynomial K) :
    (∏ i : Fin m, (Polynomial.X ^ d * Polynomial.C (t i) + Polynomial.X ^ (d + 1) * e i)).coeff
        (m * d) = ∏ i : Fin m, t i := by
  have hfac : ∀ i : Fin m,
      Polynomial.X ^ d * Polynomial.C (t i) + Polynomial.X ^ (d + 1) * e i =
        Polynomial.X ^ d * (Polynomial.C (t i) + Polynomial.X * e i) := by
    intro i
    rw [pow_succ, mul_assoc, mul_add]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm d m]
  have hcoeff := Polynomial.coeff_X_pow_mul
    (∏ i : Fin m, (Polynomial.C (t i) + Polynomial.X * e i)) (m * d) 0
  rw [zero_add] at hcoeff
  rw [hcoeff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- **Strassen–Lagrange Degeneration Elimination Theorem**:
If `P(X) = X^d · T + X^(d+1) · E(X)` over `Polynomial F`, and over an infinite extension
`K` (with `ι : F →+* K`) every specialized tensor `U(c) = P(c)` has `Price` at most `B`,
then `T` itself (base-changed to `K`) has `Price` at most `B` — with **zero** extra loss. -/
theorem price_le_of_poly_degeneration
    {F K S X I : Type} [Field F] [Field K] [Infinite K]
    [Fintype X] [Finite I]
    (ι : F →+* K) (q : Price K S)
    (L : Layout S X) (g : I → S) (hg : L.supp ⊆ Set.range g)
    (T : X → F) (E P : X → Polynomial F) (d : ℕ)
    (hdeg : ∀ x, Polynomial.X ^ d * Polynomial.C (T x) + Polynomial.X ^ (d + 1) * E x = P x)
    (B : ℝ)
    (hB : ∀ c : K, q (Raw.of L (fun x => (P x).eval₂ ι c)).obj ≤ B) :
    q (Raw.of L (fun x => ι (T x))).obj ≤ B := by
  let D : ℕ := Finset.univ.sup (fun x : X => (P x).natDegree)
  refine le_of_forall_logb_div_nat (q.width_nonneg g) D ?_
  intro m hm
  let M : ℕ := m * D + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  -- Choose `M` distinct evaluation points in the infinite field `K`
  let c : Fin M ↪ K :=
    (⟨Fin.val, Fin.val_injective⟩ : Fin M ↪ ℕ).trans (Infinite.natEmbedding K)
  let T_K : X → K := fun x => ι (T x)
  let U_K : K → X → K := fun a x => (P x).eval₂ ι a
  let coeffLag : Fin M → K := fun α =>
    (Lagrange.basis (Finset.univ : Finset (Fin M)) c α).coeff (m * d)
  let term : Fin M → (Fin m → X) → K := fun α y =>
    coeffLag α * tpi (fun _ : Fin m => U_K (c α)) y
  -- Pointwise identity: `T_K^(⊗ m) = ∑ α, coeffLag α • (U_K (c α))^(⊗ m)`
  have hsum : (∑ α : Fin M, term α) = tpi (fun _ : Fin m => T_K) := by
    funext y
    let f : Polynomial K := ∏ i : Fin m, (P (y i)).map ι
    have hf_deg_nat : f.natDegree ≤ m * D := by
      refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
      have hle : ∑ i : Fin m, ((P (y i)).map ι).natDegree ≤ ∑ _i : Fin m, D := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Polynomial.natDegree_map_le.trans
          (Finset.le_sup (f := fun x : X => (P x).natDegree) (Finset.mem_univ (y i)))
      simpa using hle
    have hf_deg : f.degree < ((Finset.univ : Finset (Fin M)).card : WithBot ℕ) := by
      have hcard : (Finset.univ : Finset (Fin M)).card = M := Fintype.card_fin M
      rw [hcard]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hf_deg_nat)
    have hinterp := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin M)))
      (v := c) (f := f) (c.injective.injOn) hf_deg
    have hcoeff_eq := congrArg (fun p : Polynomial K => p.coeff (m * d)) hinterp
    rw [Lagrange.interpolate_apply] at hcoeff_eq
    have hsum_coeff :
        (∑ i : Fin M, Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i).coeff (m * d) =
          ∑ i : Fin M, (Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i).coeff (m * d) := by
      simpa only [Polynomial.lcoeff_apply] using
        (map_sum (Polynomial.lcoeff K (m * d))
          (fun i : Fin M => Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i) Finset.univ)
    rw [hsum_coeff] at hcoeff_eq
    have hcoeff_lhs : f.coeff (m * d) = tpi (fun _ : Fin m => T_K) y := by
      have hmap : ∀ i : Fin m,
          (P (y i)).map ι =
            Polynomial.X ^ d * Polynomial.C (T_K (y i)) +
              Polynomial.X ^ (d + 1) * (E (y i)).map ι := by
        intro i
        rw [← hdeg (y i)]
        simp [T_K, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C]
      change (∏ i : Fin m, (P (y i)).map ι).coeff (m * d) = ∏ i : Fin m, T_K (y i)
      simp_rw [hmap]
      exact coeff_prod_degeneration (fun i => T_K (y i)) (fun i => (E (y i)).map ι)
    rw [hcoeff_lhs] at hcoeff_eq
    rw [Finset.sum_apply, hcoeff_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.coeff_C_mul]
    have heval : Polynomial.eval (c α) f = tpi (fun _ : Fin m => U_K (c α)) y := by
      change Polynomial.eval (c α) (∏ i : Fin m, (P (y i)).map ι) =
        ∏ i : Fin m, (P (y i)).eval₂ ι (c α)
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.eval_map]
    rw [heval, mul_comm]
  -- Apply `q.summation` on `L.pow m`
  have hsupp_pow : (L.pow m).supp ⊆ Set.range g := (L.supp_pow m).trans hg
  obtain ⟨α, hα⟩ := q.summation (L.pow m) term g hsupp_pow
  rw [hsum] at hα
  -- Relate LHS to `m * q(T_K)`
  have hlhs_pow : q (Raw.of (L.pow m) (tpi (fun _ : Fin m => T_K))).obj =
      (m : ℝ) * q (Raw.of L T_K).obj := by
    have hraw : Raw.of (L.pow m) (tpi (fun _ : Fin m => T_K)) = (Raw.of L T_K).power m := rfl
    rw [hraw, Raw.power_obj, q.pow]
  -- Drop scalar `coeffLag α` via `res_scalar` and relate RHS to `m * q(U_K (c α))`
  have hterm_le : q (Raw.of (L.pow m) (term α)).obj ≤ (m : ℝ) * B := by
    have hres : (Raw.of (L.pow m) (tpi (fun _ : Fin m => U_K (c α)))).obj.Res
        (Raw.of (L.pow m) (term α)).obj :=
      res_scalar (L.pow m) (tpi (fun _ : Fin m => U_K (c α))) (coeffLag α)
    have h1 := q.res hres
    have hraw : Raw.of (L.pow m) (tpi (fun _ : Fin m => U_K (c α))) =
        (Raw.of L (U_K (c α))).power m := rfl
    rw [hraw, Raw.power_obj, q.pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hB (c α)) (Nat.cast_nonneg m))
  rw [hlhs_pow] at hα
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbitsM : bits (Fin M) = Real.logb 2 ((m * D + 1 : ℕ) : ℝ) := by
    simp [bits, M]
  rw [hbitsM] at hα
  have hcomb : (m : ℝ) * q (Raw.of L T_K).obj ≤
      (m : ℝ) * B + q.width g * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) :=
    hα.trans (add_le_add hterm_le le_rfl)
  have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
  rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  exact hdiv

/-! ## 3. Border Crossing Rank Dichotomy (Zero-Loss Transfer from Exact Rank) -/

/-- Any border crossing decomposition of `T_n` (`n ≥ 1`) must have `0 < r + s`. -/
lemma border_rank_sum_pos {F : Type} [Field F] {n r s d : ℕ} (hn : 1 ≤ n)
    (af bf : Fin r → Fin n → Fin n → Polynomial F)
    (uf vf : Fin s → Fin n → Fin n → Polynomial F)
    (E : Fin n → Fin n → Fin n → Fin n → Polynomial F)
    (h : ∀ i j k l,
      Polynomial.X ^ d * (if i = l ∧ j = k then (1 : Polynomial F) else 0) +
        Polynomial.X ^ (d + 1) * E i j k l =
      (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) :
    0 < r + s := by
  by_contra hle
  have hr : r = 0 := by omega
  have hs : s = 0 := by omega
  subst hr hs
  let z : Fin n := ⟨0, by omega⟩
  have hz := h z z z z
  simp only [and_self, ↓reduceIte, mul_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hz
  have hc := congrArg (fun p : Polynomial F => p.coeff d) hz
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_zero] at hc
  have hlt : ¬ d + 1 ≤ d := by omega
  simp [hlt] at hc

/-- **Master Border Rectangular Dichotomy**: holds over every field `F`, every `n ≥ 3`,
every degeneration order `d : ℕ`, and every unit-circle direction `(a, b)` with zero loss. -/
theorem border_rect_crossing_dichotomy
    (F : Type) [Field F]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    {n r s d : ℕ} (hn : 3 ≤ n)
    (af bf : Fin r → Fin n → Fin n → Polynomial F)
    (uf vf : Fin s → Fin n → Fin n → Polynomial F)
    (E : Fin n → Fin n → Fin n → Fin n → Polynomial F)
    (h : ∀ i j k l,
      Polynomial.X ^ d * (if i = l ∧ j = k then (1 : Polynomial F) else 0) +
        Polynomial.X ^ (d + 1) * E i j k l =
      (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) :
    2 * b * bits (Fin n) - sharpErrConst * Real.sqrt (bits (Fin n)) ≤
        bits (Fin (max r 1)) ∨
    2 * a * bits (Fin n) - sharpErrConst * Real.sqrt (bits (Fin n)) ≤
        bits (Fin (max s 1)) := by
  let K : Type := RatFunc F
  have : Infinite K := infinite_ratFunc F
  let ι : F →+* K := algebraMap F K
  obtain ⟨q, hq⟩ := plane_all_fields K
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
  -- Define uniform upper bound `B = max BH BV + 2 * √2` independent of evaluation point `c : K`
  let BH : ℝ := 4 * (1 - b * δ + δ ^ 2 / 2) * bits (Fin n) + 2 * δ * bits (Fin (max r 1))
  let BV : ℝ := 4 * (1 - a * δ + δ ^ 2 / 2) * bits (Fin n) + 2 * δ * bits (Fin (max s 1))
  let B : ℝ := max BH BV + 2 * Real.sqrt 2
  -- Polynomial family on `Crossing.Quad (Fin n) (Fin n)`
  let T_F : Crossing.Quad (Fin n) (Fin n) → F := tmul (wire (Fin n) F) (wire (Fin n) F)
  let E_F : Crossing.Quad (Fin n) (Fin n) → Polynomial F := fun ⟨⟨i, l⟩, ⟨j, k⟩⟩ => E i j k l
  let P_F : Crossing.Quad (Fin n) (Fin n) → Polynomial F := fun ⟨⟨i, l⟩, ⟨j, k⟩⟩ =>
    (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l
  have hdeg : ∀ x,
      Polynomial.X ^ d * Polynomial.C (T_F x) + Polynomial.X ^ (d + 1) * E_F x = P_F x := by
    rintro ⟨⟨i, l⟩, ⟨j, k⟩⟩
    have hC : Polynomial.C (T_F ((i, l), (j, k))) =
        (if i = l ∧ j = k then (1 : Polynomial F) else 0) := by
      dsimp [T_F, tmul_apply, wire]
      by_cases hil : i = l <;> by_cases hjk : j = k <;> simp [hil, hjk]
    rw [hC]
    exact h i j k l
  have hwid : q.width (rectSites a b) ≤ 2 * Real.sqrt 2 :=
    (rectSites_width_le q hq ha hb hab).trans (by linarith [add_le_sqrt_two hab])
  -- Uniform bound on every specialization `c : K`
  have hB : ∀ c : K, q (Raw.of (rectLayout a b n) (fun x => (P_F x).eval₂ ι c)).obj ≤ B := by
    intro c
    let afc : Fin r → Fin n → Fin n → K := fun t i j => (af t i j).eval₂ ι c
    let bfc : Fin r → Fin n → Fin n → K := fun t k l => (bf t k l).eval₂ ι c
    let ufc : Fin s → Fin n → Fin n → K := fun t i k => (uf t i k).eval₂ ι c
    let vfc : Fin s → Fin n → Fin n → K := fun t j l => (vf t j l).eval₂ ι c
    let fH := (hCutMax afc bfc).eval
    let fV := (vCutMax ufc vfc).eval ∘ Crossing.rev
    let tsum : Bool → Crossing.Quad (Fin n) (Fin n) → K := fun fl => if fl then fH else fV
    have heq : (∑ fl : Bool, tsum fl) = fun x => (P_F x).eval₂ ι c := by
      funext ⟨⟨i, l⟩, ⟨j, k⟩⟩
      simp only [Finset.sum_apply, Fintype.sum_bool, tsum, ↓reduceIte, Bool.false_eq_true,
        fH, fV, P_F]
      rw [hCutMax_eval, vCutMax_eval_rev]
      change (∑ t, (af t i j).eval₂ ι c * (bf t k l).eval₂ ι c) +
          (∑ t, (uf t i k).eval₂ ι c * (vf t j l).eval₂ ι c) =
        Polynomial.eval₂RingHom ι c ((∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l)
      simp only [map_add, map_sum, map_mul, Polynomial.coe_eval₂RingHom]
    obtain ⟨branch, hbranch⟩ :=
      q.summation (rectLayout a b n) tsum (rectSites a b) (rectLayout_supp a b n)
    rw [heq, bits_bool, mul_one] at hbranch
    cases branch
    · have hcut := Crossing.cut_rev q (vCutMax ufc vfc)
        (rectSites a b 0) (rectSites a b 3) (rectSites a b 1) (rectSites a b 2)
        (rectVRelays δ 0) (rectVRelays δ 1)
      change q (Raw.of (rectLayout a b n) fV).obj ≤ _ at hcut
      simp only [tsum, Bool.false_eq_true, ↓reduceIte] at hbranch
      unfold Crossing.cost at hcut
      rw [hq, dist_rect_0_V0 hab, dist_rect_3_V1 hab, dist_rect_2_V0 hab,
        dist_rect_1_V1 hab, dist_rect_V0_V1 hδ_pos.le] at hcut
      have hlin := sqrt_wire_le ha1 hδ_pos.le hδ_le1
      have hV_le : q (Raw.of (rectLayout a b n) fV).obj ≤ BV := by
        dsimp [BV]
        nlinarith [hcut, hlin, hL_pos]
      exact hbranch.trans (add_le_add (hV_le.trans (le_max_right BH BV)) hwid)
    · have hcut := Crossing.cut q (hCutMax afc bfc)
        (rectSites a b 0) (rectSites a b 3) (rectSites a b 1) (rectSites a b 2)
        (rectHRelays δ 0) (rectHRelays δ 1)
      change q (Raw.of (rectLayout a b n) fH).obj ≤ _ at hcut
      simp only [tsum, ↓reduceIte] at hbranch
      unfold Crossing.cost at hcut
      rw [hq, dist_rect_0_H0 hab, dist_rect_3_H1 hab, dist_rect_1_H0 hab,
        dist_rect_2_H1 hab, dist_rect_H0_H1 hδ_pos.le] at hcut
      have hlin := sqrt_wire_le hb1 hδ_pos.le hδ_le1
      have hH_le : q (Raw.of (rectLayout a b n) fH).obj ≤ BH := by
        dsimp [BH]
        nlinarith [hcut, hlin, hL_pos]
      exact hbranch.trans (add_le_add (hH_le.trans (le_max_left BH BV)) hwid)
  -- Transfer uniform bound to `T` via Strassen–Lagrange degeneration elimination
  have hT_le := price_le_of_poly_degeneration ι q (rectLayout a b n) (rectSites a b)
    (rectLayout_supp a b n) T_F E_F P_F d hdeg B hB
  have hTK_eq : (fun x => ι (T_F x)) = tmul (wire (Fin n) K) (wire (Fin n) K) := by
    funext ⟨⟨i, l⟩, ⟨j, k⟩⟩
    dsimp [T_F, tmul_apply, wire]
    by_cases hil : i = l <;> by_cases hjk : j = k <;> simp [hil, hjk]
  rw [hTK_eq, rect_crossing_price q hq hab hn1] at hT_le
  -- Extract the dichotomy from `4 * bits (Fin n) ≤ max BH BV + 2 * √2`
  have h2δ : 0 < 2 * δ := by linarith
  have hcancel : 2 * δ * (Real.sqrt 2 / δ) = 2 * Real.sqrt 2 := by
    field_simp [hδ_pos.ne']
  dsimp [B] at hT_le
  rcases le_total BH BV with hle | hle
  · right
    rw [max_eq_right hle] at hT_le
    have hmul : 2 * δ * (2 * a * bits (Fin n) - (δ * bits (Fin n) + Real.sqrt 2 / δ)) ≤
        2 * δ * bits (Fin (max s 1)) := by
      dsimp [BV] at hT_le
      nlinarith [hT_le, hcancel]
    have hdiv := le_of_mul_le_mul_left hmul h2δ
    rwa [hbal] at hdiv
  · left
    rw [max_eq_left hle] at hT_le
    have hmul : 2 * δ * (2 * b * bits (Fin n) - (δ * bits (Fin n) + Real.sqrt 2 / δ)) ≤
        2 * δ * bits (Fin (max r 1)) := by
      dsimp [BH] at hT_le
      nlinarith [hT_le, hcancel]
    have hdiv := le_of_mul_le_mul_left hmul h2δ
    rwa [hbal] at hdiv

/-! ## 4. Milestone 3A — Border Sharp `√2` Bound & Circular Pareto Frontier -/

private lemma bits_fin_mono' {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    bits (Fin m) ≤ bits (Fin k) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  simp only [bits, Real.logb, Nat.card_fin]
  exact div_le_div_of_nonneg_right (Real.log_le_log hmR hmkR) hlog2.le

/-- **Milestone 3A (exact non-asymptotic border `√2` bound, `∀ n ≥ 3`, arbitrary field `F`)**:
Even for border / degeneration crossing decompositions of arbitrary order `d` over `Polynomial F`,
`n ^ √2 · 2 ^ (-2^(5/4) · √(log₂ n)) ≤ r + s`. -/
theorem border_crossing_sqrt2_bound
    (F : Type) [Field F] {n r s d : ℕ} (hn : 3 ≤ n)
    (af bf : Fin r → Fin n → Fin n → Polynomial F)
    (uf vf : Fin s → Fin n → Fin n → Polynomial F)
    (E : Fin n → Fin n → Fin n → Fin n → Polynomial F)
    (h : ∀ i j k l,
      Polynomial.X ^ d * (if i = l ∧ j = k then (1 : Polynomial F) else 0) +
        Polynomial.X ^ (d + 1) * E i j k l =
      (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) :
    (n : ℝ) ^ (Real.sqrt 2) * (2 : ℝ) ^ (-(sharpErrConst * Real.sqrt (Real.logb 2 (n : ℝ)))) ≤
      (r : ℝ) + (s : ℝ) := by
  have hRpos : 0 < r + s := border_rank_sum_pos (by omega) af bf uf vf E h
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
  have hdic := border_rect_crossing_dichotomy F hinv_nn hinv_nn hinv_sq hn af bf uf vf E h
  rw [h2inv] at hdic
  have hbits : Real.sqrt 2 * bits (Fin n) - sharpErrConst * Real.sqrt (bits (Fin n)) ≤
      bits (Fin (r + s)) := by
    rcases hdic with hL | hR
    · exact hL.trans (bits_fin_mono' (by omega) hR_ge_r)
    · exact hR.trans (bits_fin_mono' (by omega) hR_ge_s)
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

/-- **Milestone 3A (asymptotic border `√2 - η` bound, arbitrary field `F`)**. -/
theorem border_crossing_sqrt2_asymptotic (F : Type) [Field F] :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ r s d : ℕ,
        ∀ (af bf : Fin r → Fin n → Fin n → Polynomial F)
          (uf vf : Fin s → Fin n → Fin n → Polynomial F)
          (E : Fin n → Fin n → Fin n → Fin n → Polynomial F),
          (∀ i j k l,
            Polynomial.X ^ d * (if i = l ∧ j = k then (1 : Polynomial F) else 0) +
              Polynomial.X ^ (d + 1) * E i j k l =
            (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) →
          (n : ℝ) ^ (Real.sqrt 2 - η) ≤ (r : ℝ) + (s : ℝ) := by
  intro η hη
  let N₀ : ℕ := max 3 (Nat.ceil ((2 : ℝ) ^ ((sharpErrConst / η) ^ 2)))
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn r s d af bf uf vf E h
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hbase := border_crossing_sqrt2_bound F hn3 af bf uf vf E h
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

/-- **Milestone 3A (exact non-asymptotic border circular Pareto frontier, `∀ n ≥ 3`,
arbitrary field `F`)**:
Even for border / degeneration crossing decompositions of arbitrary order `d`,
`(log (max r 1) / log n + E)² + (log (max s 1) / log n + E)² ≥ 4` with `E = 2^(5/4) / √(log₂ n)`. -/
theorem border_crossing_pareto_circle_exact
    (F : Type) [Field F] {n r s d : ℕ} (hn : 3 ≤ n)
    (af bf : Fin r → Fin n → Fin n → Polynomial F)
    (uf vf : Fin s → Fin n → Fin n → Polynomial F)
    (E : Fin n → Fin n → Fin n → Fin n → Polynomial F)
    (h : ∀ i j k l,
      Polynomial.X ^ d * (if i = l ∧ j = k then (1 : Polynomial F) else 0) +
        Polynomial.X ^ (d + 1) * E i j k l =
      (∑ t, af t i j * bf t k l) + ∑ t, uf t i k * vf t j l) :
    let Err : ℝ := sharpErrConst / Real.sqrt (Real.logb 2 (n : ℝ))
    (Real.log ((max r 1 : ℕ) : ℝ) / Real.log (n : ℝ) + Err) ^ 2 +
    (Real.log ((max s 1 : ℕ) : ℝ) / Real.log (n : ℝ) + Err) ^ 2 ≥ 4 := by
  intro Err
  have hL_ge : Real.sqrt 2 ≤ bits (Fin n) := bits_fin_ge_sqrt_two hn
  have hL_pos : 0 < bits (Fin n) := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hL_ge
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbits_n : bits (Fin n) = Real.logb 2 (n : ℝ) := by simp [bits]
  have hE_pos : 0 < Err := by
    dsimp [Err]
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
  let X : ℝ := ρ + Err
  let Y : ℝ := σ + Err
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
  have hdic := border_rect_crossing_dichotomy F ha_nn hb_nn hab hn af bf uf vf E h
  have hE_mul : sharpErrConst * Real.sqrt (bits (Fin n)) / bits (Fin n) = Err := by
    dsimp [Err]
    rw [← hbits_n]
    have hsq : Real.sqrt (bits (Fin n)) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    have hsqL : Real.sqrt (bits (Fin n)) * Real.sqrt (bits (Fin n)) = bits (Fin n) :=
      Real.mul_self_sqrt hL_pos.le
    rw [div_eq_div_iff hL_pos.ne' hsq, mul_assoc, hsqL]
  have hR_ge2 : 2 ≤ R := by
    rcases hdic with hH | hV
    · have h1 : 2 * b - Err ≤ ρ := by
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
    · have h1 : 2 * a - Err ≤ σ := by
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

end CharPTensorPrice.BorderParetoTask

theorem Conjectures.ArxivProblems.CrossingPowerBorderPareto : (by
  classical
  exact
    ∀ (F : Type) [Field F] (n r s d : ℕ), 3 ≤ n →
      ∀ (a b : Fin r → Fin n → Fin n → Polynomial F)
        (u v : Fin s → Fin n → Fin n → Polynomial F)
        (E : Fin n → Fin n → Fin n → Fin n → Polynomial F),
        (∀ i j k l,
          Polynomial.X ^ d * (if i = l ∧ j = k then (1 : Polynomial F) else 0) +
            Polynomial.X ^ (d + 1) * E i j k l =
          (∑ t, a t i j * b t k l) + ∑ t, u t i k * v t j l) →
        let Err : ℝ := 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.logb 2 (n : ℝ))
        (Real.log ((max r 1 : ℕ) : ℝ) / Real.log (n : ℝ) + Err) ^ 2 +
        (Real.log ((max s 1 : ℕ) : ℝ) / Real.log (n : ℝ) + Err) ^ 2 ≥ 4) := by
  intro F _ n r s d hn a b u v E h
  simpa only [CharPTensorPrice.BorderParetoTask.sharpErrConst] using
    CharPTensorPrice.BorderParetoTask.border_crossing_pareto_circle_exact F hn a b u v E h
