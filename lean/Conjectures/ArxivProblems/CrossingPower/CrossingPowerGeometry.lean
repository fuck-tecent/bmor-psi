import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorRateNoFork

/-!
# Crossing Power Geometry (`CrossingPowerGeometry`)

Complete proof of the 4-site width bound (`width ≤ 16`), the crossing diagonal
exact log-price (`16 * √2 * log₂ n`), the horizontal and vertical relay-network
upper bounds (`≤ 20 * log₂ n + 2 * log₂ (r + s)`), the natural-logarithm inequality
`crossing_network_log_bound`, and the conditional end-to-end theorem
`crossing_power_of_plane_price` matching the verbatim frozen statement of
`L-arxiv-problems-crossing-power`.

Works over an arbitrary field `F` without `CharZero`, `FlatLaw`, or `TensorPrice.Laws`.
-/

noncomputable section
open scoped BigOperators Classical
open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace CharPTensorPrice

/-! ## 1. Boundary Sites and Relay Points on `Tensor.Plane` -/

/-- The four boundary sites in the frozen problem's `(i, j, k, l)` order. -/
def crossingSites : Fin 4 → Tensor.Plane :=
  ![!₂[0, 0], !₂[8, 0], !₂[0, 8], !₂[8, 8]]

/-- The two horizontal relay sites `(4, 3)` and `(4, 5)`. -/
def horizontalRelays : Fin 2 → Tensor.Plane := ![!₂[4, 3], !₂[4, 5]]

/-- The two vertical relay sites `(3, 4)` and `(5, 4)`. -/
def verticalRelays : Fin 2 → Tensor.Plane := ![!₂[3, 4], !₂[5, 4]]

@[simp] lemma crossingSites_0 : crossingSites 0 = !₂[0, 0] := rfl
@[simp] lemma crossingSites_1 : crossingSites 1 = !₂[8, 0] := rfl
@[simp] lemma crossingSites_2 : crossingSites 2 = !₂[0, 8] := rfl
@[simp] lemma crossingSites_3 : crossingSites 3 = !₂[8, 8] := rfl
@[simp] lemma horizontalRelays_0 : horizontalRelays 0 = !₂[4, 3] := rfl
@[simp] lemma horizontalRelays_1 : horizontalRelays 1 = !₂[4, 5] := rfl
@[simp] lemma verticalRelays_0 : verticalRelays 0 = !₂[3, 4] := rfl
@[simp] lemma verticalRelays_1 : verticalRelays 1 = !₂[5, 4] := rfl

/-! ## 2. Exact Euclidean Distances -/

lemma dist_plane (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : Tensor.Plane) !₂[x₂, y₂] =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma dist_P0_P1 : dist (crossingSites 0) (crossingSites 1) = 8 := by
  rw [crossingSites_0, crossingSites_1, dist_plane]
  have h : ((0 : ℝ) - 8) ^ 2 + (0 - 0) ^ 2 = 8 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P1_P3 : dist (crossingSites 1) (crossingSites 3) = 8 := by
  rw [crossingSites_1, crossingSites_3, dist_plane]
  have h : ((8 : ℝ) - 8) ^ 2 + (0 - 8) ^ 2 = 8 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P0_P2 : dist (crossingSites 0) (crossingSites 2) = 8 := by
  rw [crossingSites_0, crossingSites_2, dist_plane]
  have h : ((0 : ℝ) - 0) ^ 2 + (0 - 8) ^ 2 = 8 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P2_P3 : dist (crossingSites 2) (crossingSites 3) = 8 := by
  rw [crossingSites_2, crossingSites_3, dist_plane]
  have h : ((0 : ℝ) - 8) ^ 2 + (8 - 8) ^ 2 = 8 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P0_P3 : dist (crossingSites 0) (crossingSites 3) = 8 * Real.sqrt 2 := by
  rw [crossingSites_0, crossingSites_3, dist_plane]
  have h : ((0 : ℝ) - 8) ^ 2 + (0 - 8) ^ 2 = 8 ^ 2 * 2 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

lemma dist_P3_P0 : dist (crossingSites 3) (crossingSites 0) = 8 * Real.sqrt 2 := by
  rw [dist_comm, dist_P0_P3]

lemma dist_P1_P2 : dist (crossingSites 1) (crossingSites 2) = 8 * Real.sqrt 2 := by
  rw [crossingSites_1, crossingSites_2, dist_plane]
  have h : ((8 : ℝ) - 0) ^ 2 + (0 - 8) ^ 2 = 8 ^ 2 * 2 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

lemma dist_P0_H0 : dist (crossingSites 0) (horizontalRelays 0) = 5 := by
  rw [crossingSites_0, horizontalRelays_0, dist_plane]
  have h : ((0 : ℝ) - 4) ^ 2 + (0 - 3) ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P1_H0 : dist (crossingSites 1) (horizontalRelays 0) = 5 := by
  rw [crossingSites_1, horizontalRelays_0, dist_plane]
  have h : ((8 : ℝ) - 4) ^ 2 + (0 - 3) ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P2_H1 : dist (crossingSites 2) (horizontalRelays 1) = 5 := by
  rw [crossingSites_2, horizontalRelays_1, dist_plane]
  have h : ((0 : ℝ) - 4) ^ 2 + (8 - 5) ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P3_H1 : dist (crossingSites 3) (horizontalRelays 1) = 5 := by
  rw [crossingSites_3, horizontalRelays_1, dist_plane]
  have h : ((8 : ℝ) - 4) ^ 2 + (8 - 5) ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_H0_H1 : dist (horizontalRelays 0) (horizontalRelays 1) = 2 := by
  rw [horizontalRelays_0, horizontalRelays_1, dist_plane]
  have h : ((4 : ℝ) - 4) ^ 2 + (3 - 5) ^ 2 = 2 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P0_V0 : dist (crossingSites 0) (verticalRelays 0) = 5 := by
  rw [crossingSites_0, verticalRelays_0, dist_plane]
  have h : ((0 : ℝ) - 3) ^ 2 + (0 - 4) ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P2_V0 : dist (crossingSites 2) (verticalRelays 0) = 5 := by
  rw [crossingSites_2, verticalRelays_0, dist_plane]
  have h : ((0 : ℝ) - 3) ^ 2 + (8 - 4) ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P1_V1 : dist (crossingSites 1) (verticalRelays 1) = 5 := by
  rw [crossingSites_1, verticalRelays_1, dist_plane]
  have h : ((8 : ℝ) - 5) ^ 2 + (0 - 4) ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_P3_V1 : dist (crossingSites 3) (verticalRelays 1) = 5 := by
  rw [crossingSites_3, verticalRelays_1, dist_plane]
  have h : ((8 : ℝ) - 5) ^ 2 + (8 - 4) ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma dist_V0_V1 : dist (verticalRelays 0) (verticalRelays 1) = 2 := by
  rw [verticalRelays_0, verticalRelays_1, dist_plane]
  have h : ((3 : ℝ) - 5) ^ 2 + (4 - 4) ^ 2 = 2 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-! ## 3. Four-Site Width Bound (`width ≤ 16`) over Arbitrary Fields -/

/-- Upper triangle `(P₀, P₁, P₃)` width bound via `Triple.tri`. -/
lemma width_triangle_013 {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) :
    q.width (crossingSites ∘ ![0, 1, 3]) ≤ 8 + 4 * Real.sqrt 2 := by
  have htri := Triple.tri q (crossingSites ∘ ![0, 1, 3])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hq] at htri
  rw [dist_P0_P1, dist_P1_P3, dist_P3_P0] at htri
  linarith

/-- Lower triangle `(P₀, P₂, P₃)` width bound via `Triple.tri`. -/
lemma width_triangle_023 {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) :
    q.width (crossingSites ∘ ![0, 2, 3]) ≤ 8 + 4 * Real.sqrt 2 := by
  have htri := Triple.tri q (crossingSites ∘ ![0, 2, 3])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hq] at htri
  rw [dist_P0_P2, dist_P2_P3, dist_P3_P0] at htri
  linarith

/-- Four-site width bound `q.width crossingSites ≤ 16` via submodularity on
`A = {0, 1, 3}` and `B = {0, 2, 3}` with common diagonal `A ∩ B = {0, 3}`. -/
theorem crossingSites_width_le {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) :
    q.width crossingSites ≤ 16 := by
  let r : Rates F Tensor.Plane := ⟨q.1, Full.rates q⟩
  let A : Finset (Fin 4) := {0, 1, 3}
  let B : Finset (Fin 4) := {0, 2, 3}
  have hsub := @Rates.wid_submodular _ _ _ _ labelCopyBound r crossingSites A B
    ⟨0, (@Finset.mem_inter (Fin 4) (fun a b => Classical.propDecidable (a = b)) 0 A B).mpr
      ⟨by simp [A], by simp [B]⟩⟩
  have hwid_union : ∀ s : Finset (Fin 4), (∀ i, i ∈ s) →
      r.wid crossingSites s = q.width crossingSites := by
    intro s hs
    rw [r.wid_eq crossingSites id (by ext i; simp [hs])]
    rfl
  have hwid_inter : ∀ s : Finset (Fin 4), (∀ i, i ∈ s ↔ i = 0 ∨ i = 3) →
      r.wid crossingSites s = 8 * Real.sqrt 2 := by
    intro s hs
    have hrange : Set.range (fun b : Bool => cond b (0 : Fin 4) 3) = ↑s := by
      ext i
      simp only [Set.mem_range, Finset.mem_coe, hs]
      constructor
      · rintro ⟨b, rfl⟩; cases b <;> simp
      · rintro (rfl | rfl)
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
    rw [r.wid_eq crossingSites (fun b : Bool => cond b (0 : Fin 4) 3) hrange]
    have hcomp : crossingSites ∘ (fun b : Bool => cond b (0 : Fin 4) 3) =
        fun b : Bool => cond b (crossingSites 0) (crossingSites 3) := by
      funext b; cases b <;> rfl
    change q.width (crossingSites ∘ (fun b : Bool => cond b (0 : Fin 4) 3)) = _
    rw [hcomp, PlacementMetric.pair, hq, dist_P0_P3]
  have h_A : Set.range (![0, 1, 3] : Fin 3 → Fin 4) = ↑A := by
    ext i
    simp only [Set.mem_range, Finset.mem_coe, A, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have h_B : Set.range (![0, 2, 3] : Fin 3 → Fin 4) = ↑B := by
    ext i
    simp only [Set.mem_range, Finset.mem_coe, B, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hwid_A : r.wid crossingSites A ≤ 8 + 4 * Real.sqrt 2 := by
    rw [r.wid_eq crossingSites ![0, 1, 3] h_A]
    exact width_triangle_013 q hq
  have hwid_B : r.wid crossingSites B ≤ 8 + 4 * Real.sqrt 2 := by
    rw [r.wid_eq crossingSites ![0, 2, 3] h_B]
    exact width_triangle_023 q hq
  rw [hwid_union _ (fun i =>
        (@Finset.mem_union (Fin 4) (fun a b => Classical.propDecidable (a = b)) A B i).mpr (by
          simp only [A, B, Finset.mem_insert, Finset.mem_singleton]
          fin_cases i <;> simp)),
      hwid_inter _ (fun i =>
        (@Finset.mem_inter (Fin 4) (fun a b => Classical.propDecidable (a = b)) i A B).trans (by
          simp only [A, B, Finset.mem_insert, Finset.mem_singleton]
          fin_cases i <;> simp))] at hsub
  linarith

/-! ## 4. Non-Zero Rank and Zero-Padded Summands -/

lemma rank_sum_pos {F : Type} [Field F] {n r s : ℕ} (hn : 1 ≤ n)
    (a b : Fin r → Fin n → Fin n → F)
    (u v : Fin s → Fin n → Fin n → F)
    (h : ∀ i j k l, (if i = l ∧ j = k then (1 : F) else 0) =
      (∑ t, a t i j * b t k l) + ∑ t, u t i k * v t j l) :
    0 < r + s := by
  by_contra hle
  have hr : r = 0 := by omega
  have hs : s = 0 := by omega
  subst hr hs
  let z : Fin n := ⟨0, by omega⟩
  have hz := h z z z z
  simp at hz

lemma padded_sum_eq_of_le {α : Type*} [AddCommMonoid α] {m R : ℕ} (hm : m ≤ R)
    (g : Fin m → α) :
    (∑ t : Fin R, if ht : t.1 < m then g ⟨t.1, ht⟩ else 0) = ∑ t : Fin m, g t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Fin.sum_univ_add]
  have h1 : (∑ t : Fin m,
      if ht : (Fin.castAdd k t).1 < m then g ⟨(Fin.castAdd k t).1, ht⟩ else 0) =
      ∑ t : Fin m, g t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.castAdd]
  have h2 : (∑ t : Fin k,
      if ht : (Fin.natAdd m t).1 < m then g ⟨(Fin.natAdd m t).1, ht⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    simp
  rw [h1, h2, add_zero]

/-! ## 5. Crossing Tensor Exact Price and Relay Network Upper Bounds -/

/-- The common 4-site layout on `Quad (Fin n) (Fin n)` with crossing pairs `(P₀, P₃)` and `(P₁, P₂)`. -/
abbrev crossingLayout (n : ℕ) :
    Layout Tensor.Plane (Crossing.Quad (Fin n) (Fin n)) :=
  (Layout.wire (crossingSites 0) (crossingSites 3) (Fin n)).prod
    (Layout.wire (crossingSites 1) (crossingSites 2) (Fin n))

lemma crossingLayout_supp (n : ℕ) :
    (crossingLayout n).supp ⊆ Set.range crossingSites := by
  refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
  · refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨3, rfl⟩)
  · refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨1, rfl⟩)
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨2, rfl⟩)

/-- Exact price of the crossing tensor on `crossingLayout n`: `16 * √2 * bits (Fin n)`. -/
lemma crossing_tensor_price {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) {n : ℕ} (hn : 1 ≤ n) :
    q (Raw.of (crossingLayout n) (tmul (wire (Fin n) F) (wire (Fin n) F))).obj =
      16 * Real.sqrt 2 * bits (Fin n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change q ((Raw.edge F (crossingSites 0) (crossingSites 3) (Fin n)).prod
    (Raw.edge F (crossingSites 1) (crossingSites 2) (Fin n))).obj = _
  rw [Raw.prod_obj,
    q.mul (Raw.edge_ne F _ _ (Fin n)) (Raw.edge_ne F _ _ (Fin n)),
    q.edge, q.edge, hq, dist_P0_P3, dist_P1_P2]
  ring

/-- Zero-padded horizontal `Crossing.Cut` on `Fin (r + s)`. -/
def horizontalCut {F : Type} [Field F] {n r s : ℕ}
    (a b : Fin r → Fin n → Fin n → F) :
    Crossing.Cut F (Fin n) (Fin n) (Fin (r + s)) where
  left i j t := if ht : t.1 < r then a ⟨t.1, ht⟩ i j else 0
  right l k t := if ht : t.1 < r then b ⟨t.1, ht⟩ k l else 0

/-- Zero-padded vertical `Crossing.Cut` on `Fin (r + s)`. -/
def verticalCut {F : Type} [Field F] {n r s : ℕ}
    (u v : Fin s → Fin n → Fin n → F) :
    Crossing.Cut F (Fin n) (Fin n) (Fin (r + s)) where
  left i k t := if ht : t.1 < s then u ⟨t.1, ht⟩ i k else 0
  right l j t := if ht : t.1 < s then v ⟨t.1, ht⟩ j l else 0

lemma horizontalCut_eval {F : Type} [Field F] {n r s : ℕ}
    (a b : Fin r → Fin n → Fin n → F) (i l j k : Fin n) :
    (horizontalCut (s := s) a b).eval ((i, l), (j, k)) = ∑ t : Fin r, a t i j * b t k l := by
  unfold Crossing.Cut.eval horizontalCut
  dsimp only
  have hite : ∀ t : Fin (r + s),
      (if ht : t.1 < r then a ⟨t.1, ht⟩ i j else 0) *
      (if ht : t.1 < r then b ⟨t.1, ht⟩ k l else 0) =
      if ht : t.1 < r then a ⟨t.1, ht⟩ i j * b ⟨t.1, ht⟩ k l else 0 := by
    intro t
    by_cases ht : t.1 < r <;> simp [ht]
  simp_rw [hite]
  exact padded_sum_eq_of_le (Nat.le_add_right r s) (fun t => a t i j * b t k l)

lemma verticalCut_eval_rev {F : Type} [Field F] {n r s : ℕ}
    (u v : Fin s → Fin n → Fin n → F) (i l j k : Fin n) :
    ((verticalCut (r := r) u v).eval ∘ Crossing.rev) ((i, l), (j, k)) =
      ∑ t : Fin s, u t i k * v t j l := by
  unfold Function.comp Crossing.Cut.eval Crossing.rev verticalCut
  dsimp only [Prod.swap]
  have hite : ∀ t : Fin (r + s),
      (if ht : t.1 < s then u ⟨t.1, ht⟩ i k else 0) *
      (if ht : t.1 < s then v ⟨t.1, ht⟩ j l else 0) =
      if ht : t.1 < s then u ⟨t.1, ht⟩ i k * v ⟨t.1, ht⟩ j l else 0 := by
    intro t
    by_cases ht : t.1 < s <;> simp [ht]
  simp_rw [hite]
  exact padded_sum_eq_of_le (Nat.le_add_left s r) (fun t => u t i k * v t j l)

/-- Upper bound for the horizontal relay network: `≤ 20 * bits (Fin n) + 2 * bits (Fin (r + s))`. -/
lemma horizontal_network_price_le {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) {n r s : ℕ}
    (hn : 1 ≤ n) (hR : 0 < r + s)
    (a b : Fin r → Fin n → Fin n → F) :
    q (Raw.of (crossingLayout n) (horizontalCut (s := s) a b).eval).obj ≤
      20 * bits (Fin n) + 2 * bits (Fin (r + s)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (r + s)) := ⟨⟨0, hR⟩⟩
  have hcut := Crossing.cut q (horizontalCut (s := s) a b)
    (crossingSites 0) (crossingSites 3) (crossingSites 1) (crossingSites 2)
    (horizontalRelays 0) (horizontalRelays 1)
  change q (Raw.of (crossingLayout n) (horizontalCut (s := s) a b).eval).obj ≤ _ at hcut
  refine hcut.trans_eq ?_
  unfold Crossing.cost
  rw [hq, dist_P0_H0, dist_P3_H1, dist_P1_H0, dist_P2_H1, dist_H0_H1]
  ring

/-- Upper bound for the vertical relay network: `≤ 20 * bits (Fin n) + 2 * bits (Fin (r + s))`. -/
lemma vertical_network_price_le {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) {n r s : ℕ}
    (hn : 1 ≤ n) (hR : 0 < r + s)
    (u v : Fin s → Fin n → Fin n → F) :
    q (Raw.of (crossingLayout n) ((verticalCut (r := r) u v).eval ∘ Crossing.rev)).obj ≤
      20 * bits (Fin n) + 2 * bits (Fin (r + s)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (r + s)) := ⟨⟨0, hR⟩⟩
  have hcut := Crossing.cut_rev q (verticalCut (r := r) u v)
    (crossingSites 0) (crossingSites 3) (crossingSites 1) (crossingSites 2)
    (verticalRelays 0) (verticalRelays 1)
  change q (Raw.of (crossingLayout n) ((verticalCut (r := r) u v).eval ∘ Crossing.rev)).obj ≤ _ at hcut
  refine hcut.trans_eq ?_
  unfold Crossing.cost
  rw [hq, dist_P0_V0, dist_P3_V1, dist_P2_V0, dist_P1_V1, dist_V0_V1]
  ring

/-! ## 6. Combination via `Price.summation` and Base-2 to Natural-Log Conversion -/

lemma crossing_network_bits_bound
    {F : Type} [Field F] (q : Price F Tensor.Plane) (hq : q.d = dist)
    {n r s : ℕ} (hn : 1 ≤ n)
    (a b : Fin r → Fin n → Fin n → F)
    (u v : Fin s → Fin n → Fin n → F)
    (h : ∀ i j k l, (if i = l ∧ j = k then (1 : F) else 0) =
      (∑ t, a t i j * b t k l) + ∑ t, u t i k * v t j l) :
    0 < r + s ∧
      16 * Real.sqrt 2 * bits (Fin n) ≤
        20 * bits (Fin n) + 2 * bits (Fin (r + s)) + 16 := by
  have hR : 0 < r + s := rank_sum_pos hn a b u v h
  refine ⟨hR, ?_⟩
  let fH := (horizontalCut (s := s) a b).eval
  let fV := (verticalCut (r := r) u v).eval ∘ Crossing.rev
  let t : Bool → Crossing.Quad (Fin n) (Fin n) → F := fun b => if b then fH else fV
  have hsum : (∑ b : Bool, t b) = tmul (wire (Fin n) F) (wire (Fin n) F) := by
    funext ⟨⟨i, l⟩, ⟨j, k⟩⟩
    simp only [Finset.sum_apply, Fintype.sum_bool, t, ↓reduceIte, Bool.false_eq_true,
      tmul_apply, wire, fH, fV]
    rw [horizontalCut_eval, verticalCut_eval_rev, ← h i j k l]
    by_cases hil : i = l <;> by_cases hjk : j = k <;> simp [hil, hjk]
  obtain ⟨b, hb⟩ := q.summation (crossingLayout n) t crossingSites (crossingLayout_supp n)
  rw [hsum, crossing_tensor_price q hq hn, bits_bool, mul_one] at hb
  have hw : q.width crossingSites ≤ 16 := crossingSites_width_le q hq
  cases b
  · have hv := vertical_network_price_le q hq hn hR u v
    simp only [t, Bool.false_eq_true, ↓reduceIte, fV] at hb
    linarith
  · have hh := horizontal_network_price_le q hq hn hR a b
    simp only [t, ↓reduceIte, fH] at hb
    linarith

/-- Main geometric network estimate in natural logarithms. -/
theorem crossing_network_log_bound
    {F : Type} [Field F] (q : Price F Tensor.Plane) (hq : q.d = dist)
    {n r s : ℕ} (hn : 1 ≤ n)
    (a b : Fin r → Fin n → Fin n → F)
    (u v : Fin s → Fin n → Fin n → F)
    (h : ∀ i j k l, (if i=l ∧ j=k then (1 : F) else 0) =
      (∑ t, a t i j * b t k l) + ∑ t, u t i k * v t j l) :
    0 < r+s ∧
      16 * Real.sqrt 2 * Real.log (n : ℝ) ≤
        20 * Real.log (n : ℝ) + 2 * Real.log ((r+s : ℕ) : ℝ) +
          16 * Real.log 2 := by
  obtain ⟨hR, hbits⟩ := crossing_network_bits_bound q hq hn a b u v h
  refine ⟨hR, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbits_n : bits (Fin n) = Real.log (n : ℝ) / Real.log 2 := by
    simp [bits, Real.logb]
  have hbits_R : bits (Fin (r + s)) = Real.log ((r + s : ℕ) : ℝ) / Real.log 2 := by
    simp [bits, Real.logb]
  rw [hbits_n, hbits_R] at hbits
  have hmul := mul_le_mul_of_nonneg_right hbits hlog2.le
  have h1 : 16 * Real.sqrt 2 * (Real.log (n : ℝ) / Real.log 2) * Real.log 2 =
      16 * Real.sqrt 2 * Real.log (n : ℝ) := by
    field_simp [hlog2.ne']
  have h2 : (20 * (Real.log (n : ℝ) / Real.log 2) +
      2 * (Real.log ((r + s : ℕ) : ℝ) / Real.log 2) + 16) * Real.log 2 =
      20 * Real.log (n : ℝ) + 2 * Real.log ((r + s : ℕ) : ℝ) + 16 * Real.log 2 := by
    field_simp [hlog2.ne']
  linarith

/-! ## 7. Logarithmic-to-Power Conversion and End-to-End Conditional Theorem -/

/-- Logarithmic-to-power conversion, yielding constant `2^(-8) = 1/256` and exponent `8√2 - 10`. -/
theorem crossing_power_of_log {N R : ℝ} (hN : 0 < N) (hR : 0 < R)
    (h : 16 * Real.sqrt 2 * Real.log N ≤
      20 * Real.log N + 2 * Real.log R + 16 * Real.log 2) :
    (2 : ℝ)^(-8 : ℝ) * N^(8*Real.sqrt 2-10) ≤ R := by
  apply (Real.log_le_log_iff (by positivity) hR).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hN]
  nlinarith [h]

/-- Conditional end-to-end proof of `L-arxiv-problems-crossing-power` given universal
planar Euclidean tensor log-prices over all fields. -/
theorem crossing_power_of_plane_price
    (hplane : ∀ (F : Type) [Field F], ∃ q : Price F Tensor.Plane, q.d = dist) :
    ∀ (F : Type) [Field F], ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ r s : ℕ, ∀ (a b : Fin r → Fin n → Fin n → F)
        (u v : Fin s → Fin n → Fin n → F),
        (∀ i j k l, (if i=l ∧ j=k then (1 : F) else 0) =
          (∑ t, a t i j * b t k l) + ∑ t, u t i k * v t j l) →
        c * (n : ℝ)^(1+ε) ≤ (r : ℝ)+s := by
  classical
  intro F instF
  obtain ⟨q, hq⟩ := hplane F
  let ε : ℝ := 8 * Real.sqrt 2 - 11
  let c : ℝ := (2 : ℝ)^(-8 : ℝ)
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hroot : (11 : ℝ)/8 < Real.sqrt 2 := by
    by_contra! hle
    have hm : (Real.sqrt 2)^2 ≤ ((11 : ℝ)/8)^2 :=
      pow_le_pow_left₀ hsqrt hle 2
    norm_num at hm
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨ε, c, hε, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro r s a b u v h
  obtain ⟨hRnat, hlog⟩ := crossing_network_log_bound q hq hn a b u v h
  have hN : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hR : 0 < ((r+s : ℕ) : ℝ) := by
    exact_mod_cast hRnat
  have hb := crossing_power_of_log hN hR hlog
  have hexp : 1 + ε = 8 * Real.sqrt 2 - 10 := by
    dsimp [ε]
    ring
  dsimp [c]
  rw [hexp]
  simpa only [Nat.cast_add] using hb

/-- The fixed lower-bound constant is exactly `1/256`. -/
example : (2 : ℝ)^(-8 : ℝ) = 1/256 := by
  rw [Real.rpow_neg (by norm_num)]
  norm_num

/-- Verbatim type-compatibility check against `frozen_statement.txt`. -/
example
    (hplane : ∀ (F : Type) [Field F], ∃ q : Price F Tensor.Plane, q.d = dist) :
    (by
      classical
      exact
        ∀ (F : Type) [Field F], ∃ ε c : ℝ, 0  <  ε ∧ 0  <  c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ r s : ℕ, ∀ (a b : Fin r → Fin n → Fin n → F) (u v : Fin s → Fin n → Fin n → F), (∀ i j k l, (if i=l ∧ j=k then (1 : F) else 0) = (∑ t, a t i j * b t k l) + ∑ t, u t i k * v t j l) → c * (n : ℝ)^(1+ε) ≤ (r : ℝ)+s) :=
  crossing_power_of_plane_price hplane

end CharPTensorPrice
