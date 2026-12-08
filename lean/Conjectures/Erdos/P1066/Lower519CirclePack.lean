
import Conjectures.Erdos.P1066.Lower519Analytic

section

/-!
# Unit-Circle Arc Packing, `deg = 6` Hexagon Pinning, and Neighbor-Count Upgrades

This module proves, completely `sorri`-free and zero-topology on `Plane` (`EuclideanSpace ℝ (Fin 2)`):
1. **Branch-cut-free full-circle angle map `unitAngle : Plane → ℝ`** (`[0, 2π)` via `Real.arccos`),
   satisfying `cos (unitAngle u) = u 0`, `sin (unitAngle u) = u 1`, and
   `dist u v ≥ 1 → π / 3 ≤ |unitAngle v - unitAngle u| ≤ 5 * π / 3`.
2. **Unit-Circle Arc-Packing (`unit_circle_arc_card_le`, `unit_circle_open_arc_card_le`)**:
   - Any pairwise-`≥ 1` set of unit vectors in an arc `[a, b]` (`0 ≤ a ≤ b < 2π`) has
     `(S.card - 1) * (π / 3) ≤ b - a`.
   - Any pairwise-`≥ 1` set of unit vectors strictly buffered by `π / 3` from both ends of an
     arc of width `< (k + 2) * (π / 3)` (equivalently inside `[a + π/3, b - π/3]` with
     `b - a < (k + 2) * π / 3`) has cardinality `≤ k`.
   - **Maximum degree `≤ 6` (`penny_unit_neighbors_card_le_six`)**: Every vertex of a penny
     point set has at most `6` unit-distance neighbors.
3. **Regular-Hexagon Pinning (`deg_six_forces_hexagon`)**:
   If a vertex `v` in a penny point set has `6` distinct unit-distance neighbors and `w₀` is one
   of them (`e₀ = w₀ - v`), then ALL `6` exact `60°`-rotated hexagonal lattice points
   `v + cos(k·π/3) e₀ + sin(k·π/3) e₀⊥` (`k : Fin 6`) MUST be present among the neighbors!
   This proves the core Euclidean geometry behind tight-6 lattice forcing from first principles.
4. **Full Neighbor-Count Upgrades for `PROOF_5_19.md`**:
   - `lemma_3_1_extra_neighbors_le_two`: open-arc width `< 4π/3` forces `≤ 2` extra neighbors.
   - `lemma_4_2_1_deg_Lm13_le_five`: directly combines `deg_six_forces_hexagon` with
     `lemma_4_2_1_Lm23_collides_wstar` to prove `L_{-1,3}` has `≤ 5` unit-distance neighbors
     in any penny point set containing the rigid `h = 2` vertices `r_3, s_2, w*, L_{0,3}, L_{-1,3}`!
-/

namespace Erdos1066

/-! ## Section 1: Branch-Cut-Free Full-Circle Angle Map on `Plane` -/

/-- Branch-cut-free full-circle polar angle in `[0, 2π)` for unit vectors on `Plane`. -/
noncomputable def unitAngle (u : Plane) : ℝ :=
  if 0 ≤ u 1 then Real.arccos (u 0) else 2 * Real.pi - Real.arccos (u 0)

lemma unit_coords_abs_le_one {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    -1 ≤ u 0 ∧ u 0 ≤ 1 := by
  have h1 : u 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
  constructor <;> nlinarith

lemma cos_unitAngle {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    Real.cos (unitAngle u) = u 0 := by
  obtain ⟨hlo, hhi⟩ := unit_coords_abs_le_one hu
  unfold unitAngle
  split_ifs with hy
  · exact Real.cos_arccos hlo hhi
  · rw [Real.cos_two_pi_sub, Real.cos_arccos hlo hhi]

lemma sin_unitAngle {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    Real.sin (unitAngle u) = u 1 := by
  have hsq : 1 - u 0 ^ 2 = u 1 ^ 2 := by linarith
  unfold unitAngle
  split_ifs with hy
  · rw [Real.sin_arccos, hsq, Real.sqrt_sq hy]
  · rw [Real.sin_two_pi_sub, Real.sin_arccos, hsq]
    have hneg : 0 ≤ -u 1 := by linarith
    rw [show u 1 ^ 2 = (-u 1) ^ 2 by ring, Real.sqrt_sq hneg]
    ring

lemma unitAngle_mem_Ico {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    0 ≤ unitAngle u ∧ unitAngle u < 2 * Real.pi := by
  have hpi := Real.pi_pos
  unfold unitAngle
  split_ifs with hy
  · exact ⟨Real.arccos_nonneg _, lt_of_le_of_lt (Real.arccos_le_pi _) (by linarith)⟩
  · push Not at hy
    have hlt1 : u 0 < 1 := by
      by_contra h; push Not at h
      have : 1 ≤ u 0 ^ 2 := by nlinarith
      nlinarith [sq_pos_of_neg hy]
    have harc_pos : 0 < Real.arccos (u 0) := Real.arccos_pos.mpr hlt1
    have harc_le : Real.arccos (u 0) ≤ Real.pi := Real.arccos_le_pi _
    constructor <;> linarith

lemma unit_eq_of_unitAngle_eq {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (heq : unitAngle u = unitAngle v) : u = v := by
  ext i
  fin_cases i
  · change u 0 = v 0
    rw [← cos_unitAngle hu, ← cos_unitAngle hv, heq]
  · change u 1 = v 1
    rw [← sin_unitAngle hu, ← sin_unitAngle hv, heq]

lemma unit_dist_sq_eq_cos_sub {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    dist u v ^ 2 = 2 - 2 * Real.cos (unitAngle v - unitAngle u) := by
  rw [plane_dist_sq, Real.cos_sub, cos_unitAngle hu, cos_unitAngle hv,
    sin_unitAngle hu, sin_unitAngle hv]
  linarith

/-- Any two unit vectors at distance `≥ 1` have `cos (θ₂ - θ₁) ≤ 1/2`. -/
lemma cos_unitAngle_sub_le_half {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hd : 1 ≤ dist u v) :
    Real.cos (unitAngle v - unitAngle u) ≤ 1 / 2 := by
  have hsq := unit_dist_sq_eq_cos_sub hu hv
  have hd2 : 1 ≤ dist u v ^ 2 := by nlinarith
  linarith

/-- If two distinct unit vectors at distance `≥ 1` satisfy `unitAngle u ≤ unitAngle v`,
then BOTH the forward gap and the wrap-around gap are at least `π / 3`. -/
lemma unitAngle_gap_ge_pi_div_three {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hd : 1 ≤ dist u v) (hle : unitAngle u ≤ unitAngle v) :
    Real.pi / 3 ≤ unitAngle v - unitAngle u ∧
    Real.pi / 3 ≤ 2 * Real.pi - (unitAngle v - unitAngle u) := by
  have hpi := Real.pi_pos
  have hcos := cos_unitAngle_sub_le_half hu hv hd
  have hu_b := unitAngle_mem_Ico hu
  have hv_b := unitAngle_mem_Ico hv
  set δ := unitAngle v - unitAngle u
  have hδ_nn : 0 ≤ δ := by linarith
  have hδ_lt : δ < 2 * Real.pi := by linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have hgt : 1 / 2 < Real.cos δ := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨hδ_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    linarith
  · by_contra hlt
    push Not at hlt
    have hgt : 1 / 2 < Real.cos (2 * Real.pi - δ) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    rw [Real.cos_two_pi_sub] at hgt
    linarith

/-- Exact telescoping lower bound on an increasing sequence `f : Fin m → ℝ` with step `≥ π / 3`. -/
private lemma step_sum_ge (m : ℕ) (f : Fin m → ℝ)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m), Real.pi / 3 ≤ f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩)
    (i : ℕ) (hi : i < m) :
    f ⟨0, by omega⟩ + (i : ℝ) * (Real.pi / 3) ≤ f ⟨i, hi⟩ := by
  induction i with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := hstep k hi
    push_cast
    linarith

/-! ## Section 2: General Unit-Circle Arc-Packing & Maximum Degree `≤ 6` -/

/-- **Unit-Circle Arc-Packing Theorem:**
If `S : Finset Plane` is a nonempty set of unit vectors at pairwise distances `≥ 1` whose
full-circle angles all lie in `[a, b]`, then `(S.card - 1) * (π / 3) ≤ b - a`. -/
theorem unit_circle_arc_packing (S : Finset Plane) (hSne : S.Nonempty)
    (hunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1)
    (hpw : (S : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    {a b : ℝ} (harc : ∀ u ∈ S, a ≤ unitAngle u ∧ unitAngle u ≤ b) :
    ((S.card - 1 : ℕ) : ℝ) * (Real.pi / 3) ≤ b - a := by
  classical
  let A : Finset ℝ := S.image unitAngle
  have hinj : Set.InjOn unitAngle (S : Set Plane) := by
    intro u hu v hv heq
    exact unit_eq_of_unitAngle_eq (hunit u hu) (hunit v hv) heq
  have hAcard : A.card = S.card := Finset.card_image_of_injOn hinj
  set m := A.card
  have hm_pos : 0 < m := by
    rw [show m = S.card from hAcard]
    exact Finset.Nonempty.card_pos hSne
  let e : Fin m ↪o ℝ := A.orderEmbOfFin rfl
  have hmem : ∀ i : Fin m, ∃ u ∈ S, unitAngle u = e i := by
    intro i
    have hiA : e i ∈ A := A.orderEmbOfFin_mem rfl i
    exact Finset.mem_image.mp hiA
  have hstep : ∀ (i : ℕ) (hi : i + 1 < m),
      Real.pi / 3 ≤ e ⟨i + 1, hi⟩ - e ⟨i, by omega⟩ := by
    intro i hi
    obtain ⟨u, huS, hu_eq⟩ := hmem ⟨i, by omega⟩
    obtain ⟨v, hvS, hv_eq⟩ := hmem ⟨i + 1, hi⟩
    have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ :=
      e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have huv : u ≠ v := by
      intro h; subst h; rw [hu_eq] at hv_eq; linarith
    have hd : 1 ≤ dist u v := hpw huS hvS huv
    have hgap := (unitAngle_gap_ge_pi_div_three (hunit u huS) (hunit v hvS) hd
      (by rw [hu_eq, hv_eq]; exact hlt.le)).1
    rw [hu_eq, hv_eq] at hgap
    exact hgap
  have htele := step_sum_ge m e hstep (m - 1) (by omega)
  obtain ⟨u0, hu0S, hu0_eq⟩ := hmem ⟨0, hm_pos⟩
  obtain ⟨uL, huLS, huL_eq⟩ := hmem ⟨m - 1, by omega⟩
  have hlo : a ≤ e ⟨0, hm_pos⟩ := by rw [← hu0_eq]; exact (harc u0 hu0S).1
  have hhi : e ⟨m - 1, by omega⟩ ≤ b := by rw [← huL_eq]; exact (harc uL huLS).2
  have hm_eq : m - 1 = S.card - 1 := by omega
  rw [← hm_eq]
  linarith

/-- **Buffered Open-Arc Neighbor-Count Bound:**
If `S : Finset Plane` consists of unit vectors at pairwise distances `≥ 1` with angles inside
`[a + π/3, b - π/3]` where `b - a < (k + 2) * (π / 3)`, then `S.card ≤ k`.
(Used for Lemma 3.1 `k = 2` with `b - a < 4π/3`, Lemma 3.4 Part 2 `k = 1` with `b - a < π`, etc.) -/
theorem unit_circle_buffered_arc_card_le (S : Finset Plane)
    (hunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1)
    (hpw : (S : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    {a b : ℝ} {k : ℕ}
    (hwidth : b - a < ((k + 2 : ℕ) : ℝ) * (Real.pi / 3))
    (harc : ∀ u ∈ S, a + Real.pi / 3 ≤ unitAngle u ∧ unitAngle u ≤ b - Real.pi / 3) :
    S.card ≤ k := by
  by_cases hSne : S.Nonempty
  · have hpack := unit_circle_arc_packing S hSne hunit hpw harc
    have hpi := Real.pi_pos
    by_contra hgt
    push Not at hgt
    have hge : ((k : ℝ)) ≤ ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ S.card - 1 by omega)
    have hmul : (k : ℝ) * (Real.pi / 3) ≤ ((S.card - 1 : ℕ) : ℝ) * (Real.pi / 3) :=
      mul_le_mul_of_nonneg_right hge (by linarith)
    have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hwidth
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    exact Nat.zero_le k

/-- **Maximum Degree `≤ 6` for Unit-Distance Neighbors on `Plane`:**
Any finite set of unit vectors at pairwise distances `≥ 1` has cardinality at most `6`. -/
theorem unit_circle_card_le_six (S : Finset Plane)
    (hunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1)
    (hpw : (S : Set Plane).Pairwise (fun u v => 1 ≤ dist u v)) :
    S.card ≤ 6 := by
  classical
  by_cases hSne : S.Nonempty
  · let A : Finset ℝ := S.image unitAngle
    have hinj : Set.InjOn unitAngle (S : Set Plane) := fun u hu v hv heq =>
      unit_eq_of_unitAngle_eq (hunit u hu) (hunit v hv) heq
    have hAcard : A.card = S.card := Finset.card_image_of_injOn hinj
    set m := A.card
    have hm_pos : 0 < m := by rw [show m = S.card from hAcard]; exact Finset.Nonempty.card_pos hSne
    let e : Fin m ↪o ℝ := A.orderEmbOfFin rfl
    have hmem : ∀ i : Fin m, ∃ u ∈ S, unitAngle u = e i := fun i =>
      Finset.mem_image.mp (A.orderEmbOfFin_mem rfl i)
    have hstep : ∀ (i : ℕ) (hi : i + 1 < m),
        Real.pi / 3 ≤ e ⟨i + 1, hi⟩ - e ⟨i, by omega⟩ := by
      intro i hi
      obtain ⟨u, huS, hu_eq⟩ := hmem ⟨i, by omega⟩
      obtain ⟨v, hvS, hv_eq⟩ := hmem ⟨i + 1, hi⟩
      have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have huv : u ≠ v := by intro h; subst h; rw [hu_eq] at hv_eq; linarith
      have hgap := (unitAngle_gap_ge_pi_div_three (hunit u huS) (hunit v hvS) (hpw huS hvS huv)
        (by rw [hu_eq, hv_eq]; exact hlt.le)).1
      rw [hu_eq, hv_eq] at hgap; exact hgap
    by_cases hm1 : m = 1
    · omega
    · have htele := step_sum_ge m e hstep (m - 1) (by omega)
      obtain ⟨u0, hu0S, hu0_eq⟩ := hmem ⟨0, hm_pos⟩
      obtain ⟨uL, huLS, huL_eq⟩ := hmem ⟨m - 1, by omega⟩
      have hlt0L : e ⟨0, hm_pos⟩ < e ⟨m - 1, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hu0L : u0 ≠ uL := by intro h; subst h; rw [hu0_eq] at huL_eq; linarith
      have hwrap := (unitAngle_gap_ge_pi_div_three (hunit u0 hu0S) (hunit uL huLS)
        (hpw hu0S huLS hu0L) (by rw [hu0_eq, huL_eq]; exact hlt0L.le)).2
      rw [hu0_eq, huL_eq] at hwrap
      have hpi := Real.pi_pos
      have hm_le : ((m : ℕ) : ℝ) * (Real.pi / 3) ≤ 2 * Real.pi := by
        have hmcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : m - 1 + 1 = m := by omega
          exact_mod_cast this
        nlinarith
      have hm_le_6 : (m : ℝ) ≤ 6 := by nlinarith
      have : m ≤ 6 := by exact_mod_cast hm_le_6
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

/-! ## Section 3: First-Principles Regular-Hexagon Pinning (`deg = 6 ⇒ Regular Hexagon`) -/

/-- Exact 2D rotation sending a unit vector `e₀` to `(1, 0)` (inverse of `rotFrom`). -/
private noncomputable def rotToX (e₀ u : Plane) : Plane :=
  !₂[e₀ 0 * u 0 + e₀ 1 * u 1, -e₀ 1 * u 0 + e₀ 0 * u 1]

/-- Exact 2D rotation sending `(1, 0)` to unit vector `e₀` and `(x, y)` to `x·e₀ + y·e₀⊥`. -/
noncomputable def rotFromX (e₀ u : Plane) : Plane :=
  !₂[e₀ 0 * u 0 - e₀ 1 * u 1, e₀ 1 * u 0 + e₀ 0 * u 1]

private lemma rotToX_unit {e₀ u : Plane}
    (he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    (rotToX e₀ u) 0 ^ 2 + (rotToX e₀ u) 1 ^ 2 = 1 := by
  change (e₀ 0 * u 0 + e₀ 1 * u 1) ^ 2 + (-e₀ 1 * u 0 + e₀ 0 * u 1) ^ 2 = 1
  linear_combination (u 0 ^ 2 + u 1 ^ 2) * he₀ + hu

private lemma rotToX_dist {e₀ u v : Plane} (he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) :
    dist (rotToX e₀ u) (rotToX e₀ v) = dist u v := by
  have hsq : dist (rotToX e₀ u) (rotToX e₀ v) ^ 2 = dist u v ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    change (e₀ 0 * u 0 + e₀ 1 * u 1 - (e₀ 0 * v 0 + e₀ 1 * v 1)) ^ 2 +
      (-e₀ 1 * u 0 + e₀ 0 * u 1 - (-e₀ 1 * v 0 + e₀ 0 * v 1)) ^ 2 =
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2
    linear_combination ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) * he₀
  nlinarith [dist_nonneg (x := rotToX e₀ u) (y := rotToX e₀ v), dist_nonneg (x := u) (y := v)]

private lemma rotFromX_rotToX {e₀ u : Plane} (he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) :
    rotFromX e₀ (rotToX e₀ u) = u := by
  ext i; fin_cases i
  · change e₀ 0 * (e₀ 0 * u 0 + e₀ 1 * u 1) - e₀ 1 * (-e₀ 1 * u 0 + e₀ 0 * u 1) = u 0
    linear_combination u 0 * he₀
  · change e₀ 1 * (e₀ 0 * u 0 + e₀ 1 * u 1) + e₀ 0 * (-e₀ 1 * u 0 + e₀ 0 * u 1) = u 1
    linear_combination u 1 * he₀

private lemma rotToX_self {e₀ : Plane} (he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) :
    rotToX e₀ e₀ = !₂[1, 0] := by
  ext i; fin_cases i
  · change e₀ 0 * e₀ 0 + e₀ 1 * e₀ 1 = 1; linarith
  · change -e₀ 1 * e₀ 0 + e₀ 0 * e₀ 1 = 0; ring

/-- The `k`-th `60°`-rotated hexagonal lattice neighbor of `v` starting from unit direction `e₀`:
`hexSite v e₀ k = v + cos(k·π/3) e₀ + sin(k·π/3) e₀⊥`. -/
noncomputable def hexSite (v e₀ : Plane) (k : Fin 6) : Plane :=
  let θ : ℝ := (k.1 : ℝ) * (Real.pi / 3)
  v + rotFromX e₀ !₂[Real.cos θ, Real.sin θ]

/-- **Regular-Hexagon Pinning Theorem (`deg = 6 ⇒ All 6 Eisenstein Lattice Sites Occupied`):**
If `S : Finset Plane` has `6` distinct points at unit distance from `v` with pairwise distances
`≥ 1`, and `w₀ ∈ S` (with unit direction `e₀ = w₀ - v`), then EVERY hexagonal lattice site
`hexSite v e₀ k` (`k : Fin 6`) belongs to `S`! -/
theorem deg_six_forces_hexagon {v w₀ : Plane} {S : Finset Plane}
    (hcard : S.card = 6)
    (hw₀ : w₀ ∈ S)
    (hdist_v : ∀ w ∈ S, dist w v = 1)
    (hpw : (S : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)) :
    ∀ k : Fin 6, hexSite v (w₀ - v) k ∈ S := by
  classical
  set e₀ : Plane := w₀ - v
  have he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := by
    have hd := hdist_v w₀ hw₀
    have hsq : dist w₀ v ^ 2 = 1 := by rw [hd]; norm_num
    rw [plane_dist_sq] at hsq
    simpa [e₀] using hsq
  -- Transform `S` to unit circle around origin with `w₀` rotated to `(1, 0)`
  let f : Plane → Plane := fun w => rotToX e₀ (w - v)
  have hf_unit : ∀ w ∈ S, (f w) 0 ^ 2 + (f w) 1 ^ 2 = 1 := by
    intro w hw
    apply rotToX_unit he₀
    have hd := hdist_v w hw
    have hsq : dist w v ^ 2 = 1 := by rw [hd]; norm_num
    rw [plane_dist_sq] at hsq
    simpa using hsq
  have hf_dist : ∀ x y : Plane, dist (f x) (f y) = dist x y := by
    intro x y
    dsimp only [f]
    rw [rotToX_dist he₀]
    have hsq : dist (x - v) (y - v) ^ 2 = dist x y ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]
      change (x 0 - v 0 - (y 0 - v 0)) ^ 2 + (x 1 - v 1 - (y 1 - v 1)) ^ 2 =
        (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
      ring
    nlinarith [dist_nonneg (x := x - v) (y := y - v), dist_nonneg (x := x) (y := y)]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h0 : dist x y = 0 := by rw [← hf_dist x y, hxy, dist_self]
    exact dist_eq_zero.mp h0
  let U : Finset Plane := S.image f
  have hUcard : U.card = 6 := by rw [Finset.card_image_of_injective _ hf_inj, hcard]
  have hU_unit : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 = 1 := by
    intro u hu
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hu
    exact hf_unit w hwS
  have hU_pw : (U : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    obtain ⟨wx, hwx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨wy, hwy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [hf_dist]
    exact hpw hwx hwy (fun h => hxy (congrArg f h))
  -- Map `U` to its 6 distinct angles in `[0, 2π)`
  let A : Finset ℝ := U.image unitAngle
  have hAng_inj : Set.InjOn unitAngle (U : Set Plane) := fun x hx y hy heq =>
    unit_eq_of_unitAngle_eq (hU_unit x hx) (hU_unit y hy) heq
  have hAcard : A.card = 6 := by rw [Finset.card_image_of_injOn hAng_inj, hUcard]
  let e : Fin 6 ↪o ℝ := A.orderEmbOfFin hAcard
  have hmem : ∀ i : Fin 6, ∃ u ∈ U, unitAngle u = e i := fun i =>
    Finset.mem_image.mp (A.orderEmbOfFin_mem hAcard i)
  -- `f w₀ = (1, 0)` has `unitAngle = 0`, so `e 0 = 0`
  have h0_mem : (0 : ℝ) ∈ A := by
    refine Finset.mem_image.mpr ⟨f w₀, Finset.mem_image_of_mem f hw₀, ?_⟩
    have hfw0 : f w₀ = !₂[1, 0] := rotToX_self he₀
    rw [hfw0]
    unfold unitAngle
    simp
  have he0_eq : e 0 = 0 := by
    obtain ⟨u0, hu0, hu0_eq⟩ := hmem 0
    have hge0 : 0 ≤ e 0 := by rw [← hu0_eq]; exact (unitAngle_mem_Ico (hU_unit u0 hu0)).1
    have hle0 : e 0 ≤ 0 := by
      have hidx : ∃ j : Fin 6, e j = 0 := by
        have hmem_range : (0 : ℝ) ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]; exact h0_mem
        exact hmem_range
      obtain ⟨j, hj⟩ := hidx
      rw [← hj]
      exact e.monotone (Fin.zero_le j)
    linarith
  -- All 6 consecutive gaps (including wrap-around `2π - e 5`) are `≥ π/3`
  have hgap : ∀ (i : ℕ) (hi : i + 1 < 6),
      Real.pi / 3 ≤ e ⟨i + 1, hi⟩ - e ⟨i, by omega⟩ := by
    intro i hi
    obtain ⟨u, hu, hu_eq⟩ := hmem ⟨i, by omega⟩
    obtain ⟨v', hv', hv_eq⟩ := hmem ⟨i + 1, hi⟩
    have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have huv : u ≠ v' := by intro h; subst h; rw [hu_eq] at hv_eq; linarith
    have hg := (unitAngle_gap_ge_pi_div_three (hU_unit u hu) (hU_unit v' hv') (hU_pw hu hv' huv)
      (by rw [hu_eq, hv_eq]; exact hlt.le)).1
    rw [hu_eq, hv_eq] at hg; exact hg
  have hwrap : Real.pi / 3 ≤ 2 * Real.pi - (e 5 - e 0) := by
    obtain ⟨u0, hu0, hu0_eq⟩ := hmem 0
    obtain ⟨u5, hu5, hu5_eq⟩ := hmem 5
    have hlt : e 0 < e 5 := e.strictMono (by decide : (0 : Fin 6) < 5)
    have hu05 : u0 ≠ u5 := by intro h; subst h; rw [hu0_eq] at hu5_eq; linarith
    have hg := (unitAngle_gap_ge_pi_div_three (hU_unit u0 hu0) (hU_unit u5 hu5)
      (hU_pw hu0 hu5 hu05) (by rw [hu0_eq, hu5_eq]; exact hlt.le)).2
    rw [hu0_eq, hu5_eq] at hg; exact hg
  have g0 : Real.pi / 3 ≤ e 1 - e 0 := hgap 0 (by omega)
  have g1 : Real.pi / 3 ≤ e 2 - e 1 := hgap 1 (by omega)
  have g2 : Real.pi / 3 ≤ e 3 - e 2 := hgap 2 (by omega)
  have g3 : Real.pi / 3 ≤ e 4 - e 3 := hgap 3 (by omega)
  have g4 : Real.pi / 3 ≤ e 5 - e 4 := hgap 4 (by omega)
  -- Since the 6 gaps are each ≥ π/3 and sum to 2π = 6*(π/3), EVERY gap is EXACTLY π/3!
  have he_eq : ∀ k : Fin 6, e k = (k.1 : ℝ) * (Real.pi / 3) := by
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> linarith
  -- Decode `e k` back to `S` via `rotFromX e₀`
  intro k
  obtain ⟨u, huU, hu_ang⟩ := hmem k
  obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp huU
  have hu_eq_cs : f w = !₂[Real.cos ((k.1 : ℝ) * (Real.pi / 3)),
                           Real.sin ((k.1 : ℝ) * (Real.pi / 3))] := by
    have hwu := hf_unit w hwS
    ext i; fin_cases i
    · change (f w) 0 = Real.cos ((k.1 : ℝ) * (Real.pi / 3))
      rw [← cos_unitAngle hwu, hu_ang, he_eq k]
    · change (f w) 1 = Real.sin ((k.1 : ℝ) * (Real.pi / 3))
      rw [← sin_unitAngle hwu, hu_ang, he_eq k]
  have hw_eq : hexSite v e₀ k = w := by
    dsimp only [hexSite]
    rw [← hu_eq_cs]
    dsimp only [f]
    rw [rotFromX_rotToX he₀]
    abel
  rw [hw_eq]
  exact hwS

/-! ## Section 4: Full Neighbor-Count Upgrades for `PROOF_5_19.md` -/

/-- **Lemma 3.1 (Super-Lemma 3.5 Full Neighbor-Count Form):**
If `t` is a vertex in a penny point set whose extra unit-distance neighbors `E` (outside
`{q_i, q_{i+1}, r_i, s_{i+1}}`) all lie in the buffered sector `[a + π/3, b - π/3]` of an
open angular arc of total width `b - a < 4π/3`, then `E.card ≤ 2`. -/
theorem lemma_3_1_extra_neighbors_le_two {v : Plane} {E : Finset Plane}
    (hdist : ∀ w ∈ E, dist w v = 1)
    (hpw : (E : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {a b : ℝ} (hwidth : b - a < 4 * Real.pi / 3)
    (harc : ∀ w ∈ E, a + Real.pi / 3 ≤ unitAngle (w - v) ∧ unitAngle (w - v) ≤ b - Real.pi / 3) :
    E.card ≤ 2 := by
  classical
  let shift : Plane → Plane := fun w => w - v
  have hshift_inj : Function.Injective shift := fun x y h => by
    dsimp only [shift] at h; exact sub_left_inj.mp h
  let U := E.image shift
  have hUcard : U.card = E.card := Finset.card_image_of_injective _ hshift_inj
  rw [← hUcard]
  refine unit_circle_buffered_arc_card_le U ?_ ?_ (a := a) (b := b) (k := 2) (by push_cast; linarith) ?_
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hsq : dist w v ^ 2 = 1 := by rw [hdist w hw]; norm_num
    rw [plane_dist_sq] at hsq
    simpa [shift] using hsq
  · intro x hx y hy hxy
    obtain ⟨wx, hwx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨wy, hwy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hsq : dist (wx - v) (wy - v) ^ 2 = dist wx wy ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]
      change (wx 0 - v 0 - (wy 0 - v 0)) ^ 2 + (wx 1 - v 1 - (wy 1 - v 1)) ^ 2 = _
      ring
    have heq : dist (wx - v) (wy - v) = dist wx wy := by
      nlinarith [dist_nonneg (x := wx - v) (y := wy - v), dist_nonneg (x := wx) (y := wy)]
    rw [heq]
    exact hpw hwx hwy (fun h => hxy (congrArg shift h))
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact harc w hw

/-- **Lemma 4.2(1) (Full End-to-End Euclidean Degree Bound `deg(L_{-1,3}) ≤ 5`):**
In the rigid `h = 2` Eisenstein frame (`r_3 = (0, √3)` at `(-1, 2)`, `L_{-1,3} = (1/2, 3√3/2)`,
`L_{-2,3} = (-1/2, 3√3/2)`), for ANY penny point set `X : Finset Plane` containing `r_3` and the
outward equilateral apex `w*` of `s_2 r_3`, combining `deg_six_forces_hexagon` with
`lemma_4_2_1_Lm23_collides_wstar` (`dist L_{-2,3} w* < 1`) proves that the set of unit-distance
neighbors of `L_{-1,3}` inside `X` has cardinality **at most `5`**! -/
theorem lemma_4_2_1_deg_Lm13_le_five (X : Finset Plane)
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (hr3_mem : (!₂[(0 : ℝ), Real.sqrt 3] : Plane) ∈ X)
    (hwstar_mem :
      (let r3 : Plane := !₂[0, Real.sqrt 3]
       let s2 : Plane := !₂[-(Real.sqrt 33 / 6), 5 * Real.sqrt 3 / 6]
       let dx := r3 0 - s2 0
       let dy := r3 1 - s2 1
       (!₂[s2 0 + (dx / 2 - Real.sqrt 3 * dy / 2),
           s2 1 + (Real.sqrt 3 * dx / 2 + dy / 2)] : Plane)) ∈ X) :
    (X.filter (fun w => dist w (!₂[(1 / 2 : ℝ), 3 * Real.sqrt 3 / 2] : Plane) = 1)).card ≤ 5 := by
  set Lm13 : Plane := !₂[1 / 2, 3 * Real.sqrt 3 / 2]
  set r3 : Plane := !₂[0, Real.sqrt 3]
  set s2 : Plane := !₂[-(Real.sqrt 33 / 6), 5 * Real.sqrt 3 / 6]
  set dx := r3 0 - s2 0
  set dy := r3 1 - s2 1
  set wstar : Plane := !₂[s2 0 + (dx / 2 - Real.sqrt 3 * dy / 2),
                          s2 1 + (Real.sqrt 3 * dx / 2 + dy / 2)]
  set Lm23 : Plane := !₂[-(1 / 2), 3 * Real.sqrt 3 / 2]
  set N := X.filter (fun w => dist w Lm13 = 1)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_dist : dist r3 Lm13 = 1 := by
    have hsq : dist r3 Lm13 ^ 2 = 1 := by
      rw [plane_dist_sq]
      change ((0 : ℝ) - 1 / 2) ^ 2 + (Real.sqrt 3 - 3 * Real.sqrt 3 / 2) ^ 2 = 1
      linear_combination (1 / 4) * h3
    nlinarith [dist_nonneg (x := r3) (y := Lm13)]
  have hr3_N : r3 ∈ N := Finset.mem_filter.mpr ⟨hr3_mem, hr3_dist⟩
  -- First, `N.card ≤ 6` by `unit_circle_card_le_six`
  have hle6 : N.card ≤ 6 := by
    let shift : Plane → Plane := fun w => w - Lm13
    have hinj : Function.Injective shift := fun x y h => sub_left_inj.mp h
    rw [← Finset.card_image_of_injective N hinj]
    refine unit_circle_card_le_six (N.image shift) ?_ ?_
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have hsq : dist w Lm13 ^ 2 = 1 := by rw [(Finset.mem_filter.mp hw).2]; norm_num
      rw [plane_dist_sq] at hsq
      simpa [shift] using hsq
    · intro x hx y hy hxy
      obtain ⟨wx, hwx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨wy, hwy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hsq : dist (wx - Lm13) (wy - Lm13) ^ 2 = dist wx wy ^ 2 := by
        rw [plane_dist_sq, plane_dist_sq]
        change (wx 0 - Lm13 0 - (wy 0 - Lm13 0)) ^ 2 + (wx 1 - Lm13 1 - (wy 1 - Lm13 1)) ^ 2 = _
        ring
      have heq : dist (wx - Lm13) (wy - Lm13) = dist wx wy := by
        nlinarith [dist_nonneg (x := wx - Lm13) (y := wy - Lm13), dist_nonneg (x := wx) (y := wy)]
      rw [heq]
      exact hX (Finset.mem_filter.mp hwx).1 (Finset.mem_filter.mp hwy).1 (fun h => hxy (congrArg shift h))
  -- If `N.card = 6`, `deg_six_forces_hexagon` forces `hexSite Lm13 (r3 - Lm13) 5 = Lm23 ∈ N ⊆ X`!
  by_contra hgt5
  have hcard6 : N.card = 6 := by omega
  have hhex := deg_six_forces_hexagon hcard6 hr3_N
    (fun w hw => (Finset.mem_filter.mp hw).2)
    (fun x hx y hy hxy => hX (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
    ⟨5, by omega⟩
  -- Compute `hexSite Lm13 (r3 - Lm13) 5 = Lm23`: `r3 - Lm13 = (-1/2, -√3/2)`, rotated by `5π/3 = -π/3` gives `(-1, 0)`!
  have hsite : hexSite Lm13 (r3 - Lm13) ⟨5, by omega⟩ = Lm23 := by
    have hcos5 : Real.cos ((5 : ℝ) * (Real.pi / 3)) = 1 / 2 := by
      rw [show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]
    have hsin5 : Real.sin ((5 : ℝ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
      rw [show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.sin_two_pi_sub, Real.sin_pi_div_three]
    ext i; fin_cases i
    · change Lm13 0 + ((r3 0 - Lm13 0) * Real.cos ((5 : ℝ) * (Real.pi / 3)) -
        (r3 1 - Lm13 1) * Real.sin ((5 : ℝ) * (Real.pi / 3))) = Lm23 0
      rw [hcos5, hsin5]
      change (1 / 2 : ℝ) + ((0 - 1 / 2) * (1 / 2) - (Real.sqrt 3 - 3 * Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2)) = -(1 / 2)
      linear_combination -(1 / 4) * h3
    · change Lm13 1 + ((r3 1 - Lm13 1) * Real.cos ((5 : ℝ) * (Real.pi / 3)) +
        (r3 0 - Lm13 0) * Real.sin ((5 : ℝ) * (Real.pi / 3))) = Lm23 1
      rw [hcos5, hsin5]
      change 3 * Real.sqrt 3 / 2 + ((Real.sqrt 3 - 3 * Real.sqrt 3 / 2) * (1 / 2) + (0 - 1 / 2) * -(Real.sqrt 3 / 2)) =
        3 * Real.sqrt 3 / 2
      ring
  rw [hsite] at hhex
  have hLm23_mem : Lm23 ∈ X := (Finset.mem_filter.mp hhex).1
  have hcoll := lemma_4_2_1_Lm23_collides_wstar
  have hlt1 : dist Lm23 wstar < 1 := hcoll.2.2.2
  have hne : Lm23 ≠ wstar := by
    -- If `Lm23 = wstar`, then `dist wstar Lm13 = dist Lm23 Lm13 = 1`, wait even simpler:
    -- `wstar 0 = -(√33/12) - 1/4 ≠ -1/2 = Lm23 0` (since `√33 > 3`)!
    intro heq
    have h0 : Lm23 0 = wstar 0 := congrArg (fun p : Plane => p 0) heq
    have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    have hs33_gt : (5 : ℝ) < Real.sqrt 33 := by nlinarith [h33, Real.sqrt_nonneg 33]
    have hdx_v : dx = Real.sqrt 33 / 6 := by change (0 : ℝ) - -(Real.sqrt 33 / 6) = _; ring
    have hdy_v : dy = Real.sqrt 3 / 6 := by change Real.sqrt 3 - 5 * Real.sqrt 3 / 6 = _; ring
    have hw0_v : wstar 0 = -(Real.sqrt 33 / 12) - 1 / 4 := by
      change -(Real.sqrt 33 / 6) + (dx / 2 - Real.sqrt 3 * dy / 2) = _
      rw [hdx_v, hdy_v]; linear_combination -(1 / 12) * h3
    have hl0_v : Lm23 0 = -(1 / 2) := rfl
    linarith
  have hge1 : 1 ≤ dist Lm23 wstar := hX hLm23_mem hwstar_mem hne
  linarith

end Erdos1066
