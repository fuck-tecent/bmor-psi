import Mathlib

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/TripleMesh.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# A polynomial bound on the triangle of prime exponents

Put t + u + v = 1 with each variable at least 1/4. Their product lies
between 1/32 and 1/27. The chord of the reciprocal on this interval is
59 - 864 t u v. Summing this polynomial on the triangular mesh by two
finite differences keeps the estimate rational, including the boundary.
-/

noncomputable section
namespace HBFixedSieve.Triples

def width : ℝ := 1 / 400000

def edge (i : ℕ) : ℝ := 1 / 4 + i * width

def rest (i j : ℕ) : ℝ := 1 - edge i - edge j

def upper (i j : ℕ) : ℝ := 59 - 864 * (edge i * edge j * rest i j)

theorem width_pos : 0 < width := by norm_num [width]

theorem edge_lower (i : ℕ) : 1 / 4 ≤ edge i :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) width_pos.le)

theorem edge_pos (i : ℕ) : 0 < edge i :=
  lt_of_lt_of_le (by norm_num) (edge_lower i)

theorem edge_succ (i : ℕ) : edge (i + 1) = edge i + width := by
  simp only [edge, Nat.cast_add, Nat.cast_one]
  ring

theorem rest_lower {i j : ℕ} (hij : i + j ≤ 100000) : 1 / 4 ≤ rest i j := by
  have h : (i : ℝ) + j ≤ 100000 := by exact_mod_cast hij
  unfold rest edge width
  linarith

private theorem product_bounds {t u v : ℝ} (ht : 1/4 ≤ t) (hu : 1/4 ≤ u)
    (hv : 1/4 ≤ v) (hs : t + u + v = 1) :
    1/32 ≤ t * u * v ∧ t * u * v ≤ 1/27 := by
  have hv₀ : 0 ≤ v := by linarith
  constructor
  · have h₁ := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
    have h₂ := mul_nonneg hv₀ h₁
    have h₃ := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1/2 - v by linarith)
    nlinarith [congrArg (fun x : ℝ => v * x) hs]
  · have h₁ := mul_nonneg hv₀ (sq_nonneg (t - u))
    have h₂ := mul_nonneg (sq_nonneg (1 - 3 * v)) (show 0 ≤ 4 - 3 * v by linarith)
    have hs' : v * (t + u) ^ 2 = v * (1 - v) ^ 2 := by
      rw [show t + u = 1 - v by linarith]
    nlinarith

theorem reciprocal_upper {i j : ℕ} (hij : i + j ≤ 100000) :
    1 / (edge i * edge j * rest i j) ≤ upper i j := by
  obtain ⟨h₁, h₂⟩ := product_bounds (edge_lower i) (edge_lower j) (rest_lower hij)
    (by unfold rest; ring)
  let z := edge i * edge j * rest i j
  change 1 / z ≤ 59 - 864 * z
  have hz : 0 < z := lt_of_lt_of_le (by norm_num) h₁
  apply (div_le_iff₀ hz).mpr
  have h : 0 ≤ (z - 1/32) * (1/27 - z) :=
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  nlinarith

/-- Sum along a row of length r, starting at the edge u = 1/4. -/
private def row (i : ℕ) (r : ℝ) : ℝ :=
  59 * r - 864 * edge i *
    (1/4 * (1 - edge i - 1/4) * r +
      width * (1 - edge i - 2 * (1/4)) * r * (r - 1) / 2 -
      width ^ 2 * r * (r - 1) * (2 * r - 1) / 6)

private theorem sum_row (i n : ℕ) :
    (∑ j ∈ Finset.range n, upper i j) = row i n := by
  calc
    _ = ∑ j ∈ Finset.range n, (row i ↑(j + 1) - row i j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [upper, rest, row, Nat.cast_add, Nat.cast_one]
      rw [show edge j = 1/4 + j * width from rfl]
      ring
    _ = _ := by
      rw [Finset.sum_range_sub (fun j => row i j)]
      simp [row]

/-- Sum of the final x + 1 rows. The triangular boundary has row
lengths 1, 2, ..., x + 1 when enumerated in reverse. -/
private def triangle (x : ℝ) : ℝ :=
  let m : ℝ := 100000
  (x + 1) * (x + 2) / (4 * m ^ 3) *
    (64 * m ^ 3 + (18 * m - 18 * m ^ 2) * x +
      (9 * m + 9/2) * x * (x - 1) + 9/5 * x * (x - 1) * (x - 2))

private theorem row_difference {i : ℕ} (hi : i ≤ 100000) :
    row i ↑(100000 - i + 1) =
      triangle (100000 - i) - triangle (100000 - (↑(i + 1) : ℝ)) := by
  simp only [row, triangle, edge, width, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi, Nat.cast_ofNat]
  ring

theorem mesh_total :
    width ^ 2 * (∑ i ∈ Finset.range (100000 + 1),
      ∑ j ∈ Finset.range (100000 - i + 1), upper i j) ≤ 888 / 1000 := by
  have hsum : (∑ i ∈ Finset.range (100000 + 1),
      ∑ j ∈ Finset.range (100000 - i + 1), upper i j) =
      triangle (100000 - (↑(0 : ℕ) : ℝ)) - triangle (100000 - (↑(100000 + 1 : ℕ) : ℝ)) := by
    refine Eq.trans ?_ (Finset.sum_range_sub' (fun i => triangle (100000 - i)) (100000 + 1))
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [sum_row]
    exact row_difference (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [hsum]
  norm_num [width, triangle]

end HBFixedSieve.Triples
