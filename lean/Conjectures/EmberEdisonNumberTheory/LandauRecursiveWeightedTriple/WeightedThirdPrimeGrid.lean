import Conjectures.EmberEdisonNumberTheory.LandauRecursiveWeightedRow.WeightedThirdPrimeRow

/-
SPDX-License-Identifier: Apache-2.0
Fixed-point rounding of the weighted three-prime grid and of the A3 contribution.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Port

/-!
# Grid lower bound for the actual `weightedTripleLower`

The grid step is purely algebraic.  The archived `weightedTripleLower` squares
the common width with one `mulDown`, multiplies every program row
`weightedRowBoxSum n b i den (j + 1)` by a second `mulDown`, and sums over
`j ∈ List.range (b - 1)`.  Given one analytic bound per row, both roundings
lose only what `mulDown_spec` allows, so the grid is bounded by
`(width / scale) ^ 2` times the finite sum of the row bounds.  No analytic
input beyond the per-row hypotheses is assumed here.
-/

/-- Real-valued form of `Landau.mulDown_spec`. -/
private theorem mulDown_spec_real (x y : Nat) :
    ((Landau.mulDown x y : Nat) : ℝ) / Landau.scale ≤
      (((x : Nat) : ℝ) / Landau.scale) * (((y : Nat) : ℝ) / Landau.scale) := by
  have hq := (Rat.cast_le (K := ℝ)).2 (Landau.mulDown_spec x y)
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hq

/-- The list sum over `List.range` is the finite sum over `Finset.range`. -/
private theorem list_range_map_sum_eq_finset_sum (m : Nat) (f : Nat → ℝ) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ] <;> simp

/-- Grid lower bound for the actual `weightedTripleLower`.  If every program
row `weightedRowBoxSum n b i den (j + 1)` with `0 ≤ j < b - 1` is bounded by
`B j` after normalization, then the whole grid is bounded by the squared
normalized width times the finite sum of the row bounds. -/
theorem weightedTripleLower_le_grid
    (n b i den width : Nat) (B : Nat → ℝ)
    (hrow : ∀ j, j < b - 1 →
      (((Landau.weightedRowBoxSum n b i den (j + 1) : Nat) : ℝ) /
        Landau.scale) ≤ B j) :
    ((Landau.weightedTripleLower n b i den width : Nat) : ℝ) / Landau.scale ≤
      ((width : ℝ) / Landau.scale) ^ 2 * ∑ j ∈ Finset.range (b - 1), B j := by
  let term : Nat → Nat := fun j =>
    Landau.mulDown (Landau.mulDown width width)
      (Landau.weightedRowBoxSum n b i den (j + 1))
  let bound : Nat → ℝ := fun j => ((width : ℝ) / Landau.scale) ^ 2 * B j
  have hterm : ∀ j ∈ List.range (b - 1),
      ((term j : Nat) : ℝ) / Landau.scale ≤ bound j := by
    intro j hj
    have hmem : j < b - 1 := List.mem_range.mp hj
    have hrowj :
        (((Landau.weightedRowBoxSum n b i den (j + 1) : Nat) : ℝ) /
          Landau.scale) ≤ B j :=
      hrow j hmem
    have hrowNonneg :
        (0 : ℝ) ≤ ((Landau.weightedRowBoxSum n b i den (j + 1) : Nat) : ℝ) /
          Landau.scale := by
      positivity
    have hBj : 0 ≤ B j := le_trans hrowNonneg hrowj
    have hsquare :
        ((Landau.mulDown width width : Nat) : ℝ) / Landau.scale ≤
          ((width : ℝ) / Landau.scale) ^ 2 := by
      calc ((Landau.mulDown width width : Nat) : ℝ) / Landau.scale
        ≤ ((width : ℝ) / Landau.scale) * ((width : ℝ) / Landau.scale) :=
          mulDown_spec_real width width
        _ = ((width : ℝ) / Landau.scale) ^ 2 := by ring
    calc ((term j : Nat) : ℝ) / Landau.scale
      ≤ ((Landau.mulDown width width : Nat) : ℝ) / Landau.scale *
          (((Landau.weightedRowBoxSum n b i den (j + 1) : Nat) : ℝ) /
            Landau.scale) :=
        mulDown_spec_real (Landau.mulDown width width)
          (Landau.weightedRowBoxSum n b i den (j + 1))
      _ ≤ ((Landau.mulDown width width : Nat) : ℝ) / Landau.scale * B j :=
        mul_le_mul_of_nonneg_left hrowj (by positivity)
      _ ≤ ((width : ℝ) / Landau.scale) ^ 2 * B j :=
        mul_le_mul_of_nonneg_right hsquare hBj
  have hprogram : Landau.weightedTripleLower n b i den width =
      (List.range (b - 1)).foldl (fun total j => total + term j) 0 := by
    rfl
  have hfold := foldl_nat_add_le_list_sum
    (List.range (b - 1)) term bound 0 Landau.scale hterm
  have hsum : ((List.range (b - 1)).map bound).sum =
      ((width : ℝ) / Landau.scale) ^ 2 * ∑ j ∈ Finset.range (b - 1), B j := by
    calc ((List.range (b - 1)).map bound).sum
      = ((List.range (b - 1)).map
          (fun j => ((width : ℝ) / Landau.scale) ^ 2 * B j)).sum := rfl
      _ = ((width : ℝ) / Landau.scale) ^ 2 * ((List.range (b - 1)).map B).sum :=
        List.sum_map_mul_left (List.range (b - 1)) B (((width : ℝ) / Landau.scale) ^ 2)
      _ = ((width : ℝ) / Landau.scale) ^ 2 * ∑ j ∈ Finset.range (b - 1), B j := by
        rw [list_range_map_sum_eq_finset_sum]
  rw [hprogram]
  calc (((List.range (b - 1)).foldl (fun total j => total + term j) 0 : Nat) : ℝ) /
        Landau.scale
    ≤ ((0 : Nat) : ℝ) / Landau.scale + ((List.range (b - 1)).map bound).sum := hfold
    _ = ((width : ℝ) / Landau.scale) ^ 2 * ∑ j ∈ Finset.range (b - 1), B j := by
      rw [hsum, Nat.cast_zero, zero_div, zero_add]

/-- The whole-grid `A3` term only needs one more multiplication by a
nonnegative `α` upper bound: the actual `Landau.mulDown` of `alpha` with the
archived `weightedTripleLower` is bounded by the normalized `alpha` times the
grid bound. -/
theorem a3Lower_le_grid
    (n b i den width alpha : Nat) (B : Nat → ℝ)
    (hrow : ∀ j, j < b - 1 →
      (((Landau.weightedRowBoxSum n b i den (j + 1) : Nat) : ℝ) /
        Landau.scale) ≤ B j) :
    ((Landau.mulDown alpha (Landau.weightedTripleLower n b i den width) : Nat) :
      ℝ) / Landau.scale ≤
      ((alpha : ℝ) / Landau.scale) *
        (((width : ℝ) / Landau.scale) ^ 2 * ∑ j ∈ Finset.range (b - 1), B j) := by
  calc ((Landau.mulDown alpha (Landau.weightedTripleLower n b i den width) : Nat) :
        ℝ) / Landau.scale
    ≤ ((alpha : ℝ) / Landau.scale) *
        (((Landau.weightedTripleLower n b i den width : Nat) : ℝ) /
          Landau.scale) :=
      mulDown_spec_real alpha (Landau.weightedTripleLower n b i den width)
    _ ≤ ((alpha : ℝ) / Landau.scale) *
        (((width : ℝ) / Landau.scale) ^ 2 * ∑ j ∈ Finset.range (b - 1), B j) :=
      mul_le_mul_of_nonneg_left
        (weightedTripleLower_le_grid n b i den width B hrow) (by positivity)

end Landau.Port
