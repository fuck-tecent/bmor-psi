import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Coordinates of doubling in residue characteristic two

For the model `y² + y = x³ + Ax + B`, reduction sends the tangent slope to `x² + A`.
The x-coordinate of the double reduces to `x⁴ + A²`. If `A` reduces to zero and `B`
reduces to an idempotent, the y-coordinate of the negative double reduces to `y⁴`.
-/

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- The tangent denominator `2 * y + 1` has valuation one at an integral point. -/
theorem double_denominator_valuation (v : Valuation K Γ₀) (h2 : v (2 : K) < 1)
    {y : K} (hy : v y ≤ 1) : v (2 * y + 1) = 1 := by
  have h2y : v (2 * y) < 1 := by
    rw [map_mul]
    calc
      v (2 : K) * v y ≤ v (2 : K) * 1 := mul_le_mul_of_nonneg_left hy zero_le
      _ < 1 := by simpa only [mul_one] using h2
  rw [add_comm, v.map_one_add_of_lt h2y]

/-- The coordinates of the negative double reduce to Frobenius coordinates when `A` reduces
to zero and `B` is idempotent in the residue field. -/
theorem frobenius_double_coordinates (v : Valuation K Γ₀) (h2 : v (2 : K) < 1)
    {x y A B : K} (hx : v x ≤ 1) (hy : v y ≤ 1) (hA : v A ≤ 1) (hB : v B ≤ 1)
    (hB2 : v (B ^ 2 - B) < 1) (heq : y ^ 2 + y = x ^ 3 + A * x + B) :
    let m := (3 * x ^ 2 + A) / (2 * y + 1)
    let X := m ^ 2 - x - x
    let Y := m * (X - x) + y
    v (X - (x ^ 4 + A ^ 2)) < 1 ∧ (v A < 1 → v (Y - y ^ 4) < 1) := by
  intro m X Y
  have hden := double_denominator_valuation v h2 hy
  have hden_ne : 2 * y + 1 ≠ 0 := (map_ne_zero v).mp (by simp [hden])
  have h3 : v (3 : K) = 1 := by
    rw [show (3 : K) = 1 + 2 by norm_num, v.map_one_add_of_lt h2]
  have hx₂ : v (x ^ 2) ≤ 1 := by
    simpa only [map_pow, one_pow] using pow_le_pow_left₀ zero_le hx 2
  have hm : v m ≤ 1 := by
    dsimp only [m]
    rw [v.map_div, hden, div_one]
    exact v.map_add_le (by simpa only [map_mul, h3, one_mul] using hx₂) hA

  let O := v.valuationSubring
  let red := IsLocalRing.residue O
  let x₀ : O := ⟨x, hx⟩
  let y₀ : O := ⟨y, hy⟩
  let A₀ : O := ⟨A, hA⟩
  let B₀ : O := ⟨B, hB⟩
  let m₀ : O := ⟨m, hm⟩
  let X₀ : O := m₀ ^ 2 - x₀ - x₀
  let Y₀ : O := m₀ * (X₀ - x₀) + y₀
  have red_eq_zero (z : O) : red z = 0 ↔ v (z : K) < 1 :=
    (IsLocalRing.residue_eq_zero_iff z).trans v.mem_maximalIdeal_iff
  have h2red : red 2 = 0 := (red_eq_zero 2).mpr h2
  have h3red : red 3 = 1 := by
    rw [show (3 : O) = 2 + 1 by norm_num, map_add, h2red, map_one, zero_add]
  have h2res : (2 : IsLocalRing.ResidueField O) = 0 := by simpa only [map_ofNat] using h2red
  have square (s t : IsLocalRing.ResidueField O) : (s + t) ^ 2 = s ^ 2 + t ^ 2 := by
    linear_combination s * t * h2res
  have hmul : m₀ * (2 * y₀ + 1) = 3 * x₀ ^ 2 + A₀ := by
    apply Subtype.ext
    exact div_mul_cancel₀ _ hden_ne
  have hmred : red m₀ = red x₀ ^ 2 + red A₀ := by
    simpa only [map_mul, map_add, map_pow, h2red, h3red, map_one, zero_mul, zero_add,
      mul_one, one_mul] using congrArg red hmul
  have hXred : red X₀ = red x₀ ^ 4 + red A₀ ^ 2 := by
    dsimp only [X₀]
    rw [map_sub, map_sub, map_pow, hmred, square, sub_sub, ← two_mul (red x₀), h2res,
      zero_mul, sub_zero, ← pow_mul]

  constructor
  · exact (red_eq_zero (X₀ - (x₀ ^ 4 + A₀ ^ 2))).mp (by
      rw [map_sub, map_add, map_pow, map_pow, hXred, sub_self])
  · intro hA_lt
    have hAred : red A₀ = 0 := (red_eq_zero A₀).mpr hA_lt
    have hBred : red B₀ ^ 2 = red B₀ := by
      have h := (red_eq_zero (B₀ ^ 2 - B₀)).mpr hB2
      rwa [map_sub, map_pow, sub_eq_zero] at h
    have heq₀ : y₀ ^ 2 + y₀ = x₀ ^ 3 + A₀ * x₀ + B₀ := Subtype.ext heq
    have heq_red : red y₀ ^ 2 + red y₀ = red x₀ ^ 3 + red B₀ := by
      simpa only [map_add, map_pow, map_mul, hAred, zero_mul, add_zero] using congrArg red heq₀
    have heq_sq : red y₀ ^ 4 + red y₀ ^ 2 = red x₀ ^ 6 + red B₀ := by
      have hs : (red y₀ ^ 2 + red y₀) ^ 2 = (red x₀ ^ 3 + red B₀) ^ 2 :=
        congrArg (fun z : IsLocalRing.ResidueField O => z ^ 2) heq_red
      rwa [square, square, ← pow_mul, ← pow_mul, hBred] at hs
    exact (red_eq_zero (Y₀ - y₀ ^ 4)).mp (by
      dsimp only [Y₀]
      rw [map_sub, map_add, map_mul, map_sub, map_pow, hXred, hmred, hAred, zero_pow (by decide : 2 ≠ 0), add_zero, add_zero]
      linear_combination heq_red - heq_sq)

end Conjectures.Goldbach.FnsTwistsAtTwoAux
