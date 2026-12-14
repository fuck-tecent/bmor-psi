import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PiHalfCalc
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic

/-!
Error in the natural approximation to an arctangent. The even truncation is below the arctangent and the next odd one is above. Each pair
of integer divisions introduces at most one unit of rounding error.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace CesOsc.PiHalf

variable {r : ℕ}

theorem denom_pos (hr : 0 < r) (i : ℕ) : 0 < denom r i := by
  unfold denom
  positivity

private theorem denom_mono (hr : 0 < r) : Monotone (denom r) := by
  intro i j hij
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hr (by omega)) (by omega)

private def term (r i : ℕ) : ℝ := (denom r i : ℝ)⁻¹

private theorem term_antitone (hr : 0 < r) : Antitone (term r) := by
  intro i j hij
  exact inv_anti₀ (by exact_mod_cast denom_pos hr i) (by exact_mod_cast denom_mono hr hij)

private theorem arctan_limit (hr : 1 < r) :
    Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * term r i)
      atTop (𝓝 (Real.arctan (r : ℝ)⁻¹)) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have h : ‖(r : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hr'
  simpa only [term,denom,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv,inv_pow,mul_inv,mul_assoc]
    using (Real.hasSum_arctan h).tendsto_sum_nat

private def series (r n : ℕ) : ℝ := ∑ i ∈ range (2 * n), (-1 : ℝ) ^ i * term r i

private theorem series_error (hr : 1 < r) (n : ℕ) :
    |Real.arctan (r : ℝ)⁻¹ - series r n| ≤ term r (2 * n) := by
  have hm := term_antitone (by omega : 0 < r)
  have hl := hm.alternating_series_le_tendsto (arctan_limit hr) n
  have hu := hm.tendsto_le_alternating_series (arctan_limit hr) n
  rw [sum_range_succ, show (-1 : ℝ) ^ (2 * n) = 1 by simp, one_mul] at hu
  unfold series
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact sub_le_iff_le_add'.mpr hu

private theorem series_succ (r n : ℕ) :
    series r (n + 1) = series r n + term r (2 * n) - term r (2 * n + 1) := by
  unfold series
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
    pow_succ (-1 : ℝ) (2 * n), show (-1 : ℝ) ^ (2 * n) = 1 by simp]
  ring

private theorem term_floor (hr : 0 < r) (s i : ℕ) :
    0 ≤ (s : ℝ) * term r i - (Nat.div s (denom r i) : ℝ) ∧
    (s : ℝ) * term r i - (Nat.div s (denom r i) : ℝ) < 1 := by
  have h := Fixed.div_bounds s _ (denom_pos hr i)
  rw [div_eq_mul_inv] at h
  exact h

private theorem series_rounding (hr : 0 < r) (s n : ℕ) :
    |(s : ℝ) * series r n - (arc r s n : ℝ)| ≤ (n : ℝ) := by
  induction n with
  | zero => simp [series,arc]
  | succ n ih =>
    have hle : Nat.div s (denom r (2 * n + 1)) ≤ Nat.div s (denom r (2 * n)) :=
      Nat.div_le_div_left (denom_mono hr (by omega)) (denom_pos hr _)
    rw [series_succ,arc,Nat.cast_add,Nat.cast_sub hle,Nat.cast_succ,abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp ih
    obtain ⟨h₃,h₄⟩ := term_floor hr s (2 * n)
    obtain ⟨h₅,h₆⟩ := term_floor hr s (2 * n + 1)
    constructor <;> linarith

/-- Uniform error for n pairs at integer scale s. The first term
accounts for the omitted tail and the second for divisions. -/
theorem arc_bound (hr : 1 < r) (s n : ℕ) :
    |(s : ℝ) * Real.arctan (r : ℝ)⁻¹ - (arc r s n : ℝ)| ≤
      (s : ℝ) / (denom r (2 * n) : ℝ) + n := by
  refine (abs_sub_le _ ((s : ℝ) * series r n) _).trans ?_
  refine add_le_add ?_ (series_rounding (by omega : 0 < r) s n)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg s), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (series_error hr n) (Nat.cast_nonneg s)

end CesOsc.PiHalf
