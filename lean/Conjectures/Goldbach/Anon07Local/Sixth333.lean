import Conjectures.Goldbach.Anon07Local.Orth333
import Conjectures.Goldbach.Anon07Local.Sixth333Count

/- The additive character convention is from OurGoldbachProofs/anon-manuscript
   project 00, revision aeb26a667, Apache-2.0. Orth333 supplies orthogonality. -/
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
namespace Sq333
open Mom6

private theorem moment2 (Y : ℕ) (u : ℝ) :
    ((‖W Y u‖^2 : ℝ) : ℂ) = ∑ p ∈ pairs Y, additiveChar u (freq p) := by
  have e (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have en (k : ℤ) : additiveChar u (-k) = conj (additiveChar u k) := by
    rw [← neg333]
    simp [additiveChar]
  rw [e, W, map_sum, sum_mul, pairs, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [freq, sub_eq_add_neg,add333,en]

private theorem moment6 (Y : ℕ) (u : ℝ) :
    ((‖W Y u‖^6 : ℝ) : ℂ) = ∑ x ∈ rows Y, additiveChar u (energy x) := by
  rw [show 6 = 2*3 by decide, pow_mul, Complex.ofReal_pow, moment2]
  rw [show ∀ z : ℂ, z^3 = z*(z*z) from fun z => by ring, rows, sum_product, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul, mul_sum, sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun r _ => by simp only [energy,add333]

theorem sixth :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 1 ≤ Y →
      (∫ u in (0:ℝ)..1, ‖W Y u‖ ^ 6) ≤ K * (Y : ℝ) ^ 4 := by
  refine ⟨301, by norm_num, ?_⟩
  intro Y hY
  have he : (∫ u in (0:ℝ)..1, ‖W Y u‖ ^ 6) =
      (((rows Y).filter (fun x => energy x = 0)).card:ℝ) := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [moment6]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [orth333, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
    · intro x _
      unfold additiveChar
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [he]
  exact_mod_cast count_all Y hY

end Sq333
end
