import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

theorem Conjectures.Goldbach.ExploreDispersionCauchyBilinearVarianceSplit : (letI := Classical.propDecidable;
∀ (Q M : Finset ℕ) (c α : ℕ → ℂ) (A T : ℕ → ℕ → ℂ),
  ‖∑ q ∈ Q, c q * (∑ m ∈ M, α m * (A q m - T q m))‖ ^ 2 ≤
    (∑ m ∈ M, ‖α m‖ ^ 2) *
      ((∑ m ∈ M, ‖∑ q ∈ Q, c q * A q m‖ ^ 2) -
       2 * (∑ m ∈ M, ((∑ q ∈ Q, c q * A q m) * star (∑ q ∈ Q, c q * T q m)).re) +
       (∑ m ∈ M, ‖∑ q ∈ Q, c q * T q m‖ ^ 2))) := by
  classical
  intro Q M c α A T
  let a : ℕ → ℂ := fun m => ∑ q ∈ Q, c q * A q m
  let t : ℕ → ℂ := fun m => ∑ q ∈ Q, c q * T q m
  have hs : (∑ q ∈ Q, c q * (∑ m ∈ M, α m * (A q m - T q m))) =
      ∑ m ∈ M, α m * (a m - t m) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [a, t]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  have he (m : ℕ) : ‖a m - t m‖ ^ 2 =
      ‖a m‖ ^ 2 - 2 * (a m * star (t m)).re + ‖t m‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hs]
  have hc : ‖∑ m ∈ M, α m * (a m - t m)‖ ^ 2 ≤
      (∑ m ∈ M, ‖α m‖ ^ 2) * (∑ m ∈ M, ‖a m - t m‖ ^ 2) := by
    have hn := norm_sum_le M (fun m => α m * (a m - t m))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq M
      (fun m => ‖α m‖) (fun m => ‖a m - t m‖)
    simp only [norm_mul] at hn
    nlinarith [norm_nonneg (∑ m ∈ M, α m * (a m - t m)),
      Finset.sum_nonneg (fun m (_ : m ∈ M) => mul_nonneg (norm_nonneg (α m))
        (norm_nonneg (a m - t m)))]
  convert hc using 1
  congr 1
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl
