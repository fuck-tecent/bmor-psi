import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceComparison

noncomputable section
open Finset KcNpc
open scoped Classical ComplexConjugate

namespace KcNpcShift

theorem dft_add_real (N : ℕ) (u v : ℕ → ℝ) (j : ℕ) :
    dft N (fun n => u n + v n) j = dft N u j + dft N v j := by
  simp only [dft, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem complex_norm_add_sq (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (conj z * w).re + ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem dft_bilinear_real (N : ℕ) (hN : 1 ≤ N) (u v : ℕ → ℝ) :
    ∑ n ∈ range N, u n * v n =
      (1 / (N : ℝ)) * ∑ j ∈ range N, (conj (dft N u j) * dft N v j).re := by
  have hu := parseval_l2 N u hN
  have hv := parseval_l2 N v hN
  have huv := parseval_l2 N (fun n => u n + v n) hN
  have scalar : (∑ n ∈ range N, (u n + v n) ^ 2) =
      (∑ n ∈ range N, u n ^ 2) +
        2 * (∑ n ∈ range N, u n * v n) + ∑ n ∈ range N, v n ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have spectral : (∑ j ∈ range N, ‖dft N u j + dft N v j‖ ^ 2) =
      (∑ j ∈ range N, ‖dft N u j‖ ^ 2) +
        2 * (∑ j ∈ range N, (conj (dft N u j) * dft N v j).re) +
          ∑ j ∈ range N, ‖dft N v j‖ ^ 2 := by
    simp_rw [complex_norm_add_sq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [dft_add_real] at huv
  rw [spectral, scalar] at huv
  nlinarith [huv, hu, hv]

theorem real_pairing_le_fourier_norms (N : ℕ) (hN : 1 ≤ N) (u v : ℕ → ℝ) :
    ∑ n ∈ range N, u n * v n ≤
      (1 / (N : ℝ)) * ∑ j ∈ range N, ‖dft N u j‖ * ‖dft N v j‖ := by
  rw [dft_bilinear_real N hN u v]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ ‖conj (dft N u j) * dft N v j‖ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul, Complex.norm_conj]

def cyclicCorrelation (N : ℕ) (u g : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ range N, u t * g ((s + t) % N)

theorem correlation_pairing_le_fourier (N : ℕ) (hN : 1 ≤ N) (u g w : ℕ → ℝ) :
    ∑ s ∈ range N, cyclicCorrelation N u g s * w s ≤
      (1 / (N : ℝ)) * ∑ j ∈ range N,
        ‖dft N u j‖ * ‖dft N g j‖ * ‖dft N w j‖ := by
  have h := real_pairing_le_fourier_norms N hN (cyclicCorrelation N u g) w
  calc
    _ ≤ _ := h
    _ = _ := by
      apply congrArg (fun x : ℝ => (1 / (N : ℝ)) * x)
      apply Finset.sum_congr rfl
      intro j hj
      change ‖dft N (fun s => ∑ t ∈ range N, u t * g ((s + t) % N)) j‖ *
        ‖dft N w j‖ = _
      rw [parseval_dft_corr N u g hN j, norm_mul, Complex.norm_conj]

end KcNpcShift
