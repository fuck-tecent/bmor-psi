import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Defs
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.KernelAux1
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.KernelAux2
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.KernelAux3

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

theorem PhiK_nonneg {M : ℝ} (hM : 0 < M) (v : ℝ) : 0 ≤ PhiK M v :=
  KernelAux.PhiK_nonneg' hM v

theorem PhiK_lower {M v : ℝ} (hM : 1 ≤ M) (hv : |v| ≤ 1 / M) : M / 6 ≤ PhiK M v :=
  KernelAux.PhiK_lower' hM hv

theorem PhiK_continuous {M : ℝ} (hM : 0 < M) : Continuous (PhiK M) := by
  have _hM := hM
  exact KernelAux.PhiK_continuous' M

theorem PhiK_integrable {M : ℝ} (hM : 0 < M) : Integrable (PhiK M) :=
  KernelAux.PhiK_integrable' hM

/-- The Fourier transform of the window is `2 pi phi_M`. -/
theorem PhiK_fourier {M : ℝ} (hM : 0 < M) (s : ℝ) :
    ∫ v : ℝ, (PhiK M v : ℂ) * Complex.exp (I * (s : ℂ) * (v : ℂ)) =
      2 * Real.pi * phiM M (s : ℂ) :=
  KernelAux.PhiK_fourier' hM s

theorem phiM_differentiable {M : ℝ} (hM : 0 < M) : Differentiable ℂ (phiM M) := by
  have _hM := hM
  exact KernelAux.phiM_differentiable' M

theorem phiM_ofReal {M : ℝ} (hM : 0 < M) (s : ℝ) : phiM M (s : ℂ) = (phiR M s : ℂ) := by
  have _hM := hM
  exact KernelAux.phiM_ofReal' M s

theorem phiM_norm_le {M : ℝ} (hM : 0 < M) (s b : ℝ) :
    ‖phiM M ((s : ℂ) + (b : ℂ) * I)‖ ≤ Real.exp (b ^ 2) * phiR M s :=
  KernelAux.phiM_norm_le' hM s b

theorem phiR_nonneg {M : ℝ} (hM : 0 < M) (s : ℝ) : 0 ≤ phiR M s :=
  KernelAux.phiR_nonneg' hM s

theorem phiR_le_one {M : ℝ} (hM : 0 < M) (s : ℝ) : phiR M s ≤ 1 :=
  KernelAux.phiR_le_one' hM s

theorem phiR_continuous {M : ℝ} (hM : 0 < M) : Continuous (phiR M) := by
  have _hM := hM
  exact KernelAux.phiR_continuous' M

theorem phiR_tail {M s : ℝ} (hM : 0 < M) (hs : 2 * M ≤ |s|) :
    phiR M s ≤ M * Real.exp (-s ^ 2 / 4) :=
  KernelAux.phiR_tail' hM hs

theorem phiR_moment_integrable {M a : ℝ} (hM : 0 < M) (ha : -1 ≤ a) (ha' : a ≤ 2) :
    Integrable fun s : ℝ => phiR M s * (1 + |s|) ^ a := by
  have _ha := ha
  exact KernelAux.phiR_moment_integrable' hM ha'

theorem phiR_moments :
    ∃ C : ℝ, 0 < C ∧ ∀ M a : ℝ, 1 ≤ M → 0 ≤ a → a ≤ 2 →
      (∫ s : ℝ, phiR M s * (1 + |s|) ^ a ≤ C * M ^ (1 + a)) ∧
      (∫ s in {s : ℝ | 2 * M < |s|}, phiR M s * (1 + |s|) ^ a ≤
        C * M ^ (1 + a) * Real.exp (-M ^ 2 / 2)) :=
  KernelAux.phiR_moments'

theorem phiR_moment_neg :
    ∃ C : ℝ, 0 < C ∧ ∀ M a : ℝ, 1 ≤ M → 0 < a → a ≤ 1 →
      ∫ s : ℝ, phiR M s * (1 + |s|) ^ (a - 1) ≤ C / a * M ^ a :=
  KernelAux.phiR_moment_neg'

end

end GouLegendre
