import Conjectures.Tfc.Tf044.Kinetic
import Conjectures.Tfc.Tf044.Polar
import Conjectures.Tfc.Tf044.Ground

noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
namespace TF44

theorem flux {N : ℕ} {v : ℝ → ℝ} (hn : 1 ≤ N) (hv : Measurable v) (hl : MemLp v 2 volume) :
    (Integrable (jump N 0 v) (dv N) ↔ Integrable (kinetic ((N:ℝ)/2) v) volume) ∧
    (∫ p,jump N 0 v p ∂dv N) = (sphereCoefficient N)^2*(∫ ξ,kinetic ((N:ℝ)/2) v ξ) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ)/2 := by positivity
  have hm : AEStronglyMeasurable (jump N 0 v) (dv N) := (jumpMeas hv).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (kinetic ((N:ℝ)/2) v) volume :=
    (mult_meas hp).aestronglyMeasurable.mul (ft_l2 hl).norm.integrable_sq.aestronglyMeasurable
  have hj : ∀ᵐ p ∂dv N, 0 ≤ jump N 0 v p := .of_forall jumpNN
  have hk : ∀ᵐ ξ ∂volume, 0 ≤ kinetic ((N:ℝ)/2) v ξ :=
    .of_forall fun ξ => mul_nonneg (mult_nonneg hp ξ) (sq_nonneg _)
  have eq : (∫⁻ p, ENNReal.ofReal (jump N 0 v p) ∂dv N) = ENNReal.ofReal (sphereCoefficient N ^ 2) *
      (∫⁻ ξ, ENNReal.ofReal (kinetic ((N:ℝ)/2) v ξ)) := by
    simp only [jump,pot,zero_sub,dv,kinetic]
    rw [polar hn hv,kinetic_eq hp hl]
  constructor
  · simp only [Integrable,hm,hm',true_and,hasFiniteIntegral_iff_ofReal hj,
      hasFiniteIntegral_iff_ofReal hk,eq]
    have h0 := ENNReal.ofReal_pos.mpr (pow_pos (sphereCoefficient_pos hn) 2)
    constructor
    · intro h
      by_contra! he
      rw [top_unique he,ENNReal.mul_top h0.ne'] at h
      exact lt_irrefl _ h
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae hj hm, integral_eq_lintegral_of_nonneg_ae hk hm',
    eq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
end TF44
