import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Enclose
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxDefs

/-!
# Enclosures from alternating zeta samples

The auxiliary factor estimates are adapted from
`MertensGonekHejhalNegativeMomentsBarrier.FirstZero`,
namespace `MertensBarrier.FirstZero.ZeroBall`.
The two-scale argument of `Enclose` applies to the alternating function
directly. No division of high-precision interval data is needed.
-/

open Complex hiding eta
open Metric Set

noncomputable section

namespace CesOsc

open ZetaApprox

namespace Enclose

lemma eta_analytic {u : ℝ} (hu : 10 ≤ u) (hu' : u ≤ 1600) :
    AnalyticOnNhd ℂ eta (closedBall (rho u) (1 / 4 : ℝ)) := by
  have hden : Differentiable ℂ (fun s : ℂ => 1 - 2 * (2 : ℂ) ^ (-s)) :=
    (differentiable_const (1 : ℂ)).sub
      ((differentiable_const (2 : ℂ)).mul
        (differentiable_id.neg.const_cpow (Or.inl (by norm_num))))
  intro s hs
  exact (hden.analyticAt s).mul (zeta_analytic hu hu' s hs)

lemma eta_bound {u : ℝ} (hu : 10 ≤ u) (hu' : u ≤ 1600) :
    ∀ s ∈ closedBall (rho u) (1 / 4 : ℝ), ‖eta s‖ ≤ 30000 := by
  intro s hs
  have hr := (rectangle hu hu' hs).1
  have hp : ‖(2 : ℂ) ^ (-s)‖ ≤ (1 : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hden : ‖1 - 2 * (2 : ℂ) ^ (-s)‖ ≤ (3 : ℝ) := by
    have hh := norm_sub_le (1 : ℂ) (2 * (2 : ℂ) ^ (-s))
    norm_num only [norm_one, norm_mul, Complex.norm_ofNat] at hh
    linarith
  rw [eta, norm_mul]
  exact (mul_le_mul hden (zeta_bound hu hu' s hs) (norm_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

lemma zeta_zero_of_eta_zero {s : ℂ} (hs : s.re < 1) (hz : eta s = 0) :
    riemannZeta s = 0 := by
  apply (mul_eq_zero.mp hz).resolve_left
  intro he
  have heq : 2 * (2 : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp he).symm
  have hn := congrArg norm heq
  simp only [norm_mul, Complex.norm_ofNat, norm_one] at hn
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), neg_re] at hn
  have hp : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hp
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hn
  rw [div_eq_mul_inv] at hp
  linarith

end Enclose

open Enclose

/-- Enclose a zero from an eta residual and an eta derivative bound. -/
theorem enclose_zero_eta_deriv (hRH : RiemannHypothesis) {u ε : ℝ}
    (hu : 10 ≤ u) (hu' : u ≤ 1600) (he : 0 < ε) (hes : 10^7 * ε ≤ 1e-12)
    (hs : ‖eta (rho u)‖ ≤ ε) (hl : 5e-6 ≤ ‖deriv eta (rho u)‖) :
    ∃ v : ℝ, |v - u| ≤ 10^7 * ε ∧ riemannZeta (rho v) = 0 := by
  obtain ⟨z, hz, hz0⟩ := zero_of_deriv (eta_analytic hu hu') (eta_bound hu hu') he hes hs hl
  have hh : z ∈ closedBall (rho u) (1 / 4 : ℝ) :=
    closedBall_subset_closedBall (by linarith : 10^7 * ε ≤ 1 / 4) hz
  have hr := (rectangle hu hu' hh).2.1
  exact on_line hRH hu hu' hes hz (zeta_zero_of_eta_zero (by linarith) hz0)

/-- The second eta sample only needs to certify a coarse lower bound. -/
theorem enclose_zero_eta (hRH : RiemannHypothesis) {u ε δ : ℝ}
    (hu : 10 ≤ u) (hu' : u ≤ 1600) (he : 0 < ε)
    (hes : 10^7 * ε ≤ δ) (hd : δ ≤ 1e-12)
    (hs : ‖eta (rho u)‖ ≤ ε) (hl : 1e-5 * δ ≤ ‖eta (rho (u + δ))‖) :
    ∃ v : ℝ, |v - u| ≤ 10^7 * ε ∧ riemannZeta (rho v) = 0 := by
  apply enclose_zero_eta_deriv hRH hu hu' he (hes.trans hd) hs
  have hn := shift_norm u (δ := δ) (by linarith)
  apply deriv_of_sample (z := rho (u + δ)) (eta_analytic hu hu') (eta_bound hu hu') he _ _ hs
  all_goals rwa [hn]

end CesOsc
