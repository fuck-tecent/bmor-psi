import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectActualSpectrumMassBound.Spectrum
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments
namespace ConcDirectMass
open Finset ArithmeticFunction
open DirectActualMass (sinc amp c diag excess)
open scoped Classical
noncomputable section
def sel (x : ℝ) := x^64*Real.exp (84*(1-x))*(sinc x)^2
def wt (N : ℕ) (p : ℕ×ℕ) := amp N p * sel (((p.1:ℝ)+p.2)/N)
def coeff (N q : ℕ) (p : ℕ×ℕ) := (wt N p:ℂ)*c q p
lemma wt_bounds (N : ℕ) (p : ℕ×ℕ) : 0 ≤ wt N p ∧ wt N p ≤ DirectActualMass.wt N p := by
  have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments.1
    (((p.1:ℝ)+p.2)/N) (by positivity)
  exact ⟨mul_nonneg (DirectActualMass.amp_nonneg _ _) h.1,mul_le_mul_of_nonneg_left h.2 (DirectActualMass.amp_nonneg _ _)⟩
lemma extra_nonneg (N : ℕ) (p : ℕ×ℕ) : 0 ≤ excess N p := by
  unfold excess; split_ifs
  · exact le_rfl
  · unfold DirectActualMass.sel
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))) vonMangoldt_nonneg) vonMangoldt_nonneg
set_option maxRecDepth 6500 in
lemma upper_point {N : ℕ} (hn : 0<N) (p : ℕ×ℕ) :
    (∑ q ∈ N.divisors, coeff N q p).re ≤ (N.totient:ℝ)*(diag N p+excess N p) := by
  have hh := DirectActualMass.upper_point hn p
  have h := wt_bounds N p
  simp only [coeff,DirectActualMass.coeff,← Finset.mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh ⊢
  by_cases hz : 0 ≤ (∑ q ∈ N.divisors, c q p).re
  · exact (mul_le_mul_of_nonneg_right h.2 hz).trans hh
  · have hd : 0 ≤ diag N p := by unfold DirectActualMass.diag; split_ifs <;> simp [DirectActualMass.amp_nonneg]
    exact (mul_nonpos_of_nonneg_of_nonpos h.1 (le_of_not_ge hz)).trans
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hd (extra_nonneg _ _)))
end
end ConcDirectMass
