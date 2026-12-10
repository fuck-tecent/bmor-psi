import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertCentralReal
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertGrowth
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertUpgrade
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertInitialMoment

namespace RivatSargos2001
open MeasureTheory
noncomputable section

/-- The original low-frequency strip on every real dyadic scale satisfies
    the small-power bound required by the exponent iteration. -/
theorem rs_small_alpha_bound : rsSmallAlpha := by
  intro η hη
  let c := η/3
  let A := 1+Real.log 34+1/c
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 < A := by dsimp [A]; have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 34); positivity
  refine ⟨64*(230000000*A^3+2),by positivity,?_⟩
  intro X hX
  have hx : 1 ≤ X := by linarith
  have h0 : 0 < X := by linarith
  have hN : (⌊X⌋₊:ℝ) ≤ X := Nat.floor_le h0.le
  have hlog : Real.log (33*(⌊X⌋₊:ℝ)+1) ≤ Real.log 34+Real.log X := by
    rw [← Real.log_mul (by norm_num) h0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hpow := Real.one_le_rpow hx hc.le
  have hlogX := Real.log_le_rpow_div h0.le hc
  have hr : 1+Real.log (33*(⌊X⌋₊:ℝ)+1) ≤ A*X^c := by
    have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1+Real.log 34 by have := Real.log_nonneg (by norm_num : (1:ℝ)≤34); linarith)
    dsimp only [A]; linarith only [hh,hlog,hlogX,show (1/c)*X^c=X^c/c by ring]
  have hnon : 0 ≤ 1+Real.log (33*(⌊X⌋₊:ℝ)+1) := by
    have hh := Real.log_nonneg (show 1 ≤ 33*(⌊X⌋₊:ℝ)+1 by have := Nat.cast_nonneg (α := ℝ) ⌊X⌋₊; linarith)
    linarith
  have H : rsCLog ⌊X⌋₊ ≤ A^3*X^η := by
    apply (pow_le_pow_left₀ hnon hr 3).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast h0.le]
    congr 2
    dsimp only [c]; norm_num
  have hu := rs_central_real hX
  have hone := Real.one_le_rpow hx hη.le
  apply hu.trans
  nlinarith only [H,hone]

end
end RivatSargos2001

/-! The unconditional critical sixth moment, uniformly on all real scales. -/
namespace RivatSargos2001
noncomputable section

/-- For every positive epsilon, the normalized unweighted sixth moment with
quadratic frequency over a unit period and quartic frequency in [−N⁻³,N⁻³]
is O(N^epsilon), uniformly for real N ≥ 1. -/
theorem rs_critical_sixth_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, 1 ≤ N → rsI N ≤ C*N^ε :=
  rs_all_positive_powers rs_small_alpha_bound ε hε

/-- The same power bound holds for all nonnegative frequencies up to 2H+1
and every centered window of half-width at most C₀/H³. -/
theorem rs_initial_window_sixth (ε C₀ : ℝ) (hε : 0 < ε) (hC : 0 < C₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ℕ} {L : ℝ}, 1 ≤ H → 0 < L → L ≤ C₀/(H:ℝ)^3 →
      rsWideMoment (Finset.range (2*H+2)) L ≤ B*(H:ℝ)^ε :=
  rs_initial_window_of_powers (rs_all_positive_powers rs_small_alpha_bound) ε C₀ hε hC

/-- Uniform maximal estimate for all initial sums with bounded fixed
coefficients, including every translate of the quartic window. -/
theorem rs_initial_max_sixth (ε C₀ : ℝ) (hε : 0 < ε) (hC : 0 < C₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ℕ} {L : ℝ}, 1 ≤ H → 0 < L → L ≤ C₀/(H:ℝ)^3 →
      ∀ (S : Finset ℕ), S ⊆ Finset.range (2*H+2) → ∀ (a : ℕ → ℂ), (∀ n ∈ S, ‖a n‖ ≤ 1) →
      ∀ t : ℝ, (∫ y : ℝ in t..t+2*L, ∫ x : ℝ in 0..1, rsInitialMax H S a (y,x)) ≤ B*(H:ℝ)^ε :=
  rs_initial_max_of_powers (rs_all_positive_powers rs_small_alpha_bound) ε C₀ hε hC

end
end RivatSargos2001
