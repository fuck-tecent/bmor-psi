import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispZeroThree
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispMeanSquare

open Finset BigOperators SwitchSqrt
open scoped ComplexConjugate Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The harmonic mass of a folded secondary-modulus weight. -/
def secondaryMass (β : ℕ → ℂ) (R S : ℕ) : ℝ :=
  ∑ r ∈ bulkT R S, ‖β r‖ / (r : ℝ)

lemma norm_mainFactor_harmonic (β : ℕ → ℂ) {M Q R S q : ℕ}
    (hQ : 0 < Q) (hT : 0 < R*S) (hq : q ∈ ETwo.qWindow Q) :
    ‖mainFactor β M R S q‖ ≤ 4 * (M : ℝ) / Q * (secondaryMass β R S)^2 := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqlo : (Q : ℝ) ≤ 2*q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
  obtain ⟨c,hc1,hc2,hc⟩ := bumpHat_zero_real
  have hc0 : 0 ≤ c := by linarith
  have hhat : ‖bumpHat 0‖ ≤ 2 := by rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc2
  have hm : 2*(M : ℝ)/q ≤ 4*(M : ℝ)/Q := by
    apply (div_le_div_iff₀ hqpos hQpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hqlo (Nat.cast_nonneg M)]
  have htpos (t : ℕ) (ht : t ∈ bulkT R S) : (0 : ℝ) < t := by
    exact_mod_cast hT.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  unfold mainFactor
  calc _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        4*(M : ℝ)/Q * (‖β t‖/(t : ℝ) * (‖β u‖/(u : ℝ))) := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro u hu
      by_cases hh : t.Coprime u
      · simp only [ite_eq_left hh, jointZero, norm_mul, Complex.norm_conj, norm_div, Complex.norm_natCast]
        calc _ ≤ ‖β t‖ * ‖β u‖ * ((M : ℝ)/((q : ℝ)*t*u)*2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhat (by positivity)) (by positivity)
          _ = (2*(M : ℝ)/q) * (‖β t‖/(t : ℝ)*(‖β u‖/(u : ℝ))) := by
                field_simp [hqpos.ne',(htpos t ht).ne',(htpos u hu).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
      · simp [hh]; positivity
    _ = _ := by
      unfold secondaryMass
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.mul_sum]

lemma norm_commonMain_harmonic (β : ℕ → ℂ) {M Q R S : ℕ} (V : ℕ → ℂ)
    (hQ : 0 < Q) (hT : 0 < R*S) :
    ‖commonMain β M Q R S V‖ ≤ (4*(M : ℝ)/Q * (secondaryMass β R S)^2) *
      ∑ q ∈ ETwo.qWindow Q, ‖V q‖ := by
  unfold commonMain
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  simp only [norm_mul]
  have hh := mul_le_mul_of_nonneg_right (norm_mainFactor_harmonic β hQ hT hq (M := M)) (norm_nonneg (V q))
  exact (mul_le_of_le_one_left (by positivity) (norm_commonMain_bump_le _)).trans hh

lemma highVariance_nonneg (I : Finset ℕ) (L q : ℕ) : 0 ≤ highVariance I L q := by
  unfold highVariance
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma highVariance_zero (I : Finset ℕ) {L q : ℕ} (hL : q ≤ L) : highVariance I L q = 0 := by
  classical
  unfold highVariance
  split_ifs with hq
  · rfl
  · let : NeZero q := ⟨hq⟩
    apply Finset.sum_eq_zero
    intro b _
    have hh (χ : DirichletCharacter ℂ q) : ¬ L < χ.conductor := by
      exact not_lt.mpr ((Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level).trans hL)
    simp [classPartial, hh]

end
end TwinSwitch.Disp
