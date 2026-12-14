import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Scale

open Finset
open scoped Classical

namespace TwinSwitch.Disp

private lemma s1_scaled_M {x margin Y : ℝ} {M N Q R S : ℕ}
    (sc : ScaleBounds x margin Y M N Q R S) (hx : 1 ≤ x) :
    1/(M:ℝ) ≤ x^(-(1/20:ℝ)) := by
  have hy : 1 ≤ 768*Y := by linarith [sc.eTwo.hy]
  have hnm : (N:ℝ) ≤ M := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg N)).trans sc.eTwo.hgap
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1/20:ℝ) ≤ 3/10 by norm_num)
  rw [Real.rpow_neg (zero_le_one.trans hx), one_div]
  exact inv_anti₀ (by positivity) (h.trans (sc.eTwo.hnlo.trans hnm))

private lemma s1_scaled_algebra {A C J K L M W U D : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hm : 0 ≤ M) (hw : 0 ≤ W)
    (hM : 1/M ≤ U) (hf : K^10*U ≤ D) (hr : K^10/W ≤ D) :
    K^2*(A*C*(K^2)^2*(1+L)^6*J^2*(K/M+1/W)) ≤ A*(128*C)*J^2*L^6*D := by
  have hL' : 1+L ≤ 2*L := by linarith
  have hfirst : K^7/M ≤ D := by
    rw [show K^7/M = K^7*(1/M) by ring]
    exact (mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) hM (by positivity) (by positivity)).trans hf
  have hrough : K^6/W ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hw).trans hr
  calc
    _ ≤ K^2*(A*C*(K^2)^2*(2*L)^6*J^2*(K/M+1/W)) := by gcongr
    _ = A*(64*C)*J^2*L^6*(K^7/M + K^6/W) := by ring
    _ ≤ A*(64*C)*J^2*L^6*(D+D) := by gcongr
    _ = _ := by ring

/-- The first dispersion sum has the same power saving as the mixed and
second moments, with two powers of the divisor bound reserved for Cauchy. -/
theorem firstOne_power :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin u : ℝ} {M N Q R S L P : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin (dispY x margin) M N Q R S → PowerBudget x margin u P →
      1 ≤ L → L < dispW x u →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → dispW x u ≤ p) →
      (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ dispK x margin u) →
      (∀ t ∈ T, ‖β t‖ ≤ (dispK x margin u:ℝ)^2) →
      (dispK x margin u:ℝ)^2 * ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*(1+Real.log x)^2*(L:ℝ)^6*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h⟩ := firstOne_normalized
  refine ⟨128*C,by positivity,?_⟩
  intro x margin u M N Q R S L P I T β sc pb hL hLW hi hT hr hτ hβ
  have hh := h sc hLW (by omega) hi hT hr hτ (by positivity) hβ
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    (s1_scaled_algebra (by positivity) hC.le (by exact_mod_cast pb.k_ge)
      (by exact_mod_cast hL) (by positivity) (by positivity)
      (s1_scaled_M sc pb.x_ge) pb.first pb.rough)

end TwinSwitch.Disp
