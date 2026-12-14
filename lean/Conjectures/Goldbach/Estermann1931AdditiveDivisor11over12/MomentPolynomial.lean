import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Coefficient
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

namespace Estermann
noncomputable section

def moebiusWeight (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)/(n:ℝ)^2

theorem abs_moebiusWeight_le (n : ℕ) : |moebiusWeight n| ≤ 1/(n:ℝ)^2 := by
  rw [moebiusWeight, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

theorem moment_majorant (n : ℕ) :
    |moebiusWeight n| * (1+Real.log n)^2 ≤ 25*(n:ℝ)^(-(3/2) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num [moebiusWeight]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/4)
  have hv := Real.one_le_rpow h1 (by norm_num : (0:ℝ)≤1/4)
  have hs : 1+Real.log n ≤ 5*(n:ℝ)^(1/4:ℝ) := by linarith
  have hpos : 0 ≤ 1+Real.log n := by linarith [Real.log_nonneg h1]
  calc
    _ ≤ (1/(n:ℝ)^2)*(5*(n:ℝ)^(1/4:ℝ))^2 :=
      mul_le_mul (abs_moebiusWeight_le _) (pow_le_pow_left₀ hpos hs 2) (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp.le, one_div, ← Real.rpow_two, ← Real.rpow_neg hp.le]
      calc
        _ = 25 * ((n:ℝ)^(-(2:ℝ)) * n^(1/4*(2:ℕ):ℝ)) := by norm_num; ring
        _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem summable_moebius_moments :
    Summable moebiusWeight ∧
    Summable (fun n : ℕ => moebiusWeight n*Real.log n) ∧
    Summable (fun n : ℕ => moebiusWeight n*(Real.log n)^2) := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left 25
  have nonnegLog (n : ℕ) : 0 ≤ Real.log n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  refine ⟨h.of_norm_bounded fun n => ?_, h.of_norm_bounded fun n => ?_,
    h.of_norm_bounded fun n => ?_⟩
  · rw [Real.norm_eq_abs]
    refine le_trans ?_ (moment_majorant n)
    calc
      _ = |moebiusWeight n| * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [nonnegLog n, sq_nonneg (Real.log n)]) (abs_nonneg _)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nonnegLog n)]
    refine le_trans ?_ (moment_majorant n)
    exact mul_le_mul_of_nonneg_left (by nlinarith [nonnegLog n, sq_nonneg (Real.log n)]) (abs_nonneg _)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.log n))]
    refine le_trans ?_ (moment_majorant n)
    exact mul_le_mul_of_nonneg_left (by nlinarith [nonnegLog n]) (abs_nonneg _)

theorem moebiusWeight_tsum : ∑' n : ℕ, moebiusWeight n = 6/Real.pi^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  convert moebius_at_two using 1
  unfold LSeries
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (by norm_num)]
  push_cast [moebiusWeight]
  norm_num

private theorem moment_expansion (t : ℝ) (n : ℕ) :
    moebiusWeight n*(t-Real.log n+Real.eulerMascheroniConstant)^2 =
      (moebiusWeight n*(t+Real.eulerMascheroniConstant)^2 +
      (moebiusWeight n*Real.log n)*(-2*(t+Real.eulerMascheroniConstant))) +
      moebiusWeight n*(Real.log n)^2 := by ring

theorem summable_shifted_moment (t : ℝ) : Summable (fun n : ℕ =>
    moebiusWeight n*(t-Real.log n+Real.eulerMascheroniConstant)^2) := by
  obtain ⟨h0,h1,h2⟩ := summable_moebius_moments
  simp_rw [moment_expansion]
  exact ((h0.mul_right _).add (h1.mul_right _)).add h2

theorem moment_polynomial : ∃ b c : ℝ, ∀ t : ℝ,
    (∑' n : ℕ, moebiusWeight n*(t-Real.log n+Real.eulerMascheroniConstant)^2) =
      (6/Real.pi^2)*t^2 + b*t + c := by
  obtain ⟨h0,h1,h2⟩ := summable_moebius_moments
  let L := ∑' n : ℕ, moebiusWeight n*Real.log n
  let Q := ∑' n : ℕ, moebiusWeight n*(Real.log n)^2
  let γ := Real.eulerMascheroniConstant
  let a := 6/Real.pi^2
  refine ⟨2*a*γ-2*L, a*γ^2-2*L*γ+Q,?_⟩
  intro t
  simp_rw [moment_expansion]
  rw [((h0.mul_right _).add (h1.mul_right _)).tsum_add h2,
    (h0.mul_right _).tsum_add (h1.mul_right _), tsum_mul_right, tsum_mul_right, moebiusWeight_tsum]
  dsimp [L,Q,γ,a]
  ring

end
end Estermann
