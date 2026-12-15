import Conjectures.EmberEdisonNumberTheory.OeisAbelMoebiusZetaZeroObstruction.Series
import Conjectures.EmberEdisonNumberTheory.OeisAbelZetaZeroObstruction.GammaZetaPole

open MeasureTheory Set Filter Asymptotics TopologicalSpace
open Complex hiding exp log
open scoped Topology

namespace OEIS.A055615

noncomputable section

theorem moebiusAbelCoeff_eq_zero_or_pos (n : ℕ) :
    moebiusAbelCoeff n = 0 ∨ 0 < (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · left
    exact moebiusAbelCoeff_zero
  · right
    exact_mod_cast hn

theorem summable_norm_moebiusAbelCoeff_div_rpow {s : ℂ} (hs : 2 < s.re) :
    Summable (fun n : ℕ => ‖moebiusAbelCoeff n‖ / (n : ℝ) ^ s.re) := by
  have hL : LSeriesSummable moebiusAbelCoeff s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using norm_moebiusAbelCoeff_le n
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term moebiusAbelCoeff s n‖) := hL.norm
  refine hnorm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · simp [hn, moebiusAbelCoeff]
  · rfl

theorem hasSum_mellin_moebiusAbelSeries {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ => Complex.Gamma s * moebiusAbelCoeff n / (n : ℂ) ^ s)
      (mellin moebiusAbelSeries s) := by
  have hs0 : 0 < s.re := by linarith
  have h := hasSum_mellin (a := moebiusAbelCoeff) (p := fun n : ℕ => (n : ℝ))
    moebiusAbelCoeff_eq_zero_or_pos hs0
    (fun t ht => by simpa [moebiusAbelTerm] using hasSum_moebiusAbelTerm ht)
    (summable_norm_moebiusAbelCoeff_div_rpow hs)
  simpa using h

theorem LSeries_moebiusAbelCoeff_eq (s : ℂ) :
    LSeries moebiusAbelCoeff s =
      LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (s - 1) := by
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    rw [moebiusAbelCoeff]
    have hpow : (n : ℂ) ^ s = (n : ℂ) ^ (s - 1) * (n : ℂ) := by
      calc
        (n : ℂ) ^ s = (n : ℂ) ^ ((s - 1) + 1) := by rw [sub_add_cancel]
        _ = (n : ℂ) ^ (s - 1) * (n : ℂ) := by
          rw [cpow_add _ _ (Nat.cast_ne_zero.mpr hn), cpow_one]
    rw [hpow, mul_comm (n : ℂ) (ArithmeticFunction.moebius n : ℂ)]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn)

theorem mellin_moebiusAbelSeries_eq {s : ℂ} (hs : 2 < s.re) :
    mellin moebiusAbelSeries s = Complex.Gamma s / riemannZeta (s - 1) := by
  have hsum := (hasSum_mellin_moebiusAbelSeries hs).tsum_eq
  have hs1 : 1 < (s - 1).re := by
    rw [sub_re, one_re]
    linarith
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs1
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1] at hmul
  have hinv : LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (s - 1) =
      1 / riemannZeta (s - 1) := by
    have hz : riemannZeta (s - 1) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
    rw [eq_div_iff hz]
    calc
      LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (s - 1) *
          riemannZeta (s - 1)
        = riemannZeta (s - 1) *
            LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (s - 1) :=
          mul_comm _ _
      _ = 1 := hmul
  calc
    mellin moebiusAbelSeries s
      = ∑' n : ℕ, Complex.Gamma s * moebiusAbelCoeff n / (n : ℂ) ^ s := hsum.symm
    _ = Complex.Gamma s * ∑' n : ℕ, moebiusAbelCoeff n / (n : ℂ) ^ s := by
        simp_rw [mul_div_assoc]
        rw [tsum_mul_left]
    _ = Complex.Gamma s * LSeries moebiusAbelCoeff s := by
        rw [LSeries_def₀ moebiusAbelCoeff_zero s]
    _ = Complex.Gamma s *
          LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (s - 1) := by
        rw [LSeries_moebiusAbelCoeff_eq s]
    _ = Complex.Gamma s * (1 / riemannZeta (s - 1)) := by rw [hinv]
    _ = Complex.Gamma s / riemannZeta (s - 1) := by ring

theorem no_finite_abel_limit_of_zeta_zero_moebius {ρ : ℂ}
    (hρ : OEIS.A055615.IsNontrivialZetaZero ρ) :
    ¬ ∃ L : ℂ, Tendsto moebiusAbelSeries (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have htop : moebiusAbelSeries =O[Filter.atTop]
      fun t : ℝ => Real.exp (-(1 : ℝ) * t) := by
    simpa only [neg_one_mul, one_mul] using isBigO_moebiusAbelSeries_atTop
  exact OEIS.A055615.no_finite_abel_limit_of_zeta_zero
    locallyIntegrableOn_moebiusAbelSeries hL zero_lt_one htop hρ
    (fun _ hs => mellin_moebiusAbelSeries_eq hs)

end
end OEIS.A055615
