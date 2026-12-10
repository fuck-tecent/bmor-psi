import Mathlib
/- The absolutely convergent Euler estimate adapts AlpogeRoutePostGrhAnchoredLogDerivative, anchorEuler, at e0987a60 to real part three. -/
namespace AnchorExterior
open Complex Set Filter MeasureTheory
private theorem tail_rpow {p : ℝ} (hp : p < -1) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ p) ≤ 1 / (-p - 1) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ p) (Ici (1 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [show 1 ≤ a from ha]) hab (by linarith)
  have hp' := AntitoneOn.tsum_comp_add_le_integral 1 hanti
    (integrableOn_Ioi_rpow_of_lt hp zero_lt_one) (fun t ht => Real.rpow_nonneg (by linarith [show 1 < t from ht]) _)
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow] at hp'
  rw [show -p - 1 = -(p + 1) by ring, div_neg, ← neg_div]
  exact hp'

private theorem log_le_sqrt_pos {y : ℝ} (hy : 0 < y) : Real.log y ≤ Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt y / 2 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hy.le] at h
  linarith [Real.log_two_lt_d9]

theorem anchorEuler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖logDeriv χ.LFunction ((3 : ℂ) + (u : ℂ) * I)‖ ≤ 2 := by
  let s : ℂ := (3 : ℂ) + (u : ℂ) * I
  have hs1 : 1 < s.re := by simp [s]
  have hs2 : s.re = 3 := by simp [s]
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs1,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1] at hL
  change ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 2
  rw [← norm_neg, ← neg_div, ← hL]
  let T (n : ℕ) := LSeries.term ((fun n : ℕ => χ n) *
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s n
  have hTs : Summable T := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have hts : ‖∑' n : ℕ, T n‖ ≤ ∑' n : ℕ, ‖T n‖ := norm_tsum_le_tsum_norm hTs.norm
  refine hts.trans ?_
  rw [← hTs.norm.sum_add_tsum_nat_add 2]
  have h0 : T 0 = 0 := by simp [T, LSeries.term]
  have h1 : T 1 = 0 := by simp [T, LSeries.term]
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, norm_zero, add_zero, zero_add]
  refine ((hTs.norm.comp_injective (add_left_injective 2)).tsum_le_tsum ?_
      ((Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).comp_injective
        (add_left_injective 2))).trans ?_
  · intro n
    have hn : 0 < n + 2 := by omega
    have hnR : (0 : ℝ) < (n + 2 : ℕ) := Nat.cast_pos.mpr hn
    have hlam : 0 ≤ ArithmeticFunction.vonMangoldt (n + 2) := ArithmeticFunction.vonMangoldt_nonneg
    change ‖T (n + 2)‖ ≤ ((n + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)
    simp only [T, LSeries.term, Nat.ne_of_gt hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hlam, Complex.norm_natCast_cpow_of_pos hn, hs2]
    calc _ ≤ Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (3 : ℝ) := by
          exact div_le_div_of_nonneg_right
            ((mul_le_of_le_one_left hlam (χ.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log)
            (Real.rpow_nonneg hnR.le _)
      _ ≤ Real.sqrt ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (3 : ℝ) := by
          gcongr; exact log_le_sqrt_pos hnR
      _ ≤ ((n + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hnR]
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n+2 by omega))
          norm_num
  · exact (tail_rpow (by norm_num : (-3 / 2 : ℝ) < -1)).trans (by norm_num)

end AnchorExterior
