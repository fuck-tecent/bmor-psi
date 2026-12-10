import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTermAux7
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Tools

/-!
Helpers for the MAIN TERM family, part 8: the line `Re z = 3` of Lemma 2.2, where the Dirichlet
series of `D_q` converges absolutely and can be integrated termwise.
-/

namespace GouB2

open MeasureTheory Filter

/-- The point `3 + i y`. -/
noncomputable def mtL (y : ℝ) : ℂ := ((3 : ℝ) : ℂ) + (y : ℂ) * Complex.I

theorem mtL_re (y : ℝ) : (mtL y).re = 3 := by simp [mtL]

theorem mtL_im (y : ℝ) : (mtL y).im = y := by simp [mtL]

theorem mtL_ne_zero (y : ℝ) : -(mtL y) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [mtL] at this

theorem mt_norm_div_cpow_eq (h q : ℕ) (hq : 0 < q) {z w : ℂ} (hre : z.re = w.re)
    (hw : 0 < w.re) : ‖((h : ℂ) / (q : ℂ)) ^ (-z)‖ = ‖((h : ℂ) / (q : ℂ)) ^ (-w)‖ := by
  rw [mt_div_cpow, mt_div_cpow, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hq,
    Complex.norm_natCast_cpow_of_pos hq, hre]
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    have hz : -z ≠ 0 := by
      intro e
      have := congrArg Complex.re e
      simp at this
      linarith
    have hw' : -w ≠ 0 := by
      intro e
      have := congrArg Complex.re e
      simp at this
      linarith
    rw [Nat.cast_zero, Complex.zero_cpow hz, Complex.zero_cpow hw']
  · rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.norm_natCast_cpow_of_pos hpos]
    simp [hre]

/-- `N^z q^(-z) Γ(1+z) Efun(1+z)` on the line `Re z = 3`. -/
noncomputable def mtB (q N : ℕ) (y : ℝ) : ℂ :=
  (N : ℂ) ^ (mtL y) * (q : ℂ) ^ (-(mtL y)) * mellin wt (1 + mtL y)

theorem mtB_cont (q N : ℕ) (hq : 0 < q) (hN : 0 < N) : Continuous (mtB q N) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hL : Continuous mtL := by unfold mtL; fun_prop
  have h3 : Continuous (fun y => mellin wt (1 + mtL y)) := by
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    have hd := mt_mellin_wt_diff (s := 1 + mtL y) (by rw [Complex.add_re, mtL_re]; norm_num)
    exact hd.continuousAt.comp (f := fun y => 1 + mtL y) (continuous_const.add hL).continuousAt
  unfold mtB
  exact ((hL.const_cpow (Or.inl hN0)).mul (hL.neg.const_cpow (Or.inl hq0))).mul h3

theorem mtB_bound (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖mtB q N y‖ ≤ M * (1 + y ^ 2)⁻¹ := by
  obtain ⟨K, hK, hGE⟩ := mt_GE_bound 4 4 (by norm_num)
  refine ⟨(N : ℝ) ^ (3 : ℝ) * K, by positivity, fun y => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold mtB
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hN, Complex.norm_natCast_cpow_of_pos hq,
    mtL_re, mt_mellin_wt (by rw [Complex.add_re, mtL_re]; norm_num)]
  have h1 : (q : ℝ) ^ ((-(mtL y)).re) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hq1
    rw [Complex.neg_re, mtL_re]; norm_num
  have h2 := hGE (1 + mtL y) (by rw [Complex.add_re, mtL_re]; norm_num)
    (by rw [Complex.add_re, mtL_re]; norm_num)
  rw [Complex.add_im, mtL_im, Complex.one_im, zero_add] at h2
  have hy := abs_nonneg y
  have h3 : K / (1 + |y|) ^ 4 ≤ K * (1 + y ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply inv_anti₀ (by positivity)
    nlinarith [sq_abs y, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : (1 : ℝ) ≤ 1 + |y|) 2]
  calc (N : ℝ) ^ (3 : ℝ) * (q : ℝ) ^ ((-(mtL y)).re) *
        ‖Complex.Gamma (1 + mtL y) * Efun (1 + mtL y)‖
      ≤ (N : ℝ) ^ (3 : ℝ) * 1 * (K * (1 + y ^ 2)⁻¹) := by
        gcongr
        exact h2.trans h3
    _ = (N : ℝ) ^ (3 : ℝ) * K * (1 + y ^ 2)⁻¹ := by ring

theorem mtB_int (q N : ℕ) (hq : 0 < q) (hN : 0 < N) : Integrable (mtB q N) := by
  obtain ⟨M, hM, hb⟩ := mtB_bound q N hq hN
  exact (integrable_inv_one_add_sq.const_mul M).mono' (mtB_cont q N hq hN).aestronglyMeasurable
    (Eventually.of_forall hb)

/-- The `h`-th term of the Dirichlet series on the line `Re z = 3`. -/
noncomputable def mtF (q N h : ℕ) (y : ℝ) : ℂ :=
  ((Kq q h : ℝ) : ℂ) * ((h : ℂ) / (q : ℂ)) ^ (-(mtL y)) * mtB q N y

theorem mtF_norm (q N h : ℕ) (hq : 0 < q) (y : ℝ) :
    ‖mtF q N h y‖ = ‖((Kq q h : ℝ) : ℂ) * ((h : ℂ) / (q : ℂ)) ^ (-((3 : ℝ) : ℂ))‖ * ‖mtB q N y‖ := by
  unfold mtF
  rw [norm_mul, norm_mul, norm_mul, mt_norm_div_cpow_eq h q hq (w := ((3 : ℝ) : ℂ))
    (by rw [mtL_re]; simp) (by simp)]

theorem mtF_int (q N h : ℕ) (hq : 0 < q) (hN : 0 < N) : Integrable (mtF q N h) := by
  have hc : Continuous (mtF q N h) := by
    unfold mtF
    have hL : Continuous mtL := by unfold mtL; fun_prop
    exact (continuous_const.mul (hL.neg.const_cpow (Or.inr mtL_ne_zero))).mul
      (mtB_cont q N hq hN)
  refine ((mtB_int q N hq hN).norm.const_mul
    ‖((Kq q h : ℝ) : ℂ) * ((h : ℂ) / (q : ℂ)) ^ (-((3 : ℝ) : ℂ))‖).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [mtF_norm q N h hq y]

theorem mtF_sum_int (q N : ℕ) (hq : 0 < q) :
    Summable (fun h : ℕ => ∫ y, ‖mtF q N h y‖) := by
  have hs := (mt_Dq_series q hq ((3 : ℝ) : ℂ) (by norm_num)).2
  refine (hs.mul_right (∫ y, ‖mtB q N y‖)).congr (fun h => ?_)
  simp_rw [mtF_norm q N h hq]
  rw [integral_const_mul]

theorem mtF_hasSum (q N : ℕ) (hq : 0 < q) (y : ℝ) :
    HasSum (fun h : ℕ => mtF q N h y) (Dq q (mtL y) * mtB q N y) := by
  have h := (mt_Dq_series q hq (mtL y) (by rw [mtL_re]; norm_num)).1
  exact h.mul_right (mtB q N y)

theorem mtF_zero (q N : ℕ) (y : ℝ) : mtF q N 0 y = 0 := by
  unfold mtF
  rw [Nat.cast_zero, zero_div, Complex.zero_cpow (mtL_ne_zero y)]
  ring

theorem mtF_eq (q N h : ℕ) (hq : 0 < q) (hN : 0 < N) (y : ℝ) :
    mtF q N h y = ((Kq q h : ℝ) : ℂ) * ((((h : ℝ) / (N : ℝ) : ℝ)) : ℂ) ^ (-(mtL y)) *
      (Complex.Gamma (1 + mtL y) * Efun (1 + mtL y)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e1 : ((((h : ℝ) / (N : ℝ) : ℝ)) : ℂ) = (h : ℂ) / (N : ℂ) := by push_cast; rfl
  have hqq : (q : ℂ) ^ (mtL y) * (q : ℂ) ^ (-(mtL y)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hq0 h.1
  unfold mtF mtB
  rw [e1, mt_div_cpow h q, mt_div_cpow h N, mt_mellin_wt (by rw [Complex.add_re, mtL_re]; norm_num)]
  linear_combination ((Kq q h : ℝ) : ℂ) * (h : ℂ) ^ (-mtL y) * (N : ℂ) ^ (mtL y) *
    (Complex.Gamma (1 + mtL y) * Efun (1 + mtL y)) * hqq

end GouB2
