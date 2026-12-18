import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.TriangleLogSaving.K043 : (∀ (C1 C2 : ℝ), 0 ≤ C1 → 0 ≤ C2 →
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N n : ℝ) (M : ℕ) (γ ρ X : Fin M → ℝ),
      Real.exp 20 ≤ N → 1 ≤ n →
      let L : ℝ := Real.log (N / 2)
      let x0 : ℝ := C * n * Real.log N
      (∀ i : Fin M, 0 ≤ X i) →
      (∑ i : Fin M, X i) ≤ (9 / 20 : ℝ) * Real.sqrt (N / 2) →
      (∀ y ∈ Set.Icc (0 : ℝ) (2 * L),
        ‖∑ i : Fin M, ((X i - ρ i : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))‖
          ≤ C1 * Real.sqrt (n * Real.log N)) →
      (∀ y ∈ Set.Icc (0 : ℝ) (2 * L), ∀ D : ℝ, 0 < D →
        (∀ k : ℤ, D ≤ |y - (k : ℝ) * L|) →
        ‖∑ i : Fin M, ((ρ i : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))‖
          ≤ C2 * L / D) →
      (∀ i : Fin M, ∃ k : ℤ, γ i = 2 * Real.pi * ((k : ℝ) + 1 / 8) / L) →
      x0 ≤ Real.exp (L - 1 / 20) →
      C2 * L / (1 / 20 : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt x0 →
      ∀ x : ℝ, x0 ≤ x →
        0 ≤ 1 - 2 * Real.rpow x (-(1 / 2 : ℝ)) *
          (∑ i : Fin M, ((X i : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ i * Real.log x : ℝ) : ℂ))).re) := by
  intro C1 C2 hC1 _hC2
  refine ⟨16 * C1 ^ 2 + 1, by nlinarith [sq_nonneg C1], ?_⟩
  intro N n M γ ρ X hN hn L x0 hX_nn hX_sum hfluct hmean _hγ _hx0_ub hC2_bd x hx
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos 20) hN
  have hlogN_ge20 : (20 : ℝ) ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 20) hN
    rwa [Real.log_exp] at h
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hL_ge19 : 19 ≤ L := by
    dsimp only [L]
    rw [Real.log_div hN_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hC_ge1 : (1 : ℝ) ≤ 16 * C1 ^ 2 + 1 := by nlinarith [sq_nonneg C1]
  have hx0_ge20 : 20 ≤ x0 := by
    dsimp only [x0]
    have hCn : 1 ≤ (16 * C1 ^ 2 + 1) * n := by nlinarith
    nlinarith
  have hx_pos : 0 < x := by linarith
  have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hrpow_eq : Real.rpow x (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    change x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹
    rw [Real.rpow_neg hx_pos.le, ← Real.sqrt_eq_rpow]
  rw [hrpow_eq]
  -- Suffices to prove 2 * ‖S‖ ≤ Real.sqrt x
  set S : ℂ := ∑ i : Fin M, ((X i : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ i * Real.log x : ℝ) : ℂ))
  suffices hS_le : 2 * ‖S‖ ≤ Real.sqrt x by
    have hre_le : S.re ≤ ‖S‖ := Complex.re_le_norm S
    have h1 : 2 * (Real.sqrt x)⁻¹ * S.re ≤ 2 * (Real.sqrt x)⁻¹ * ‖S‖ :=
      mul_le_mul_of_nonneg_left hre_le (by positivity)
    have h2 : 2 * (Real.sqrt x)⁻¹ * ‖S‖ ≤ 1 := by
      rw [show 2 * (Real.sqrt x)⁻¹ * ‖S‖ = (2 * ‖S‖) / Real.sqrt x by ring,
        div_le_one hsqrt_x_pos]
      exact hS_le
    linarith
  by_cases hx_hi : Real.exp (L - 1 / 20) ≤ x
  · -- Large x: direct triangle inequality using ∑ X i ≤ (9/20) * sqrt (N / 2)
    have hS_norm : ‖S‖ ≤ ∑ i : Fin M, X i := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hX_nn i),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hN2_eq : N / 2 = Real.exp L := by
      dsimp only [L]
      exact (Real.exp_log (by positivity : 0 < N / 2)).symm
    have hN2_le : N / 2 ≤ Real.exp (1 / 20) * x := by
      have h1 : Real.exp L = Real.exp (1 / 20) * Real.exp (L - 1 / 20) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hN2_eq, h1]
      exact mul_le_mul_of_nonneg_left hx_hi (Real.exp_pos _).le
    have hexp_le : Real.exp (1 / 20) ≤ (10 / 9 : ℝ) ^ 2 := by
      have h1 : 1 - (1 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 20 : ℝ)); linarith
      have h2 : Real.exp (1 / 20 : ℝ) = (Real.exp (-(1 / 20 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [h2]
      have h3 : (Real.exp (-(1 / 20 : ℝ)))⁻¹ ≤ (19 / 20 : ℝ)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
      have h4 : (19 / 20 : ℝ)⁻¹ ≤ (10 / 9 : ℝ) ^ 2 := by norm_num
      linarith
    have hsqrt_le : Real.sqrt (N / 2) ≤ (10 / 9 : ℝ) * Real.sqrt x := by
      have h1 : N / 2 ≤ (10 / 9 : ℝ) ^ 2 * x := le_trans hN2_le (mul_le_mul_of_nonneg_right hexp_le hx_pos.le)
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at h2
      exact h2
    linarith
  · -- Intermediate x: x0 ≤ x < exp (L - 1 / 20), so log x ∈ [1/20, L - 1/20] ⊆ [0, 2L]
    push Not at hx_hi
    have hlogx_lt : Real.log x < L - 1 / 20 := by
      have h := Real.log_lt_log hx_pos hx_hi
      rwa [Real.log_exp] at h
    have hlogx_ge : (1 : ℝ) ≤ Real.log x := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [show Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
          have := (inv_le_inv₀ (Real.exp_pos (-(1 / 2 : ℝ))) (by norm_num : (0 : ℝ) < 1 / 2)).mpr h1
          linarith
        have h3 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; congr 1; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h1 : Real.exp 1 ≤ x := by linarith
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hlogx_mem : Real.log x ∈ Set.Icc (0 : ℝ) (2 * L) := ⟨by linarith, by linarith⟩
    have hdist : ∀ k : ℤ, (1 / 20 : ℝ) ≤ |Real.log x - (k : ℝ) * L| := by
      intro k
      by_cases hk0 : k ≤ 0
      · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        have hkl : (k : ℝ) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk' (by linarith)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · push Not at hk0
        have hk1 : (1 : ℤ) ≤ k := by omega
        have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hkl : L ≤ (k : ℝ) * L := by nlinarith
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hS_split : S =
        (∑ i : Fin M, ((X i - ρ i : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ i * Real.log x : ℝ) : ℂ))) +
        (∑ i : Fin M, ((ρ i : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ i * Real.log x : ℝ) : ℂ))) := by
      dsimp only [S]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    have hS_tri : ‖S‖ ≤ C1 * Real.sqrt (n * Real.log N) + C2 * L / (1 / 20 : ℝ) := by
      rw [hS_split]
      have h1 := norm_add_le
        (∑ i : Fin M, ((X i - ρ i : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ i * Real.log x : ℝ) : ℂ)))
        (∑ i : Fin M, ((ρ i : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ i * Real.log x : ℝ) : ℂ)))
      have h2 := hfluct (Real.log x) hlogx_mem
      have h3 := hmean (Real.log x) hlogx_mem (1 / 20 : ℝ) (by norm_num) hdist
      linarith
    have hC1_bd : C1 * Real.sqrt (n * Real.log N) ≤ (1 / 4 : ℝ) * Real.sqrt x0 := by
      have hsq_le : (4 * C1 * Real.sqrt (n * Real.log N)) ^ 2 ≤ x0 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp only [x0]
        have hnn : 0 ≤ n * Real.log N := by positivity
        nlinarith
      have h1 : 4 * C1 * Real.sqrt (n * Real.log N) ≤ Real.sqrt x0 := by
        rw [Real.le_sqrt (by positivity) (by linarith)]
        exact hsq_le
      linarith
    have hsqrt_mono : Real.sqrt x0 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    linarith
