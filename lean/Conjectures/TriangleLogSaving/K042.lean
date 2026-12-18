import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

open Complex
open scoped BigOperators Classical

lemma norm_le_sqrt_two_mul {z : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hre : |z.re| ≤ T) (him : |z.im| ≤ T) : ‖z‖ ≤ Real.sqrt 2 * T := by
  have hre2 : z.re ^ 2 ≤ T ^ 2 := by
    have h := abs_le.mp hre
    nlinarith [h.1, h.2, hT]
  have him2 : z.im ^ 2 ≤ T ^ 2 := by
    have h := abs_le.mp him
    nlinarith [h.1, h.2, hT]
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 2 * T ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (z.re ^ 2 + z.im ^ 2) ≤ Real.sqrt (2 * T ^ 2) :=
    Real.sqrt_le_sqrt hsq
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have h2 : Real.sqrt (2 * T ^ 2) = Real.sqrt 2 * T := by
    rw [show (2 * T ^ 2 : ℝ) = 2 * T ^ 2 by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hT]
  exact hsqrt.trans_eq h2

theorem Conjectures.TriangleLogSaving.K042 :
    ∀ (M Q : ℕ) (L Γmax T : ℝ) (γ : Fin M → ℝ) (ρ : Fin M → ℝ)
      (X : Fin M → ℝ) (grid : Fin Q → ℝ),
      1 ≤ M → 1 ≤ Q → 0 < L → 0 < Γmax → 0 ≤ T →
      (∀ i : Fin M, 0 ≤ γ i ∧ γ i ≤ Γmax) →
      (∀ i : Fin M, 0 ≤ ρ i ∧ ρ i ≤ 1) →
      (∀ i : Fin M, X i = 0 ∨ X i = 1) →
      (∀ y ∈ Set.Icc (0 : ℝ) (2 * L), ∃ q : Fin Q, |y - grid q| ≤ 1 / ((M : ℝ) * Γmax)) →
      let Z : ℝ → ℂ := fun y =>
        ∑ i : Fin M, ((X i - ρ i : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))
      (∀ q : Fin Q, |(Z (grid q)).re| ≤ T ∧ |(Z (grid q)).im| ≤ T) →
      ∀ y ∈ Set.Icc (0 : ℝ) (2 * L), ‖Z y‖ ≤ Real.sqrt 2 * T + 2 := by
  intro M Q L Γmax T γ ρ X grid hM hQ hL hΓ hT hγ hρ hX hcover
  let Z : ℝ → ℂ := fun y =>
    ∑ i : Fin M, ((X i - ρ i : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))
  change (∀ q : Fin Q, |(Z (grid q)).re| ≤ T ∧ |(Z (grid q)).im| ≤ T) →
    ∀ y ∈ Set.Icc (0 : ℝ) (2 * L), ‖Z y‖ ≤ Real.sqrt 2 * T + 2
  intro hgrid y hy
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMΓ : 0 < (M : ℝ) * Γmax := mul_pos hMpos hΓ
  have hlip : ∀ x z : ℝ, ‖Z z - Z x‖ ≤ (M : ℝ) * Γmax * |z - x| := by
    intro x z
    have hdiff : Z z - Z x = ∑ i : Fin M,
        ((X i - ρ i : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((γ i * z : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ))) := by
      dsimp [Z]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hdiff]
    refine (norm_sum_le (Finset.univ : Finset (Fin M)) (fun i : Fin M =>
      ((X i - ρ i : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((γ i * z : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ))))).trans ?_
    have hterm : ∀ i : Fin M,
        ‖((X i - ρ i : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((γ i * z : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ)))‖ ≤
          Γmax * |z - x| := by
      intro i
      rw [norm_mul]
      have hc : ‖((X i - ρ i : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        rcases hX i with h0 | h1
        · rw [h0, zero_sub, abs_neg, abs_of_nonneg (hρ i).1]
          linarith [(hρ i).2]
        · rw [h1]
          have hnonneg : 0 ≤ 1 - ρ i := by linarith [(hρ i).2]
          rw [abs_of_nonneg hnonneg]
          linarith [(hρ i).1]
      have hdiffexp : ‖Complex.exp (Complex.I * ((γ i * z : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ))‖ ≤ Γmax * |z - x| := by
        have hfac : Complex.exp (Complex.I * ((γ i * z : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (((γ i * z - γ i * x : ℝ)) : ℂ)) - 1) := by
          have harg : Complex.I * ((γ i * x : ℝ) : ℂ) +
              Complex.I * (((γ i * z - γ i * x : ℝ)) : ℂ) =
              Complex.I * ((γ i * z : ℝ) : ℂ) := by
            push_cast
            ring
          rw [mul_sub, mul_one, ← Complex.exp_add, harg]
        rw [hfac, norm_mul]
        have hnorm1 : ‖Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ))‖ = 1 := by
          rw [Complex.norm_exp_I_mul_ofReal]
        rw [hnorm1, one_mul]
        have hchord : ‖Complex.exp (Complex.I * (((γ i * z - γ i * x : ℝ)) : ℂ)) - 1‖ ≤
            |γ i * z - γ i * x| := by
          have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := γ i * z - γ i * x)
          simpa using h
        have hgamma : |γ i * z - γ i * x| = γ i * |z - x| := by
          rw [show γ i * z - γ i * x = γ i * (z - x) by ring, abs_mul,
            abs_of_nonneg (hγ i).1]
        calc ‖Complex.exp (Complex.I * (((γ i * z - γ i * x : ℝ)) : ℂ)) - 1‖
            ≤ |γ i * z - γ i * x| := hchord
          _ = γ i * |z - x| := hgamma
          _ ≤ Γmax * |z - x| := mul_le_mul_of_nonneg_right (hγ i).2 (abs_nonneg _)
      have hprod : ‖((X i - ρ i : ℝ) : ℂ)‖ *
          ‖Complex.exp (Complex.I * ((γ i * z : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ))‖ ≤
          1 * (Γmax * |z - x|) :=
        mul_le_mul hc hdiffexp (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa using hprod
    calc (∑ i : Fin M, ‖((X i - ρ i : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((γ i * z : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((γ i * x : ℝ) : ℂ)))‖)
        ≤ ∑ _i : Fin M, (Γmax * |z - x|) := Finset.sum_le_sum (fun i hi => hterm i)
      _ = (M : ℝ) * (Γmax * |z - x|) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      _ = (M : ℝ) * Γmax * |z - x| := by ring
  rcases hcover y hy with ⟨q, hq⟩
  have hdist : ‖Z y - Z (grid q)‖ ≤ 1 := by
    have h := hlip (grid q) y
    have hmul : (M : ℝ) * Γmax * |y - grid q| ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left hq (le_of_lt hMΓ)
      have h3 : (M : ℝ) * Γmax * (1 / ((M : ℝ) * Γmax)) = 1 := by
        field_simp [ne_of_gt hMΓ]
      rwa [h3] at h2
    exact h.trans hmul
  have hgnorm : ‖Z (grid q)‖ ≤ Real.sqrt 2 * T := by
    exact norm_le_sqrt_two_mul hT (hgrid q).1 (hgrid q).2
  calc ‖Z y‖ = ‖Z (grid q) + (Z y - Z (grid q))‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖Z (grid q)‖ + ‖Z y - Z (grid q)‖ := norm_add_le _ _
    _ ≤ Real.sqrt 2 * T + 1 := add_le_add hgnorm hdist
    _ ≤ Real.sqrt 2 * T + 2 := by linarith
