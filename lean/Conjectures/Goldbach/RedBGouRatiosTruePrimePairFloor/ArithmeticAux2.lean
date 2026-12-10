import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ArithmeticAux1

/-!
Helpers for the family ARITHMETIC, part 2: termwise integration of the product of the two prime
sums (`Schi_eq_tsum`).
-/

namespace GouB2

open ArithmeticFunction

/-- The majorant `Λ(m) exp(-20 m / N)` of the terms of `Psi`. -/
noncomputable def uterm (N m : ℕ) : ℝ := vonMangoldt m * Real.exp (20 * (-((m : ℝ) / (N : ℝ))))

theorem uterm_nonneg (N m : ℕ) : 0 ≤ uterm N m :=
  mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le

theorem vonMangoldt_le_self (m : ℕ) : vonMangoldt m ≤ (m : ℝ) :=
  vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg m))

theorem summable_uterm (N : ℕ) (hN : 1 ≤ N) : Summable (uterm N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set r : ℝ := Real.exp (-(20 / (N : ℝ))) with hr
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    have : 0 < 20 / (N : ℝ) := by positivity
    linarith
  have hsum := summable_pow_mul_geometric_of_norm_lt_one 1 hr1
  refine Summable.of_nonneg_of_le (uterm_nonneg N) (fun m => ?_) hsum
  have hexp : Real.exp (20 * (-((m : ℝ) / (N : ℝ)))) = r ^ m := by
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    ring
  unfold uterm
  rw [hexp, pow_one]
  exact mul_le_mul_of_nonneg_right (vonMangoldt_le_self m) (pow_nonneg (Real.exp_pos _).le m)

theorem norm_psi_term_le {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (ξ : ℝ) (m : ℕ) :
    ‖((vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) *
        Complex.exp (-(cxi ξ / (N : ℂ) * (m : ℂ)))‖ ≤ uterm N m := by
  have h1 : -(cxi ξ / (N : ℂ) * (m : ℂ)) = cxi ξ * ((-((m : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, h1,
    norm_exp_cxi_mul]
  unfold uterm
  calc vonMangoldt m * ‖χ (m : ZMod q)‖ * Real.exp (20 * (-((m : ℝ) / (N : ℝ))))
      ≤ vonMangoldt m * 1 * Real.exp (20 * (-((m : ℝ) / (N : ℝ)))) := by
        gcongr
        exact χ.norm_le_one _
    _ = vonMangoldt m * Real.exp (20 * (-((m : ℝ) / (N : ℝ)))) := by ring

theorem continuous_cxi : Continuous cxi := by
  unfold cxi
  exact continuous_const.sub
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

set_option maxHeartbeats 1000000 in
theorem Schi_eq_tsum_aux {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun p : ℕ × ℕ =>
        ((vonMangoldt p.1 : ℝ) : ℂ) * χ (p.1 : ZMod q) *
          (((vonMangoldt p.2 : ℝ) : ℂ) * (star χ) (p.2 : ZMod q)) *
          wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)))
      (Schi χ N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hu := summable_uterm N hN
  -- the terms of the two series
  set a : ℝ → ℕ → ℂ := fun ξ m => ((vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) *
    Complex.exp (-(cxi ξ / (N : ℂ) * (m : ℂ))) with ha
  set b : ℝ → ℕ → ℂ := fun ξ m => ((vonMangoldt m : ℝ) : ℂ) * (star χ) (m : ZMod q) *
    Complex.exp (-(cxi ξ / (N : ℂ) * (m : ℂ))) with hb
  have ha_le : ∀ ξ m, ‖a ξ m‖ ≤ uterm N m := fun ξ m => norm_psi_term_le χ N ξ m
  have hb_le : ∀ ξ m, ‖b ξ m‖ ≤ uterm N m := fun ξ m => norm_psi_term_le (star χ) N ξ m
  have ha_sn : ∀ ξ, Summable fun m => ‖a ξ m‖ := fun ξ =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (ha_le ξ) hu
  have hb_sn : ∀ ξ, Summable fun m => ‖b ξ m‖ := fun ξ =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb_le ξ) hu
  have ha_hs : ∀ ξ, HasSum (a ξ) (Psi χ (cxi ξ / (N : ℂ))) := fun ξ =>
    (ha_sn ξ).of_norm.hasSum
  have hb_hs : ∀ ξ, HasSum (b ξ) (Psi (star χ) (cxi ξ / (N : ℂ))) := fun ξ =>
    (hb_sn ξ).of_norm.hasSum
  set F : ℕ × ℕ → ℝ → ℂ := fun p ξ =>
    ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (a ξ p.1 * b ξ p.2) with hF
  have hT : Continuous fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)
  have hcont_a : ∀ m, Continuous fun ξ => a ξ m := fun m =>
    continuous_const.mul (Complex.continuous_exp.comp
      (((continuous_cxi.div_const _).mul continuous_const).neg))
  have hcont_b : ∀ m, Continuous fun ξ => b ξ m := fun m =>
    continuous_const.mul (Complex.continuous_exp.comp
      (((continuous_cxi.div_const _).mul continuous_const).neg))
  have hcontF : ∀ p, Continuous (F p) := fun p =>
    (hT.mul (Complex.continuous_exp.comp continuous_cxi)).mul ((hcont_a p.1).mul (hcont_b p.2))
  have key : HasSum (fun p : ℕ × ℕ => ∫ ξ in (-1 : ℝ)..1, F p ξ)
      (∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
        (Psi χ (cxi ξ / (N : ℂ)) * Psi (star χ) (cxi ξ / (N : ℂ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ => Real.exp 20 * (uterm N p.1 * uterm N p.2)) ?_ ?_ ?_ ?_ ?_
    · exact fun p => (hcontF p).aestronglyMeasurable
    · intro p
      refine Filter.Eventually.of_forall fun ξ hξ => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hξ
      have h0 : 0 ≤ 1 - |ξ| := by
        have := abs_le.mpr ⟨hξ.1.le, hξ.2⟩
        linarith
      have h1 : 1 - |ξ| ≤ 1 := by
        have := abs_nonneg ξ
        linarith
      have hE0 : ‖Complex.exp (cxi ξ)‖ = Real.exp 20 := by
        have := norm_exp_cxi_mul ξ 1
        simpa using this
      rw [hF]
      simp only
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, hE0]
      calc (1 - |ξ|) * Real.exp 20 * (‖a ξ p.1‖ * ‖b ξ p.2‖)
          ≤ 1 * Real.exp 20 * (uterm N p.1 * uterm N p.2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
              (mul_le_mul (ha_le ξ p.1) (hb_le ξ p.2) (norm_nonneg _) (uterm_nonneg _ _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg zero_le_one (Real.exp_pos _).le)
        _ = Real.exp 20 * (uterm N p.1 * uterm N p.2) := by ring
    · refine Filter.Eventually.of_forall fun ξ _ => ?_
      exact (hu.mul_of_nonneg hu (uterm_nonneg N) (uterm_nonneg N)).mul_left _
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun ξ _ => ?_
      exact ((ha_hs ξ).mul (hb_hs ξ)
        (summable_mul_of_summable_norm (ha_sn ξ) (hb_sn ξ))).mul_left _
  have hint : ∀ p : ℕ × ℕ, ∫ ξ in (-1 : ℝ)..1, F p ξ =
      ((vonMangoldt p.1 : ℝ) : ℂ) * χ (p.1 : ZMod q) *
          (((vonMangoldt p.2 : ℝ) : ℂ) * (star χ) (p.2 : ZMod q)) *
          wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)) := by
    intro p
    unfold wt
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    have hE : Complex.exp (cxi ξ * (1 - ((((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
        Complex.exp (cxi ξ) * Complex.exp (-(cxi ξ / (N : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(cxi ξ / (N : ℂ) * (p.2 : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    simp only [hF, ha, hb]
    rw [hE]
    ring
  have hfun : (fun p : ℕ × ℕ => ∫ ξ in (-1 : ℝ)..1, F p ξ) = fun p : ℕ × ℕ =>
      ((vonMangoldt p.1 : ℝ) : ℂ) * χ (p.1 : ZMod q) *
          (((vonMangoldt p.2 : ℝ) : ℂ) * (star χ) (p.2 : ZMod q)) *
          wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)) := funext hint
  rw [hfun] at key
  exact key

end GouB2
