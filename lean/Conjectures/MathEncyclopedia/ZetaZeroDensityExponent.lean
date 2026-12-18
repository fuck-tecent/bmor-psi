import Mathlib
import Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis
import Conjectures.Goldbach.ZetaZeroCountExplicit

-- Generalized RH from dududuguo (c8ffa5c86d7152e6a7ed85783b2e17c7b7c7265c).
-- Explicit zero count from lokinko (95e6a12b38ad50f4ab7d1b22ef41cff1a7f82ee6).
-- Both results are imported from the verified project modules.

/- Use the zero count at twice the requested height, so the estimate valid
   for heights at least 3 also covers the full interval 2 ≤ T < 3. -/
private theorem bee_density_bound {ε T N : ℝ} (hε : 0 < ε) (hT : 2 ≤ T)
    (hb : |N - (((2*T) / (2 * Real.pi)) * Real.log ((2*T) / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
        0.2 * Real.log (2*T) + 5) :
    N ≤ (2 / ε + 2 / ε + 6) * T ^ (1 + ε) := by
  have hp : 0 < T := by linarith
  have h1 : 1 ≤ T := by linarith
  have hw : 1 ≤ T ^ ε := Real.one_le_rpow h1 hε.le
  have htw : 1 ≤ T * T ^ ε := one_le_mul_of_one_le_of_one_le h1 hw
  have hlog : Real.log (2*T) ≤ (2 / ε) * T ^ ε := by
    rw [Real.log_mul (by norm_num) hp.ne']
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
    have h' := Real.log_le_rpow_div hp.le hε
    rw [show (2 / ε) * T ^ ε = 2 * (T ^ ε / ε) by ring]
    linarith
  have h2 : 0 < 2 * Real.pi := by positivity
  have hden : 1 ≤ 2 * Real.pi * Real.exp 1 := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) he
  have ha : 2*T / (2*Real.pi) ≤ T := by
    rw [div_le_iff₀ h2]
    nlinarith [mul_nonneg hp.le (show 0 ≤ Real.pi - 1 by linarith [Real.pi_gt_three])]
  have hb' : Real.log (2*T / (2*Real.pi*Real.exp 1)) ≤ (2 / ε) * T ^ ε :=
    (Real.log_le_log (by positivity) (div_le_self (by positivity) hden)).trans hlog
  have hc := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2*T / (2*Real.pi) by positivity)
  have hd := mul_le_mul_of_nonneg_right ha (show 0 ≤ (2 / ε) * T ^ ε by positivity)
  have he := mul_le_mul_of_nonneg_right (show (0.2 : ℝ) ≤ T by linarith)
    (show 0 ≤ (2 / ε) * T ^ ε by positivity)
  rw [Real.rpow_add hp, Real.rpow_one]
  linarith only [(abs_le.mp hb).2, hc, hd, he, hlog, htw]

private theorem bee_density_from_zero_count
    (grh : (by
  classical
  exact
    let trivialZeros : ∀ {q : ℕ}, DirichletCharacter ℂ q → Set ℤ := fun {q : ℕ} (χ : DirichletCharacter ℂ q) => if q = 1 then {-2 * (n + 1) | (n : ℕ) } else if χ.Odd then { -2 * n - 1 | (n : ℕ) } else { - 2 * n | (n : ℕ) }
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
        (hs_nontrivial : s ∉ Int.cast '' trivialZeros χ), s.re = 1 / 2))
    (count : (∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) -
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
        0.2 * Real.log T + 5)) : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1/2 ≤ σ → σ ≤ 1 → 2 ≤ T →
     ((∑ᶠ s ∈ {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}, analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε)) := by
  classical
  intro ε hε
  refine ⟨2 / ε + 2 / ε + 6, by positivity, ?_⟩
  intro σ T hσ _ hT
  have hp : 0 < T := by linarith
  let S := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  let f := S.indicator (fun z => analyticOrderNatAt riemannZeta z)
  rw [finsum_mem_def]
  change ((∑ᶠ s, f s : ℕ) : ℝ) ≤ _
  -- All nonzero contributions are on the critical line, including multiplicity.
  have hsupp (s : ℂ) (hs : f s ≠ 0) :
      σ ≤ s.re ∧ s.re = 1/2 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0 := by
    have hmem : s ∈ S := by
      by_contra h
      exact hs (Set.indicator_of_notMem h _)
    have ha : analyticOrderNatAt riemannZeta s ≠ 0 := by
      simpa only [f, Set.indicator_of_mem hmem] using hs
    have hz := apply_eq_zero_of_analyticOrderNatAt_ne_zero ha
    refine ⟨hmem.1, ?_, hmem.2.2.1, hmem.2.2.2, hz⟩
    apply grh 1 1 DirichletCharacter.isPrimitive_one_level_one s
    · rwa [DirichletCharacter.LFunction_modOne_eq]
    · rintro ⟨k, _, hk⟩
      have hi := hmem.2.2.1
      rw [← hk] at hi
      simpa using hi
  rcases hσ.eq_or_lt with heq | hgt
  · obtain ⟨Z, hZ, hb⟩ := count (2*T) (by linarith)
    have hs : Function.support f ⊆ (Z : Set ℂ) := by
      intro s hs
      obtain ⟨_, hr, hi, ht, hz⟩ := hsupp s hs
      exact (hZ s).mpr ⟨by linarith, by linarith, hi, by linarith, hz⟩
    have hsum : (∑ᶠ s, f s) ≤ ∑ s ∈ Z, analyticOrderNatAt riemannZeta s := by
      rw [finsum_eq_sum_of_support_subset _ hs]
      apply Finset.sum_le_sum
      intro s _
      by_cases hm : s ∈ S
      · exact (Set.indicator_of_mem hm _).le
      · simp [f, hm]
    rw [show 2 * (1 - σ) + ε = 1 + ε by linarith]
    exact (Nat.cast_le.mpr hsum).trans (bee_density_bound hε hT hb)
  · have hz : f = 0 := by
      funext s
      change f s = 0
      by_contra hn
      obtain ⟨hs, hr, _⟩ := hsupp s hn
      linarith
    rw [hz]
    simp only [Pi.zero_apply, finsum_zero, Nat.cast_zero]
    positivity

theorem Conjectures.MathEncyclopedia.ZetaZeroDensityExponent : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1/2 ≤ σ → σ ≤ 1 → 2 ≤ T →
     ((∑ᶠ s ∈ {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}, analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε)) := by
  exact bee_density_from_zero_count Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis Conjectures.Goldbach.ZetaZeroCountExplicit
