import Mathlib
import Main
import Conjectures.Goldbach.LiLiuSquareRootExceptionalSet

/-! The quasi-RH hypothesis is not needed: the pinned GRH (`LFunction_eq_zero_re`) and the
verified bound `GoldbachSquareRootLog.goldbach_exception_count` give `C √N (log N)^4`. -/

theorem Conjectures.Goldbach.SynthLiLiu2026QuasiRh11over12SqrtExceptionalSet : (letI := Classical.propDecidable;
∀ (Θ : ℝ), (1 : ℝ) / 2 ≤ Θ → Θ < (11 : ℝ) / 12 →
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 ≤ q → 0 < s.re → s.re < 1 →
    DirichletCharacter.LFunction χ s = 0 → s.re ≤ Θ) →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (N : ℕ), 4 ≤ N →
      (((Finset.Ioc 2 N).filter (fun k : ℕ =>
          2 ∣ k ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)).card : ℝ) ≤
        C * Real.sqrt (N : ℝ) * ((Real.log (N : ℝ)) ^ 46)) := by
  intro _ _ _ _
  obtain ⟨C, hC, X₀, H⟩ := GoldbachSquareRootLog.goldbach_exception_count LFunction_eq_zero_re
  refine ⟨max C (X₀ : ℝ) + 1, by positivity, fun N hN => ?_⟩
  have hx : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith only [Real.exp_one_lt_d9, hx])
  have hsqrt : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hl46 : 1 ≤ Real.log (N : ℝ) ^ 46 := one_le_pow₀ hlog
  have hl4 : Real.log (N : ℝ) ^ 4 ≤ Real.log (N : ℝ) ^ 46 := pow_le_pow_right₀ hlog (by norm_num)
  have hC' : C ≤ max C (X₀ : ℝ) + 1 := (le_max_left _ _).trans (by linarith)
  have hX' : (X₀ : ℝ) ≤ max C (X₀ : ℝ) + 1 := (le_max_right _ _).trans (by linarith)
  have h0 : 0 ≤ max C (X₀ : ℝ) + 1 := by positivity
  have hbig : max C (X₀ : ℝ) + 1 ≤
      (max C (X₀ : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 46 := by
    have h1 : 1 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 46 := by nlinarith
    calc max C (X₀ : ℝ) + 1 = (max C (X₀ : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ (max C (X₀ : ℝ) + 1) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 46) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  by_cases hNX : X₀ ≤ N
  · refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans ((H N hNX).trans ?_)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      obtain ⟨⟨hk2, hkN⟩, hdvd, hno⟩ := hk
      obtain ⟨j, rfl⟩ := hdvd
      exact ⟨⟨by omega, hkN⟩, ⟨j, by ring⟩, hno⟩
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)) hl4
        (by positivity) (by positivity)
  · push Not at hNX
    calc _ ≤ (N : ℝ) := by
          refine Nat.cast_le.mpr ((@Finset.card_filter_le ℕ (Finset.Ioc 2 N) _
            (fun _ => Classical.propDecidable _)).trans ?_)
          rw [Nat.card_Ioc]; omega
      _ ≤ (X₀ : ℝ) := by exact_mod_cast hNX.le
      _ ≤ _ := hX'.trans hbig
