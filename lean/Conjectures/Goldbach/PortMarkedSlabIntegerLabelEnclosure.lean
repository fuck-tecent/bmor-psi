import Mathlib

theorem Conjectures.Goldbach.PortMarkedSlabIntegerLabelEnclosure : (by
  classical
  exact
    ∀ (denominator prime base step : ℕ),
      0 < denominator → 2 < prime → step ≤ 16 →
      let scale : ℕ := 10 ^ 10
      let numerator := scale * base * (16 * (prime - 1))
      let divisor := denominator * (16 * (prime - 1) - step)
      let roundedUp := numerator / divisor + if numerator % divisor = 0 then 0 else 1
      let label := ((base : ℝ) / denominator) / (1 - ((step : ℝ) / 16) / ((prime : ℝ) - 1))
      ((numerator / divisor : ℕ) : ℝ) ≤ (scale : ℝ) * label ∧
        (scale : ℝ) * label ≤ (roundedUp : ℝ)) := by
  intro denominator prime base step hden hprime hstep scale numerator divisor roundedUp label
  have hle : step ≤ 16 * (prime - 1) := by omega
  have hA : 0 < 16 * (prime - 1) - step := by omega
  have hDiv : 0 < divisor := by
    dsimp only [divisor]
    exact Nat.mul_pos hden hA
  have hDen : (denominator : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hprimeR : (2 : ℝ) < (prime : ℝ) := by exact_mod_cast hprime
  have hpm : ((prime - 1 : ℕ) : ℝ) = (prime : ℝ) - 1 := by
    have h1 : 1 ≤ prime := by omega
    rw [Nat.cast_sub h1]
    norm_num
  have hstepR : (step : ℝ) ≤ 16 := by exact_mod_cast hstep
  have hsub : ((16 * (prime - 1) - step : ℕ) : ℝ) =
      16 * ((prime : ℝ) - 1) - (step : ℝ) := by
    rw [Nat.cast_sub hle]
    push_cast
    rw [hpm]
  have hslab : 1 - ((step : ℝ) / 16) / ((prime : ℝ) - 1) =
      (16 * ((prime : ℝ) - 1) - step) / (16 * ((prime : ℝ) - 1)) := by
    have hp : (prime : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp]
  have hsubNe : 16 * ((prime : ℝ) - 1) - (step : ℝ) ≠ 0 := by
    have hc : (0 : ℝ) < ((16 * (prime - 1) - step : ℕ) : ℝ) := by exact_mod_cast hA
    rw [hsub] at hc
    linarith
  have hnotOne : 1 - ((step : ℝ) / 16) / ((prime : ℝ) - 1) ≠ 0 := by
    rw [hslab]
    exact div_ne_zero hsubNe (mul_ne_zero (by norm_num) (by linarith))
  have key : (scale : ℝ) * label = (numerator : ℝ) / (divisor : ℝ) := by
    dsimp only [scale, numerator, divisor, label]
    push_cast
    rw [hpm, hsub, hslab]
    field_simp [hDen, hsubNe]
  constructor
  · rw [key]
    exact Nat.cast_div_le
  · rw [key]
    have hlt : numerator % divisor < divisor := Nat.mod_lt _ hDiv
    have hdm : divisor * (numerator / divisor) + numerator % divisor = numerator :=
      Nat.div_add_mod numerator divisor
    have hcast : (numerator : ℝ) =
        (divisor : ℝ) * ((numerator / divisor : ℕ) : ℝ) + ((numerator % divisor : ℕ) : ℝ) := by
      have h := congrArg (fun x : ℕ => (x : ℝ)) hdm
      push_cast at h
      linarith
    have hfrac : (numerator : ℝ) / (divisor : ℝ) =
        ((numerator / divisor : ℕ) : ℝ) + ((numerator % divisor : ℕ) : ℝ) / (divisor : ℝ) := by
      rw [hcast]
      field_simp
    rw [hfrac]
    have hrem : ((numerator % divisor : ℕ) : ℝ) / (divisor : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hDiv)]
      exact_mod_cast hlt
    by_cases hmod : numerator % divisor = 0
    · have hz : ((numerator % divisor : ℕ) : ℝ) = 0 := by rw [hmod]; norm_num
      rw [hz, zero_div]
      dsimp only [roundedUp]
      rw [if_pos hmod]
      push_cast
      linarith
    · dsimp only [roundedUp]
      rw [if_neg hmod]
      push_cast
      linarith
