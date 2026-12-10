import Mathlib

theorem Conjectures.Goldbach.AlpogeWangRamanujanNarrowToWideFareyHeight : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let height := fun (X : ℝ) (q : ℕ) (β : ℝ) => (q : ℝ)*(1+X*|β|)
    let row := fun (N d : ℕ) (α : ℝ) =>
      ∑ j ∈ Finset.Icc 1 (N/d), e ((d : ℝ)*(j : ℝ)*α)
    ∀ (X : ℝ) (q p : ℕ) (a b : ℤ) (β η : ℝ),
      2 ≤ X → 0 < q → 0 < p →
      (q : ℝ) ≤ Real.sqrt X → (p : ℝ) ≤ Real.sqrt X →
      a.natAbs.Coprime q → b.natAbs.Coprime p →
      (a : ℝ)/(q : ℝ)+β = (b : ℝ)/(p : ℝ)+η →
      |β| ≤ 2/((q : ℝ)*Real.sqrt X) →
      |η| ≤ 1/((p : ℝ)*Real.sqrt X) →
      height X q β ≤ 12*height X p η) := by
  classical
  dsimp only
  intro X q p a b β η hX hq hp hq_le hp_le haq hbp heq hβ hη
  have hX0 : 0 < X := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hsq_sq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hheight_nonneg : 0 ≤ (p : ℝ) * (1 + X * |η|) := by positivity
  by_cases hsame : a * (p : ℤ) = b * (q : ℤ)
  · have hqp : q = p := by
      have h1 : q ∣ a.natAbs * p := by
        have habs : a.natAbs * p = b.natAbs * q := by
          have := congrArg Int.natAbs hsame
          simpa [Int.natAbs_mul] using this
        rw [habs]
        exact dvd_mul_left q b.natAbs
      have h2 : p ∣ b.natAbs * q := by
        have habs : a.natAbs * p = b.natAbs * q := by
          have := congrArg Int.natAbs hsame
          simpa [Int.natAbs_mul] using this
        rw [← habs]
        exact dvd_mul_left p a.natAbs
      have hq_dvd_p : q ∣ p := haq.symm.dvd_of_dvd_mul_left h1
      have hp_dvd_q : p ∣ q := hbp.symm.dvd_of_dvd_mul_left h2
      exact Nat.dvd_antisymm hq_dvd_p hp_dvd_q
    subst hqp
    have hab : a = b := by
      have hpz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      exact mul_right_cancel₀ hpz hsame
    subst hab
    have hβη : β = η := by linarith
    subst hβη
    linarith
  · have hqβ : (q : ℝ) * (1 + X * |β|) ≤ 3 * Real.sqrt X := by
      have h1 : (q : ℝ) * X * |β| ≤ 2 * Real.sqrt X := by
        have hmul := mul_le_mul_of_nonneg_left hβ (show 0 ≤ (q : ℝ) * X by positivity)
        have hEq : (q : ℝ) * X * (2 / ((q : ℝ) * Real.sqrt X)) = 2 * Real.sqrt X := by
          field_simp [hq0.ne', hsq_pos.ne']
          linarith [hsq_sq]
        linarith
      linarith [show (q : ℝ) * (1 + X * |β|) = (q : ℝ) + (q : ℝ) * X * |β| by ring]
    by_cases hp_big : Real.sqrt X / 4 ≤ (p : ℝ)
    · have h1 : (p : ℝ) ≤ (p : ℝ) * (1 + X * |η|) := by
        have : 0 ≤ (p : ℝ) * X * |η| := by positivity
        linarith
      linarith
    · push Not at hp_big
      have hdiff_ge : 1 / ((q : ℝ) * (p : ℝ)) ≤ |η - β| := by
        have hsub : η - β = ((a * (p : ℤ) - b * (q : ℤ) : ℤ) : ℝ) / ((q : ℝ) * (p : ℝ)) := by
          push_cast
          field_simp [hq0.ne', hp0.ne']
          have hcross : (a : ℝ) * (p : ℝ) + β * ((q : ℝ) * (p : ℝ)) =
              (b : ℝ) * (q : ℝ) + η * ((q : ℝ) * (p : ℝ)) := by
            have := congrArg (fun t => t * ((q : ℝ) * (p : ℝ))) heq
            field_simp [hq0.ne', hp0.ne'] at this
            linarith
          linarith
        rw [hsub, abs_div, abs_of_pos (mul_pos hq0 hp0)]
        have hne : a * (p : ℤ) - b * (q : ℤ) ≠ 0 := sub_ne_zero.mpr hsame
        have hone : (1 : ℝ) ≤ |((a * (p : ℤ) - b * (q : ℤ) : ℤ) : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |a * (p : ℤ) - b * (q : ℤ)| := Int.one_le_abs hne
          exact_mod_cast h1
        exact div_le_div_of_nonneg_right hone (mul_pos hq0 hp0).le
      have hη_ge : 1 / (2 * (q : ℝ) * (p : ℝ)) ≤ |η| := by
        have htri : |η - β| ≤ |η| + |β| := abs_sub η β
        have h2 : 2 / ((q : ℝ) * Real.sqrt X) ≤ 1 / (2 * (q : ℝ) * (p : ℝ)) := by
          rw [div_le_div_iff₀ (mul_pos hq0 hsq_pos) (by positivity)]
          nlinarith
        have h3 : 1 / ((q : ℝ) * (p : ℝ)) - 1 / (2 * (q : ℝ) * (p : ℝ)) =
            1 / (2 * (q : ℝ) * (p : ℝ)) := by
          field_simp [hq0.ne', hp0.ne']
          ring
        linarith
      have hpXη : Real.sqrt X / 2 ≤ (p : ℝ) * X * |η| := by
        have h1 := mul_le_mul_of_nonneg_left hη_ge (show 0 ≤ (p : ℝ) * X by positivity)
        have hEq : (p : ℝ) * X * (1 / (2 * (q : ℝ) * (p : ℝ))) = X / (2 * (q : ℝ)) := by
          field_simp [hq0.ne', hp0.ne']
        have h2 : Real.sqrt X / 2 ≤ X / (2 * (q : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [hsq_sq]
        linarith
      have h12 : 6 * Real.sqrt X ≤ 12 * ((p : ℝ) * (1 + X * |η|)) := by
        linarith [show (p : ℝ) * (1 + X * |η|) = (p : ℝ) + (p : ℝ) * X * |η| by ring]
      linarith
