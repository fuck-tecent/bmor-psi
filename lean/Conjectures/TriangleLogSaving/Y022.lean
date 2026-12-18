import Mathlib

private lemma integral_cos_two_pi_int_mul (m : ℤ) (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * t) = 0 := by
  set c : ℝ := 2 * Real.pi * (m : ℝ) with hc_def
  have hc : c ≠ 0 := by
    rw [hc_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => Real.sin (c * x) / c) (Real.cos (c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => c * x) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * t) * c) t :=
      (Real.hasDerivAt_sin (c * t)).comp t h1
    have h3 := h2.div_const c
    rwa [mul_div_cancel_right₀ _ hc] at h3
  have hint : IntervalIntegrable (fun t : ℝ => Real.cos (c * t)) MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have h1 : Real.sin (c * 1) = 0 := by
    have heq : c * 1 = ((2 * m : ℤ) : ℝ) * Real.pi := by
      rw [hc_def]
      push_cast
      ring
    rw [heq, Real.sin_int_mul_pi]
  have h0 : Real.sin (c * 0) = 0 := by
    simp
  rw [hmain, h1, h0]
  simp

theorem Conjectures.TriangleLogSaving.Y022 : (∀ B : ℕ, 1 ≤ B →
  let f : Fin B → ℝ → ℝ := fun k x =>
    Real.sqrt 2 * Real.cos (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * x)
  (∑ k : Fin B, ∫ t in (0 : ℝ)..1, (f k t) ^ 2) = (B : ℝ) ∧
  (∫ t in (0 : ℝ)..1, (∑ k : Fin B, f k t) ^ 2) = (B : ℝ) ∧
  (∀ t0 : ℝ, ∃ t : ℝ, (B : ℝ) * Real.sqrt 2 ≤ ∑ k : Fin B, f k (t + t0))) := by
  intro B _ f
  have hcont_f : ∀ k : Fin B, Continuous (f k) := by
    intro k
    exact continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hdiag : ∀ k : Fin B, ∫ t in (0 : ℝ)..1, (f k t) ^ 2 = 1 := by
    intro k
    have hpt : ∀ t : ℝ,
        (f k t) ^ 2 =
          1 + Real.cos (2 * Real.pi * (((2 : ℤ) ^ ((k : ℕ) + 1) : ℤ) : ℝ) * t) := by
      intro t
      dsimp [f]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hcos := Real.cos_two_mul (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * t)
      have harg : 2 * (2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * t) =
          2 * Real.pi * (((2 : ℤ) ^ ((k : ℕ) + 1) : ℤ) : ℝ) * t := by
        push_cast
        ring
      rw [harg] at hcos
      linarith
    simp_rw [hpt]
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable
        (fun t : ℝ => Real.cos (2 * Real.pi * (((2 : ℤ) ^ ((k : ℕ) + 1) : ℤ) : ℝ) * t))
        MeasureTheory.volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hint1 hint2]
    have hm : (2 : ℤ) ^ ((k : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [integral_cos_two_pi_int_mul _ hm]
    simp
  have hoff : ∀ j k : Fin B, j ≠ k → ∫ t in (0 : ℝ)..1, f j t * f k t = 0 := by
    intro j k hjk
    set m₁ : ℤ := (2 : ℤ) ^ (j : ℕ) + (2 : ℤ) ^ (k : ℕ)
    set m₂ : ℤ := (2 : ℤ) ^ (j : ℕ) - (2 : ℤ) ^ (k : ℕ)
    have hpt : ∀ t : ℝ,
        f j t * f k t =
          Real.cos (2 * Real.pi * (m₁ : ℝ) * t) + Real.cos (2 * Real.pi * (m₂ : ℝ) * t) := by
      intro t
      dsimp [f]
      set x : ℝ := 2 * Real.pi * ((2 : ℝ) ^ (j : ℕ)) * t
      set y : ℝ := 2 * Real.pi * ((2 : ℝ) ^ (k : ℕ)) * t
      have hsq : Real.sqrt 2 * Real.cos x * (Real.sqrt 2 * Real.cos y) =
          2 * (Real.cos x * Real.cos y) := by
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc Real.sqrt 2 * Real.cos x * (Real.sqrt 2 * Real.cos y)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos x * Real.cos y) := by ring
          _ = 2 * (Real.cos x * Real.cos y) := by rw [hs]
      rw [hsq]
      have hadd := Real.cos_add x y
      have hsub := Real.cos_sub x y
      have hxpy : x + y = 2 * Real.pi * (m₁ : ℝ) * t := by
        simp only [x, y, m₁]
        push_cast
        ring
      have hxmy : x - y = 2 * Real.pi * (m₂ : ℝ) * t := by
        simp only [x, y, m₂]
        push_cast
        ring
      rw [hxpy] at hadd
      rw [hxmy] at hsub
      linarith
    simp_rw [hpt]
    have hint1 : IntervalIntegrable (fun t : ℝ => Real.cos (2 * Real.pi * (m₁ : ℝ) * t))
        MeasureTheory.volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ => Real.cos (2 * Real.pi * (m₂ : ℝ) * t))
        MeasureTheory.volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hint1 hint2]
    have hm1 : m₁ ≠ 0 := by
      have hpos1 : (0 : ℤ) < (2 : ℤ) ^ (j : ℕ) := by positivity
      have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (k : ℕ) := by positivity
      linarith
    have hm2 : m₂ ≠ 0 := by
      intro hzero
      have heq_int : (2 : ℤ) ^ (j : ℕ) = (2 : ℤ) ^ (k : ℕ) := sub_eq_zero.mp hzero
      have heq_nat : (2 : ℕ) ^ (j : ℕ) = (2 : ℕ) ^ (k : ℕ) := by
        exact_mod_cast heq_int
      have hval : (j : ℕ) = (k : ℕ) := Nat.pow_right_injective (by norm_num : 1 < 2) heq_nat
      exact hjk (Fin.ext hval)
    rw [integral_cos_two_pi_int_mul m₁ hm1, integral_cos_two_pi_int_mul m₂ hm2, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp [hdiag]
  · have hexpand : ∀ t : ℝ, (∑ k : Fin B, f k t) ^ 2 =
        ∑ j : Fin B, ∑ k : Fin B, f j t * f k t := by
      intro t
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ j : Fin B,
          ∫ t in (0 : ℝ)..1, ∑ k : Fin B, f j t * f k t = 1 := by
        intro j
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.sum_eq_single j]
          · simp_rw [← sq]
            exact hdiag j
          · intro k _ hkj
            exact hoff j k hkj.symm
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        · intro k _
          exact ((hcont_f j).mul (hcont_f k)).intervalIntegrable 0 1
      simp [hinner]
    · intro j _
      have hsum_int : IntervalIntegrable (∑ k : Fin B, fun t => f j t * f k t)
          MeasureTheory.volume 0 1 :=
        IntervalIntegrable.sum Finset.univ fun k _ =>
          ((hcont_f j).mul (hcont_f k)).intervalIntegrable 0 1
      convert hsum_int using 1
      ext t
      simp
  · intro t0
    refine ⟨-t0, ?_⟩
    have hterm : ∀ k : Fin B, f k 0 = Real.sqrt 2 := by
      intro k
      dsimp [f]
      simp
    simp [hterm]
