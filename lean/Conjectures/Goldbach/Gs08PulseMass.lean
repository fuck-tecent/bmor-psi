import Mathlib

theorem Conjectures.Goldbach.Gs08PulseMass : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ d : ℝ, 0 < d → d < 1/2 → ∀ a ∈ Set.Ico (0:ℝ) 1, ∀ p : ℕ, 0 < p → (∫ t in (Set.Icc (0:ℝ) 1), I p a d t) = 2*d) := by
  classical
  intro H I d hd hd' a _ p hp
  let f := fun x : ℝ => if ∃ z : ℤ, |x - z| ≤ d then (1 : ℝ) else 0
  have per : Function.Periodic f 1 := by
    intro x
    have e : (∃ z : ℤ, |x + 1 - z| ≤ d) ↔ ∃ z : ℤ, |x - z| ≤ d := by
      constructor
      · rintro ⟨z,h⟩
        refine ⟨z-1, ?_⟩
        push_cast
        rwa [show x - ((z : ℝ) - 1) = x + 1 - z by ring]
      · rintro ⟨z,h⟩
        refine ⟨z+1, ?_⟩
        push_cast
        rwa [show x + 1 - ((z : ℝ) + 1) = x - z by ring]
    simp only [f, e]
  have mass : (∫ x in (-1/2 : ℝ)..(-1/2 + 1), f x) = 2*d := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have sub : Set.Icc (-d) d ⊆ Set.Ioc (-1/2) (-1/2 + 1) := by
      rintro x ⟨h,k⟩
      constructor <;> linarith
    calc
      _ = ∫ x in Set.Ioc (-1/2 : ℝ) (-1/2 + 1),
          (Set.Icc (-d) d).indicator (fun _ => (1 : ℝ)) x := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        rintro x ⟨hx,hy⟩
        have e : (∃ z : ℤ, |x - z| ≤ d) ↔ x ∈ Set.Icc (-d) d := by
          constructor
          · rintro ⟨z,h⟩
            obtain ⟨u,v⟩ := abs_le.mp h
            have l : (-1 : ℝ) < z := by linarith
            have r : (z : ℝ) < 1 := by linarith
            have l' : (-1 : ℤ) < z := by exact_mod_cast l
            have r' : z < 1 := by exact_mod_cast r
            have : z = 0 := by omega
            subst z
            simpa using abs_le.mp h
          · intro h
            exact ⟨0, by simpa using abs_le.mpr (show -d ≤ x ∧ x ≤ d from h)⟩
        simp only [f, Set.indicator, e]
      _ = _ := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_self_of_subset_right sub, MeasureTheory.setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
  have hi := per.intervalIntegrable one_ne_zero
    (intervalIntegral.intervalIntegrable_of_integral_ne_zero (mass.trans_ne (by positivity)))
  have hP : (p : ℝ) ≠ 0 := by positivity
  change (∫ t in Set.Icc (0:ℝ) 1, f (p*t-a)) = 2*d
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left (fun x => f (x-a)) hP,
    mul_zero, mul_one, intervalIntegral.integral_comp_sub_right f,
    show (p:ℝ) - a = 0 - a + (p:ℤ) • (1:ℝ) by simp [zsmul_eq_mul]; ring,
    per.intervalIntegral_add_zsmul_eq _ _ hi, per.intervalIntegral_add_eq _ (-1/2),
    mass, smul_eq_mul, zsmul_eq_mul, Int.cast_natCast, inv_mul_cancel_left₀ hP]
