import Mathlib
open MeasureTheory Set

private theorem pulseMass (a d : ℝ) (hd : 0 < d) (hu : d < 1/2)
    (p : ℕ) (hp : 0 < p) : by
      classical
      exact (∫ t in Icc (0:ℝ) 1, if ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d then (1:ℝ) else 0) = 2*d := by
  classical
  let f := fun x : ℝ => if ∃ z : ℤ, |x-a-z| ≤ d then (1:ℝ) else 0
  have per : Function.Periodic f 1 := by
    intro x
    have e : (∃ z : ℤ, |x+1-a-z| ≤ d) ↔ ∃ z : ℤ, |x-a-z| ≤ d := by
      constructor
      · rintro ⟨z,h⟩
        exact ⟨z-1, by push_cast; convert h using 2; ring⟩
      · rintro ⟨z,h⟩
        exact ⟨z+1, by push_cast; convert h using 2; ring⟩
    simp only [f, e]
  have one : (∫ x in (0:ℝ)..1, f x) = 2*d := by
    have e := per.intervalIntegral_add_eq 0 (a-1/2)
    rw [zero_add] at e
    rw [e, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    have sub : Icc (a-d) (a+d) ⊆ Icc (a-1/2) (a-1/2+1) :=
      Icc_subset_Icc (by linarith) (by linarith)
    trans ∫ x in Icc (a-1/2) (a-1/2+1), (Icc (a-d) (a+d)).indicator (fun _ => (1:ℝ)) x
    · apply setIntegral_congr_fun measurableSet_Icc
      rintro x ⟨hl,hr⟩
      have iff : (∃ z : ℤ, |x-a-z| ≤ d) ↔ x ∈ Icc (a-d) (a+d) := by
        constructor
        · rintro ⟨z,h⟩
          obtain ⟨h₁,h₂⟩ := abs_le.mp h
          have l : (-1:ℤ) < z := by exact_mod_cast (show (-1:ℝ) < z by linarith)
          have r : z < (1:ℤ) := by exact_mod_cast (show (z:ℝ) < 1 by linarith)
          have : z = 0 := by omega
          subst z
          norm_num at h₁ h₂
          constructor <;> linarith
        · rintro ⟨h₁,h₂⟩
          exact ⟨0, by rw [Int.cast_zero, sub_zero, abs_le]; constructor <;> linarith⟩
      simp only [f, iff, indicator]
    · rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr sub,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (show (∫ x in (0:ℝ)..1, f x) ≠ 0 by rw [one]; positivity)
  have many := per.intervalIntegral_add_zsmul_eq (p:ℤ) 0
    (per.intervalIntegrable₀ one_ne_zero hi)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one, one] at many
  have hn : (p:ℝ) ≠ 0 := by positivity
  change (∫ t in Icc (0:ℝ) 1, f (p*t)) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f hn, mul_zero, mul_one, many, smul_eq_mul,
    inv_mul_cancel_left₀ hn]

theorem Conjectures.Goldbach.Gs08LoadMean : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ S : Finset ℕ, ∀ a : ℕ → ℝ, ∀ d : ℝ, let X := fun t : ℝ => ∑ p ∈ S, I p (a p) d t; (∀ p ∈ S, 0 < p ∧ a p ∈ Set.Ico (0:ℝ) 1) → 0 < d → d < 1/2 → (∫ t in (Set.Icc (0:ℝ) 1), X t) = 2*d*S.card) := by
  classical
  intro H I S a d X h hd hu
  have mass (p : ℕ) (hp : p ∈ S) :
      (∫ t in Icc (0:ℝ) 1, I p (a p) d t) = 2*d :=
    pulseMass (a p) d hd hu p (h p hp).1
  have hi (p : ℕ) (hp : p ∈ S) : IntegrableOn (I p (a p) d) (Icc (0:ℝ) 1) := by
    by_contra hn
    have e := mass p hp
    rw [integral_undef hn] at e
    linarith
  unfold X
  rw [integral_finsetSum S hi, Finset.sum_congr rfl mass, Finset.sum_const,
    nsmul_eq_mul, mul_comm]
