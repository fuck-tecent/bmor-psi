import Mathlib

open MeasureTheory

theorem Conjectures.TriangleLogSaving.D04a : (∀ (f : ℕ → ℝ) (X : ℕ), 3 ≤ X →
 let B := ∑ j ∈ Finset.Icc X (X^2), (f j)^2 / (j : ℝ)^3
 let I := ∫ t in (X : ℝ)..((X : ℝ)^2 + 1), (f ⌊t⌋₊)^2 / t^3
 B / 8 ≤ I ∧ I ≤ B) := by
  intro f X hX
  let g := fun t : ℝ => (f ⌊t⌋₊)^2 / t^3
  let c := fun j : ℕ => (f j)^2 / (j:ℝ)^3
  have step : ∀ j : ℕ, X ≤ j →
      IntervalIntegrable g volume j ((j:ℝ)+1) ∧
      c j / 8 ≤ (∫ t in (j:ℝ)..((j:ℝ)+1), g t) ∧
      (∫ t in (j:ℝ)..((j:ℝ)+1), g t) ≤ c j := by
    intro j hj
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hj0 : (0:ℝ) < j := by linarith
    have hab : (j:ℝ) ≤ j+1 := by linarith
    have hcont : ContinuousOn (fun t : ℝ => (f j)^2 / t^3) (Set.uIcc (j:ℝ) (j+1)) := by
      rw [Set.uIcc_of_le hab]
      apply continuousOn_const.div (continuousOn_id.pow 3)
      intro t ht
      exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hj0 ht.1))
    have hint : IntervalIntegrable g volume j ((j:ℝ)+1) := by
      apply hcont.intervalIntegrable.congr_ae
      rw [Set.uIoc_of_le hab]
      have ne : ∀ᵐ t : ℝ ∂volume, t ≠ (j:ℝ)+1 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ne] with t ht hn
      have hh := Nat.floor_eq_iff (hj0.trans ht.1).le |>.mpr
        (show (j:ℝ) ≤ t ∧ t < j+1 from ⟨ht.1.le, lt_of_le_of_ne ht.2 hn⟩)
      simp only [g, hh]
    have cmp : ∀ t ∈ Set.Ioo (j:ℝ) (j+1), c j / 8 ≤ g t ∧ g t ≤ c j := by
      intro t ht
      have h₁ := ht.1
      have h₂ := ht.2
      have h₃ : t ≤ 2 * (j:ℝ) := by linarith
      have hh : ⌊t⌋₊ = j := (Nat.floor_eq_iff (hj0.trans h₁).le).mpr ⟨h₁.le,h₂⟩
      unfold g c
      rw [hh, show (f j)^2 / (j:ℝ)^3 / 8 = (f j)^2 / (2 * (j:ℝ))^3 by ring]
      constructor
      · exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (hj0.trans h₁) 3)
          (pow_le_pow_left₀ (hj0.trans h₁).le h₃ 3)
      · exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hj0 3)
          (pow_le_pow_left₀ hj0.le h₁.le 3)
    refine ⟨hint, ?_, ?_⟩
    · have hh := intervalIntegral.integral_mono_on_of_le_Ioo hab
        (f := fun _ => c j / 8) intervalIntegrable_const hint (fun t ht => (cmp t ht).1)
      simpa [intervalIntegral.integral_const] using hh
    · have hh := intervalIntegral.integral_mono_on_of_le_Ioo hab
        (g := fun _ => c j) hint intervalIntegrable_const (fun t ht => (cmp t ht).2)
      simpa [intervalIntegral.integral_const] using hh
  have hx : X ≤ X^2+1 := by nlinarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := g) (μ := volume)
    (a := fun j : ℕ => (j:ℝ)) hx (fun j hj => by
      push_cast
      exact (step j hj.1).1)
  push_cast at hsum
  have hs : Finset.Icc X (X^2) = Finset.Ico X (X^2 + 1) := by
    ext j
    simp
  change (∑ j ∈ Finset.Icc X (X^2), c j) / 8 ≤ (∫ t in (X:ℝ)..((X:ℝ)^2+1), g t) ∧
    (∫ t in (X:ℝ)..((X:ℝ)^2+1), g t) ≤ ∑ j ∈ Finset.Icc X (X^2), c j
  rw [hs, ← hsum, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun j hj => (step j (Finset.mem_Ico.mp hj).1).2.1,
    Finset.sum_le_sum fun j hj => (step j (Finset.mem_Ico.mp hj).1).2.2⟩
