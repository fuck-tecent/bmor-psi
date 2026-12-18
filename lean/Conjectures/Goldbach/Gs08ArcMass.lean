import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith

open MeasureTheory

theorem Conjectures.Goldbach.Gs08ArcMass : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ d : ℝ, 0 < d → d < 1/2 → ∀ a ∈ Set.Ico (0:ℝ) 1, (∫ t in (Set.Icc (0:ℝ) 1), I 1 a d t) = 2*d) := by
  classical
  intro H I d hd hhalf a _
  let P := fun t : ℝ => ∃ z : ℤ, |t - a - z| ≤ d
  let f := fun t : ℝ => if P t then (1 : ℝ) else 0
  have per : Function.Periodic f 1 := by
    intro t
    have shift : P (t + 1) ↔ P t := by
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z - 1, ?_⟩
        rw [Int.cast_sub, Int.cast_one, show t - a - (z - 1 : ℝ) = t + 1 - a - z by ring]
        exact hz
      · rintro ⟨z, hz⟩
        refine ⟨z + 1, ?_⟩
        rw [Int.cast_add, Int.cast_one, show t + 1 - a - (z + 1 : ℝ) = t - a - z by ring]
        exact hz
    simp only [f, shift]
  let s := a - 1 / 2
  have move := per.intervalIntegral_add_eq 0 s
  rw [zero_add, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (show s ≤ s + 1 by linarith)] at move
  simp only [I, H, Nat.cast_one, one_mul]
  change (∫ t in Set.Icc (0 : ℝ) 1, f t) = 2 * d
  rw [integral_Icc_eq_integral_Ioc, move]
  have sub : Set.Icc (a - d) (a + d) ⊆ Set.Ioc s (s + 1) := by
    rintro t ⟨hl, hu⟩
    dsimp [s]
    constructor <;> linarith
  calc
    _ = ∫ t in Set.Ioc s (s + 1),
        (Set.Icc (a - d) (a + d)).indicator (fun _ => (1 : ℝ)) t := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      rintro t ⟨hl, hu⟩
      dsimp [s] at hl hu
      have hit : P t ↔ t ∈ Set.Icc (a - d) (a + d) := by
        constructor
        · rintro ⟨z, hz⟩
          obtain ⟨h₁, h₂⟩ := abs_le.mp hz
          have zl : (-1 : ℝ) < z := by linarith
          have zu : (z : ℝ) < 1 := by linarith
          have hzl : (-1 : ℤ) < z := by exact_mod_cast zl
          have hzu : z < 1 := by exact_mod_cast zu
          have hzero : z = 0 := by omega
          rw [hzero, Int.cast_zero] at h₁ h₂
          constructor <;> linarith
        · rintro ⟨h₁, h₂⟩
          refine ⟨0, ?_⟩
          rw [Int.cast_zero, abs_le]
          constructor <;> linarith
      simp only [f, hit, Set.indicator]
    _ = 2 * d := by
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr sub,
        setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
