import Mathlib

theorem Conjectures.Goldbach.BealSum : (by
  classical
  exact
    ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → b*c + a*c + a*b < a*b*c → (1 : ℝ)/(min a 7 : ℕ) + (1 : ℝ)/(min b 7 : ℕ) + (1 : ℝ)/(min c 7 : ℕ) ≤ (41/42 : ℝ)) := by
  intro a b c ha hb hc h
  -- Replacing an exponent by 7 preserves strict hyperbolicity:
  -- the other two must be at least 2 and 3 in some order.
  have clip (x y z : ℕ) (hy : 2 ≤ y) (hz : 2 ≤ z)
      (hs : y*z + x*z + x*y < x*y*z) :
      y*z + min x 7*z + min x 7*y < min x 7*y*z := by
    obtain hx | hx := le_total x 7
    · rwa [min_eq_left hx]
    rw [min_eq_right hx]
    have hp : 6 ≤ y*z ∨ y = 2 ∧ z = 2 := by
      by_cases ey : 3 ≤ y
      · exact Or.inl (Nat.mul_le_mul ey hz)
      by_cases ez : 3 ≤ z
      · exact Or.inl (Nat.mul_le_mul hy ez)
      exact Or.inr ⟨by omega, by omega⟩
    rcases hp with hp | ⟨rfl, rfl⟩
    · by_cases ey : 3 ≤ y
      · nlinarith only [hp, Nat.mul_le_mul_right z ey, Nat.mul_le_mul_left y hz]
      · have ez : 3 ≤ z := by
          by_contra! h'
          have : z = 2 := by omega
          rw [this] at hp
          omega
        nlinarith only [hp, Nat.mul_le_mul_right z hy, Nat.mul_le_mul_left y ez]
    · omega
  let A := min a 7
  let B := min b 7
  let C := min c 7
  have hA : 2 ≤ A := le_min ha (by decide)
  have hB : 2 ≤ B := le_min hb (by decide)
  have hC : 2 ≤ C := le_min hc (by decide)
  have h₁ : b*c + A*c + A*b < A*b*c := clip a b c hb hc h
  have h₂ : c*A + B*A + B*c < B*c*A :=
    clip b c A hc hA (by nlinarith only [h₁])
  have h₃ : A*B + C*B + C*A < C*A*B :=
    clip c A B hA hB (by nlinarith only [h₂])
  -- Only a small closed arithmetic check remains, reduced in the kernel.
  have small : ∀ i j k : Fin 8, 2 ≤ i.val → 2 ≤ j.val → 2 ≤ k.val →
      i.val*j.val + k.val*j.val + k.val*i.val < k.val*i.val*j.val →
      42 * (i.val*j.val + k.val*j.val + k.val*i.val) ≤ 41 * (k.val*i.val*j.val) := by
    decide +kernel
  have hbnd : 42 * (A*B + C*B + C*A) ≤ 41 * (C*A*B) :=
    small ⟨A, by unfold A; omega⟩ ⟨B, by unfold B; omega⟩ ⟨C, by unfold C; omega⟩ hA hB hC h₃
  have hreal : (42 : ℝ) * (A*B + C*B + C*A) ≤ 41 * ((C:ℝ)*A*B) := by
    exact_mod_cast hbnd
  change (1 : ℝ) / A + 1 / B + 1 / C ≤ 41 / 42
  have pA : 0 < (A : ℝ) := by positivity
  have pB : 0 < (B : ℝ) := by positivity
  have pC : 0 < (C : ℝ) := by positivity
  field_simp
  nlinarith only [hreal]
