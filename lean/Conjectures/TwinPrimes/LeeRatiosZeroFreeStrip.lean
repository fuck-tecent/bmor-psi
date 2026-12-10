import Mathlib
import New.Main

private lemma riemannZeta_ne_zero_of_half_lt_re :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  by_cases hneg : ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)
  · obtain ⟨n, hn⟩ := hneg
    have hre : s.re = -2 * ((n : ℝ) + 1) := by
      rw [hn]
      simp only [Complex.mul_re]
      simp
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · have h := New.zeta_zeros_on_line New.grh s hz hneg hs1
    linarith

theorem Conjectures.TwinPrimes.LeeRatiosZeroFreeStrip : (by
  classical
  exact
    let P := fun (p : ℕ) (z : ℂ) => (p : ℂ) ^ (-1 - z)
    let A := fun (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then
      ((1 - P p (c + d)) * (1 - P p (b + c) - P p (a + d) + P p (c + d))) /
        ((1 - P p (b + c)) * (1 - P p (a + d))) else 1
    let iz := fun (s : ℂ) => if s = 1 then 0 else (riemannZeta s)⁻¹
    let Y := fun (a b c d : ℂ) => riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
      iz (1 + a + d) * iz (1 + b + c) * A a b c d
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I)
    let H := fun (θ ν : ℝ) => ∀ ε : ℝ, 0 < ε → ∃ C U₀ : ℝ, 0 < C ∧ 1 ≤ U₀ ∧
      ∀ U : ℝ, U₀ ≤ U → ∀ a b c d : ℂ,
        (∀ z ∈ ({a,b,c,d} : Set ℂ), 3 / 64 ≤ z.re ∧ z.re ≤ 5 / 64 ∧ |z.im| ≤ U ^ ν) →
        let f := fun x : ℝ => Z a x * Z b (-x) / (Z c x * Z d (-x))
        IntervalIntegrable f MeasureTheory.volume 0 U ∧
        ‖(∫ x in (0 : ℝ)..U, f x) - (U : ℂ) * Y a b c d -
          (∫ x in (0 : ℝ)..U, ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-a-b) * Y (-b) (-a) c d)‖ ≤ C * U ^ (θ + ε)
    ∀ θ ν : ℝ, 1 / 2 ≤ θ → θ < (39 - Real.sqrt 177) / 32 → 0 < ν → ν ≤ 1 / 4 → H θ ν → ∀ z : ℂ, 35/64 ≤ z.re → z.re ≤ 37/64 → riemannZeta z ≠ 0) := by
  dsimp only
  intro _ _ _ _ _ _ _ z hlo hhi
  refine riemannZeta_ne_zero_of_half_lt_re z (by linarith) ?_
  intro hz1
  rw [hz1, Complex.one_re] at hhi
  norm_num at hhi
