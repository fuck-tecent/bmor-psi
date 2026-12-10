import Mathlib
import Main

open Filter

namespace GoldbachPowers113

/-- The accepted non-vanishing result implies the precise regularity test of
Definition 16.4 for every sufficiently large dyadic scale, uniformly in N. -/
theorem eventually_regular (δ A₀ A₁ Υ G₀ : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A₁)
    (hΥ : 0 ≤ Υ) :
    ∀ᶠ X : ℝ in atTop, ∀ N : ℕ,
      let ℓ := Real.log X
      let D := 12*(A₁+5)/δ^2
      let w := D*Real.log ℓ/ℓ
      let K := max (2*A₁+9) G₀ + 1
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ κ : ℕ, 1 ≤ κ → (κ:ℝ) ≤ (ℓ+1)^A₀ → q ∣ N*κ → ℓ^Υ < (q:ℝ) →
          ¬ ∃ ρ : ℂ, 1-2*w < ρ.re ∧ |ρ.im| ≤ ℓ^K ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  let D := 12*(A₁+5)/δ^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hb := (isLittleO_log_rpow_atTop (r := (1:ℝ)) zero_lt_one).bound
    (show 0 < 1/(8*D) by positivity)
  filter_upwards [Real.tendsto_log_atTop.eventually hb, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hb hL
  let L := Real.log X
  change 1 ≤ L at hL
  change ‖Real.log L‖ ≤ _ * ‖L^(1:ℝ)‖ at hb
  rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hL), Real.norm_of_nonneg (by linarith)] at hb
  have hL0 : 0 < L := by linarith
  have hwidth : D*Real.log L/L ≤ 1/8 := by
    apply (div_le_iff₀ hL0).2
    calc D*Real.log L ≤ D*((1/(8*D))*L) := mul_le_mul_of_nonneg_left hb hD.le
         _ = (1/8)*L := by field_simp
  intro N
  dsimp only
  intro q _ χ hprim κ _ _ _ hq
  rintro ⟨ρ, hρ, _, hz⟩
  change 1-2*(D*Real.log L/L) < ρ.re at hρ
  have hq2 : (1:ℝ) < q := (Real.one_le_rpow hL hΥ).trans_lt hq
  have hn : χ ≠ 1 := by
    rintro rfl
    change DirichletCharacter.conductor (1 : DirichletCharacter ℂ q) = q at hprim
    rw [DirichletCharacter.conductor_one] at hprim
    exact (by exact_mod_cast hq2 : 1 < q).ne hprim
  exact LFunction_ne_zero_of_half_lt_re q χ ρ (by linarith) (.inl hn) hz

end GoldbachPowers113
