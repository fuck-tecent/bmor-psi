import Mathlib
open Finset
theorem ShortFrequency.heavy_energy : (by
  classical
  exact
    ∀ (K : ℕ), 0 < K → ∀ (σ : ℝ), 0 < σ → σ ≤ 1 →
      ∀ (m : Fin K → ℝ) (z : Fin K → ℂ),
        (∀ i, 0 ≤ m i ∧ ‖z i‖ ≤ m i) → (∑ i, m i) = 1 →
        σ ≤ ‖∑ i, z i‖ →
        1 ≤ 4/σ^2 * (∑ i ∈ Finset.univ.filter (fun i => σ/(4*(K : ℝ)) ≤ m i),
          ‖z i‖^2/m i)) := by
  classical
  intro K hK σ hσ _ m z hm hmass hs
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  let c := σ/(4*(K:ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  let E := fun i => if c ≤ m i then ‖z i‖^2/m i else 0
  have point (i : Fin K) : ‖z i‖ ≤ c + (σ/4)*m i + E i/σ := by
    dsimp only [E]
    split_ifs with hi
    · have hp := hc.trans_le hi
      have h : ‖z i‖ ≤ (σ/4)*m i + ‖z i‖^2/m i/σ := by
        field_simp
        nlinarith only [sq_nonneg (2*‖z i‖-σ*m i)]
      linarith
    · rw [zero_div, add_zero]
      exact ((hm i).2.trans (lt_of_not_ge hi).le).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hm i).1))
  have h := hs.trans ((norm_sum_le _ _).trans (sum_le_sum fun i _ => point i))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hmass, ← sum_div, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hk' : (K:ℝ)*σ/(4*(K:ℝ)) = σ/4 := by field_simp
  rw [hk'] at h
  rw [← sum_div] at h
  have he : σ/2 ≤ (∑ i, E i)/σ := by linarith
  have hsq := (le_div_iff₀ hσ).mp he
  rw [sum_filter]
  change 1 ≤ 4/σ^2*(∑ i, E i)
  field_simp
  nlinarith only [hsq,sq_nonneg σ]