import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
# The bounded prime-power test

This conversion follows the same bounded-exponent observation as
`AnfCesaroShortPow.cesaro_lambda` in the community module
`Conjectures.Goldbach.AnfCesaroShortIntervalPowerOpen`.
-/
namespace CesOsc

theorem lambda_eq (m : ℕ) [Decidable (∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime)] :
    (if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime
      then Real.log (m.minFac : ℝ) else 0) = ArithmeticFunction.vonMangoldt m := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases h : IsPrimePow m
  · obtain ⟨k, hk, hk₀, he⟩ := (isPrimePow_nat_iff_bounded_log_minFac m).mp h
    rw [ite_eq_left h]
    exact ite_eq_left ⟨k, Finset.mem_Icc.mpr ⟨hk₀, hk.trans (Nat.log_le_self 2 m)⟩,
      he.symm, Nat.minFac_prime h.ne_one⟩
  · rw [ite_eq_right h]
    apply ite_eq_right
    rintro ⟨k, hk, he, hp⟩
    exact h ((isPrimePow_nat_iff m).mpr ⟨_, k, hp, (Finset.mem_Icc.mp hk).1, he⟩)

end CesOsc
