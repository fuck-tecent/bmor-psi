import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridDecode

/-! Degree-9 odd logarithmic series lower bound for `PM.Grid.Box.lower`.
Adapted from the Goldbach-Proofs contributors' #3110 source
`PortWangSieveSbbSameBandPairLowerPremise.MainPrice` (original `MainGrid`). -/

noncomputable section
namespace PM.Grid.Box

private theorem lower_aux {m u : ℝ} (hm : 0 < m) (hu : (9 / 50 : ℝ) * m ≤ u) :
    let x := u - (9 / 50 : ℝ) * m
    8 * m * x * (315 * u ^ 8 + 105 * u ^ 6 * x ^ 2 + 63 * u ^ 4 * x ^ 4 +
      45 * u ^ 2 * x ^ 6 + 35 * x ^ 8) / (315 * u ^ 10) ≤ PM.Cell.rate (u / m) := by
  intro x
  have hp : 0 < u := by linarith
  let z : ℝ := x / u
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hu) hp.le
  have hz1 : z < 1 := (div_lt_one hp).mpr (by unfold x; linarith)
  have hh := Real.sum_range_le_log_div hz0 hz1 5
  have he : (1 + z) / (1 - z) = (u / m) / (9 / 100) - 1 := by
    rw [div_eq_iff (show 1 - z ≠ 0 by linarith)]
    unfold z x
    field_simp
    ring
  rw [he] at hh
  norm_num [Finset.sum_range_succ] at hh
  have hlhs :
      8 * m * x * (315 * u ^ 8 + 105 * u ^ 6 * x ^ 2 + 63 * u ^ 4 * x ^ 4 +
        45 * u ^ 2 * x ^ 6 + 35 * x ^ 8) / (315 * u ^ 10) =
      8 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / 9) / (u / m) := by
    unfold z
    field_simp
    ring
  rw [hlhs]
  unfold PM.Cell.rate
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem lower_le (u : ℕ) (hu : 180000 * K ≤ u) :
    (lower u : ℝ) / Q ≤ PM.Cell.rate ((u : ℝ) / M) := by
  have hK : 0 < K := by decide
  have hM : 0 < (M : ℝ) := by exact_mod_cast (by decide : 0 < M)
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast (by decide : 0 < Q)
  have hu_pos : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hAM : ((180000 * K : ℕ) : ℝ) = (9 / 50 : ℝ) * (M : ℝ) := by
    rw [M]
    push_cast
    ring
  have hu' : (9 / 50 : ℝ) * (M : ℝ) ≤ (u : ℝ) := by
    rw [← hAM]
    exact_mod_cast hu
  let x : ℕ := u - 180000 * K
  have hx_cast : (x : ℝ) = (u : ℝ) - (9 / 50 : ℝ) * (M : ℝ) := by
    dsimp only [x]
    rw [Nat.cast_sub hu, hAM]
  have hdiv : lower u * (315 * u ^ 10) ≤
      8 * M * Q * x * (315 * u ^ 8 + 105 * u ^ 6 * x ^ 2 + 63 * u ^ 4 * x ^ 4 +
        45 * u ^ 2 * x ^ 6 + 35 * x ^ 8) :=
    Nat.div_mul_le_self _ _
  have hdivR : (lower u : ℝ) * (315 * (u : ℝ) ^ 10) ≤
      8 * (M : ℝ) * (Q : ℝ) * (x : ℝ) *
        (315 * (u : ℝ) ^ 8 + 105 * (u : ℝ) ^ 6 * (x : ℝ) ^ 2 +
          63 * (u : ℝ) ^ 4 * (x : ℝ) ^ 4 + 45 * (u : ℝ) ^ 2 * (x : ℝ) ^ 6 +
          35 * (x : ℝ) ^ 8) := by
    exact_mod_cast hdiv
  have hround : (lower u : ℝ) / (Q : ℝ) ≤
      8 * (M : ℝ) * (x : ℝ) *
        (315 * (u : ℝ) ^ 8 + 105 * (u : ℝ) ^ 6 * (x : ℝ) ^ 2 +
          63 * (u : ℝ) ^ 4 * (x : ℝ) ^ 4 + 45 * (u : ℝ) ^ 2 * (x : ℝ) ^ 6 +
          35 * (x : ℝ) ^ 8) / (315 * (u : ℝ) ^ 10) := by
    rw [div_le_div_iff₀ hQ (by positivity)]
    calc
      (lower u : ℝ) * (315 * (u : ℝ) ^ 10) ≤
          8 * (M : ℝ) * (Q : ℝ) * (x : ℝ) *
            (315 * (u : ℝ) ^ 8 + 105 * (u : ℝ) ^ 6 * (x : ℝ) ^ 2 +
              63 * (u : ℝ) ^ 4 * (x : ℝ) ^ 4 + 45 * (u : ℝ) ^ 2 * (x : ℝ) ^ 6 +
              35 * (x : ℝ) ^ 8) := hdivR
      _ = 8 * (M : ℝ) * (x : ℝ) *
            (315 * (u : ℝ) ^ 8 + 105 * (u : ℝ) ^ 6 * (x : ℝ) ^ 2 +
              63 * (u : ℝ) ^ 4 * (x : ℝ) ^ 4 + 45 * (u : ℝ) ^ 2 * (x : ℝ) ^ 6 +
              35 * (x : ℝ) ^ 8) * (Q : ℝ) := by
          rw [mul_right_comm (8 * (M : ℝ)) (Q : ℝ), mul_right_comm _ (Q : ℝ)]
  refine hround.trans ?_
  rw [hx_cast]
  exact lower_aux hM hu'

end PM.Grid.Box
end
