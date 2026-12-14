import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Scales

open Filter

noncomputable section

namespace YuAlmostEqual

theorem eventually_minor_budget (k : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (P U : ℕ), P ≤ N → 1 ≤ P → U = (2 * P) ^ k →
      let s : ℝ := ((2 ^ k : ℕ) : ℝ)
      let B := 6 * (U : ℝ) / (N : ℝ) ^ (1 / 2000 : ℝ)
      B ^ (2 / s) * (2 * (U : ℝ)) ^ (1 - 1 / s) *
        (C * (P : ℝ) ^ (s - (k : ℝ) + 1 / 2000)) ^ (1 / s) ≤
        (U : ℝ) * (P : ℝ) / (32 * Real.log (N : ℝ) ^ 3) := by
  let s : ℝ := ((2 ^ k : ℕ) : ℝ)
  let ε : ℝ := 1 / 2000
  let d : ℝ := ε / s
  let K : ℝ := (6 : ℝ) ^ (2 / s) * (2 : ℝ) ^ (1 - 1 / s) *
    C ^ (1 / s) * ((2 : ℝ) ^ k) ^ (1 / s)
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d, ε]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_pow_le hd 3 (32 * K)]
    with N hN hlogPow
  intro P U hPN hP hU
  change (6 * (U : ℝ) / (N : ℝ) ^ ε) ^ (2 / s) * (2 * (U : ℝ)) ^ (1 - 1 / s) *
    (C * (P : ℝ) ^ (s - (k : ℝ) + ε)) ^ (1 / s) ≤
    (U : ℝ) * (P : ℝ) / (32 * Real.log (N : ℝ) ^ 3)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hUpos : (0 : ℝ) < U := by rw [hU]; positivity
  have hUfac : (U : ℝ) = (2 : ℝ) ^ k * (P : ℝ) ^ k := by
    rw [hU]
    push_cast
    rw [mul_pow]
  have hB :
      (6 * (U : ℝ) / (N : ℝ) ^ ε) ^ (2 / s) =
        (6 : ℝ) ^ (2 / s) * (U : ℝ) ^ (2 / s) * (N : ℝ) ^ (-(2 * d)) := by
    have hpow : ((N : ℝ) ^ ε) ^ (2 / s) = (N : ℝ) ^ (2 * d) := by
      rw [← Real.rpow_mul hNpos.le]
      congr 1
      dsimp [d]
      ring
    rw [Real.div_rpow (show (0 : ℝ) ≤ 6 * U by positivity) (Real.rpow_nonneg hNpos.le ε),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hUpos.le,
      hpow, Real.rpow_neg hNpos.le] <;> rfl
  have hcombineU :
      (U : ℝ) ^ (2 / s) * (U : ℝ) ^ (1 - 1 / s) = (U : ℝ) * (U : ℝ) ^ (1 / s) := by
    calc
      _ = (U : ℝ) ^ (1 + 1 / s) := by
        rw [← Real.rpow_add hUpos]
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hUpos, Real.rpow_one]
  have hUs :
      (U : ℝ) ^ (1 / s) = ((2 : ℝ) ^ k) ^ (1 / s) * (P : ℝ) ^ ((k : ℝ) / s) := by
    rw [hUfac, Real.mul_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (pow_nonneg hPpos.le _),
      ← Real.rpow_natCast_mul hPpos.le, mul_one_div]
  have hcombineP :
      (P : ℝ) ^ ((k : ℝ) / s) * (P : ℝ) ^ ((s - (k : ℝ) + ε) * (1 / s)) =
        (P : ℝ) * (P : ℝ) ^ d := by
    have hexp : (k : ℝ) / s + (s - (k : ℝ) + ε) * (1 / s) = 1 + d := by
      dsimp [d]
      field_simp [hs.ne'] <;> ring
    rw [← Real.rpow_add hPpos, hexp, Real.rpow_add hPpos, Real.rpow_one]
  have hPn : (P : ℝ) ^ d ≤ (N : ℝ) ^ d :=
    Real.rpow_le_rpow hPpos.le (by exact_mod_cast hPN) hd.le
  calc
    _ = (6 : ℝ) ^ (2 / s) * (2 : ℝ) ^ (1 - 1 / s) * C ^ (1 / s) *
        ((U : ℝ) ^ (2 / s) * (U : ℝ) ^ (1 - 1 / s)) *
        ((P : ℝ) ^ ((s - (k : ℝ) + ε) * (1 / s))) * (N : ℝ) ^ (-(2 * d)) := by
      rw [hB, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) hUpos.le,
        Real.mul_rpow hC (Real.rpow_nonneg hPpos.le (s - (k : ℝ) + ε)),
        ← Real.rpow_mul hPpos.le]
      ring
    _ = K * (U : ℝ) * (N : ℝ) ^ (-(2 * d)) *
        ((P : ℝ) ^ ((k : ℝ) / s) * (P : ℝ) ^ ((s - (k : ℝ) + ε) * (1 / s))) := by
      rw [hcombineU, hUs]
      unfold K
      ring
    _ = K * (U : ℝ) * (P : ℝ) * ((N : ℝ) ^ (-(2 * d)) * (P : ℝ) ^ d) := by
      rw [hcombineP]
      ring
    _ ≤ K * (U : ℝ) * (P : ℝ) * ((N : ℝ) ^ (-(2 * d)) * (N : ℝ) ^ d) := by
      gcongr
    _ = K * (U : ℝ) * (P : ℝ) / (N : ℝ) ^ d := by
      rw [← Real.rpow_add hNpos, show -(2*d)+d = -d by ring,
        Real.rpow_neg hNpos.le, ← div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos _) (by positivity)).2
      calc
        _ = (U : ℝ) * (P : ℝ) * (32 * K * Real.log (N : ℝ) ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogPow (by positivity)

end YuAlmostEqual
