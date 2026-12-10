import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P058

/- The underlying arithmetic inequality is from the edafe375 Prop71 source.
   The new statements keep its value and absorb the displayed shift factors. -/
namespace KcCor82Uniform

lemma primitive_constant_le {L H : ℝ} {N : ℤ}
    (hL : 1 ≤ L) (hH : 0 ≤ H) (hN : (N.natAbs : ℝ) ≤ L ^ H) :
    1024 + 16384 * (10 * (N.natAbs : ℝ) + 1) ≤ 181248 * L ^ H := by
  have hpow : 1 ≤ L ^ H := Real.one_le_rpow hL hH
  nlinarith only [hpow, hN]

lemma divisor_cube_le {L H : ℝ} {N : ℤ}
    (hL : 1 ≤ L) (hN : (N.natAbs : ℝ) ≤ L ^ H) :
    (N.natAbs.divisors.card : ℝ) ^ 3 ≤ L ^ (3 * H) := by
  have hτ : (N.natAbs.divisors.card : ℝ) ≤ L ^ H :=
    (Nat.cast_le.mpr (Nat.card_divisors_le_self N.natAbs)).trans hN
  calc
    (N.natAbs.divisors.card : ℝ) ^ 3 ≤ (L ^ H) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 3
    _ = L ^ (3 * H) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
      congr 1
      ring

lemma shift_fifth_le {L H Na : ℝ} (hL : 1 ≤ L) (hNa : 0 ≤ Na)
    (hNaH : Na ≤ L ^ H) : Na ^ 5 ≤ L ^ (5 * H) := by
  calc
    Na ^ 5 ≤ (L ^ H) ^ 5 := pow_le_pow_left₀ hNa hNaH 5
    _ = L ^ (5 * H) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
      congr 1
      ring

theorem arith_point_uniform
    {L x V Y Xr M₁ M₂ Na Λ C A₀ A₁ A₂ E H C31 C5 Cρ q4 U S : ℝ}
    (hL : 1 ≤ L) (hx : 1 ≤ x) (hV : 0 ≤ V) (hY : 0 < Y)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hXr : Xr = M₁ * M₂) (hXx : Xr ≤ x) (hNa : 1 ≤ Na)
    (hNaH : Na ≤ L ^ H) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 3 * L ^ A₀)
    (hA0 : 0 ≤ A₀) (hC : 0 ≤ C) (hC31 : 0 ≤ C31) (hC5 : 0 ≤ C5) (hCρ : 0 ≤ Cρ)
    (hA1 : 2 * A₁ = (E + 5 * H) + 10 * A₀ + 1 + 2 * C + 2)
    (hA2 : 2 * A₂ = (E + 5 * H) + 10 * A₀ + 1 + A₀ + 4 * C + 4)
    (hbig : L ^ (4 * A₀ + 4 * C + 3 + ((E + 5 * H) + 10 * A₀ + 1) + 1) ≤ x)
    (hU : U = 4 * Xr) (hlogU : Real.log U ≤ 2 * L)
    (hS : S = (L ^ C) ^ 4 * (C31 * U * Real.log U ^ 3))
    (hq4 : q4 ≤ Na ^ 4 * (L ^ A₀) ^ 4) (hq40 : 0 ≤ q4) :
    q4 * (Cρ / (Xr / Na) *
      ((KcShiftTII.HB.KsF' x (4 * Y * V) (Λ * (Xr / Na) / 2) U S (V * Y * L ^ (-A₂))
        (M₁ * L ^ (-A₁)) (C5 * M₂ * L * (M₂ * (L ^ C) ^ 2)) +
        2 * (Λ / x) ^ 2 * KcShiftTII.HB.KbF' (4 * Y * V) (Λ * (Xr / Na) / 2) U S) *
        (Λ * Real.pi))) ≤
      (3 * Real.pi * Cρ * (11910144 * C31 + 16 * C5)) * V ^ 2 * Y ^ 2 * Xr *
        L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) := by
  have h := KcShiftTII.HB.arith_point (E := E + 5 * H)
    hL hx hV hY hM₁ hM₂ hXr hXx hNa hΛ1 hΛ hA0 hC hC31 hC5 hCρ
    hA1 hA2 hbig hU hlogU hS hq4 hq40
  have hLpos : 0 < L := by linarith
  have hNa5 := shift_fifth_le hL (by linarith : 0 ≤ Na) hNaH
  have hdec : Na ^ 5 * L ^ (5 * A₀ - ((E + 5 * H) + 10 * A₀ + 1) - 1) ≤
      L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) := by
    calc
      _ ≤ L ^ (5 * H) * L ^ (5 * A₀ - ((E + 5 * H) + 10 * A₀ + 1) - 1) :=
        mul_le_mul_of_nonneg_right hNa5 (Real.rpow_nonneg (by linarith) _)
      _ = _ := by
        rw [← Real.rpow_add hLpos]
        congr 1
        ring
  let K := (3 * Real.pi * Cρ * (11910144 * C31 + 16 * C5)) * V ^ 2 * Y ^ 2 * Xr
  have hXr0 : 0 ≤ Xr := by rw [hXr]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  calc
    _ ≤ K * (Na ^ 5 * L ^ (5 * A₀ - ((E + 5 * H) + 10 * A₀ + 1) - 1)) := by
      simpa only [K, mul_assoc, mul_left_comm, mul_comm] using h
    _ ≤ K * L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) :=
      mul_le_mul_of_nonneg_left hdec hK
    _ = _ := by rfl

end KcCor82Uniform
