import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Arith.
Source SHA256 5793fd393db1c1002c841ccd5a7d3836d73d64e5361f3ccdf85cee23093d7013; Git blob 6a7f9cf3068d82b563e7d6a61183b10736ea0c53.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Block H-B, the bookkeeping of Section 4 (paper p. 28): with `A₁ = (E₁ + 2C + 2)/2`,
`A₂ = (E₁ + A₀ + 4C + 4)/2`, `E₁ = E + 10A₀ + 1`, the bounds of Steps 6 and 7 give
`K_s + 2(Λ/x)² K_b ≪ V² Y² X² L^(-E₁-1)`, and the bound on one point of the arcs is
`≪ |N|⁵ V² Y² X L^(5A₀-E₁-1)`. -/

noncomputable section

namespace KcShiftTII.HB

/-- The bound `K_b` for all `σ` (as in Theta). -/
def KbF' (CB T U S : ℝ) : ℝ := CB ^ 2 * (80 * (T + U) * S)

/-- The bound `K_s` for `|σ| ≤ x` (as in Theta). -/
def KsF' (x CB T U S ρ KM KN : ℝ) : ℝ :=
  CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + U) * S) + ρ ^ 2 * (80 * (T + U) * S) + CB ^ 2 * KM ^ 2 * KN

lemma rp_mul {L : ℝ} (hL : 0 < L) (a b : ℝ) : L ^ a * L ^ b = L ^ (a + b) :=
  (Real.rpow_add hL a b).symm

lemma rp_pow {L : ℝ} (hL : 0 < L) (a : ℝ) (n : ℕ) : (L ^ a) ^ n = L ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, mul_comm]

lemma rp_nat {L : ℝ} (n : ℕ) : L ^ n = L ^ (n : ℝ) := (Real.rpow_natCast L n).symm

set_option maxHeartbeats 1000000 in
theorem arith_point {L x V Y Xr M₁ M₂ Na Λ C A₀ A₁ A₂ E C31 C5 Cρ q4 U S : ℝ}
    (hL : 1 ≤ L) (hx : 1 ≤ x) (hV : 0 ≤ V) (hY : 0 < Y) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hXr : Xr = M₁ * M₂) (hXx : Xr ≤ x) (hNa : 1 ≤ Na) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 3 * L ^ A₀)
    (hA0 : 0 ≤ A₀) (hC : 0 ≤ C) (hC31 : 0 ≤ C31) (hC5 : 0 ≤ C5) (hCρ : 0 ≤ Cρ)
    (hA1 : 2 * A₁ = E + 10 * A₀ + 1 + 2 * C + 2)
    (hA2 : 2 * A₂ = E + 10 * A₀ + 1 + A₀ + 4 * C + 4)
    (hbig : L ^ (4 * A₀ + 4 * C + 3 + (E + 10 * A₀ + 1) + 1) ≤ x)
    (hU : U = 4 * Xr) (hlogU : Real.log U ≤ 2 * L)
    (hS : S = (L ^ C) ^ 4 * (C31 * U * Real.log U ^ 3))
    (hq4 : q4 ≤ Na ^ 4 * (L ^ A₀) ^ 4) (hq40 : 0 ≤ q4) :
    q4 * (Cρ / (Xr / Na) * ((KsF' x (4 * Y * V) (Λ * (Xr / Na) / 2) U S (V * Y * L ^ (-A₂))
        (M₁ * L ^ (-A₁)) (C5 * M₂ * L * (M₂ * (L ^ C) ^ 2)) +
      2 * (Λ / x) ^ 2 * KbF' (4 * Y * V) (Λ * (Xr / Na) / 2) U S) * (Λ * Real.pi))) ≤
    (3 * Real.pi * Cρ * (11910144 * C31 + 16 * C5)) * Na ^ 5 * V ^ 2 * Y ^ 2 * Xr *
      L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) := by
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hXr1 : 1 ≤ Xr := by rw [hXr]; nlinarith
  have hXr0 : 0 < Xr := by linarith
  have hNa0 : 0 < Na := by linarith
  set lA := L ^ A₀ with hlA
  set lC := L ^ C with hlC
  set E₁ := E + 10 * A₀ + 1 with hE₁
  set l := L ^ (-E₁ - 1) with hl
  have hlA1 : 1 ≤ lA := Real.one_le_rpow hL hA0
  have hlC1 : 1 ≤ lC := Real.one_le_rpow hL hC
  have hl0 : 0 < l := Real.rpow_pos_of_pos hL0 _
  -- exponent identities
  have e2 : (L ^ (-A₂)) ^ 2 * lA * lC ^ 4 * L ^ 3 = l := by
    rw [rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0, hl]
    congr 1; push_cast; linarith
  have e3 : (L ^ (-A₁)) ^ 2 * L * lC ^ 2 = l := by
    rw [rp_pow hL0, rp_pow hL0]
    conv_lhs => rw [show (L ^ ((2 : ℕ) * -A₁ : ℝ)) * L = L ^ ((2 : ℕ) * -A₁ : ℝ) * L ^ (1 : ℝ) by
      rw [Real.rpow_one]]
    rw [rp_mul hL0, rp_mul hL0, hl]
    congr 1; push_cast; linarith
  have e4 : lA ^ 4 * lC ^ 4 * L ^ 3 ≤ x * l := by
    have : lA ^ 4 * lC ^ 4 * L ^ 3 = L ^ (4 * A₀ + 4 * C + 3 + E₁ + 1) * l := by
      rw [rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, hl, rp_mul hL0]
      congr 1; push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hbig hl0.le
  have e5 : lA ^ 5 * l = L ^ (5 * A₀ - E₁ - 1) := by
    rw [rp_pow hL0, hl, rp_mul hL0]
    congr 1; push_cast; ring
  -- the pieces
  have hU4 : 4 ≤ U := by rw [hU]; linarith
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hlog3 : Real.log U ^ 3 ≤ 8 * L ^ 3 := by
    calc Real.log U ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogU0 hlogU 3
      _ = 8 * L ^ 3 := by ring
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hSb : S ≤ 32 * C31 * lC ^ 4 * L ^ 3 * Xr := by
    rw [hS, hU]
    have : C31 * (4 * Xr) * Real.log (4 * Xr) ^ 3 ≤ C31 * (4 * Xr) * (8 * L ^ 3) := by
      rw [← hU]
      exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
    calc lC ^ 4 * (C31 * (4 * Xr) * Real.log (4 * Xr) ^ 3)
        ≤ lC ^ 4 * (C31 * (4 * Xr) * (8 * L ^ 3)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 32 * C31 * lC ^ 4 * L ^ 3 * Xr := by ring
  set T := Λ * (Xr / Na) / 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hXN : Xr / Na ≤ Xr := div_le_self hXr0.le hNa
  have hTb : T ≤ 2 * lA * Xr := by
    rw [hT]
    have : Λ * (Xr / Na) ≤ (3 * lA) * Xr := mul_le_mul hΛ hXN (by positivity) (by positivity)
    linarith
  have hTU : T + U ≤ 6 * lA * Xr := by
    rw [hU]; linarith [hTb, mul_le_mul_of_nonneg_right hlA1 hXr0.le]
  have hTU0 : 0 ≤ T + U := by positivity
  have hTUS : (T + U) * S ≤ 192 * C31 * lA * lC ^ 4 * L ^ 3 * Xr ^ 2 := by
    calc (T + U) * S ≤ (6 * lA * Xr) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) :=
          mul_le_mul hTU hSb hS0 (by positivity)
      _ = 192 * C31 * lA * lC ^ 4 * L ^ 3 * Xr ^ 2 := by ring
  set W := V ^ 2 * Y ^ 2 * Xr ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  -- K_b
  have hKb : KbF' (4 * Y * V) T U S ≤ 245760 * C31 * W * (lA * lC ^ 4 * L ^ 3) := by
    unfold KbF'
    have := mul_le_mul_of_nonneg_left hTUS (by positivity : (0 : ℝ) ≤ (4 * Y * V) ^ 2 * 80)
    calc (4 * Y * V) ^ 2 * (80 * (T + U) * S) = (4 * Y * V) ^ 2 * 80 * ((T + U) * S) := by ring
      _ ≤ (4 * Y * V) ^ 2 * 80 * (192 * C31 * lA * lC ^ 4 * L ^ 3 * Xr ^ 2) := this
      _ = 245760 * C31 * W * (lA * lC ^ 4 * L ^ 3) := by rw [hW]; ring
  have hΛx2 : (Λ / x) ^ 2 ≤ 9 * lA ^ 2 / x ^ 2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc Λ ^ 2 ≤ (3 * lA) ^ 2 := pow_le_pow_left₀ (by linarith) hΛ 2
      _ = 9 * lA ^ 2 := by ring
  have hpow3 : lA * lC ^ 4 * L ^ 3 ≤ lA ^ 4 * lC ^ 4 * L ^ 3 := by
    have : lA ≤ lA ^ 4 := by
      calc lA = lA ^ 1 := (pow_one _).symm
        _ ≤ lA ^ 4 := pow_le_pow_right₀ hlA1 (by norm_num)
    have h0 : 0 ≤ lC ^ 4 * L ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right this h0]
  have hpow3' : lA ^ 3 * lC ^ 4 * L ^ 3 ≤ lA ^ 4 * lC ^ 4 * L ^ 3 := by
    have : lA ^ 3 ≤ lA ^ 4 := pow_le_pow_right₀ hlA1 (by norm_num)
    have h0 : 0 ≤ lC ^ 4 * L ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right this h0]
  have hxl : x * l / x ^ 2 ≤ l := by
    rw [div_le_iff₀ (by positivity)]
    have hx2 : x ≤ x ^ 2 := le_self_pow₀ hx (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hx2 hl0.le]
  have htail : 2 * (Λ / x) ^ 2 * KbF' (4 * Y * V) T U S ≤ 4423680 * C31 * W * l := by
    have h1 : 2 * (Λ / x) ^ 2 * KbF' (4 * Y * V) T U S ≤
        2 * (9 * lA ^ 2 / x ^ 2) * (245760 * C31 * W * (lA * lC ^ 4 * L ^ 3)) := by
      have hKb0 : 0 ≤ KbF' (4 * Y * V) T U S := by unfold KbF'; positivity
      exact mul_le_mul (by linarith) hKb hKb0 (by positivity)
    have h2 : 2 * (9 * lA ^ 2 / x ^ 2) * (245760 * C31 * W * (lA * lC ^ 4 * L ^ 3)) =
        4423680 * C31 * W * ((lA ^ 3 * lC ^ 4 * L ^ 3) / x ^ 2) := by ring
    have h3 : (lA ^ 3 * lC ^ 4 * L ^ 3) / x ^ 2 ≤ l :=
      le_trans (div_le_div_of_nonneg_right (le_trans hpow3' e4) (by positivity)) hxl
    rw [h2] at h1
    refine le_trans h1 ?_
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  -- K_s
  have hterm1 : (4 * Y * V) ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + U) * S) ≤ 7471104 * C31 * W * l := by
    have hTx : T / x ^ 2 ≤ 2 * lA / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]
      have h1 : T * x ≤ 2 * lA * Xr * x := mul_le_mul_of_nonneg_right hTb hx0.le
      have h2 : 2 * lA * Xr * x ≤ 2 * lA * x * x := by gcongr
      linarith
    have hTx0 : 0 ≤ T / x ^ 2 := by positivity
    have h3 : (T / x ^ 2) ^ 3 ≤ (2 * lA / x) ^ 3 := pow_le_pow_left₀ hTx0 hTx 3
    have h4 : (4 * Y * V) ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + U) * S) ≤
        (4 * Y * V) ^ 2 * (304 * (2 * lA / x) ^ 3 * (192 * C31 * lA * lC ^ 4 * L ^ 3 * Xr ^ 2)) := by
      have : 304 * (T / x ^ 2) ^ 3 * (T + U) * S = 304 * (T / x ^ 2) ^ 3 * ((T + U) * S) := by ring
      rw [this]
      gcongr
    have h5 : (4 * Y * V) ^ 2 * (304 * (2 * lA / x) ^ 3 * (192 * C31 * lA * lC ^ 4 * L ^ 3 * Xr ^ 2)) =
        7471104 * C31 * W * ((lA ^ 4 * lC ^ 4 * L ^ 3) / x ^ 3) := by
      rw [hW]; field_simp; ring
    have h6 : (lA ^ 4 * lC ^ 4 * L ^ 3) / x ^ 3 ≤ l := by
      have h7 : (lA ^ 4 * lC ^ 4 * L ^ 3) / x ^ 3 ≤ x * l / x ^ 3 :=
        div_le_div_of_nonneg_right e4 (by positivity)
      refine le_trans h7 ?_
      rw [div_le_iff₀ (by positivity)]
      have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hx3 hl0.le]
    rw [h5] at h4
    exact le_trans h4 (mul_le_mul_of_nonneg_left h6 (by positivity))
  have hterm2 : (V * Y * L ^ (-A₂)) ^ 2 * (80 * (T + U) * S) ≤ 15360 * C31 * W * l := by
    have h1 : (V * Y * L ^ (-A₂)) ^ 2 * (80 * (T + U) * S) =
        V ^ 2 * Y ^ 2 * (L ^ (-A₂)) ^ 2 * 80 * ((T + U) * S) := by ring
    rw [h1]
    calc V ^ 2 * Y ^ 2 * (L ^ (-A₂)) ^ 2 * 80 * ((T + U) * S)
        ≤ V ^ 2 * Y ^ 2 * (L ^ (-A₂)) ^ 2 * 80 * (192 * C31 * lA * lC ^ 4 * L ^ 3 * Xr ^ 2) :=
          mul_le_mul_of_nonneg_left hTUS (by positivity)
      _ = 15360 * C31 * W * ((L ^ (-A₂)) ^ 2 * lA * lC ^ 4 * L ^ 3) := by rw [hW]; ring
      _ = 15360 * C31 * W * l := by rw [e2]
  have hterm3 : (4 * Y * V) ^ 2 * (M₁ * L ^ (-A₁)) ^ 2 * (C5 * M₂ * L * (M₂ * lC ^ 2)) =
      16 * C5 * W * l := by
    rw [← e3, hW, hXr]; ring
  have hKs : KsF' x (4 * Y * V) T U S (V * Y * L ^ (-A₂)) (M₁ * L ^ (-A₁))
      (C5 * M₂ * L * (M₂ * lC ^ 2)) ≤ (7471104 * C31 + 15360 * C31 + 16 * C5) * W * l := by
    unfold KsF'
    rw [hterm3]
    linarith [hterm1, hterm2]
  have hsum : KsF' x (4 * Y * V) T U S (V * Y * L ^ (-A₂)) (M₁ * L ^ (-A₁))
      (C5 * M₂ * L * (M₂ * lC ^ 2)) + 2 * (Λ / x) ^ 2 * KbF' (4 * Y * V) T U S ≤
      (11910144 * C31 + 16 * C5) * W * l := by
    linarith [hKs, htail]
  -- the point bound
  have hsum0 : 0 ≤ KsF' x (4 * Y * V) T U S (V * Y * L ^ (-A₂)) (M₁ * L ^ (-A₁))
      (C5 * M₂ * L * (M₂ * lC ^ 2)) + 2 * (Λ / x) ^ 2 * KbF' (4 * Y * V) T U S := by
    unfold KsF' KbF'
    have : 0 ≤ T / x ^ 2 := by positivity
    positivity
  have hCX : Cρ / (Xr / Na) = Cρ * Na / Xr := by field_simp
  rw [hCX]
  have hΛπ : Λ * Real.pi ≤ 3 * lA * Real.pi := by
    exact mul_le_mul_of_nonneg_right hΛ Real.pi_pos.le
  calc q4 * (Cρ * Na / Xr * ((KsF' x (4 * Y * V) T U S (V * Y * L ^ (-A₂)) (M₁ * L ^ (-A₁))
          (C5 * M₂ * L * (M₂ * lC ^ 2)) + 2 * (Λ / x) ^ 2 * KbF' (4 * Y * V) T U S) *
          (Λ * Real.pi)))
      ≤ (Na ^ 4 * lA ^ 4) * (Cρ * Na / Xr * (((11910144 * C31 + 16 * C5) * W * l) *
          (3 * lA * Real.pi))) := by
        apply mul_le_mul hq4 _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hsum hΛπ (by positivity) (by positivity)
    _ = (3 * Real.pi * Cρ * (11910144 * C31 + 16 * C5)) * Na ^ 5 * V ^ 2 * Y ^ 2 * Xr *
          (lA ^ 5 * l) := by
        rw [hW]; field_simp
    _ = (3 * Real.pi * Cρ * (11910144 * C31 + 16 * C5)) * Na ^ 5 * V ^ 2 * Y ^ 2 * Xr *
          L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) := by
        rw [e5]

end KcShiftTII.HB

end
end SourcePart001

