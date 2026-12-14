import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortDefs

namespace GranTwist
open Filter

private lemma scale_PQ {X H : ℝ} (hx : 0 < Real.log X) (hy : 300000 ≤ Real.log (Real.log X))
    (hH : shortRange X H) : smallP X ≤ smallQ H := by
  have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hH.1
  have hq : 0 < smallQ H := Real.rpow_pos_of_pos hH0 _
  have hp : 0 < smallP X := Real.rpow_pos_of_pos hx _
  rw [← Real.log_le_log_iff hp hq, smallP, smallQ, Real.log_rpow hx, Real.log_rpow hH0]
  have hm := pow_le_pow_right₀ (show 1 ≤ Real.log (Real.log X) by linarith) (show 2 ≤ (8:ℕ) by decide)
  have hl := hH.2.2
  push_cast
  linarith only [hm,hl,mul_le_mul_of_nonneg_right hy (show 0 ≤ Real.log (Real.log X) by linarith)]

private lemma scale_GP {X : ℝ} (h : 10 ≤ Real.log X) :
    Real.log (X^5) ^ 20 ≤ smallP X / 2 := by
  have h1 : 1 ≤ Real.log X := by linarith
  have h0 : 0 < Real.log X := by linarith
  rw [Real.log_pow]
  push_cast
  calc
    (5 * Real.log X)^20 ≤ (Real.log X ^ 2)^20 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    _ ≤ smallP X / 2 := by
      rw [← pow_mul, le_div_iff₀ (by norm_num)]
      calc
        _ ≤ Real.log X ^ (2*20) * Real.log X :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Real.log X ^ (2*20+1) := (pow_succ _ _).symm
        _ ≤ smallP X := by
          rw [smallP, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

private lemma scale_size {X H : ℝ} (hX : 1 ≤ X) (hH : shortRange X H)
    (hl : 1 ≤ Real.log H) : H ≤ X ∧ smallQ H ≤ X ^ (1/100:ℝ) ∧
      Real.log (smallQ H) ^ 800 ≤ smallP X := by
  have h : 1 ≤ H := le_trans (by norm_num) hH.1
  have h0 : 0 < H := zero_lt_one.trans_le h
  have hXH : H ≤ X := hH.2.1.trans
    ((Real.rpow_le_rpow_of_exponent_le hX (show (1/100:ℝ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one X))
  have hQ : smallQ H ≤ H := (Real.rpow_le_rpow_of_exponent_le h
      (show (1/50:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one H)
  refine ⟨hXH, hQ.trans hH.2.1, ?_⟩
  have hQ0 : 1 ≤ smallQ H := Real.one_le_rpow h (by norm_num)
  have h1 := Real.log_le_log h0 hXH
  calc
    _ ≤ Real.log X ^ (800:ℕ) :=
      pow_le_pow_left₀ (Real.log_nonneg hQ0)
        (Real.log_le_log (zero_lt_one.trans_le hQ0) (hQ.trans hXH)) _
    _ ≤ smallP X := by
      rw [smallP, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hl.trans h1) (by norm_num)

set_option maxRecDepth 4096 in
private lemma scale_small {X H : ℝ} (hx : 0 < X) (hl : 100 ≤ Real.log X)
    (hs : Real.log (Real.log X) ≤ (1/10000)*Real.log X)
    (hH : shortRange X H) :
    2*H * smallT X ^ 3 ≤ X ^ (1/2:ℝ) ∧ 3*(smallQ H)^2 ≤ X ^ (1/2:ℝ) := by
  have hh : 0 < H := lt_of_lt_of_le (by norm_num) hH.1
  have hx' : 0 < Real.log X := by linarith
  have ht : 0 < smallT X := pow_pos hx' _
  have hq : 0 < smallQ H := Real.rpow_pos_of_pos hh _
  have hH' := Real.log_le_log hh hH.2.1
  rw [Real.log_rpow hx] at hH'
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hh.ne',
      Real.log_pow, smallT, Real.log_pow, Real.log_rpow hx]
    push_cast
    linarith only [hs, hl, hH', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      smallQ, Real.log_rpow hh, Real.log_rpow hx]
    push_cast
    linarith only [hl, hH', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem scale : ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, shortRange X H → Scale X H := by
  have hb := (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1 / 10000 by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 100,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 300000,
    Real.tendsto_log_atTop.eventually hb] with X hX hl hx hy hs H hH
  change 300000 ≤ Real.log (Real.log X) at hy
  have h0 : 0 < X := by linarith
  have h1 : 1 ≤ Real.log X := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hH.1
  have hL : 100 ≤ Real.log H := le_trans (by linarith : (100:ℝ) ≤ Real.log (Real.log X))
    ((le_self_pow₀ (by linarith) (show (8:ℕ) ≠ 0 by decide)).trans hH.2.2)
  obtain ⟨hHX,hQX,hlogP⟩ := scale_size hX hH (by linarith)
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (Real.log_nonneg hX)] at hs
  obtain ⟨hHZ,hQZ⟩ := scale_small h0 hl hs hH
  refine ⟨h1, by linarith, hHX, ?_, scale_PQ (by linarith) hy hH,
    ?_, hQX, scale_GP (by linarith), hlogP, hHZ, hQZ⟩
  · exact hx.trans (Real.self_le_rpow_of_one_le h1 (by norm_num))
  · have hq : 0 < smallQ H := Real.rpow_pos_of_pos hH0 _
    rw [← Real.log_le_log_iff (by positivity) hH0,
      Real.log_mul (by norm_num) hq.ne', smallQ, Real.log_rpow hH0]
    linarith only [hL, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end GranTwist
