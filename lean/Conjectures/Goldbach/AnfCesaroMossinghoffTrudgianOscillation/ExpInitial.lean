import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ExpRound

/-! Scaling by 2^64 makes each Taylor factor at most 2^(-96). -/

noncomputable section
namespace CesOsc.ExpEval
open Fixed

def smallAngle (k x : ℕ) : ℝ := (x : ℝ) / S k / 2^64

private theorem smallAngle_bound (k x : ℕ) (hx : (x : ℝ) / S k ≤ 65536) :
    smallAngle k x ^ 2 ≤ 1 / (2 : ℝ)^96 := by
  have h : smallAngle k x ≤ 1 / (2 : ℝ)^48 := by
    unfold smallAngle
    exact (div_le_div_of_nonneg_right hx (by positivity : (0:ℝ) ≤ 2^64)).trans
      (by norm_num)
  have h0 : 0 ≤ smallAngle k x := by unfold smallAngle; positivity
  exact (pow_le_pow_left₀ h0 h 2).trans (by norm_num)

private theorem cosSquare_bounds (k x : ℕ) :
    0 ≤ (S k : ℝ) * smallAngle k x ^ 2 - cosSquare k x ∧
    (S k : ℝ) * smallAngle k x ^ 2 - cosSquare k x < 1 := by
  have hs : (S k : ℝ) * smallAngle k x ^ 2 = ((x*x : ℕ) : ℝ) / S (k+128) := by
    unfold smallAngle S
    push_cast
    rw [pow_add]
    field_simp
  rw [hs]
  exact floor_bounds (k+128) (x*x)

private theorem small_power_bound (k n : ℕ) (hn : k ≤ 96 * n) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1 / (2 : ℝ)^96) :
    (S k : ℝ) * u^n ≤ 1 := by
  calc
    _ ≤ (S k : ℝ) * (1 / (2 : ℝ)^96)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu' _) (cast_S_pos k).le
    _ = (2 : ℝ)^k / 2^(96*n) := by
      rw [div_pow, one_pow, ← pow_mul, S, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, mul_one]
    _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      exact pow_le_pow_right₀ (by norm_num) hn)

set_option maxRecDepth 4096 in
theorem initial_bounds (k x : ℕ) (hx : (x : ℝ) / S k ≤ 65536) :
    cosInitial k x ≤ S k ∧
    |(cosInitial k x : ℝ) - S k * (1 - Real.cos (smallAngle k x))| ≤ 6 := by
  let n := k / 96 + 1
  have hu := smallAngle_bound k x hx
  have hy : (smallAngle k x)^2 ≤ 1/2 := hu.trans (by norm_num)
  obtain ⟨ha,hb⟩ := cosSquare_bounds k x
  obtain ⟨hc,hd⟩ := horner_bounds k (cosSquare k x) (sq_nonneg (smallAngle k x)) hy ha hb n 0
  have hpow := small_power_bound k (n+1) (by unfold n; omega) (sq_nonneg (smallAngle k x)) hu
  have herr : |(S k : ℝ) * (Real.cos (smallAngle k x) - (1 - exactHorner ((smallAngle k x)^2) n 0))| ≤ 2 := by
    rw [abs_mul, abs_of_pos (cast_S_pos k)]
    refine (mul_le_mul_of_nonneg_left (exactHorner_error (smallAngle k x) hy n) (cast_S_pos k).le).trans ?_
    change (S k : ℝ) * ((smallAngle k x)^2)^(n+1) ≤ 1 at hpow
    linarith
  refine ⟨hc, ?_⟩
  change |(cosHorner k (S k) (cosSquare k x) n 0 : ℝ) - S k * (1 - Real.cos (smallAngle k x))| ≤ 6
  rw [abs_le] at hd herr ⊢
  constructor <;> linarith

end CesOsc.ExpEval
