import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic

/-! An integer certificate for reciprocal square roots. -/

namespace CesOsc.Fixed

/-- Check a proposed floor of `S k / √n` by squaring twice. -/
def sqrtCheck (k n y : ℕ) : Bool :=
  let a := Nat.mul (S k) (S k)
  let b := Nat.add y 1
  Nat.ble (Nat.mul (Nat.mul y y) n) a && Nat.blt a (Nat.mul (Nat.mul b b) n)

theorem sqrtCheck_iff (k n y : ℕ) :
    sqrtCheck k n y = true ↔ y ^ 2 * n ≤ S k ^ 2 ∧ S k ^ 2 < (y + 1) ^ 2 * n := by
  change (Nat.ble (y * y * n) (S k * S k) &&
    Nat.blt (S k * S k) ((y + 1) * (y + 1) * n)) = true ↔ _
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, sq]

theorem sqrtCheck_sqrt (k : ℕ) {n : ℕ} (hn : 0 < n) :
    sqrtCheck k n (Nat.sqrt (S k ^ 2 / n)) = true := by
  rw [sqrtCheck_iff, ← Nat.le_div_iff_mul_le hn, ← Nat.div_lt_iff_lt_mul hn]
  exact ⟨Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩

theorem sqrtCheck_bounds {k n y : ℕ} (hn : 0 < n) (h : sqrtCheck k n y = true) :
    0 ≤ 1 / Real.sqrt n - v k 0 y ∧
    1 / Real.sqrt n - v k 0 y < 1 / (S k : ℝ) := by
  obtain ⟨hl, hu⟩ := (sqrtCheck_iff k n y).mp h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := cast_S_pos k
  have hpos : 0 ≤ (S k : ℝ) ^ 2 / n := by positivity
  have hlo : (y : ℝ) ≤ Real.sqrt ((S k : ℝ) ^ 2 / n) := by
    rw [Real.le_sqrt (by positivity) hpos, le_div_iff₀ hn']
    exact_mod_cast hl
  have hup : Real.sqrt ((S k : ℝ) ^ 2 / n) < y + (1 : ℝ) := by
    rw [Real.sqrt_lt hpos (by positivity), div_lt_iff₀ hn']
    exact_mod_cast hu
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hs.le] at hlo hup
  have eq : 1 / Real.sqrt n - v k 0 y =
      ((S k : ℝ) / Real.sqrt n - y) / S k := by
    rw [v, Nat.cast_zero, sub_zero, sub_div, div_right_comm, div_self hs.ne']
  rw [eq]
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hs.le, (div_lt_div_iff_of_pos_right hs).mpr
    (by linarith only [hup])⟩

theorem sqrtCheck_bound {k n y : ℕ} (hn : 0 < n) (h : sqrtCheck k n y = true) :
    |1 / Real.sqrt n - v k 0 y| ≤ 1 / (S k : ℝ) := by
  rw [abs_of_nonneg (sqrtCheck_bounds hn h).1]
  exact (sqrtCheck_bounds hn h).2.le

theorem sqrt_recip_le_one {n : ℕ} (hn : 0 < n) : |1 / Real.sqrt n| ≤ 1 := by
  have h : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  rw [abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le zero_lt_one h |>.trans_eq (one_div_one)

end CesOsc.Fixed
