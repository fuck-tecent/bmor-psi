import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.LogRank.TangentScale : (by
  classical
  exact
    ∀ N : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ r : ℝ, 1 ≤ r → ∃ (d : ℕ) (K : ℝ), 2 ≤ d ∧ 2 ≤ K ∧
    (2 + (d : ℝ))^N ≤ Real.log K ∧ 2*r ≤ K^d ∧
    K ≤ Real.exp (C * Real.rpow (Real.log (2+r)) (1-c))) := by
  intro N
  let c : ℝ := 1 / ((N : ℝ) + 2)
  have hc : 0 < c := by unfold c; positivity
  have hlt : c < 1 := (div_lt_one (by positivity : 0 < (N : ℝ) + 2)).mpr (by linarith)
  let C : ℝ := 6 ^ N + 2
  refine ⟨C, c, by unfold C; positivity, hc, hlt, ?_⟩
  intro r hr
  let L := Real.log (2 + r)
  have hr' : 0 < 2 + r := by linarith
  have hl : 1 ≤ L := (Real.le_log_iff_exp_le hr').mpr (by linarith [Real.exp_one_lt_d9])
  have hl' : 0 < L := by linarith
  let u : ℝ := L ^ c
  let v : ℝ := L ^ (1-c)
  have hu : 1 ≤ u := Real.one_le_rpow hl hc.le
  have hv : 1 ≤ v := Real.one_le_rpow hl (by linarith)
  have huv : u * v = L := by
    unfold u v
    rw [← Real.rpow_add hl', show c + (1 - c) = 1 by ring, Real.rpow_one]
  have hpow : u ^ N ≤ v := by
    unfold u v
    rw [← Real.rpow_mul_natCast hl'.le]
    apply Real.rpow_le_rpow_of_exponent_le hl
    have he : c * ((N : ℝ) + 2) = 1 := by
      unfold c
      field_simp
    linarith
  let d := ⌈u⌉₊ + 2
  have hd : u ≤ (d : ℝ) := by
    unfold d
    push_cast
    linarith [Nat.le_ceil u]
  have hd' : 2 + (d : ℝ) ≤ 6 * u := by
    unfold d
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ u by linarith)]
  have hC : 2 ≤ C := by unfold C; linarith [show 0 < (6:ℝ)^N by positivity]
  refine ⟨d, Real.exp (C * v), by unfold d; omega, ?_, ?_, ?_, le_rfl⟩
  · have ha := Real.add_one_le_exp (C*v)
    nlinarith
  · rw [Real.log_exp]
    refine (pow_le_pow_left₀ (by positivity) hd' N).trans ?_
    rw [mul_pow]
    exact mul_le_mul (by unfold C; linarith) hpow (by positivity) (by linarith)
  · rw [← Real.exp_nat_mul]
    have hb : 2 * L ≤ (d : ℝ) * (C*v) := by
      calc
        2 * L = u * (2*v) := by rw [← huv]; ring
        _ ≤ (d : ℝ) * (C*v) := mul_le_mul hd
          (mul_le_mul_of_nonneg_right hC (by linarith)) (by linarith) (by positivity)
    apply le_trans _ (Real.exp_le_exp.mpr hb)
    rw [two_mul L, Real.exp_add, show Real.exp L = 2 + r from Real.exp_log hr']
    nlinarith
