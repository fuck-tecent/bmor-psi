import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceComparison
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylFiniteShiftV1

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

def powerIncrement (d n q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, (n + q) ^ i * n ^ (d - 1 - i)

def monomialLinearPhase (d : ℕ) (α ξ : ℝ) (n : ℕ) : ℝ :=
  α * (n : ℝ) ^ d + ξ * (n : ℝ)

theorem powerIncrement_identity (d n q : ℕ) :
    q * powerIncrement d n q + n ^ d = (n + q) ^ d := by
  have hd := geom_sum₂_mul_of_ge (show n ≤ n + q by omega) d
  have he : n + q - n = q := by omega
  rw [he] at hd
  have hp : n ^ d ≤ (n + q) ^ d := Nat.pow_le_pow_left (by omega) d
  calc
    _ = powerIncrement d n q * q + n ^ d := by ring
    _ = ((n + q) ^ d - n ^ d) + n ^ d := by rw [show powerIncrement d n q * q =
      (n + q) ^ d - n ^ d from hd]
    _ = _ := Nat.sub_add_cancel hp

theorem powerIncrement_bound (d n q N : ℕ) (hn : n ≤ 2 * N) (hq : q ≤ N) :
    powerIncrement d n q ≤ d * (3 * N) ^ (d - 1) := by
  have hnq : n + q ≤ 3 * N := by omega
  have hn' : n ≤ 3 * N := by omega
  calc
    _ ≤ ∑ _i ∈ Finset.range d, (3 * N) ^ (d - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hid : i + (d - 1 - i) = d - 1 := by
        have := Finset.mem_range.mp hi
        omega
      calc
        _ ≤ (3 * N) ^ i * (3 * N) ^ (d - 1 - i) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hnq i) (Nat.pow_le_pow_left hn' _)
        _ = _ := by rw [← pow_add, hid]
    _ = _ := by simp [nsmul_eq_mul]

theorem power_shift_pointwise (d n q : ℕ) (α ξ : ℝ) (a : ℤ) :
    ‖KcNpc.eK (monomialLinearPhase d α ξ (n + q)) -
      KcNpc.eK ((q : ℝ) * ξ) * KcNpc.eK (monomialLinearPhase d α ξ n)‖ ≤
      2 * Real.pi * |(q : ℝ) * α - (a : ℝ)| * (powerIncrement d n q : ℝ) := by
  let b := powerIncrement d n q
  have hR : (q : ℝ) * (b : ℝ) + (n : ℝ) ^ d =
      ((n : ℝ) + (q : ℝ)) ^ d := by
    exact_mod_cast powerIncrement_identity d n q
  have hphase : monomialLinearPhase d α ξ (n + q) -
      (monomialLinearPhase d α ξ n + (q : ℝ) * ξ + (a : ℝ) * (b : ℝ)) =
      ((q : ℝ) * α - (a : ℝ)) * (b : ℝ) := by
    dsimp only [monomialLinearPhase]
    push_cast
    rw [← hR]
    ring
  have hint : (a : ℝ) * (b : ℝ) = ((a * (b : ℤ) : ℤ) : ℝ) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  have hcenter : KcNpc.eK
      (monomialLinearPhase d α ξ n + (q : ℝ) * ξ + (a : ℝ) * (b : ℝ)) =
      KcNpc.eK ((q : ℝ) * ξ) * KcNpc.eK (monomialLinearPhase d α ξ n) := by
    rw [hint, KcNpc.parseval_eK_shift, KcNpc.parseval_eK_add]
    ring
  calc
    _ = ‖KcNpc.eK (monomialLinearPhase d α ξ (n + q)) - KcNpc.eK
        (monomialLinearPhase d α ξ n + (q : ℝ) * ξ + (a : ℝ) * (b : ℝ))‖ := by
      rw [hcenter]
    _ ≤ 2 * Real.pi * |monomialLinearPhase d α ξ (n + q) -
        (monomialLinearPhase d α ξ n + (q : ℝ) * ξ + (a : ℝ) * (b : ℝ))| :=
      KcNpc.model_eK_lip _ _
    _ = _ := by
      rw [hphase, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b)]
      ring

theorem power_nonresonant (d N ℓ u q : ℕ) (α ξ V : ℝ) (a : ℤ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hℓ : ℓ ≤ N) (hu : u + ℓ ≤ 2 * N)
    (hq : q ≤ N) (hV : 0 ≤ V)
    (happrox : |(q : ℝ) * α - (a : ℝ)| ≤ V / (N : ℝ) ^ d) :
    ‖1 - KcNpc.eK ((q : ℝ) * ξ)‖ *
      ‖∑ j ∈ Icc 1 ℓ, KcNpc.eK (monomialLinearPhase d α ξ (u + j))‖ ≤
      2 * (q : ℝ) + (2 * Real.pi * (d : ℝ) * (3 : ℝ) ^ (d - 1)) * V := by
  let f : ℕ → ℂ := fun j => KcNpc.eK (monomialLinearPhase d α ξ (u + j))
  let δ : ℝ := 2 * Real.pi * (V / (N : ℝ) ^ d) *
    ((d : ℝ) * (3 * (N : ℝ)) ^ (d - 1))
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hf : ∀ j : ℕ, ‖f j‖ ≤ 1 := by
    intro j
    exact (KcNpc.parseval_norm_eK _).le
  have hpoint : ∀ j ∈ Icc 1 ℓ, ‖f (j + q) - KcNpc.eK ((q : ℝ) * ξ) * f j‖ ≤ δ := by
    intro j hj
    have hjℓ := (Finset.mem_Icc.mp hj).2
    have hn : u + j ≤ 2 * N := by omega
    have hinc : (powerIncrement d (u + j) q : ℝ) ≤
        (d : ℝ) * (3 * (N : ℝ)) ^ (d - 1) := by
      exact_mod_cast powerIncrement_bound d (u + j) q N hn hq
    have hp := power_shift_pointwise d (u + j) q α ξ a
    have hp' : ‖f (j + q) - KcNpc.eK ((q : ℝ) * ξ) * f j‖ ≤
        2 * Real.pi * |(q : ℝ) * α - (a : ℝ)| * (powerIncrement d (u + j) q : ℝ) := by
      simpa only [f, Nat.add_assoc] using hp
    refine hp'.trans ?_
    dsimp only [δ]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left happrox (by positivity : 0 ≤ 2 * Real.pi))
      hinc (Nat.cast_nonneg _) (by positivity)
  have hb := nonresonant_of_pointwise f (KcNpc.eK ((q : ℝ) * ξ)) ℓ q δ hf hpoint
  have hℓR : (ℓ : ℝ) ≤ N := by exact_mod_cast hℓ
  have hpow : (N : ℝ) ^ d = (N : ℝ) ^ (d - 1) * (N : ℝ) := by
    rw [← pow_succ]
    congr 1
    omega
  have hcancel : (N : ℝ) * δ =
      (2 * Real.pi * (d : ℝ) * (3 : ℝ) ^ (d - 1)) * V := by
    dsimp only [δ]
    rw [mul_pow, hpow]
    field_simp [ne_of_gt hNr] <;> ring
  have hscaled : (ℓ : ℝ) * δ ≤
      (2 * Real.pi * (d : ℝ) * (3 : ℝ) ^ (d - 1)) * V := by
    exact (mul_le_mul_of_nonneg_right hℓR hδ).trans_eq hcancel
  exact hb.trans (add_le_add le_rfl hscaled)

end KcNpcShift
