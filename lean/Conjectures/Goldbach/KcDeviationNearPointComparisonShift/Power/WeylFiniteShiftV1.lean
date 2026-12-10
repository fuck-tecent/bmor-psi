import Mathlib

open Finset
open scoped Classical

namespace KcNpcShift

def natWindowSum (f : ℕ → ℂ) (ℓ : ℕ) : ℂ := ∑ n ∈ Icc 1 ℓ, f n

theorem nat_window_one_shift (f : ℕ → ℂ) (ℓ : ℕ) :
    natWindowSum (fun n => f (n + 1)) ℓ - natWindowSum f ℓ = f (ℓ + 1) - f 1 := by
  unfold natWindowSum
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ℓ + 1) (fun n => f (n + 1)),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ ℓ + 1) f]
    linear_combination ih

theorem nat_window_shift_norm (f : ℕ → ℂ) (ℓ q : ℕ)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    ‖natWindowSum (fun n => f (n + q)) ℓ - natWindowSum f ℓ‖ ≤ 2 * (q : ℝ) := by
  induction q with
  | zero => simp [natWindowSum]
  | succ q ih =>
    have hfun : (fun n => f (n + (q + 1))) = (fun n => f ((n + 1) + q)) := by
      funext n
      congr 1
      omega
    rw [hfun]
    have hone : ‖natWindowSum (fun n => f ((n + 1) + q)) ℓ -
        natWindowSum (fun n => f (n + q)) ℓ‖ ≤ 2 := by
      rw [nat_window_one_shift (fun n => f (n + q)) ℓ]
      calc
        _ ≤ ‖f ((ℓ + 1) + q)‖ + ‖f (1 + q)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [hf ((ℓ + 1) + q), hf (1 + q)]
    calc
      _ = ‖(natWindowSum (fun n => f ((n + 1) + q)) ℓ -
          natWindowSum (fun n => f (n + q)) ℓ) +
          (natWindowSum (fun n => f (n + q)) ℓ - natWindowSum f ℓ)‖ := by
        congr 1
        ring
      _ ≤ ‖natWindowSum (fun n => f ((n + 1) + q)) ℓ -
          natWindowSum (fun n => f (n + q)) ℓ‖ +
          ‖natWindowSum (fun n => f (n + q)) ℓ - natWindowSum f ℓ‖ := norm_add_le _ _
      _ ≤ 2 + 2 * (q : ℝ) := add_le_add hone ih
      _ = 2 * ((q + 1 : ℕ) : ℝ) := by push_cast; ring

theorem nonresonant_from_shift (f : ℕ → ℂ) (z : ℂ) (ℓ q : ℕ) (E : ℝ)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (hshift : ‖natWindowSum (fun n => f (n + q)) ℓ - z * natWindowSum f ℓ‖ ≤ E) :
    ‖1 - z‖ * ‖natWindowSum f ℓ‖ ≤ 2 * (q : ℝ) + E := by
  have hb : ‖natWindowSum f ℓ - natWindowSum (fun n => f (n + q)) ℓ‖ ≤ 2 * (q : ℝ) := by
    rw [norm_sub_rev]
    exact nat_window_shift_norm f ℓ q hf
  calc
    _ = ‖(1 - z) * natWindowSum f ℓ‖ := (norm_mul _ _).symm
    _ = ‖(natWindowSum f ℓ - natWindowSum (fun n => f (n + q)) ℓ) +
        (natWindowSum (fun n => f (n + q)) ℓ - z * natWindowSum f ℓ)‖ := by
      congr 1
      ring
    _ ≤ ‖natWindowSum f ℓ - natWindowSum (fun n => f (n + q)) ℓ‖ +
        ‖natWindowSum (fun n => f (n + q)) ℓ - z * natWindowSum f ℓ‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hb hshift

theorem nonresonant_of_pointwise (f : ℕ → ℂ) (z : ℂ) (ℓ q : ℕ) (δ : ℝ)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (hpoint : ∀ n ∈ Icc 1 ℓ, ‖f (n + q) - z * f n‖ ≤ δ) :
    ‖1 - z‖ * ‖natWindowSum f ℓ‖ ≤ 2 * (q : ℝ) + (ℓ : ℝ) * δ := by
  apply nonresonant_from_shift f z ℓ q ((ℓ : ℝ) * δ) hf
  have hid : natWindowSum (fun n => f (n + q)) ℓ - z * natWindowSum f ℓ =
      ∑ n ∈ Icc 1 ℓ, (f (n + q) - z * f n) := by
    simp only [natWindowSum, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hid]
  calc
    _ ≤ ∑ n ∈ Icc 1 ℓ, ‖f (n + q) - z * f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 ℓ, δ := Finset.sum_le_sum hpoint
    _ = _ := by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]

end KcNpcShift
