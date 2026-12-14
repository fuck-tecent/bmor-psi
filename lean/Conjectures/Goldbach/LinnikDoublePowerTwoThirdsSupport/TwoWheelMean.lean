import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPrimeMean
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoWheelMean -/
section

/-! Normalization of the first moment of the weighted prime signal. -/

namespace Lin2
open Finset Filter LinnikK3Outside.SteppedVariance
open scoped Topology

variable {H : ℕ} [NeZero H] {W : ℕ → ℝ}

private theorem row_shift_eq (hw : Function.Periodic W H) (i : ℕ) :
    rowMean H (fun a => W (a + jump i)) = Wheel.one H W i := by
  have hH : (H:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  rw [rowMean, Wheel.one, mul_sum, mul_sum]
  refine sum_bij' (fun n _ => (n:ZMod H) + (jump i : ZMod H))
    (fun x _ => (x - (jump i : ZMod H)).val) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => mem_range.mpr (ZMod.val_lt _)
  · intro n hn
    rw [add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]
  · intro x _
    rw [ZMod.natCast_zmod_val, sub_add_cancel]
  · intro n hn
    rw [add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn),
      ← Nat.cast_add, ZMod.val_natCast, hw.map_mod_nat, model]
    by_cases h : n.Coprime H
    · rw [ite_eq_left h, ite_eq_left h]
      field_simp
    · simp [h]

private theorem row_forward_eq (h : Wheel.Fits H W) {D : ℕ} (hD : 0 < D) :
    rowMean H (forward D W) = 1 := by
  have he (n : ℕ) : (if n.Coprime H then forward D W n else 0) =
      (D:ℝ)⁻¹ * ∑ i ∈ Icc 1 D, if n.Coprime H then W (n + jump i) else 0 := by
    by_cases hn : n.Coprime H <;> simp [hn, forward]
  calc
    rowMean H (forward D W) =
        (D:ℝ)⁻¹ * ∑ i ∈ Icc 1 D, rowMean H (fun n => W (n + jump i)) := by
      simp only [rowMean, he]
      rw [← mul_sum, sum_comm, mul_left_comm, ← mul_sum]
    _ = 1 := by
      simp only [row_shift_eq h.1, h.2.2.2.1, sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)

private theorem jump_periodic (h : Wheel.Fits H W) (i n : ℕ) :
    W (n + jump (i+(H/2).totient)) = W (n + jump i) := by
  have he : 2 * (H/2) = H := Nat.mul_div_cancel' h.2.2.1
  have hc : Nat.Coprime 2 (H/2) :=
    (Nat.squarefree_mul_iff.mp (show Squarefree (2 * (H/2)) by rw [he]; exact h.2.1)).1
  have hj : jump (i+(H/2).totient) ≡ jump i [MOD H] := by
    have hm := ((Nat.ModEq.pow_totient hc).mul_left (2^i)).mul_left' 2
    rw [he, mul_one, ← pow_add, ← pow_succ', ← pow_succ'] at hm
    exact hm
  rw [← h.1.map_mod_nat (n + jump (i+(H/2).totient)), ← h.1.map_mod_nat (n + jump i)]
  exact congrArg W (hj.add_left n)

theorem Wheel.Fits.signal_mean (h : Wheel.Fits H W) :
    Tendsto (fun N => mean N (cap N (len N)) (signal W (1/50) N (len N))) atTop (𝓝 1) := by
  have hH : 0 < H := Nat.pos_of_ne_zero (NeZero.ne H)
  have hD : 0 < (H/2).totient :=
    Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hH h.2.2.1) (by decide))
  simpa only [row_forward_eq h hD] using
    signal_limit hH hD W h.1 (jump_periodic h) (1/50)

end Lin2

end
