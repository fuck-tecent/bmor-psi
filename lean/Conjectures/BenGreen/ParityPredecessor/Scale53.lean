import Conjectures.BenGreen.ParityPredecessor.Base53
noncomputable section
open Finset ArithmeticFunction Filter
open scoped Classical
namespace BG53

namespace Scale53
lemma log_tendsto : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma scale (k : ℕ) : ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    (k:ℝ)*L^((1:ℝ)/2-(1/2)/8) ≤ L := by
  have ht : Tendsto (fun H : ℕ => Real.sqrt (Real.log (H:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp log_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop (k:ℝ)),
    log_tendsto.eventually (eventually_ge_atTop 1)] with H hk hL
  let L := Real.log (H:ℝ)
  have h : L^((1:ℝ)/2-(1/2)/8) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  exact (mul_le_mul hk h (by exact Real.rpow_nonneg (by unfold L; linarith) _)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by linarith))
end Scale53

theorem power100 : ∀ᶠ H : ℕ in atTop, ∀ p : ℕ,
    (p:ℝ) ≤ Real.exp ((Real.log (H:ℝ))^((1:ℝ)/2-(1/2)/8)) → p^100≤H := by
  filter_upwards [Scale53.scale 100, eventually_gt_atTop 0] with H hx hH
  intro p hp
  have h := pow_le_pow_left₀ (by positivity) hp 100
  rw [← Real.exp_nat_mul] at h
  have hb := (h.trans (Real.exp_le_exp.mpr hx)).trans_eq
    (Real.exp_log (show (0:ℝ) < H by exact_mod_cast hH))
  exact_mod_cast hb

theorem prod_small (k : ℕ) : ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    Real.exp ((k:ℝ)*L^((1:ℝ)/2-(1/2)/8)) < (2:ℝ)^(⌊2*L⌋₊+1) := by
  filter_upwards [Scale53.scale k] with H hx
  let L := Real.log (H:ℝ)
  have ha : L < ((⌊2*L⌋₊+1 : ℕ):ℝ) * Real.log 2 := by
    push_cast
    have h := Nat.lt_floor_add_one (2*L)
    have hl : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul := mul_lt_mul_of_pos_left hl (show 0 < (⌊2*L⌋₊:ℝ)+1 by positivity)
    linarith
  have h := Real.exp_lt_exp.mpr (lt_of_le_of_lt hx ha)
  rwa [Real.exp_nat_mul (Real.log 2), Real.exp_log (by norm_num : (0:ℝ)<2)] at h

theorem bucket_big (k : ℕ) : ∀ᶠ H : ℕ in atTop,
    10000000*k ≤ ⌊((1:ℝ)/2-(1/2)/4) * Real.log (Real.log (H:ℝ))/Real.log 2⌋₊ := by
  have ht := Real.tendsto_log_atTop.comp Scale53.log_tendsto
  have h := (ht.const_mul_atTop (by norm_num : 0 < (1:ℝ)/2-(1/2)/4)).atTop_div_const
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
  exact (tendsto_nat_floor_atTop.comp h).eventually (eventually_ge_atTop _)

end BG53
