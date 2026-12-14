import Conjectures.Goldbach.Ogp05Divisor.AdEst

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

namespace Sieve

lemma count_primes {X : ℕ} (hy : 2 ≤ y X) : ((P X).card:ℝ) + 1 ≤ y X ^ (7:ℕ) := by
  have hsub : P X ⊆ disk (y X) := by
    intro p hp
    rw [mem_disk,N_nat]
    exact (Nat.cast_le.mpr (mem_gPrimaryPrimes.mp hp).2).trans (Nat.floor_le (by linarith))
  have hb := (Nat.cast_le.mpr (card_le_card hsub)).trans
    (disk_le (show 1 ≤ y X by linarith))
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hy 6)
    (show 0 ≤ y X by linarith)
  linarith

lemma steps {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X) :
    ((P X).card + 1 : ℝ)^⌈V X⌉₊ ≤ (X:ℝ)^(1/4:ℝ) := by
  have hv' : 0 < V X := by linarith
  have hx' : 0 ≤ (X:ℝ) := by positivity
  refine (pow_le_pow_left₀ (by positivity) (count_primes hy) _).trans ?_
  unfold y
  rw [← Real.rpow_mul_natCast hx', ← Real.rpow_mul_natCast hx']
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have h := Nat.ceil_lt_add_one hv'.le
  push_cast
  field_simp
  linarith

lemma edge_decay {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X) :
    edge X * ((P X).card + 1 : ℝ)^⌈V X⌉₊ * V X ≤ 172 * X := by
  have hx' : 1 ≤ (X:ℝ) := by linarith
  have hx0 : 0 < (X:ℝ) := by linarith
  have he : edge X ≤ 43 * (X:ℝ)^(1/2:ℝ) := by
    rw [edge,Real.sqrt_eq_rpow]
    linarith [Real.one_le_rpow hx' (show (0:ℝ) ≤ 1/2 by norm_num)]
  have hv' : V X ≤ 4 * (X:ℝ)^(1/4:ℝ) := by
    unfold V
    linarith [log_le_sub_one_of_pos (log_pos (by linarith : 1 < (X:ℝ))),
      log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 1/4)]
  calc
    _ ≤ (43 * (X:ℝ)^(1/2:ℝ)) * (X:ℝ)^(1/4:ℝ) * (4 * (X:ℝ)^(1/4:ℝ)) := by
      have hs := steps hx hv hy
      have : 0 ≤ V X := by linarith
      gcongr
    _ = 172 * X := by
      have h : (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/4:ℝ) * (X:ℝ)^(1/4:ℝ) = X := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      linarith

lemma decay {v l : ℝ} (hv : 1 ≤ v) (hl : l ≤ 2 * v) :
    exp (l/25) * v ≤ 2 * 2^⌈v⌉₊ := by
  have h : v ≤ 2 * exp (v/2) := by linarith [add_one_le_exp (v/2)]
  calc
    _ ≤ exp (l/25) * (2 * exp (v/2)) := by gcongr
    _ = 2 * exp (l/25 + v/2) := by rw [exp_add]; ring
    _ ≤ 2 * exp ((⌈v⌉₊:ℝ) * log 2) := by
      have hb := mul_le_mul_of_nonneg_left log_two_gt_d9.le (by positivity : 0 ≤ (⌈v⌉₊:ℝ))
      gcongr
      linarith [Nat.le_ceil v]
    _ = _ := by rw [exp_nat_mul, exp_log (by norm_num)]

lemma major_decay {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X) :
    major X (P X) 1 ⌈V X⌉₊ * V X ≤ 188 * X := by
  have h : 2 * (π * X) * exp ((∑ p ∈ P X, 1 / N p)/25) / 2^⌈V X⌉₊ * V X ≤
      4 * (π * X) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (decay hv hm) (by positivity : 0 ≤ π * X)]
  rw [major,add_mul,N_one,div_one]
  linarith only [h,edge_decay hx hv hy,
    mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity : (0:ℝ) ≤ X)]

end Sieve
end Dv05Aux
