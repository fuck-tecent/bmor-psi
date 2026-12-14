import Conjectures.Goldbach.Ogp05Divisor.DvBase
import Conjectures.Goldbach.Ogp05Divisor.AdTransfer

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

open Dv05Aux.Sieve

lemma mod_ne (k : ℕ) : modulus k ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero k (mem_gPrimaryPrimes.mp hp).1.2.ne_zero

lemma mod_upper {k : ℕ} (hk : 1 ≤ k) :
    log (N (modulus k)) ≤ 47 * (k:ℝ)^3 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb : ((primes k).card:ℝ) ≤ 47 * k := by
    refine (Nat.cast_le.mpr (card_le_card (show primes k ⊆ disk k from ?_))).trans
      (disk_le hk')
    intro p hp
    rw [mem_disk,N_nat,Nat.cast_le]
    exact (mem_gPrimaryPrimes.mp hp).2
  rw [modulus,N_prod,Real.log_prod (s:=primes k) (fun p hp =>
    (N_pos (pow_ne_zero k (mem_gPrimaryPrimes.mp hp).1.2.ne_zero)).ne')]
  calc
    _ ≤ ∑ _p ∈ primes k, (k:ℝ) * k := by
      apply sum_le_sum
      intro p hp
      rw [N_pow,Real.log_pow]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (Real.log_le_self (N_nn p)).trans ?_
      rw [N_nat,Nat.cast_le]
      exact (mem_gPrimaryPrimes.mp hp).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (k:ℝ)*k)).trans_eq
        (by ring)

theorem mod_small : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ 2*V X →
    N (modulus k) ≤ (X:ℝ)^(1/8:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/4000)
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with X hh hx hx' k hk hv
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast hx'
  change 1 ≤ log (X:ℝ) at hx
  have hV : 0 ≤ V X := log_nonneg hx
  change ‖(V X)^(3:ℝ)‖ ≤ 1/4000 * ‖log X ^ (1:ℝ)‖ at hh
  rw [Real.rpow_one,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by linarith),show (3:ℝ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast] at hh
  rw [← log_le_log_iff (N_pos (mod_ne k)) (by positivity),log_rpow hx0]
  have hi := pow_le_pow_left₀ (by positivity) hv 3
  linarith only [mod_upper hk,hi,hh, hx]

lemma edge_q {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    {s : Finset G} (hs : s ⊆ P X) {q : G} (hq : N q ≤ (X:ℝ)^(1/8:ℝ)) :
    N q * (edge X * ((s.card:ℝ)+1)^⌈V X⌉₊) * V X ≤ 344 * X := by
  have hx0 : 0 < (X:ℝ) := by linarith
  have hx' : 1 ≤ (X:ℝ) := by linarith
  have he : edge X ≤ 43 * (X:ℝ)^(1/2:ℝ) := by
    rw [edge,Real.sqrt_eq_rpow]
    linarith [Real.one_le_rpow hx' (show (0:ℝ) ≤ 1/2 by norm_num)]
  have hv' : V X ≤ 8 * (X:ℝ)^(1/8:ℝ) := by
    unfold V
    linarith [log_le_sub_one_of_pos (log_pos (by linarith : 1 < (X:ℝ))),
      log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 1/8)]
  have hc : ((s.card:ℝ)+1)^⌈V X⌉₊ ≤ (X:ℝ)^(1/4:ℝ) := by
    apply le_trans _ (steps hx hv hy)
    have := card_le_card hs
    gcongr
  have hn := N_nn q
  have he0 : 0 ≤ edge X := by unfold edge; positivity
  have hv0 : 0 ≤ V X := by linarith
  calc
    _ ≤ (X:ℝ)^(1/8:ℝ) * (43 * (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/4:ℝ)) *
        (8 * (X:ℝ)^(1/8:ℝ)) := by gcongr
    _ = 344 * X := by
      have h : (X:ℝ)^(1/8:ℝ) * (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/4:ℝ) *
          (X:ℝ)^(1/8:ℝ) = X := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      linarith

end Dv05
