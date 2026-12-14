import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Lift

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.PowerTail.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real Residues CMGold

namespace Residues
variable {L : ℝ} {r m : ℕ}

theorem loss_anti (hL : 1 ≤ L) (hr : m ≤ r) : loss L r ≤ loss L m := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hr)) (log_nonneg hL)

theorem loss_mul (h : 0 < L) (k n : ℕ) :
    L^k * loss L (n+k) = loss L n := by
  rw [loss,loss,← exp_log (pow_pos h k),log_pow,← exp_add]
  congr 1;push_cast;ring

theorem loss_small (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, exp (-c*L) ≤ loss L n := by
  have h := isLittleO_log_id_atTop.bound (show 0 < c / (n+1:ℝ) by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L hL hn
  rw [Real.norm_of_nonneg (log_nonneg hn),id, Real.norm_of_nonneg (zero_le_one.trans hn),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hL
  exact exp_le_exp.mpr (by linarith [log_nonneg hn])

theorem loss_power (h : 0 < L) (r : ℕ) : loss L r = 1 / L^(r:ℝ) := by
  rw [loss,one_div,Real.rpow_def_of_pos h,← exp_neg,neg_mul,mul_comm]

end Residues

theorem ell_pow {p : Idl} (_hp : p ≠ 0) (k : ℕ) :
    ell (p^k) = k * ell p := by
  simp only [ell,mass,map_pow,Nat.cast_pow,Real.log_pow]

def higher (m : ℝ) := (ball (exp m)).filter fun p => IsPrimePow p ∧ ¬Prime p

theorem higher_count {m C : ℝ} (hm : 1 ≤ m)
    (hC : ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x) :
    ((higher m).card:ℝ) ≤ C * exp (m/2) * (3*m) := by
  let V := ball (exp (m/2)) ×ˢ range (⌊2*m⌋₊+1)
  have hs : higher m ⊆ V.image (fun t : Idl × ℕ => t.1 ^ t.2) := by
    intro p hp
    obtain ⟨h₁,⟨q,k,hq,hk,rfl⟩,h₂⟩ := mem_filter.mp hp
    have he : 2 ≤ k := by
      have hk₁ : k ≠ 1 := by rintro rfl;rw [pow_one] at h₂;exact h₂ hq
      omega
    have hq₁ : 1/2 ≤ ell q := by
      have h := log_le_log (by norm_num) (show (2:ℝ) ≤ mass q by
        unfold mass
        exact_mod_cast (show 2 ≤ q.absNorm from prime_norm hq))
      exact le_trans (by linarith [log_two_gt_d9] : 1/2 ≤ log 2) h
    have hu := (ell_le (pow_ne_zero k hq.ne_zero)).mpr ((mem_ball (exp_pos m).le).mp h₁).2
    rw [ell_pow hq.ne_zero] at hu
    have hq₂ : ell q ≤ m/2 := by nlinarith [show (2:ℝ) ≤ k by exact_mod_cast he]
    have hk₂ : (k:ℝ) ≤ 2*m := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    exact mem_image.mpr ⟨(q,k),mem_product.mpr
      ⟨(mem_ball (exp_pos _).le).mpr ⟨hq.ne_zero,(ell_le hq.ne_zero).mp hq₂⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk₂))⟩,rfl⟩
  have ht := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hs).trans card_image_le)
  rw [show V = _ from rfl,card_product,card_range] at ht
  push_cast at ht
  refine ht.trans (mul_le_mul (hC _ (exp_pos _).le) ?_ (by positivity)
    ((Nat.cast_nonneg _).trans (hC _ (exp_pos _).le)))
  linarith [Nat.floor_le (by linarith : 0 ≤ 2*m)]

namespace Channel
variable {F D J : Idl} {r : R}

theorem simple_bound (H : Idl) (r : R) (I : Idl) :
    0 ≤ inClass H r I (fun _ => 1) ∧ inClass H r I (fun _ => 1) ≤ 2 := by
  unfold inClass
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => ?_).trans ?_
  · split <;> norm_num
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast gens_card I

def theta (F D : Idl) (r : R) (J : Idl) (m : ℝ) :=
  ∑ p ∈ primes m, ell p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem prime_change {m C : ℝ} (hm : 1 ≤ m)
    (hC : ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x) :
    |count F D r J (exp m) - theta F D r J m| ≤ 6*C*m^2 * exp (m/2) := by
  let v (p : Idl) := vm p * inClass (F*D) r (p*(F*J)) (fun _ => 1)
  have he : theta F D r J m = ∑ p ∈ primes m, v p := by
    exact sum_congr rfl fun p h => by unfold v; rw [vm_prime (mem_primes.mp h).1];rfl
  have hh : count F D r J (exp m) - theta F D r J m = ∑ p ∈ higher m, v p := by
    rw [he,sub_eq_iff_eq_add,count,higher,primes,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    change v p = _
    by_cases hp : Prime p
    · simp [hp]
    by_cases hq : IsPrimePow p
    · simp [hp,hq]
    simp [v,hp,hq,vm]
  rw [hh]
  have hu (p) (hp : p ∈ higher m) : |v p| ≤ m * 2 := by
    have hv := simple_bound (F*D) r (p*(F*J))
    have h := (mem_ball (exp_pos m).le).mp (mem_filter.mp hp).1
    rw [abs_of_nonneg (show 0 ≤ v p from mul_nonneg (vm_nonneg _) hv.1)]
    exact mul_le_mul ((vm_le_log_absNorm p).trans ((ell_le h.1).mpr h.2)) hv.2 hv.1 (by linarith)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hu).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (higher_count hm hC) (by linarith : 0 ≤ m*2)).trans_eq ?_
  ring

end Channel
end Disc47
