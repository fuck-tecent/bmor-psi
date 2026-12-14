import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.PowerTail

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Ray.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real Residues MaynardFiniteRay

namespace Residues

theorem loss_mono {L m : ℝ} (hL : 0 < L) (hm : L ≤ m) (n : ℕ) :
    loss m n ≤ loss L n :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (log_le_log hL hm) (by simp))

theorem loss_pay {L w t : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (n : ℕ) (h : t ≤ L) :
    t * (w * loss L (n+1)) ≤ w * loss L n := by
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg hw (loss_pos _ _).le)).trans_eq ?_
  rw [mul_comm L,mul_assoc w,loss_rule _ _ hL]

theorem loss_pair {L w : ℝ} (hL : 2 ≤ L) (hw : 0 ≤ w) (n : ℕ) :
    w * loss L (n+1) + w * loss L (n+1) ≤ w * loss L n := by
  rw [← two_mul]
  exact loss_pay (by linarith) hw n hL

end Residues

namespace Channel
variable {F D J : Idl} {r : R} {E m L : ℝ}

theorem theta_approx (n : ℕ) (hE : 0 ≤ E) :
    ∀ᶠ m in atTop, ∀ {F D : Idl} {r : R}, Channel F D r →
      mass D ≤ exp (E * log m) → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
      |theta F D r J m - residueDensity D * exp m| ≤ exp m * loss m n := by
  obtain ⟨A,hA,h⟩ := control ((n+1+1:ℕ):ℝ) E (by positivity) hE
  obtain ⟨C,hC,hc⟩ := ball_count
  filter_upwards [tendsto_exp_atTop.eventually h,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop A,eventually_ge_atTop (6*C),loss_small (n+1+3) (1/2) (by norm_num)] with
    m hm hm₀ hm₁ hm₂ hm₃
  intro F D r hr hu J hj hco
  have hp : 0 < m := by linarith
  have ht : mass D ≤ log (exp m)^E := by
    rw [log_exp,rpow_def_of_pos hp,mul_comm]
    exact hu
  have hk := hm hr ht hj hco
  rw [log_exp] at hk
  have h₁ : |count F D r J (exp m) - residueDensity D * exp m| ≤ exp m * loss m (n+1) := by
    refine hk.trans ?_
    have hv := loss_pay hp (exp_pos m).le (n+1) hm₁
    rw [loss_power hp] at hv
    exact le_trans (le_of_eq (by ring)) hv
  have h₂ : |theta F D r J m - count F D r J (exp m)| ≤ exp m * loss m (n+1) := by
    rw [abs_sub_comm]
    refine (prime_change (by linarith : 1 ≤ m) hc).trans ?_
    calc
      _ ≤ m*m^2 * exp (m/2) := by gcongr
      _ = exp m * (m^3 * exp (-(1/2)*m)) := by
        rw [mul_left_comm (exp m),← exp_add,show m + -(1/2)*m = m/2 by ring]
        ring
      _ ≤ exp m * (m^3 * loss m (n+1+3)) := by gcongr
      _ = _ := by rw [loss_mul hp]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans (loss_pair hm₀ (exp_pos _).le n))

def window (F D : Idl) (r : R) (J : Idl) (L m : ℝ) :=
  ∑ p ∈ band L m, ell p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem win_sub (h : L ≤ m) (F D : Idl) (r : R) (J : Idl) :
    window F D r J L m = theta F D r J m - theta F D r J L := by
  have hb : band L m = primes m \ primes L := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff,mem_band,Disc47.mem_primes]
    constructor
    · rintro ⟨hp,h₁,h₂⟩
      exact ⟨⟨hp,h₂⟩,fun e => h₁.not_ge (Disc47.mem_primes.mp e).2⟩
    · rintro ⟨⟨hp,h₁⟩,h₂⟩
      exact ⟨hp,lt_of_not_ge fun e => h₂ (Disc47.mem_primes.mpr ⟨hp,e⟩),h₁⟩
  have hp : primes L ⊆ primes m := by
    intro p he
    obtain ⟨h₁,h₂⟩ := mem_primes.mp he
    exact mem_primes.mpr ⟨h₁,h₂.trans h⟩
  rw [window,hb,theta,theta,sum_sdiff_eq_sub hp]

def Accurate (L : ℝ) (n : ℕ) (E : ℝ) :=
  ∀ m : ℝ, L ≤ m → ∀ {F D : Idl} {r : R}, Channel F D r →
    mass D ≤ exp (E * log L) → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
    |window F D r J L m - residueDensity D * (exp m - exp L)| ≤ exp m * loss L n

theorem accurate (n : ℕ) (hE : 0 ≤ E) :
    ∀ᶠ L in atTop, Accurate L n E := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (theta_approx (n+1) hE)
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop (2:ℝ)] with L h hl'
  intro m hm F D r hc hd J hj hco
  have hp : 0 < L := by linarith
  have h₁ := hl L h hc hd hj hco
  have h₂ := hl m (h.trans hm) hc
    (hd.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_le_log hp hm) hE))) hj hco
  rw [win_sub hm,mul_sub,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans ?_)
  refine le_trans ?_ (loss_pair hl' (exp_pos m).le n)
  exact add_le_add (mul_le_mul_of_nonneg_left (loss_mono hp hm _) (exp_pos m).le)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hm) (loss_pos _ _).le)

end Channel
end Disc47
