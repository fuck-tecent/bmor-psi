import Mathlib

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/BalancedWindow.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Reciprocal primes in a short interval of exponents

Finite summation by parts and Chebyshev's upper bound give a uniform bound
for the sum of log p / p. Only the logarithmic length of the interval enters.
-/

noncomputable section
namespace HBFixedSieve.Balanced
open Finset

private def logMass (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S.filter (· ≤ n), Real.log p

private def abel (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S.filter (· ≤ n), Real.log p * (1 / (p : ℝ) - 1 / (n : ℝ))

private lemma logMass_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    logMass S n ≤ 4 * n := by
  have hsub : S.filter (· ≤ n) ⊆ n.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, hS p (mem_filter.mp hp).1⟩
  have h4 : Real.log 4 ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    logMass S n ≤ ∑ p ∈ n.primesLE, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ = Chebyshev.theta n := (Chebyshev.theta_eq_sum_primesLE_log n).symm
    _ ≤ Real.log 4 * (n : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)

private lemma abel_succ (S : Finset ℕ) (n : ℕ) :
    abel S (n+1) = abel S n +
      logMass S n * (1 / (n : ℝ) - 1 / ((n+1 : ℕ) : ℝ)) := by
  let f (p : ℕ) := Real.log p * (1 / (p : ℝ) - 1 / ((n+1 : ℕ) : ℝ))
  have heq : ∑ p ∈ S.filter (· ≤ n), f p = abel S (n+1) := by
    refine sum_subset (fun p hp => mem_filter.mpr
      ⟨(mem_filter.mp hp).1, Nat.le.step (mem_filter.mp hp).2⟩) ?_
    intro p hp hpn
    have hp' := mem_filter.mp hp
    have hne : ¬ p ≤ n := fun h => hpn (mem_filter.mpr ⟨hp'.1, h⟩)
    have : p = n+1 := by omega
    simp [this, f]
  rw [← heq, abel, logMass, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by unfold f; ring

private lemma abel_step_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 0 < n) :
    abel S (n+1) ≤ abel S n + 4 * (Real.log (n+1 : ℕ) - Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff := sub_nonneg.mpr (one_div_le_one_div_of_le hn0
    (show (n : ℝ) ≤ (n : ℝ)+1 by linarith))
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
  rw [Real.log_div hn0.ne' hn1.ne'] at hlog
  rw [abel_succ, add_le_add_iff_left, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ 4 * (n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (logMass_le hS n) hdiff
    _ = 4 * (1 - (n : ℝ) / ((n : ℝ) + 1)) := by field_simp
    _ ≤ _ := by linarith

private lemma abel_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hmin : ∀ p ∈ S, a ≤ p) :
    abel S b ≤ 4 * (Real.log b - Real.log a) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [sub_self, mul_zero]
    apply le_of_eq
    refine sum_eq_zero fun p hp => ?_
    have hp' := mem_filter.mp hp
    rw [le_antisymm hp'.2 (hmin p hp'.1), sub_self, mul_zero]
  | succ b hb ih =>
    exact (abel_step_bound hS (lt_of_lt_of_le ha hb)).trans (by linarith)

private lemma log_sum_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hmin : ∀ p ∈ S, a ≤ p) (hmax : ∀ p ∈ S, p ≤ b) :
    ∑ p ∈ S, Real.log p / p ≤ 4 * (Real.log b - Real.log a) + 4 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
  have hf : S.filter (· ≤ b) = S := filter_true_of_mem hmax
  have hlog : logMass S b * (1 / b) ≤ 4 :=
    (mul_le_mul_of_nonneg_right (logMass_le hS b) (by positivity : 0 ≤ 1 / (b : ℝ))).trans_eq
      (by field_simp)
  calc
    _ = abel S b + logMass S b * (1 / b) := by
      rw [abel, logMass, hf, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := add_le_add (abel_le hS ha hab hmin) hlog

def window (H : ℕ) (δ : ℝ) : Finset ℕ :=
  H.primesLE.filter fun p =>
    (H : ℝ) ^ ((1 : ℝ)/2 - 2*δ) ≤ p ∧ (p : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ)/2 + δ)

/-- An interval of width 3 δ in exponents has reciprocal prime mass at most
64 δ once δ log H is at least one. -/
theorem window_le {H : ℕ} {δ : ℝ} (hH : 1 < H) (hd : δ ≤ 1/8)
    (hlog : 1 ≤ δ * Real.log H) :
    ∑ p ∈ window H δ, (1 : ℝ) / p ≤ 64 * δ := by
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH1
  have hL := Real.log_pos hH1
  have hd0 : 0 < δ := pos_of_mul_pos_left (zero_lt_one.trans_le hlog) hL.le
  let S := window H δ
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have hprime : ∀ p ∈ S, p.Prime := fun _ hp =>
      Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    have ha : a ∈ S := S.min'_mem hS
    have hb : b ∈ S := S.max'_mem hS
    have ha0 := (hprime a ha).pos
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (hprime b hb).pos
    have hmin : ∀ p ∈ S, a ≤ p := fun _ hp => S.min'_le _ hp
    have hmax : ∀ p ∈ S, p ≤ b := fun _ hp => S.le_max' _ hp
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hH0 _) (mem_filter.mp ha).2.1
    have hlb := Real.log_le_log hb0 (mem_filter.mp hb).2.2
    rw [Real.log_rpow hH0] at hla hlb
    have hlogmin : Real.log H / 4 ≤ Real.log a := by
      nlinarith only [hla, mul_le_mul_of_nonneg_right hd hL.le]
    have hsum := log_sum_le hprime ha0 (hmin _ hb) hmin hmax
    apply le_of_mul_le_mul_left _ (show 0 < Real.log H / 4 by positivity)
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ S, Real.log p / p := by
        apply sum_le_sum
        intro p hp
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (hlogmin.trans
          (Real.log_le_log (by exact_mod_cast ha0) (by exact_mod_cast hmin p hp)))
          (Nat.cast_nonneg _)
      _ ≤ _ := by linarith only [hsum, hla, hlb, hlog]
  · rw [show window H δ = ∅ from not_nonempty_iff_eq_empty.mp hS, sum_empty]
    positivity

end HBFixedSieve.Balanced
