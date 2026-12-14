import Mathlib

/- Derived from FixedDiameterClusterPowerExceptions.EulerTail in the same project. -/

/-!
# Large prime divisors of a bounded nonzero integer

The product of t distinct primes larger than D is at least D^t. Thus the
sum of 1/(p-1) over such divisors of V ≤ X^K is at most K log X/(D log D).
-/

namespace FixedCluster

open Finset Filter

theorem euler_cut_tendsto :
    Tendsto (fun X : ℕ => ⌊Real.log X / 100000⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))

theorem prime_set_card_pow (S : Finset ℕ) (D : ℕ) (hS : ∀ p ∈ S, D < p) :
    D ^ S.card ≤ ∏ p ∈ S, p := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod fun p hp => (hS p hp).le

theorem prime_set_inv_le (S : Finset ℕ) {D : ℕ} (hD : 0 < D) (hS : ∀ p ∈ S, D < p) :
    (∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤ S.card / (D : ℝ) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  calc
    _ ≤ ∑ _p ∈ S, 1 / (D : ℝ) := by
      refine sum_le_sum fun p hp => one_div_le_one_div_of_le hd ?_
      have ht : (D : ℝ) + 1 ≤ p := by exact_mod_cast hS p hp
      linarith
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one_div]

theorem prime_divisor_tail (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ V : ℕ, V ≠ 0 → V ≤ X^K →
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ⌊Real.log X / 100000⌋₊ < p ∧ p ∣ V) →
        (∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤ ε := by
  have hlt := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp euler_cut_tendsto)
  filter_upwards [euler_cut_tendsto.eventually (eventually_ge_atTop 2),
    hlt.eventually (eventually_ge_atTop ((K : ℝ) * 200000 / ε))] with X hD hlog
  intro V hV hVX S hS
  let D := ⌊Real.log X / 100000⌋₊
  change 2 ≤ D at hD
  change (K : ℝ) * 200000 / ε ≤ Real.log D at hlog
  have h1 : (1 : ℝ) < D := by exact_mod_cast hD
  have hd : (0 : ℝ) < D := by linarith
  have hltD : ∀ p ∈ S, D < p := fun p hp => (hS p hp).2.1
  have hsubs : S ⊆ V.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2.2, hV⟩
  have hprod : D ^ S.card ≤ X ^ K := by
    have hdvd : (∏ p ∈ S, p) ∣ V :=
      (prod_dvd_prod_of_subset _ _ (fun p => p) hsubs).trans (Nat.prod_primeFactors_dvd V)
    exact (prime_set_card_pow S D hltD).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hV) hdvd).trans hVX)
  have hlogprod := Real.log_le_log (pow_pos hd S.card)
    (show (D : ℝ) ^ S.card ≤ (X : ℝ) ^ K by exact_mod_cast hprod)
  rw [Real.log_pow, Real.log_pow] at hlogprod
  have hX : Real.log X ≤ 200000 * D := by
    have hfloor : Real.log X / 100000 < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  refine (prime_set_inv_le S (by omega : 0 < D) hltD).trans ((div_le_iff₀ hd).mpr ?_)
  apply le_of_mul_le_mul_right _ (Real.log_pos h1)
  calc
    _ ≤ (K : ℝ) * Real.log X := hlogprod
    _ ≤ K * (200000 * (D : ℝ)) := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
    _ ≤ ε * D * Real.log D := by
      have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hlog) hd.le
      linarith

end FixedCluster
