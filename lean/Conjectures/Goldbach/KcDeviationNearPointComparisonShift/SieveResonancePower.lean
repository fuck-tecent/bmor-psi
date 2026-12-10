import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SieveResonance

/- Resonance prime-product arithmetic, with every finite product bound proved below. -/
noncomputable section
namespace KcNpcShift
open Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ)

/-- Pairwise coprime divisors of q have product dividing q. -/
theorem selected_moduli_product_dvd
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℕ) (S : Finset ι) (hs : ∀ i ∈ S, m i ∣ q) :
    (∏ i ∈ S, m i) ∣ q := by
  classical
  have hdiv (T : Finset ι) : (∀ i ∈ T, m i ∣ q) → (∏ i ∈ T, m i) ∣ q := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      intro ht
      have hc : (m a).Coprime (∏ i ∈ T, m i) := by
        apply Nat.Coprime.prod_right
        intro i hi
        exact hcop a i (by intro h; subst i; exact ha hi)
      rw [Finset.prod_insert ha]
      exact hc.mul_dvd_of_dvd_of_dvd
        (ht a (Finset.mem_insert_self _ _))
        (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)))
  exact hdiv S hs

/-- The large-modulus threshold pays for all five choices per resonant coordinate. -/
theorem resonant_five_power_le
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (D q : ℕ) (hD : 0 < D) (hq : 0 < q)
    (hlarge : ∀ i, 5 ^ (2 * D) ≤ m i) :
    (5 : ℝ) ^ ((Finset.univ.filter (fun i => m i ∣ q)).card) ≤
      (q : ℝ) ^ (1 / (2 * (D : ℝ))) := by
  classical
  let J : Finset ι := Finset.univ.filter (fun i => m i ∣ q)
  have hdvd : (∏ i ∈ J, m i) ∣ q :=
    selected_moduli_product_dvd m hcop q J (fun i hi => (Finset.mem_filter.mp hi).2)
  have hle : (∏ i ∈ J, m i) ≤ q := Nat.le_of_dvd hq hdvd
  have hnat : 5 ^ (2 * D * J.card) ≤ q := by
    calc
      _ = (5 ^ (2 * D)) ^ J.card := pow_mul 5 (2 * D) J.card
      _ = ∏ _i ∈ J, 5 ^ (2 * D) := by simp
      _ ≤ ∏ i ∈ J, m i := Finset.prod_le_prod (fun i _ => hlarge i)
      _ ≤ q := hle
  have hpow_nat : ((5 : ℕ) ^ J.card) ^ (2 * D) ≤ q := by
    rw [← pow_mul, Nat.mul_comm J.card (2 * D)]
    exact hnat
  have hpow : ((5 : ℝ) ^ J.card) ^ (2 * D) ≤ (q : ℝ) := by
    exact_mod_cast hpow_nat
  have hn : 2 * D ≠ 0 := by omega
  have hroot := Real.rpow_le_rpow
    (show 0 ≤ ((5 : ℝ) ^ J.card) ^ (2 * D) by positivity) hpow
    (show 0 ≤ (((2 * D : ℕ) : ℝ))⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hn] at hroot
  simpa only [J, one_div, Nat.cast_mul, Nat.cast_ofNat] using hroot

variable [∀ i, NeZero (m i)]

/-- Closed resonance bound for the actual coefficients; no reduced denominator needed. -/
theorem scaled_resonant_coefficient_power_bound
    (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (D q : ℕ) (hD : 0 < D) (hq : 0 < q)
    (hlarge : ∀ i, 5 ^ (2 * D) ≤ m i)
    (R : ℝ) (hR : 1 < R) :
    (∑ k : ComplexSieveCube m with unitExp ((q : ℝ) * sieveFrequency m k) = 1,
      |sieveMass m R * integerSieveCoefficient m R k|) ≤
        (q : ℝ) ^ (1 / (2 * (D : ℝ))) :=
  (scaled_resonant_coefficient_sum_bound m hprime hcop R hR q).trans
    (resonant_five_power_le m hcop D q hD hq hlarge)

end KcNpcShift
