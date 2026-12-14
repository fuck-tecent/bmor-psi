import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KcNestedSieve

open Finset
open scoped BigOperators

noncomputable section

def inputDensity (B d p : ℕ) : ℝ :=
  if p ∣ B then 0 else if p ∣ d then 1 / (p : ℝ) else 1 / ((p : ℝ) - 1)

def outputDensity (B p : ℕ) : ℝ :=
  if 2 < p ∧ ¬ p ∣ B then 1 / ((p : ℝ) - 1) else 0

def factorCorrection (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

lemma inputDensity_eq_totient {B d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hB : ¬ p ∣ B) :
    inputDensity B d p = (d.totient : ℝ) / ((d * p).totient : ℝ) := by
  have hφ : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  have hp' : 1 ≤ p := hp.one_le
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpm : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  unfold inputDensity
  rw [if_neg hB, Nat.mul_comm d p]
  split_ifs with h
  · rw [Nat.totient_mul_of_dvd h, Nat.cast_mul]
    field_simp [hφ, hp0]
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp h, Nat.cast_mul, Nat.cast_sub hp', Nat.cast_one]
    field_simp [hφ, hpm]

lemma local_factor_normalize {B d p : ℕ} (hp : p.Prime)
    (hcop : d.Coprime B) (hparity : 2 ∣ B * d) :
    1 - inputDensity B d p =
      (1 - outputDensity B p) *
        (if 2 < p ∧ p ∣ d then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
        (if p ∣ d then 1 - 1 / (p : ℝ) else 1) := by
  by_cases hpd : p ∣ d
  · have hpB : ¬ p ∣ B := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, h⟩) hcop
    by_cases hp2 : 2 < p
    · have hbig : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      simp [inputDensity, outputDensity, hpB, hp2, hpd]
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp [hp1, hp2', hp0]
      <;> ring
    · simp [inputDensity, outputDensity, hpB, hp2, hpd]
  · by_cases hpB : p ∣ B
    · simp [inputDensity, outputDensity, hpd, hpB]
    · have hp2 : 2 < p := by
        have hne : p ≠ 2 := by
          rintro rfl
          exact (Nat.prime_two.dvd_or_dvd hparity).elim hpB hpd
        have := hp.two_le
        omega
      simp [inputDensity, outputDensity, hpd, hpB, hp2]

lemma euler_normalize {B d : ℕ} {P : Finset ℕ} (hd : 0 < d)
    (hcop : d.Coprime B) (hparity : 2 ∣ B * d)
    (hprime : ∀ p ∈ P, p.Prime) (hsub : d.primeFactors ⊆ P) :
    (∏ p ∈ P, (1 - inputDensity B d p)) / (d.totient : ℝ) =
      (∏ p ∈ P, (1 - outputDensity B p)) * factorCorrection d / (d : ℝ) := by
  have hfilter : P.filter (fun p => p ∣ d) = d.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨hP, hD⟩ => ⟨hprime p hP, hD, hd.ne'⟩,
      fun h => ⟨hsub (Nat.mem_primeFactors.mpr h), h.2.1⟩⟩
  have hfilter' : P.filter (fun p => 2 < p ∧ p ∣ d) =
      d.primeFactors.filter (fun p => 2 < p) := by
    rw [← hfilter, filter_filter]
    ext p
    simp [and_comm, and_left_comm, and_assoc]
  have hφ : (d.totient : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    simpa only [one_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors d)
  have h1 : (∏ p ∈ P, (1 - inputDensity B d p)) =
      (∏ p ∈ P, (1 - outputDensity B p)) * factorCorrection d *
        ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [factorCorrection, ← hfilter', ← hfilter, prod_filter, prod_filter,
      ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => local_factor_normalize (hprime p hp) hcop hparity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hφ0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  rw [h1, div_eq_div_iff hφ0 hd0, hφ]
  ring

end
end KcNestedSieve

