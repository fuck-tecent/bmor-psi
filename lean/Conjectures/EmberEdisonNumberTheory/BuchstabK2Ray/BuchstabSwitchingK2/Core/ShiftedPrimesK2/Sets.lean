import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Core.MultiplicativeOmega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/Core/ShiftedPrimesK2/Sets.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2

def shiftedCoprimePrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)

def midPrimes (N z y : ℕ) : Finset ℕ :=
  (Finset.Ico z y).filter (fun q => q.Prime ∧ ¬ q ∣ N)

def smallPrimes (N y : ℕ) : Finset ℕ :=
  (Finset.range y).filter (fun p => p.Prime ∧ ¬ p ∣ N)

def bTriples (N z y : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Ico z y).product ((Finset.Ico y N).product (Finset.Ico y N))).filter
    fun ⟨p₁, p₂, p₃⟩ =>
      p₂ ≤ p₃ ∧ p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      ¬ p₁ ∣ N ∧ ¬ p₂ ∣ N ∧ ¬ p₃ ∣ N ∧ p₁ * p₂ * p₃ < N

def bSet (N z y : ℕ) : Finset ℕ :=
  (bTriples N z y).image (fun t => N - t.1 * t.2.1 * t.2.2)

def sievedBSet (N z y : ℕ) : Finset ℕ :=
  (bSet N z y).filter (fun b => ∀ r ∈ Finset.range y, r.Prime → ¬ r ∣ N → ¬ r ∣ b)

theorem not_dvd_of_dvd_sub {N p r : ℕ} (hpN : p < N) (hp_prime : p.Prime)
    (hp_ndvd : ¬ p ∣ N) (hr_prime : r.Prime) (hr_sub : r ∣ N - p) :
    ¬ r ∣ N := by
  intro hrN
  have hr_le : p ≤ N := le_of_lt hpN
  have hrp : r ∣ p := by
    have h1 : N - (N - p) = p := Nat.sub_sub_self hr_le
    rw [← h1]
    exact Nat.dvd_sub hrN hr_sub
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hrp
  subst heq
  exact hp_ndvd hrN

end BuchstabSwitchingK2
