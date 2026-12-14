import Mathlib

open Finset BigOperators

namespace FouvryRadziwillDiv

noncomputable def tauK (k n : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin k → Fin n)).filter
      (fun f : Fin k → Fin n =>
        (∏ i : Fin k, ((f i).val + 1)) = n)).card : ℝ)

noncomputable def compSet (Q : ℝ) (a : ℤ) : Finset ℕ :=
  (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q a.natAbs)

noncomputable def jLo (δ x : ℝ) : ℝ :=
  Real.exp ((Real.log x) ^ δ)

noncomputable def jHi (δ x : ℝ) : ℝ :=
  x ^ δ

noncomputable def stepDelta (A x : ℝ) : ℝ :=
  (Real.log x) ^ (-A)

noncomputable def numIntervals (δ A x : ℝ) : ℕ :=
  Nat.ceil ((δ * Real.log x - (Real.log x) ^ δ) / Real.log (1 + stepDelta A x)) + 1

noncomputable def endpt (δ A x : ℝ) (ℓ : ℕ) : ℝ :=
  jLo δ x * (1 + stepDelta A x) ^ ℓ

def hasPrimeInRange (lo hi : ℝ) (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ lo < (p : ℝ) ∧ (p : ℝ) ≤ hi

def hasTwoPrimesInStep (lo hi : ℝ) (n : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ lo < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ hi ∧
    lo < (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ hi ∧ (p₁ * p₂) ∣ n

noncomputable def goodSet (δ A x : ℝ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ =>
    hasPrimeInRange (jLo δ x) (endpt δ A x (numIntervals δ A x)) n ∧
    ∀ ℓ ∈ Finset.range (numIntervals δ A x),
      ¬ hasTwoPrimesInStep (endpt δ A x ℓ) (endpt δ A x (ℓ + 1)) n)

abbrev CompModuliProp : Prop :=
  letI := Classical.propDecidable;
  ∀ (k : ℕ) (ε A : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
    ∃ C_cm : ℝ, 0 < C_cm ∧
      ∀ (M N x Q : ℝ) (a : ℤ) (α : ℕ → ℂ),
        2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
        1 ≤ Q → 1 ≤ Int.natAbs a → (Int.natAbs a : ℝ) ≤ x / 12 →
        ((Real.exp ((Real.log x) ^ ε) ≤ N ∧
            N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - ε))) ∨
         (Real.exp ((Real.log x) ^ ε) ≤ N ∧
            N ≤ (x ^ (((7 : ℝ) / 90) - ε)) ∧
            Q ≤ (x ^ (((53 : ℝ) / 105) - ε)))) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
        (∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
            (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q (Int.natAbs a)),
          ‖(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
              ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
                (fun n : ℕ =>
                  x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
                α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
           (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
             (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
               ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
                 (fun n : ℕ =>
                   x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                   Nat.Coprime (m * n) q),
                 α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))‖ ≤
          C_cm * x / ((Real.log x) ^ A)) ∧
        (∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
            (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q (Int.natAbs a)),
          ‖(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
              ∑ _ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
                (fun n : ℕ =>
                  x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
                α m) -
           (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
             (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
               ∑ _ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
                 (fun n : ℕ =>
                   x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                   Nat.Coprime (m * n) q),
                 α m)‖ ≤
          C_cm * x / ((Real.log x) ^ A))

end FouvryRadziwillDiv
