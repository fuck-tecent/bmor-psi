import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/HighDefs.lean, Apache-2.0. -/

/-!
# The range of moduli in the upper sieve

An even target L is bracketed by one dyadic block. The classes in the
progression errors are always reduced. The larger set of moduli in
the splitting condition serves only to index the sum.
-/

noncomputable section
namespace FIGold
open Filter Goldbach.Dyadic2k.HighModulus

def smallMods (k L : ℕ) := ((Finset.Ioc 0 (lowCutoff k)).filter Odd).filter
  (fun r : ℕ => Nat.Coprime L r)

def largeMods (k L : ℕ) := (highModuli k).filter (fun r : ℕ => Nat.Coprime L r)

def APSplit (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 53 / 100 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
      (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
      (∀ (i : Fin N) (n : ℕ),
        (⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
        (⌊((2 ^ k : ℕ) : ℝ) ^ (53 / 100 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

def HighStatement : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        APSplit J k c →
      |weightedError (largeMods k L) c (progressionError L)| ≤ ε * scale k

def LowStatement : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ smallMods k L, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (smallMods k L) c (progressionError L)| ≤ ε * scale k

def sing (L : ℕ) : ℝ :=
  let P : ℕ := max 3 (Nat.floor (Real.log (L : ℝ)))
  2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
    (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ L),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)))

end FIGold
