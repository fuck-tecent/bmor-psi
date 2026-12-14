import Mathlib

namespace KcNestedSieve

open Filter Finset
open scoped BigOperators Classical

noncomputable section

def twinProduct : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def singular (b : ℤ) : ℝ :=
  2 * twinProduct * rho b.natAbs

def evenShiftFactor (b : ℤ) : ℕ :=
  if Even b then 0 else 1

def valid (b : ℤ) (d : ℕ) : Prop :=
  1 ≤ d ∧ d.Coprime b.natAbs ∧ Even (b * (d : ℤ))

def hit (K : ℕ) (W Wp : ℕ → Finset ℕ) (d : ℕ) : Prop :=
  Squarefree d ∧
    (∃ k ∈ Icc 7 K, (d.primeFactors.filter fun p => p ∈ W k).card ≥ k) ∧
    ∀ p ∈ d.primeFactors, ∀ q ∈ d.primeFactors,
      p ∈ Wp K → q ∈ Wp K → p < q → 8 * Real.log (p : ℝ) ≤ Real.log (q : ℝ)

structure WindowHyp (b : ℤ) (K : ℕ) (x C : ℝ) (W Wp : ℕ → Finset ℕ)
    (v : ℕ → ℝ) : Prop where
  subset : ∀ k ∈ Icc 7 K, W k ⊆ Wp k
  mono : ∀ k ∈ Icc 7 (K - 1), W k ⊆ W (k + 1)
  mono_plus : ∀ k ∈ Icc 7 (K - 1), Wp k ⊆ Wp (k + 1)
  primes : ∀ k ∈ Icc 7 K, ∀ p ∈ Wp k,
    Nat.Prime p ∧ Odd p ∧ ¬ (p : ℤ) ∣ b ∧ Real.log x ^ 3 < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ))
  mass : ∀ k ∈ Icc 7 K,
    |∑ p ∈ W k, 1 / (p : ℝ) - v k * Real.log (Real.log x)| ≤
      C * Real.log (Real.log (Real.log x))
  mass_diff : ∀ k ∈ Icc 7 K,
    (∑ p ∈ (Wp k).filter (fun p => p ∉ W k), 1 / (p : ℝ)) ≤
      C * Real.log (Real.log (Real.log x))
  nonneg : ∀ k ∈ Icc 7 K, 0 ≤ v k
  mono_v : ∀ k ∈ Icc 7 (K - 1), v k ≤ v (k + 1)
  last_le_half : v K ≤ 1 / 2

abbrev Box (K : ℕ) := ↥(Icc 7 K : Finset ℕ)

def boxes (m K : ℕ) : Finset (Box K → ℕ) :=
  Fintype.piFinset (fun _ => range (m + 1))

def increment (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 7 then v 7 else v k - v (k - 1)

def crosses {K : ℕ} (n : Box K → ℕ) : Prop :=
  ∃ k : Box K, (k : ℕ) ≤ ∑ i : Box K, if (i : ℕ) ≤ (k : ℕ) then n i else 0

def probabilityTerm {K : ℕ} (m : ℕ) (v : ℕ → ℝ) (n : Box K → ℕ) : ℝ :=
  (m.factorial : ℝ) /
    ((∏ i : Box K, ((n i).factorial : ℝ)) * ((m - ∑ i : Box K, n i).factorial : ℝ)) *
    (∏ i : Box K, increment v (i : ℕ) ^ n i) * (1 - v K) ^ (m - ∑ i : Box K, n i)

def beta (m K : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ n ∈ boxes m K, if crosses n then probabilityTerm m v n else 0

def trueBeta (m K : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ n ∈ boxes m K, if crosses n ∧ (∑ i : Box K, n i) ≤ m then probabilityTerm m v n else 0

def harmonicScale (b : ℤ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ evenShiftFactor b) * Real.log (Real.log x) ^ m / (m.factorial : ℝ)

def massScale (b : ℤ) (m : ℕ) (x Y : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ evenShiftFactor b) * singular b * Y * Real.log (Real.log x) ^ m /
    ((m.factorial : ℝ) * Real.log x ^ 2)

def pairCount (b σ : ℤ) (d : ℕ) (X : ℝ) : ℝ :=
  (((range (⌊X⌋₊ + 1)).filter (fun q : ℕ =>
    q.Prime ∧ (b + σ * (d : ℤ) * (q : ℤ)).toNat.Prime)).card : ℝ)

def nestedCount (r K : ℕ) (b σ : ℤ) (Y : ℝ) (W Wp : ℕ → Finset ℕ) : ℝ :=
  ∑ d ∈ range (⌊Y⌋₊ + 1), ∑ q ∈ range (⌊Y⌋₊ + 1),
    if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧
      (d : ℝ) * (q : ℝ) ≤ Y ∧ ArithmeticFunction.cardFactors d = r ∧
      ¬ hit K W Wp d ∧ (b + σ * (d : ℤ) * (q : ℤ)).toNat.Prime
    then (1 : ℝ) else 0

def theta : ℝ := 4999 / 10000
def sieveLevel (X : ℝ) : ℝ := X ^ theta
def zLower (X : ℝ) : ℝ := sieveLevel X ^ (4 / 13 : ℝ)
def zUpper (X : ℝ) : ℝ := sieveLevel X ^ (4 / 11 : ℝ)

def band (X : ℝ) : Finset ℕ :=
  (range (⌊zUpper X⌋₊ + 1)).filter fun p => p.Prime ∧ zLower X ≤ (p : ℝ) ∧ (p : ℝ) < zUpper X

def rough (z : ℝ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, z ≤ (p : ℝ)

end
end KcNestedSieve

