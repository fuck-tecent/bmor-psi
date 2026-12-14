import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Conclusion

/-
Two-point cancellation over F₃[T].

The Frobenius reduction turns the sum into the correlation at shift 1.
Write c(n,H) for the mean of λ(f)λ(f+H) over monic f of degree n.

* The graph argument in Residues through Dilation compares c(n,H) with
  the weighted average of c(n+deg p,pH) over a band of primes, with weights
  3^(-deg p). PrimeBands applies this twice on separated degree ranges.
* Characters bounds the second moment over short intervals in arithmetic
  progressions. Bilinear translates the first prime variable and squares.
  Equal translates cost 3^(-r). For unequal translates the new shift is Dq
  with D nonzero of degree below r, so the interval bound applies.
* Conclusion chooses r and the two degree ranges and combines the errors.

The strategy is inspired by the integer arguments in OpenAI, Ordinary
two-point correlations of multiplicative functions (2026), and S. D. Hughes,
Two-point Chowla and multiplicative functions at shifted primes (arXiv:2612.15815).
-/

theorem Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla : (∀ (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let polyOf : ∀ m : ℕ, (Fin m → ZMod 3) → Polynomial (ZMod 3) := fun m c =>
      Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial (ZMod 3) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 3)) _ _
    let lam : Polynomial (ZMod 3) → ℤ := fun P =>
      ∑ m ∈ Finset.range (P.natDegree / 2 + 1),
        ∑ c ∈ @Finset.filter (Fin m → ZMod 3) (fun c : Fin m → ZMod 3 => (polyOf m c) ^ 2 ∣ P)
            (Classical.decPred _) Finset.univ,
          μ (P / (polyOf m c) ^ 2)
    |((∑ c : Fin n → ZMod 3, lam (polyOf n c) * lam (polyOf n c ^ 3 - polyOf n c) : ℤ) : ℝ)| ≤ ε * (3 : ℝ) ^ n) := by
  intro ε he
  obtain ⟨N,hN⟩ := F3Chowla.chowla ε he
  refine ⟨max N 1, fun n hn => ?_⟩
  change |((∑ c : Fin n → ZMod 3, F3Chowla.expanded (Wave151A.polyOf n c) *
    F3Chowla.expanded (Wave151A.polyOf n c ^ 3 - Wave151A.polyOf n c) : ℤ) : ℝ)| ≤ ε * 3 ^ n
  rw [F3Chowla.reduce (le_of_max_le_right hn)]
  exact hN n (le_of_max_le_left hn)
