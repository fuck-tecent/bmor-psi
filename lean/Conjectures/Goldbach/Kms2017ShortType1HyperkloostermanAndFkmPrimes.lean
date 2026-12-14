import Mathlib
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsAllRanks
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.FkmPrimes

theorem Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes : (letI := Classical.propDecidable;
(∀ (k : ℕ), 2 ≤ k →
  ∀ (ε : ℝ), 0 < ε →
    ∃ C_kms : ℝ, 0 < C_kms ∧
      ∀ (q : ℕ), q.Prime →
        ∀ (c : ℤ), Nat.Coprime (Int.natAbs c) q →
          ∀ (M N n₀ : ℕ),
            1 ≤ M → 1 ≤ N → M ≤ N ^ 2 →
            1 ≤ n₀ → n₀ + N ≤ q →
            (M : ℝ) * (N : ℝ) < ((q : ℝ) ^ ((3 : ℝ) / 2)) →
            ∀ (α : ℕ → ℂ), (∀ m ∈ Finset.Icc 1 M, ‖α m‖ ≤ 1) →
              (let Kl_k : ℤ → ℂ := fun u =>
                 (((-1 : ℂ) ^ (k - 1)) /
                   ((((q : ℝ) ^ (((k : ℝ) - 1) / 2)) : ℝ) : ℂ)) *
                 ∑ x ∈ (Finset.univ : Finset (Fin k → Fin q)).filter
                   (fun x : Fin k → Fin q =>
                     (∀ i : Fin k, 1 ≤ (x i).val) ∧
                     ((q : ℤ) ∣
                       (Finset.prod (Finset.univ : Finset (Fin k))
                         (fun i => ((x i).val : ℤ)) - u))),
                   Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                     (((∑ i : Fin k, (x i).val : ℕ) : ℂ) / (q : ℂ)));
               ‖∑ m ∈ Finset.Icc 1 M,
                 α m * ∑ n ∈ Finset.Icc n₀ (n₀ + N - 1),
                   Kl_k (c * (m : ℤ) * (n : ℤ))‖ ≤
               C_kms * ((q : ℝ) ^ ε) *
                 ((∑ m ∈ Finset.Icc 1 M, ‖α m‖) ^ ((1 : ℝ) / 2)) *
                 ((∑ m ∈ Finset.Icc 1 M, ‖α m‖ ^ 2) ^ ((1 : ℝ) / 4)) *
                 ((M : ℝ) ^ ((1 : ℝ) / 4)) * (N : ℝ) *
                 ((((M : ℝ) ^ 2 * ((N : ℝ) ^ 5)) / ((q : ℝ) ^ 3)) ^ (-((1 : ℝ) / 12))))) ∧
(∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 48 →
  ∃ C_fkm : ℝ, 0 < C_fkm ∧
    ∀ (p : ℕ), p.Prime →
      ∀ (X : ℝ), 2 ≤ X →
        ∀ (n : ℤ), Nat.Coprime (Int.natAbs n) p →
          (let Kl₂ : ℤ → ℂ := fun u =>
             ((-1 : ℂ) / ((Real.sqrt (p : ℝ)) : ℂ)) *
             ∑ x ∈ Finset.Icc 1 (p - 1),
               ∑ y ∈ (Finset.Icc 1 (p - 1)).filter
                 (fun y : ℕ => ((p : ℤ) ∣ ((x : ℤ) * (y : ℤ) - u))),
                 Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                   (((x + y : ℕ) : ℂ) / (p : ℂ)));
           ‖∑ r ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun r : ℕ => r.Prime ∧ (r : ℝ) < X),
             Kl₂ (n * (r : ℤ)) * ((Real.log (r : ℝ)) : ℂ)‖ ≤
           C_fkm * X * ((1 + (p : ℝ) / X) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-η))))) := by
  exact ⟨KmsFkm.kms_of_typeOne KmsFkm.Shift.all_ranks, KmsFkm.primes⟩
