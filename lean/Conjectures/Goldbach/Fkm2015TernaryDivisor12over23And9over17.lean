import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.LaurentPoint
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpFinish
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Outer
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PointClause
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterTaper

/-!
# The ternary divisor function in arithmetic progressions

The pointwise argument uses the amplification and projective correlation
method of Prahlad Sharma, arXiv:2303.06087, Sections 3 and 6. We use finite cyclic
Fourier inversion and trapezoidal weights. The correlation estimate is
proved in the imported modules by direct computation on the Dwork quotients.
The two mean estimates follow from the stronger all-moduli bound.
-/

theorem Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17 : (letI := Classical.propDecidable;
(∀ (ε A : ℝ), 0 < ε → 0 < A →
  ∃ C_pt : ℝ, 0 < C_pt ∧
    ∀ (x : ℝ) (q : ℕ) (a : ℤ),
      3 ≤ x → q.Prime → (q : ℝ) ≤ (x ^ (((12 : ℝ) / 23) - ε)) →
      Nat.Coprime (Int.natAbs a) q →
      (let τ₃ : ℕ → ℝ := fun n =>
         ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ);
       |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ₃ n) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), τ₃ n)| ≤
       C_pt * x / ((q : ℝ) * ((Real.log x) ^ A)))) ∧
(∀ (a : ℤ), a ≠ 0 →
  ∀ (ε A : ℝ), 0 < ε → 0 < A →
    ∃ C_avg : ℝ, 0 < C_avg ∧
      ∀ (x Q : ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((9 : ℝ) / 17) - ε)) →
        (let τ₃ : ℕ → ℝ := fun n =>
           ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ);
         ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter
           (fun q : ℕ => q.Prime ∧ Nat.Coprime q (Int.natAbs a)),
           |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ₃ n) -
            (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), τ₃ n)| ≤
         C_avg * x / ((Real.log x) ^ A))) ∧
(∀ (a : ℤ), a ≠ 0 →
  ∀ (ε A : ℝ), 0 < ε → 0 < A →
    ∃ C_hb : ℝ, 0 < C_hb ∧
      ∀ (x Q : ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((11 : ℝ) / 21) - ε)) →
        (let τ₃ : ℕ → ℝ := fun n =>
           ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ);
         ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
           |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ₃ n) -
            (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), τ₃ n)| ≤
         C_hb * x / ((Real.log x) ^ A)))) := by
  exact ⟨Dwork.Tau.FKM.pointwise_of (Dwork.FKM.prime_saving_of_smoothBox
    (Dwork.FKM.smoothBox_of_tapered (Dwork.FKM.taperedBound_of_corr Dwork.FKM.correlation))),
    Dwork.Tau.FKM.averages⟩
