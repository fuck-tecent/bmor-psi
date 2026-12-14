import Mathlib
import Main
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Decomposition
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvry
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropSmallDivisor
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropZhang
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorMain
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSmoothMain
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughMain

theorem Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors :
    (letI := Classical.propDecidable;
(∀ (a : ℤ), a ≠ 0 →
  ∀ (δ η A : ℝ),
    0 < δ → δ < (1 : ℝ) / 42 →
    0 < η → 2 * δ + η / 2 < min ((1 : ℝ) / 10 - 7 * δ / 5 - η) ((1 : ℝ) / 2 - 19 * δ - η) →
    0 < A →
    ∃ C_may : ℝ, 0 < C_may ∧
      ∀ (x : ℝ), 3 ≤ x →
        (let D₁ : ℝ := x ^ (2 * δ + η / 2);
         let D₂ : ℝ := min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η))
                           (x ^ ((1 : ℝ) / 2 - 19 * δ - η));
         ∑ q ∈ (Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊).filter
           (fun q : ℕ =>
             Nat.Coprime q (Int.natAbs a) ∧
             ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂),
           |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
               ArithmeticFunction.vonMangoldt n) -
            (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n)| ≤
         C_may * x / ((Real.log x) ^ A))) ∧
(∀ (a : ℤ), a ≠ 0 →
  ∀ (δ A : ℝ), 0 < δ → δ < (1 : ℝ) / 55 → 0 < A →
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧
      ∀ (x Q : ℝ), x₀ ≤ x → 1 ≤ Q → Q ≤ (x ^ (((1 : ℝ) / 2) + δ)) →
        ∃ B : Finset ℕ,
          B ⊆ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ ∧
          (B.card : ℝ) ≤ 18 * δ * Q ∧
          ∀ q ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
            q ∉ B → Nat.Coprime q (Int.natAbs a) →
            |(((Finset.Icc 1 ⌊x⌋₊).filter
                (fun p : ℕ => p.Prime ∧ ((q : ℤ) ∣ ((p : ℤ) - a)))).card : ℝ) -
             (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) /
               (Nat.totient q : ℝ)| ≤
            x / ((Nat.totient q : ℝ) * ((Real.log x) ^ A)))) := by
  obtain ⟨h1, h2⟩ := Conjectures.Goldbach.Maynard11over21.part1_and_part2_of_engines
    LFunction_eq_zero_re
    Conjectures.Goldbach.Maynard11over21.propFouvry_proved
    Conjectures.Goldbach.Maynard11over21.propSmallDivisor_proved
    Conjectures.Goldbach.Maynard11over21.propZhang_proved
    Conjectures.Goldbach.Maynard11over21.TripleSmooth.lemmaTripleSmooth_proved
    Conjectures.Goldbach.Maynard11over21.TripleRoughMain.lemmaTripleCombined
    Conjectures.Goldbach.Maynard11over21.TripleDivisor.propTripleDivisor_proved
  refine ⟨?_, ?_⟩
  · intro a ha δ η A hδ0 hδ42 hη0 hgap hA0
    obtain ⟨C_may, hC, hb⟩ := h1 a ha δ η A hδ0 hδ42 hη0 hgap hA0
    refine ⟨C_may, hC, fun x hx => ?_⟩
    dsimp only
    convert hb x hx
  · intro a ha δ A hδ0 hδ55 hA0
    obtain ⟨x₀, hx₀, hb⟩ := h2 a ha δ A hδ0 hδ55 hA0
    refine ⟨x₀, hx₀, fun x Q hx hQ1 hQle => ?_⟩
    obtain ⟨B, hBsub, hBcard, hBbound⟩ := hb x Q hx hQ1 hQle
    refine ⟨B, hBsub, hBcard, fun q hq hnotB hcop => ?_⟩
    convert hBbound q hq hnotB hcop
