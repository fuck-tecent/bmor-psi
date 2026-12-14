import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Minorant
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Main
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3WideBV

theorem Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8 : (letI := Classical.propDecidable;
(∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (A : ℝ), 0 < A →
        ∃ x₀ : ℝ, 3 ≤ x₀ ∧
          ∀ (x : ℝ), x₀ ≤ x →
            ∃ B : Finset ℕ,
              B ⊆ Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊ ∧
              (B.card : ℝ) ≤ (x ^ (((1 : ℝ) / 2) + δ)) / ((Real.log x) ^ A) ∧
              ∀ q ∈ Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊,
                q ∉ B →
                (∃ d ∈ q.divisors,
                  x ^ (((2 : ℝ) / 5) + 5 * δ) ≤ (d : ℝ) ∧
                  (d : ℝ) ≤ x ^ ((3 : ℝ) / 7)) →
                ∀ (a : ℤ), Nat.Coprime (Int.natAbs a) q →
                  c₀ * x / ((Nat.totient q : ℝ) * Real.log x) ≤
                    (((Finset.Icc 1 ⌊x⌋₊).filter
                      (fun p : ℕ => p.Prime ∧ ((q : ℤ) ∣ ((p : ℤ) - a)))).card : ℝ)) ∧
(∀ (a : ℤ), a ≠ 0 →
  ∀ (A ε : ℝ), 0 < A → 0 < ε →
    ∃ (C_exp C_bound : ℝ), 1 ≤ C_exp ∧ 0 < C_bound ∧
      ∀ (x y Q : ℝ),
        3 ≤ x →
        ((Real.log x) ^ C_exp) ≤ y → y ≤ (x ^ (1 / C_exp)) →
        1 ≤ Q → Q ≤ (x ^ (((5 : ℝ) / 8) - ε)) →
        (let Smooth : Finset ℕ :=
           (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y);
         ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
           |((Smooth.filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) -
            ((Smooth.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
         C_bound * (Smooth.card : ℝ) / ((Real.log x) ^ A))) ∧
(∀ (a : ℤ), a ≠ 0 →
  ∀ (A ε : ℝ), 0 < A → 0 < ε →
    ∃ (B_exp C_ft : ℝ), 0 < B_exp ∧ 0 < C_ft ∧
      ∀ (x y Q : ℝ),
        3 ≤ x →
        Real.exp ((Real.log x) ^ (((2 : ℝ) / 3) + ε)) ≤ y → y ≤ x →
        1 ≤ Q → Q ≤ Real.sqrt x / ((Real.log x) ^ B_exp) →
        (let Smooth : Finset ℕ :=
           (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y);
         ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
           |((Smooth.filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) -
            ((Smooth.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
         C_ft * (Smooth.card : ℝ) / ((Real.log x) ^ A)))) := by
  refine ⟨?_, ?_, ?_⟩
  · convert MaynardPascadi.Part1Minorant.part1_theorem
  · intro a ha A ε hA hε
    obtain ⟨C_exp, C_bound, h1, h2, h3⟩ := MaynardPascadi.Part2Main.part2_theorem a ha A ε hA hε
    refine ⟨C_exp, C_bound, h1, h2, fun x y Q hx hy1 hy2 hQ1 hQ2 => ?_⟩
    have h4 := h3 x y Q hx hy1 hy2 hQ1 hQ2
    dsimp only at h4 ⊢
    refine (le_of_eq ?_).trans (h4.trans (le_of_eq ?_))
    · refine Finset.sum_congr (by ext; simp) fun q _ => congrArg abs (congrArg₂ (· - ·)
        (congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext; simp))
        (congrArg (fun s : Finset ℕ => (s.card : ℝ) / (Nat.totient q : ℝ)) (by ext; simp)))
    · exact congrArg (fun s : Finset ℕ => C_bound * (s.card : ℝ) / (Real.log x) ^ A) (by ext; simp)
  · intro a ha A ε hA hε
    obtain ⟨B_exp, C_ft, h1, h2, h3⟩ :=
      MaynardPascadi.part3_of_part2 MaynardPascadi.Part2Main.part2_theorem a ha A ε hA hε
    refine ⟨B_exp, C_ft, h1, h2, fun x y Q hx hy1 hy2 hQ1 hQ2 => ?_⟩
    have h4 := h3 x y Q hx hy1 hy2 hQ1 hQ2
    dsimp only at h4 ⊢
    refine (le_of_eq ?_).trans (h4.trans (le_of_eq ?_))
    · refine Finset.sum_congr (by ext; simp) fun q _ => congrArg abs (congrArg₂ (· - ·)
        (congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext; simp))
        (congrArg (fun s : Finset ℕ => (s.card : ℝ) / (Nat.totient q : ℝ)) (by ext; simp)))
    · exact congrArg (fun s : Finset ℕ => C_ft * (s.card : ℝ) / (Real.log x) ^ A) (by ext; simp)
