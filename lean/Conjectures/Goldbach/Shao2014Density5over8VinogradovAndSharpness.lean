import Mathlib
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.MainAssembly
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Local5over8
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Sharpness

theorem Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness : (letI := Classical.propDecidable;
(∀ (A : ℕ → Prop),
  (∀ n : ℕ, A n → n.Prime) →
  (∃ (δ : ℝ) (X₀ : ℕ),
    (5 : ℝ) / 8 < δ ∧ 2 ≤ X₀ ∧
    ∀ X : ℕ, X₀ ≤ X →
      δ * (((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun p : ℕ => A p)).card : ℝ)) →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N % 2 = 1 →
    ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
      A p₁ ∧ A p₂ ∧ A p₃ ∧ p₁ + p₂ + p₃ = N) ∧
(∀ (m : ℕ), 1 ≤ m → m % 2 = 1 →
  ∀ (S : Finset ℕ),
    S ⊆ (Finset.Icc 1 m).filter (fun a : ℕ => Nat.Coprime a m) →
    ((5 : ℝ) / 8) * (Nat.totient m : ℝ) < (S.card : ℝ) →
    ∀ r ∈ Finset.range m,
      ∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ a₃ ∈ S, (a₁ + a₂ + a₃) % m = r) ∧
(∃ (A₀ : ℕ → Prop),
  (∀ n : ℕ, A₀ n → n.Prime) ∧
  (∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        (((5 : ℝ) / 8) - ε) *
          (((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime)).card : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun p : ℕ => A₀ p)).card : ℝ)) ∧
  (∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ N % 2 = 1 ∧
    ¬∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
      A₀ p₁ ∧ A₀ p₂ ∧ A₀ p₃ ∧ p₁ + p₂ + p₃ = N))) :=
  ⟨Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.part1_shao_theorem_1_1,
   fun m hm1 hmodd S hS hcard r hr =>
     Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Local5over8.part2_local_5over8
       m hm1 hmodd S (fun a ha => by simpa using hS ha) hcard r hr,
   Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.part3_sharpness⟩
