import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Residue
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKawadaWooley
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuFifth
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuBalancedProof

theorem Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers : (letI := Classical.propDecidable;
(∀ p : Fin 14 → ℕ,
  (∀ i : Fin 14, 7 ≤ p i ∧ (p i).Prime) →
  (∑ i : Fin 14, ((p i) ^ 4)) % 240 = 14) ∧
(∃ N₄ : ℕ, 240 ≤ N₄ ∧
  ∀ N : ℕ, N₄ ≤ N → N % 240 = 14 →
    ∃ p : Fin 14 → ℕ,
      (∀ i : Fin 14, p i ∈ Finset.Icc 7 N ∧ (p i).Prime) ∧
      (∑ i : Fin 14, ((p i) ^ 4)) = N) ∧
(∃ N₅ : ℕ, 63 ≤ N₅ ∧
  ∀ N : ℕ, N₅ ≤ N → N % 2 = 1 →
    ∃ p : Fin 21 → ℕ,
      (∀ i : Fin 21, p i ∈ Finset.Icc 3 N ∧ (p i).Prime) ∧
      (∑ i : Fin 21, ((p i) ^ 5)) = N)) := by
  exact ⟨KawadaWooley.kawada_residue,
    KawadaWooley.QuarticKumchev.quartic_representation,
    KawadaWooley.QuinticFengLiu.fifth_of_balanced KawadaWooley.QuinticFengLiu.balanced_input⟩
