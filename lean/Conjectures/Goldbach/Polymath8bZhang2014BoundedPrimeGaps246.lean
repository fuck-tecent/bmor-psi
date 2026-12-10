import Main
import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.MainProof

theorem Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246 : (letI := Classical.propDecidable;
(∀ H : Finset ℕ,
  H.card = 50 →
  (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p)) →
  ∀ N₀ : ℕ,
    ∃ n : ℕ, N₀ ≤ n ∧
      2 ≤ ((H.filter (fun h : ℕ => (n + h).Prime)).card)) ∧
(∃ H : Finset ℕ,
  H.card = 50 ∧ 0 ∈ H ∧ 246 ∈ H ∧ (∀ h ∈ H, h ≤ 246) ∧
  (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p))) ∧
(∀ N₀ : ℕ,
  ∃ (p q : ℕ),
    N₀ ≤ p ∧ p < q ∧ q - p ≤ 246 ∧ p.Prime ∧ q.Prime)) := by
  exact Polymath246.main_of_grh LFunction_eq_zero_re
