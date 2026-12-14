import Mathlib

theorem Conjectures.Goldbach.PortDyadicEqualProductSplit : (by
  classical
  exact
    let dyadic := fun Y : ℝ => Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊
    let main := fun (v d : ℕ) => (if v.Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)
    ∀ (N : ℕ) (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ),
      (∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
        ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m *
          ((if n * m ≡ N [MOD q * s * r] then 1 else 0) - main (n * m) (q * s * r))) =
      (∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
        ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m * (if n * m = N then 1 else 0)) +
      (∑ qm ∈ dyadic Q ×ˢ dyadic V, (γ₁ qm.1 * β qm.2) *
        ∑ sr ∈ dyadic S ×ˢ dyadic R, γ₂ sr.1 * γ₃ sr.2 *
          ∑ n ∈ dyadic U, α n *
            ((if n * qm.2 ≠ N ∧ n * qm.2 ≡ N [MOD qm.1 * sr.1 * sr.2] then 1 else 0) -
              main (n * qm.2) (qm.1 * sr.1 * sr.2)))) := by
  intro dyadic main N U V Q S R α β γ₁ γ₂ γ₃
  classical
  simp only [Finset.sum_product, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm (s := dyadic V) (t := dyadic S), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (s := dyadic V) (t := dyadic R), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm (s := dyadic V) (t := dyadic U), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : n * m = N
  · simp [h, Nat.ModEq.refl]
    ring
  · simp [h]
    ring
