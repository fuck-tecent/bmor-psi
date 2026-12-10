import Mathlib

/-!
# Reindexing double sums by the product (KSH)

`Σ_(d ≤ A) Σ_(g ≤ B) f d g G(d g) = Σ_(n ≤ X) G n Σ_((d, g) ∈ divisorsAntidiagonal n) [d ≤ A, g ≤ B] f d g`
for `G` supported on `[1, X]`.
-/

namespace KcShiftP71

open Finset

theorem sum_sum_mul_eq_sum_antidiag (A B X : ℕ) (f : ℕ → ℕ → ℝ) (G : ℕ → ℝ)
    (hG : ∀ n, G n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    ∑ d ∈ Finset.Icc 1 A, ∑ g ∈ Finset.Icc 1 B, f d g * G (d * g) =
      ∑ n ∈ Finset.Icc 1 X, G n *
        ∑ p ∈ n.divisorsAntidiagonal, (if p.1 ≤ A ∧ p.2 ≤ B then f p.1 p.2 else 0) := by
  classical
  rw [← Finset.sum_product']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => (⟨p.1 * p.2, p⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp hne
    have hG0 : G (p.1 * p.2) ≠ 0 := by
      intro h; apply hne; rw [h, mul_zero]
    obtain ⟨h1, h2⟩ := hG _ hG0
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨h1, h2⟩, ?_⟩
    try simp only [true_and]
    omega
  · intro p _ _ q _ _ h
    simp only [Sigma.mk.inj_iff] at h
    exact eq_of_heq h.2
  · intro s hs hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hs
    obtain ⟨⟨hn1, hnX⟩, hprod, hn0⟩ := hs
    have hcond : s.2.1 ≤ A ∧ s.2.2 ≤ B := by
      by_contra hc
      apply hne
      rw [if_neg hc, mul_zero]
    have hp1 : 1 ≤ s.2.1 := by
      rcases Nat.eq_zero_or_pos s.2.1 with h | h
      · rw [h, zero_mul] at hprod; omega
      · exact h
    have hp2 : 1 ≤ s.2.2 := by
      rcases Nat.eq_zero_or_pos s.2.2 with h | h
      · rw [h, mul_zero] at hprod; omega
      · exact h
    refine ⟨s.2, ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hp1, hcond.1⟩, ⟨hp2, hcond.2⟩⟩
    · intro h
      apply hne
      rw [if_pos hcond, ← hprod, mul_comm]
      exact h
    · obtain ⟨n, q⟩ := s
      simp only at hprod
      subst hprod
      rfl
  · intro p hp _
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    rw [if_pos ⟨hp.1.2, hp.2.2⟩, mul_comm]

end KcShiftP71
