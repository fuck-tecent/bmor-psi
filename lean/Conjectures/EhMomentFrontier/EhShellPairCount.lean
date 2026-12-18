import Mathlib

theorem Conjectures.EhMomentFrontier.EhShellPairCount : (by
  classical
  exact ∀ N : ℕ,
    let G := fun q : ℕ => (Finset.Icc 1 (max 1 q)).filter (fun a => Nat.Coprime a q)
    ((Finset.Ioc (N/2) N).sigma G).card ≤ N^2) := by
  intro N G
  rw [Finset.card_sigma, sq]
  calc
    _ ≤ ∑ _q ∈ Finset.Ioc (N/2) N, N := by
      apply Finset.sum_le_sum
      intro q hq
      rw [Finset.mem_Ioc] at hq
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    _ ≤ N*N := by
      rw [Finset.sum_const, smul_eq_mul, Nat.card_Ioc]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
