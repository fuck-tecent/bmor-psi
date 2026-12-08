import Mathlib

theorem Conjectures.Cuts.Refute79c8390fe7733bca2d8b33e4 : ¬ (by
    classical
    exact ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : K),
      (Finset.univ.filter (fun pq : K × K => pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 = a)).card *
          ((Fintype.card K : ℚ) - 1) ^ 2 =
        (if a = 0 then (Fintype.card K : ℚ) - 1 else (Fintype.card K : ℚ) - 2) *
          (Fintype.card K : ℚ)) := by
  intro h
  have hcard :
      (Finset.univ.filter (fun pq : ZMod 2 × ZMod 2 => pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 = 0)).card
        = 1 := by decide
  have hn : Fintype.card (ZMod 2) = 2 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 := h (ZMod 2) 0
  rw [hcard, hn] at h2
  norm_num at h2
