import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop4Assembly

theorem Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171 : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
      let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (((39171 : ℝ) / 10000) + ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
  intro ε hε
  obtain ⟨N₀, hN₀, hbound⟩ := Chen1978.chen_1978_final ε hε
  refine ⟨N₀, hN₀, fun N hN h2N => ?_⟩
  have h := hbound N hN h2N
  dsimp only at h ⊢
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    congr 1
    ext p
    simp
  · congr 2
    congr 1
    congr 1
    · congr 1
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p
      simp
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p
      simp
