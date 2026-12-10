import Mathlib
import Conjectures.Goldbach.KcTargetCor112ListTargetSets.GreedyList
import Conjectures.Goldbach.KcTargetCor112ListTargetSets.SupBadSet

theorem Conjectures.Goldbach.KcTargetCor112ListTargetSets : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (D β γ : ℝ), 0 ≤ D → 0 ≤ β → β < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ T : ℕ, 1 ≤ T → (T : ℝ) ≤ (Real.log X) ^ β →
    ∃ Ls : Finset ℕ,
      (Ls.card : ℝ) ≤ 6 * (T : ℝ) * Real.log X / ((γ - β) * Real.log (Real.log X)) ∧
      (∀ a ∈ Ls, ∃ r : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (r i)) ∧ Function.Injective r ∧ a = ∏ i : Fin k, r i) ∧
      (∀ a ∈ Ls, (a : ℝ) ≤ 2 * (Real.log X) ^ (B * ((7 : ℝ) ^ (k : ℝ) - 1) / 6)) ∧
      (∀ a ∈ Ls, ∀ b ∈ Ls, a ≠ b → Nat.Coprime a b) ∧
      (      let S := fun N : ℕ => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
      let R := fun (N a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
      let Sa := fun (N a : ℕ) => S N * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
      ∀ Ts : Finset ℕ, (∀ N ∈ Ts, Even N ∧ (X : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) → (Ts.card : ℝ) ≤ (T : ℝ) →
        ∃ G : Finset ℕ, G ⊆ Ls ∧ 2 * G.card > Ls.card ∧
          (∀ a ∈ G, ∀ N ∈ Ts, Nat.Coprime a N) ∧
          (∀ a ∈ G, ∀ N ∈ Ts, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
            |R N a x y - Sa N a * (y - x) / (a : ℝ)| ≤
              (Real.log X) ^ (-(D + (γ - β) / 2)) * Sa N a * (N : ℝ) / (a : ℝ)))) := by
  classical
  intro hGRH D β γ hD hβ hβγ k hk
  rcases hGRH with ⟨β₀, hβ₀, hLf⟩
  obtain ⟨Bmark, hBmark, N₀, hN₀⟩ :=
    GoldbachCor112.sup_bad_set_reciprocal_small ⟨β₀, hβ₀, hLf⟩ D β γ hD hβ hβγ k hk
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this.le
  have hB2 : 2 ≤ Bmark := (le_max_left _ _).trans hBmark
  have hBγ2 : γ + 2 ≤ Bmark := (le_max_right _ _).trans hBmark
  refine GoldbachCor112.greedy_list_target_sets β₀ hβ₀ hLf D β γ hD hβ hβγ k hk1
    Bmark ((γ + β) / 2) 1 (by linarith) (by linarith) (by linarith) (by linarith) zero_le_one
    ⟨N₀, fun N hN hEv => ?_⟩
  simpa only [one_mul, GoldbachCor112.Saval, GoldbachCor112.Sval, GoldbachCor112.Rval] using
    hN₀ N hN hEv
