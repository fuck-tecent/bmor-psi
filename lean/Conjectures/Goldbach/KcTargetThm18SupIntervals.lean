import Mathlib
import Main
import Conjectures.Goldbach.KcTargetThm18SupIntervals.Lem109AllChars
import Conjectures.Goldbach.KcTargetThm18SupIntervals.WeightedBilinear
import Conjectures.Goldbach.KcTargetThm18SupIntervals.SupIntervals

theorem Conjectures.Goldbach.KcTargetThm18SupIntervals : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (D γ : ℝ), 0 ≤ D → 0 < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
    a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
  let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
  ∀ J : ℕ → ℝ × ℝ, (∀ a ∈ (Finset.Icc 1 N).filter inA, 0 ≤ (J a).1 ∧ (J a).1 ≤ (J a).2 ∧ (J a).2 ≤ (N : ℝ)) →
    ∑ a ∈ (Finset.Icc 1 N).filter inA, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| ≤
      C₀ * (N : ℝ) / L ^ (D + γ)) := by
  have hGRH : KcThm16.GRHHyp := fun q _ χ s hs0 hs1 hz => LFunction_eq_zero_re q χ s hs0 hs1 hz
  have h109 : KcThm18.Lem109Stmt := KcThm18.lem109_all_chars hGRH
  have h103w : KcThm18.Prop103iWeightedStmt := KcThm18.prop103_i_weighted
  intro hZF D γ hD hγ k hk
  obtain ⟨B, hB2, _, C₀, hC₀, N₀, hN₀⟩ :=
    KcThm18.thm18_sup_intervals_of_grh hGRH h103w h109 hZF D γ hD hγ k hk
  refine ⟨B, hB2, C₀, hC₀, N₀, fun N hN hNeven J hJ => ?_⟩
  refine (le_of_eq ?_).trans (hN₀ N hN hNeven J (fun a ha => hJ a (by
    simp only [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ha.2.1, ha.2.2.1, fun i => ?_⟩
    exact (congrArg Finset.card (by ext ℓ; simp only [Finset.mem_filter])).trans (ha.2.2.2 i))))
  refine Finset.sum_congr ?_ fun a _ => ?_
  · ext a
    simp only [Finset.mem_filter]
  · refine congrArg abs (congrArg₂ (· - ·) ?_ ?_)
    · exact Finset.sum_congr (by ext p; simp only [Finset.mem_filter]) fun _ _ => rfl
    · refine congrArg (fun s => s * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((J a).2 - (J a).1) / (a : ℝ)) ?_
      refine congrArg₂ (· * ·) (congrArg (2 * ·) ?_) ?_
      · exact tprod_congr fun p => by by_cases hp : Nat.Prime p ∧ 2 < p <;> simp [hp]
      · exact Finset.prod_congr rfl fun p _ => by by_cases hp : 2 < p <;> simp [hp]
