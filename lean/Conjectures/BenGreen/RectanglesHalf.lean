import Conjectures.BenGreen.RectangleWeakNet

/- 引用已验证社区模块 RectangleWeakNet 的80倍整数界，取统一门槛1000。 -/

theorem Conjectures.BenGreen.RectanglesHalf : (by
  classical
  exact
    ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ T : Finset (ℝ × ℝ), T.card ≤ A.card/2 ∧ ∀ x y : ℝ × ℝ, k ≤ (A.filter (fun p => p ∈ Set.Icc x y)).card → ∃ t ∈ T, t ∈ Set.Icc x y) := by
  classical
  refine ⟨1000, ?_⟩
  intro A
  obtain ⟨T, hT, hh⟩ := G76.portions_to_80 G76.portion_estimate 1000 (by norm_num) A
  exact ⟨T, by omega, hh⟩
