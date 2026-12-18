import Conjectures.BenGreen.RectangleWeakNet

/- 引用已验证社区模块 RectangleWeakNet；其几何论证和作者署名保存在原模块。
本文件用其中80倍整数界推出固定门槛1000时的半数点界。 -/

theorem Conjectures.BenGreen.RectangleThousand : (by
  classical
  exact
    let k : ℕ := 1000
    ∀ A : Finset (ℝ × ℝ), ∃ T : Finset (ℝ × ℝ), T.card ≤ A.card/2 ∧ ∀ x y : ℝ × ℝ, k ≤ (A.filter (fun p => p ∈ Set.Icc x y)).card → ∃ t ∈ T, t ∈ Set.Icc x y) := by
  classical
  dsimp only
  intro A
  obtain ⟨T, hT, hh⟩ := G76.portions_to_80 G76.portion_estimate 1000 (by norm_num) A
  exact ⟨T, by omega, hh⟩
