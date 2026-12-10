import Mathlib

theorem Conjectures.Cuts.Refutecba2f88ef6a3e7550f3facdc : ¬ (∀ (F : Type) [Field F] [CharP F 2] (V u₁ u₂ s₁ s₂ : Polynomial F) (d tu ts mtop : ℕ),
      V ∣ (u₁ - u₂) → V ∣ (s₁ - s₂) → 1 ≤ tu → 1 ≤ ts →
      (∀ m n : ℕ, V ∣ ((u₁ ^ m + s₁ ^ n) - (u₂ ^ m + s₂ ^ n))) ∧
      ((u₁ + s₁) ^ 2 - (u₂ + s₂) ^ 2 = (u₁ - u₂) ^ 2 + (s₁ - s₂) ^ 2) ∧
      (d - 2 - 4 * (tu - 1) ≥ 3 * mtop → d - 4 * (ts - 1) ≥ 3 * mtop →
        3 * mtop + 4 * tu ≤ d + 2 ∧ 3 * mtop + 4 * ts ≤ d)) := by
  intro h
  -- 反例：F = ZMod 2，V = 1，u₁ = u₂ = s₁ = s₂ = 0，d = 10，tu = 1，ts = 2，mtop = 1。
  -- 两个前件成立（8 ≥ 3、6 ≥ 3），但结论第二项要求 3·1 + 4·2 = 11 ≤ 10。
  have hd := h (ZMod 2) (1 : Polynomial (ZMod 2))
    (0 : Polynomial (ZMod 2)) (0 : Polynomial (ZMod 2))
    (0 : Polynomial (ZMod 2)) (0 : Polynomial (ZMod 2)) 10 1 2 1
  have h3 := hd (by simp) (by simp) (by omega) (by omega)
  have h4 := h3.2.2 (by omega) (by omega)
  omega
