import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleRound

/- The third direction is averaged first. Each of the next two directions
is enlarged by translation only after its other two differences have been
fixed. All three errors use the same absolute constant. -/
namespace GBDiag
open Finset GreenTao Filter Schedule
open scoped BigOperators

private theorem three_passes {a b c d e f g z : ℝ}
    (ha : a ≤ b) (hb : b ≤ 2*c+z) (hc : c ≤ 2*d) (hd : d ≤ 2*e+z)
    (he : e ≤ 2*f) (hf : f ≤ 2*g+z) : a ≤ 32*g+21*z := by linarith

theorem cubeAv_schedule :
    ∃ K : ℝ, 0 < K ∧ ∀ (B W₀ A L₁ L₂ L₃ : ℕ),
      2 ≤ B → 0 < W₀ → 0 < A → (∀ d ∈ band B, d ∣ A) →
      0 < L₁ → 0 < L₂ → 0 < L₃ →
      ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ b ∈ unitsOf (gtW w),
      ∀ N₁ N₂ M₁ M₂ M₃ : ℕ,
      0 < H w m → m ≤ Y w m / B → 2 * Y w m ≤ m^6 →
      m ≤ N₁ → m ≤ N₂ → m ≤ M₁ → m ≤ M₂ → m ≤ M₃ →
      N₁ ≤ m^6 → N₂ ≤ m^6 → M₁ ≤ m^6 → M₂ ≤ m^6 → M₃ ≤ m^6 →
      Schedule.Scales B (H w m) (Y w m) W₀ N₂ M₃ L₃ m →
      Schedule.Scales B (H w m) (2 * Y w m) W₀ N₂ M₂ L₂ m →
      Schedule.Scales B (H w m) (2 * (Y w m / B)) (A * W₀) N₁ M₁ L₁ m →
      cubeAv B (Y w m) W₀ A N₁ N₂ (H w m) (bal w b m) ≤
        32 * Fejer L₁ M₁ (fun u => Fejer L₂ M₂ (fun v =>
          Fejer L₃ M₃ (cube (H w m) (bal w b m) u v))) + K / B := by
  obtain ⟨K, hK, h⟩ := stage
  refine ⟨21 * K, by positivity, ?_⟩
  intro B W₀ A L₁ L₂ L₃ hB hW₀ hA hdiv _hL₁ hL₂ hL₃
  have hb : 0 < B := by omega
  have haw := Nat.mul_pos hA hW₀
  filter_upwards [h B 3 (A*W₀) W₀ W₀ hb haw hW₀ hW₀, h B 2 (A*W₀) L₃ W₀ hb haw hL₃ hW₀,
    h B 1 L₂ L₃ (A*W₀) hb hL₂ hL₃ haw] with w hw₃ hw₂ hw₁
  filter_upwards [hw₃, hw₂, hw₁, eventually_ge_atTop (2*B)] with m hm₃ hm₂ hm₁ hm
  intro b hb' N₁ N₂ M₁ M₂ M₃ hH hZ hy hn₁ hn₂ hm₁' hm₂' hm₃' hN₁ hN₂ _hM₁ hM₂ hM₃ s₃ s₂ s₁
  have hzy := Nat.div_le_self (Y w m) B
  have hY := hZ.trans hzy
  have hy' : Y w m ≤ m^6 := by omega
  have hz := hzy.trans hy'
  have h₃ := hm₃ b hb' _ _ _ _ _ _ _ hH hZ hY hn₁ hn₂ hn₂ hm₃' hz hy' hN₁ hN₂
    (fun _ => Nat.mul_div_le _ _) s₃
  have h₂ := hm₂ b hb' _ (2 * Y w m) _ _ _ _ _ hH hZ (by omega) hn₁ hm₃' hn₂ hm₂'
    hz hy hN₁ hM₃ (fun e => False.elim (by omega)) s₂
  have h₁ := hm₁ b hb' _ (2 * (Y w m / B)) _ _ _ _ _ hH hZ (by omega) hm₂' hm₃' hn₁ hm₁'
    hz (by omega) hM₂ hM₃ (fun e => False.elim (by omega)) s₁
  rw [finish] at h₁
  have hf := bal_off w b m
  rw [mul_div_assoc]
  exact three_passes (entry hf hdiv _ _ _ _) h₃
    (link₂ hf hb (hm.trans hY) _ _ _ _ _ _) h₂
    (link₁ hf hb (hm.trans hZ) _ _ _ _ _ _ _) h₁

end GBDiag
