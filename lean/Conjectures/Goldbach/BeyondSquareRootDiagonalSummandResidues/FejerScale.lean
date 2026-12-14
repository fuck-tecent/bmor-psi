import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.FejerBound

/- The losses from the three global progressions are fixed before the
W-trick parameter. This also records the normalization for a short interval. -/
namespace GBDiag

noncomputable section
open Finset GreenTao Filter
open scoped BigOperators

namespace Fejer

private lemma floor_bound {N L : ℕ} {ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hb : ρ ≤ 1) :
    L * ⌊ρ * (N : ℝ) / L⌋₊ ≤ N := by
  have hl : 0 < (L : ℝ) := by positivity
  have h := (le_div_iff₀ hl).mp (Nat.floor_le (show 0 ≤ ρ * (N:ℝ) / L by positivity))
  have hc : ((L * ⌊ρ * (N:ℝ) / L⌋₊ : ℕ) : ℝ) ≤ N := by
    rw [Nat.cast_mul, mul_comm]
    exact h.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hb)
  exact_mod_cast hc

private lemma ratio_bound {N L P : ℕ} {ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hM : 0 < ⌊ρ * (N : ℝ) / L⌋₊) (hP : P ≤ 20 * N) :
    (P:ℝ) / ⌊ρ * (N : ℝ) / L⌋₊ ≤ 40 * L / ρ := by
  have hl : 0 < (L : ℝ) := by positivity
  have hm : 0 < (⌊ρ * (N : ℝ) / L⌋₊ : ℝ) := by positivity
  have hx := Nat.div_two_lt_floor (Nat.floor_pos.mp hM)
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2), div_lt_iff₀ hl] at hx
  have hp : (P : ℝ) ≤ 20 * N := by exact_mod_cast hP
  rw [div_le_div_iff₀ hm hρ]
  calc
    _ ≤ 20 * N * ρ := mul_le_mul_of_nonneg_right hp hρ.le
    _ = 20 * (ρ * N) := by ring
    _ ≤ 20 * (((⌊ρ * (N : ℝ) / L⌋₊ : ℝ) * 2) * L) :=
        mul_le_mul_of_nonneg_left hx.le (by norm_num)
    _ = _ := by ring

private lemma zero_length (L₁ M₁ L₂ M₂ L₃ M₃ : ℕ) (g : ℤ → ℤ → ℤ → ℝ)
    (h : M₁ = 0 ∨ M₂ = 0 ∨ M₃ = 0) :
    Fejer L₁ M₁ (fun u => Fejer L₂ M₂ (fun v => Fejer L₃ M₃ (g u v))) = 0 := by
  have h0 : seg 0 = ∅ := by simp [seg]
  rcases h with h | h | h <;> simp [h, Fejer, h0]

theorem scaled {N L₁ L₂ L₃ : ℕ} {ρ₁ ρ₂ ρ₃ : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (r₁ : 0 < ρ₁) (r₂ : 0 < ρ₂) (r₃ : 0 < ρ₃)
    (b₁ : ρ₁ ≤ 1) (b₂ : ρ₂ ≤ 1) (b₃ : ρ₃ ≤ 1)
    {f : ℤ → ℝ} (hf : ∀ x, x ∉ seg N → f x = 0)
    {η : ℝ} (hη : 0 ≤ η)
    (hu : ∀ (P : ℕ) [NeZero P], P.Prime → 10 * N < P → P ≤ 20 * N →
      MrtTt2018.u3Pow8Real (fun x : ZMod P => f (x.val : ℤ)) ≤ η) :
    Fejer L₁ ⌊ρ₁ * (N : ℝ) / L₁⌋₊ (fun u =>
      Fejer L₂ ⌊ρ₂ * (N : ℝ) / L₂⌋₊ (fun v =>
        Fejer L₃ ⌊ρ₃ * (N : ℝ) / L₃⌋₊ (cube N f u v))) ≤
      20 * (40 * (L₁:ℝ) / ρ₁) * (40 * L₂ / ρ₂) * (40 * L₃ / ρ₃) * η := by
  let M₁ := ⌊ρ₁ * (N:ℝ) / L₁⌋₊
  let M₂ := ⌊ρ₂ * (N:ℝ) / L₂⌋₊
  let M₃ := ⌊ρ₃ * (N:ℝ) / L₃⌋₊
  by_cases h : M₁ = 0 ∨ M₂ = 0 ∨ M₃ = 0
  · rw [zero_length L₁ M₁ L₂ M₂ L₃ M₃ _ h]
    positivity
  have m₁ : 0 < M₁ := by omega
  have m₂ : 0 < M₂ := by omega
  have m₃ : 0 < M₃ := by omega
  have d₁ : L₁ * M₁ ≤ N := floor_bound h₁ r₁ b₁
  have d₂ : L₂ * M₂ ≤ N := floor_bound h₂ r₂ b₂
  have d₃ : L₃ * M₃ ≤ N := floor_bound h₃ r₃ b₃
  have hN : 0 < N := lt_of_lt_of_le (Nat.mul_pos h₁ m₁) d₁
  obtain ⟨P, hp, hP, hP'⟩ := Nat.exists_prime_lt_and_le_two_mul (10 * N) (by omega)
  have hp' : P ≤ 20 * N := by omega
  let _ : NeZero P := ⟨hp.ne_zero⟩
  have hr : (P : ℝ) / N ≤ 20 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hp')
  have e₁ := ratio_bound h₁ r₁ m₁ hp'
  have e₂ := ratio_bound h₂ r₂ m₂ hp'
  have e₃ := ratio_bound h₃ r₃ m₃ hp'
  refine (fejer_cube_le (P := P) (by omega) f hf h₁ h₂ h₃ m₁ m₂ m₃ d₁ d₂ d₃).trans ?_
  calc
    _ ≤ (P:ℝ) / N * (P / (M₁:ℝ) * (P / (M₂:ℝ) * (P / (M₃:ℝ) * η))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu P hp hP hp') (by positivity)) (by positivity))
          (by positivity)) (by positivity)
    _ ≤ 20 * (40 * (L₁:ℝ) / ρ₁ * (40 * L₂ / ρ₂ * (40 * L₃ / ρ₃ * η))) := by
      exact mul_le_mul hr (mul_le_mul e₁ (mul_le_mul e₂
        (mul_le_mul_of_nonneg_right e₃ hη) (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end Fejer

theorem global_fejer_of_u3
    (hU : ∀ η : ℝ, 0 < η → ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ (P : ℕ) [NeZero P], P.Prime → 10 * H w m < P → P ≤ 20 * H w m →
      ∀ b ∈ unitsOf (gtW w),
      MrtTt2018.u3Pow8Real (fun x : ZMod P => bal w b m (x.val : ℤ)) ≤ η)
    {L₁ L₂ L₃ : ℕ} {ρ₁ ρ₂ ρ₃ : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (r₁ : 0 < ρ₁) (r₂ : 0 < ρ₂) (r₃ : 0 < ρ₃)
    (b₁ : ρ₁ ≤ 1) (b₂ : ρ₂ ≤ 1) (b₃ : ρ₃ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ b ∈ unitsOf (gtW w),
    Fejer L₁ ⌊ρ₁ * (H w m : ℝ) / L₁⌋₊ (fun u =>
      Fejer L₂ ⌊ρ₂ * (H w m : ℝ) / L₂⌋₊ (fun v =>
        Fejer L₃ ⌊ρ₃ * (H w m : ℝ) / L₃⌋₊ (cube (H w m) (bal w b m) u v))) ≤ ε := by
  let C := 20 * (40 * (L₁:ℝ) / ρ₁) * (40 * L₂ / ρ₂) * (40 * L₃ / ρ₃)
  have hC : 0 < C := by unfold C; positivity
  have ht : 0 < ε / C := by positivity
  filter_upwards [hU (ε/C) ht] with w hw
  filter_upwards [hw] with m hm
  intro b hb
  have hf : ∀ x, x ∉ seg (H w m) → bal w b m x = 0 :=
    fun x hx => ite_eq_right hx
  refine (Fejer.scaled h₁ h₂ h₃ r₁ r₂ r₃ b₁ b₂ b₃ hf ht.le
    (fun P _ hp hlo hhi => hm P hp hlo hhi b hb)).trans_eq ?_
  exact mul_div_cancel₀ ε hC.ne'

end
end GBDiag
