import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleFinal
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.GlobalFejer
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScaleChoices

namespace GBDiag.Parameter
open GreenTao Filter Finset

/- The two short averages have respective lengths R/(A W₀ K) and R/(W₀ K).
A common global step suffices, provided it absorbs every small gcd. -/

theorem small_cube :
    ∃ U : ℝ, 0 < U ∧ ∀ (B W₀ A K : ℕ),
      2 ≤ B → 0 < W₀ → 0 < A → 0 < K → (∀ d ∈ band B, d ∣ A) →
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ b ∈ unitsOf (gtW w),
        cubeAv B (Y w m) W₀ A (R m / (A * W₀ * K)) (R m / (W₀ * K))
          (H w m) (bal w b m) ≤ 32 * ε + U / B := by
  obtain ⟨U, hU, hs⟩ := cubeAv_schedule
  refine ⟨U, hU, ?_⟩
  intro B W₀ A K hB hW hA hK hdiv ε hε
  have hb : 0 < B := by omega
  have haw := Nat.mul_pos hA hW
  let L := Nat.factorial (A * W₀ * B * B ^ 2)
  have hL : 0 < L := Nat.factorial_pos _
  have hd₁ : ∀ d, 0 < d → d ≤ A * W₀ * B * B ^ 2 → d ∣ L :=
    fun _ h hp => Nat.dvd_factorial h hp
  have hd₂ : ∀ d, 0 < d → d ≤ W₀ * B * B ^ 2 → d ∣ L :=
    fun d h hp => hd₁ d h (hp.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hA))))
  obtain ⟨hp, hq⟩ := frac_bounds hb hK
  filter_upwards [hs B W₀ A L L L hB hW hA hdiv hL hL hL,
    global_fejer hL hL hL hp hp hp hq hq hq ε hε] with w hs' hf
  filter_upwards [hs', hf, y_bounds w B hb, short_bounds w (A*W₀) K B haw hK hb,
    short_bounds w W₀ K B hW hK hb, window_bounds w hb hK hL,
    choose_scales w hb haw hK hL hd₁, choose_scales w hb hW hK hL hd₂,
    eventually_ge_atTop 1] with m hs'' hf' hy hn₁ hn₂ hm hc₁ hc₂ hm1
  intro b hbu
  have hH : 0 < H w m := lt_of_lt_of_le (pow_pos hm1 _) hy.2.2.2
  have hz : Y w m ≤ 2 * B * (Y w m / B) := by
    have hmod := Nat.mod_lt (Y w m) hb
    have he := Nat.mod_add_div (Y w m) B
    have hle := Nat.le_mul_of_pos_right B (hm1.trans hy.1)
    rw [Nat.mul_assoc]; omega
  have h₃ := hc₂ (Y w m) (Nat.le_mul_of_pos_left _ (by positivity))
    (Nat.le_mul_of_pos_left _ (by decide))
  have h₂ := hc₂ (2 * Y w m) ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))) le_rfl
  have h₁ := hc₁ (2 * (Y w m / B)) (hz.trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ (by decide)))) (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  exact (hs'' b hbu _ _ _ _ _ hH hy.1 hy.2.1 hn₁.1 hn₂.1 hm.1 hm.1 hm.1
    hn₁.2.1 hn₂.2.1 hm.2 hm.2 hm.2 h₃ h₂ h₁).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hf' b hbu) (by norm_num)) _)

end GBDiag.Parameter
