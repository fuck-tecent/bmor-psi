import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentStages

/- All old shift variables remain inside the next Cauchy step. Thus the
majorants of the removed factors are needed only in the mean. -/
namespace GBDiag.Moment

open Finset
open scoped BigOperators
noncomputable section

abbrev Packet := ℤ → ℤ → ℤ → ℤ → ℤ → ℝ

def active (Y D A d N₁ N₂ : ℕ) (F : Packet) : ℝ :=
  momAv Y D A d N₁ N₂ fun h g i j k => if nondeg h g then F h g i j k else 0

theorem shifts₁ {N₁ N₂ A d : ℕ} (hA : A / d * N₁ ≤ N₂) {i : ℤ} (hi : i ∈ seg N₁) :
    0 ≤ ((A / d : ℕ) : ℤ) * i ∧ ((A / d : ℕ) : ℤ) * i ≤ (N₂ : ℤ) := by
  obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
  exact ⟨mul_nonneg (by positivity) (by omega),
    (mul_le_mul_of_nonneg_left hi₁ (by positivity : 0 ≤ ((A / d : ℕ) : ℤ))).trans
      (by exact_mod_cast hA)⟩

private theorem seg_nonempty {N : ℕ} (hN : 0 < N) : (seg N).Nonempty :=
  ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

private theorem triple {C ε₁ ε₂ ε₃ I₀ I₁ I₂ I₃ : ℝ}
    (h₁ : Trial (2 * C ^ 2) I₀ ε₁ I₁)
    (h₂ : Trial (2 * (C ^ 2) ^ 2) I₁ ε₂ I₂)
    (h₃ : Trial (2 * (C ^ 4) ^ 2) I₂ ε₃ I₃)
    (hb₁ : ε₁ ≤ 2 ^ 9) (hb₂ : ε₂ ≤ 2 ^ 9) (hb₃ : ε₃ ≤ 2 ^ 9) :
    I₀ ^ 8 ≤ 2 ^ 70 * C ^ 24 * I₃ := by
  have t₁ : I₀ ^ 2 ≤ 2 ^ 10 * C ^ 2 * I₁ := by
    refine h₁.sq.trans (mul_le_mul_of_nonneg_right ?_ h₁.hc)
    exact (mul_le_mul_of_nonneg_left hb₁ (by positivity : 0 ≤ 2 * C ^ 2)).trans_eq (by ring)
  have t₂ : I₁ ^ 2 ≤ 2 ^ 10 * C ^ 4 * I₂ := by
    refine h₂.sq.trans (mul_le_mul_of_nonneg_right ?_ h₂.hc)
    exact (mul_le_mul_of_nonneg_left hb₂ (by positivity : 0 ≤ 2 * (C ^ 2) ^ 2)).trans_eq (by ring)
  have t₃ : I₂ ^ 2 ≤ 2 ^ 10 * C ^ 8 * I₃ := by
    refine h₃.sq.trans (mul_le_mul_of_nonneg_right ?_ h₃.hc)
    exact (mul_le_mul_of_nonneg_left hb₃ (by positivity : 0 ≤ 2 * (C ^ 4) ^ 2)).trans_eq (by ring)
  have t₄ : I₀ ^ 4 ≤ 2 ^ 30 * C ^ 8 * I₂ := by
    have he := pow_le_pow_left₀ (sq_nonneg _) t₁ 2
    rw [mul_pow] at he
    calc
      I₀ ^ 4 = (I₀ ^ 2) ^ 2 := by ring
      _ ≤ _ := he
      _ ≤ _ := mul_le_mul_of_nonneg_left t₂ (sq_nonneg _)
      _ = _ := by ring
  have he := pow_le_pow_left₀ (by positivity) t₄ 2
  rw [mul_pow] at he
  calc
    I₀ ^ 8 = (I₀ ^ 4) ^ 2 := by ring
    _ ≤ _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_left t₃ (sq_nonneg _)
    _ = _ := by ring

variable {Y D A d N₁ N₂ H T W a : ℕ} {f μ ρ : ℤ → ℝ} {C : ℝ}

private theorem active_first (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₂ ≤ T)
    (hA : A / d * N₁ ≤ N₂) (hf : ∀ x ∉ seg H, f x = 0) (hμ : ∀ x, 0 ≤ μ x)
    (hb : ∀ x, |f x| ≤ C * μ x) (ht : ∀ t ∉ boxT T, ρ t = 0) :
    Trial (2 * C ^ 2)
      (𝔼 u ∈ rad (Y / D), 𝔼 g ∈ rad Y,
        if nondeg ((d : ℤ) * u) g then start H T W a f ρ ((d : ℤ) * u) g else 0)
      (active Y D A d N₁ N₂ fun _ _ _ _ _ => 𝔼 x ∈ seg H, μ x)
      (active Y D A d N₁ N₂ fun h g i _ _ => middle₁ H T W a f μ ρ h g i) := by
  have h₁ := seg_nonempty hN₁
  have h₂ := seg_nonempty hN₂
  simp only [active, momAv, expect_const h₂, expect_const h₁]
  refine Trial.avg (by positivity) fun u _ => Trial.avg (by positivity) fun g _ => ?_
  by_cases h : nondeg ((d : ℤ) * u) g
  · simp only [ite_eq_left h, mul_sub]
    refine first_step hf hμ hb ht W a _ g (seg N₁) h₁ (fun i => ((A / d : ℕ) : ℤ) * i) ?_
    intro i hi
    exact ⟨(shifts₁ hA hi).1, (shifts₁ hA hi).2.trans (by exact_mod_cast hN)⟩
  · simp only [ite_eq_right h, expect_const_zero]
    exact Trial.null _

private theorem active_second (hN₂ : 0 < N₂) (hN : N₂ ≤ T)
    (hf : ∀ x ∉ seg H, f x = 0) (hμ : ∀ x, 0 ≤ μ x)
    (hb : ∀ x, |f x| ≤ C * μ x) (ht : ∀ t ∉ boxT T, ρ t = 0) :
    Trial (2 * (C ^ 2) ^ 2)
      (active Y D A d N₁ N₂ fun h g i _ _ => middle₁ H T W a f μ ρ h g i)
      (active Y D A d N₁ N₂ fun h g i _ _ => 𝔼 x ∈ seg H, momA₂ μ W h g i x)
      (active Y D A d N₁ N₂ fun h g i j _ => middle₂ H T W a f μ ρ h g i j) := by
  have h₂ := seg_nonempty hN₂
  simp only [active, momAv, expect_const h₂]
  refine Trial.avg (by positivity) fun u _ => Trial.avg (by positivity) fun g _ =>
    Trial.avg (by positivity) fun i _ => Trial.avg (by positivity) fun j _ => ?_
  by_cases h : nondeg ((d : ℤ) * u) g
  · simp only [ite_eq_left h]
    refine second_step hf hμ hb ht W a _ g _ (seg N₂) h₂ ?_
    intro x hx
    have := mem_Icc.mp hx
    omega
  · simp only [ite_eq_right h, expect_const_zero]
    exact Trial.null _

private theorem active_third (hN₂ : 0 < N₂) (hN : N₂ ≤ T)
    (hf : ∀ x ∉ seg H, f x = 0) (hμ : ∀ x, 0 ≤ μ x)
    (hb : ∀ x, |f x| ≤ C * μ x) (ht : ∀ t ∉ boxT T, ρ t = 0) :
    Trial (2 * (C ^ 4) ^ 2)
      (active Y D A d N₁ N₂ fun h g i j _ => middle₂ H T W a f μ ρ h g i j)
      (active Y D A d N₁ N₂ fun h g i j _ => 𝔼 x ∈ seg H, momA₃ μ W h g i j x)
      (active Y D A d N₁ N₂ (last H T W a f μ ρ)) := by
  have h₂ := seg_nonempty hN₂
  simp only [active, momAv, expect_const h₂]
  refine Trial.avg (by positivity) fun u _ => Trial.avg (by positivity) fun g _ =>
    Trial.avg (by positivity) fun i _ => Trial.avg (by positivity) fun j _ =>
    Trial.avg (by positivity) fun i' _ => Trial.avg (by positivity) fun j' _ => ?_
  by_cases h : nondeg ((d : ℤ) * u) g
  · simp only [ite_eq_left h]
    refine third_step hf hμ hb ht W a _ g _ _ (seg N₂) h₂ ?_
    intro x hx
    have := mem_Icc.mp hx
    omega
  · simp only [ite_eq_right h, expect_const_zero]
    exact Trial.null _

theorem iterate {ε : ℝ} {ρ₀ : ℤ → ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₂ ≤ T)
    (hA : A / d * N₁ ≤ N₂) (hf : ∀ x ∉ seg H, f x = 0) (hμ : ∀ x, 0 ≤ μ x)
    (hb : ∀ x, |f x| ≤ C * μ x) (ht : ∀ t ∉ boxT T, ρ t = 0)
    (hm : MomentBounds Y D A d N₁ N₂ H T W a μ ρ₀ ε) :
    (𝔼 u ∈ rad (Y / D), 𝔼 g ∈ rad Y,
      if nondeg ((d : ℤ) * u) g then start H T W a f ρ ((d : ℤ) * u) g else 0) ^ 8 ≤
      2 ^ 70 * C ^ 24 * active Y D A d N₁ N₂ (last H T W a f μ ρ) :=
  triple (active_first hN₁ hN₂ hN hA hf hμ hb ht)
    (active_second hN₂ hN hf hμ hb ht)
    (active_third hN₂ hN hf hμ hb ht) hm.first hm.second hm.third

end
end GBDiag.Moment
