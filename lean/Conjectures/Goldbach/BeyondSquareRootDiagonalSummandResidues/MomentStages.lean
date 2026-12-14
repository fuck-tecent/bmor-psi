import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentShift

/- The three successive slopes are h, g and h+g. At each stage the retained
factor at x and the factor at t still impose the original rectangle. -/
namespace GBDiag.Moment
open Finset
open scoped BigOperators
noncomputable section

theorem quad_nn {μ : ℤ → ℝ} (hμ : ∀ x, 0 ≤ μ x) (x u v : ℤ) : 0 ≤ quad μ x u v :=
  mul_nonneg (mul_nonneg (mul_nonneg (hμ _) (hμ _)) (hμ _)) (hμ _)

theorem quad_dom {f μ : ℤ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C * μ x) (x u v : ℤ) :
    |quad f x u v| ≤ C ^ 4 * quad μ x u v := by
  have e (i j : ℤ) := mul_le_mul (hb i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hb _))
  rw [quad, mul_assoc (f x * _), abs_mul, abs_mul, abs_mul]
  refine (mul_le_mul (e x (x + u)) (e (x + v) (x + u + v))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans (e _ _))).trans_eq ?_
  unfold quad
  ring

theorem momU_nn {μ : ℤ → ℝ} (hμ : ∀ x, 0 ≤ μ x) (W : ℕ) (h g z₁ z₂ z₃ x : ℤ) :
    0 ≤ momU μ W h g z₁ z₂ z₃ x :=
  mul_nonneg (quad_nn hμ _ _ _) (quad_nn hμ _ _ _)

theorem momU_dom {f μ : ℤ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C * μ x)
    (W : ℕ) (h g z₁ z₂ z₃ x : ℤ) :
    |momU f W h g z₁ z₂ z₃ x| ≤ C ^ 8 * momU μ W h g z₁ z₂ z₃ x := by
  rw [momU, abs_mul]
  refine (mul_le_mul (quad_dom hb _ _ _) (quad_dom hb _ _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (quad_dom hb _ _ _))).trans_eq ?_
  unfold momU
  ring

private def sl (W a : ℕ) (s t : ℤ) : ℤ := s * ((W : ℤ) * t + a)
private def pair (f : ℤ → ℝ) (x u : ℤ) := f x * f (x + u)

private theorem pair_quad (f : ℤ → ℝ) (x u v : ℤ) :
    quad f x u v = pair f x u * pair f (x + v) u := by
  unfold quad pair
  rw [add_right_comm x u v, mul_assoc (f x * _)]

private def res₁ (f ρ : ℤ → ℝ) (W a : ℕ) (h g x t : ℤ) : ℝ :=
  f x * f (x + sl W a g t) * f (x + sl W a (h + g) t) * ρ t

private def res₂ (f μ ρ : ℤ → ℝ) (W a : ℕ) (h g z₁ x t : ℤ) : ℝ :=
  pair f x (-h * W * z₁) * pair f (x + sl W a (h + g) t) (g * W * z₁) *
    μ (x + sl W a h t) * pair ρ t z₁

private def res₃ (f μ ρ : ℤ → ℝ) (W a : ℕ) (h g z₁ z₂ x t : ℤ) : ℝ :=
  quad f x (-h * W * z₁) (-g * W * z₂) *
    pair μ (x + sl W a h t) ((h - g) * W * z₂) *
    pair μ (x + sl W a g t) ((g - h) * W * z₁) * quad ρ t z₁ z₂

def start (H T W a : ℕ) (f ρ : ℤ → ℝ) (h g : ℤ) : ℝ :=
  𝔼 x ∈ seg H, 𝔼 t ∈ boxT T, quad f x (((W : ℤ) * t + a) * h) (((W : ℤ) * t + a) * g) * ρ t

def middle₁ (H T W a : ℕ) (f μ ρ : ℤ → ℝ) (h g z₁ : ℤ) : ℝ :=
  𝔼 x ∈ seg H, 𝔼 t ∈ boxT T, momA₂ f W h g z₁ (x + sl W a g t) * res₂ f μ ρ W a h g z₁ x t

def middle₂ (H T W a : ℕ) (f μ ρ : ℤ → ℝ) (h g z₁ z₂ : ℤ) : ℝ :=
  𝔼 x ∈ seg H, 𝔼 t ∈ boxT T,
    momA₃ f W h g z₁ z₂ (x + sl W a (h + g) t) * res₃ f μ ρ W a h g z₁ z₂ x t

def last (H T W a : ℕ) (f μ ρ : ℤ → ℝ) (h g z₁ z₂ z₃ : ℤ) : ℝ :=
  𝔼 x ∈ seg H, momU f W h g z₁ z₂ z₃ x * (𝔼 t ∈ boxT T, momG μ ρ W a h g z₁ z₂ z₃ x t)

private theorem change_slope (W a : ℕ) (x h t z : ℤ) :
    x + sl W a h t - sl W a h (t + z) = x + -h * W * z := by
  unfold sl
  ring

private theorem move_slope (W a : ℕ) (x h g t z : ℤ) :
    x + -h * W * z + sl W a g (t + z) = x + sl W a g t + (g - h) * W * z := by
  unfold sl
  ring

private theorem move_1 (f μ ρ : ℤ → ℝ) (W a : ℕ) (h g x t z₁ : ℤ) :
    μ (x + sl W a h t) *
      (res₁ f ρ W a h g x t *
        res₁ f ρ W a h g (x + sl W a h t - sl W a h (t + z₁)) (t + z₁)) =
      momA₂ f W h g z₁ (x + sl W a g t) * res₂ f μ ρ W a h g z₁ x t := by
  simp only [res₁, momA₂, res₂, pair, change_slope, move_slope, add_sub_cancel_left]
  ac_rfl

private theorem move_2 (f μ ρ : ℤ → ℝ) (W a : ℕ) (h g x t z₁ z₂ : ℤ) :
    momA₂ μ W h g z₁ (x + sl W a g t) *
      (res₂ f μ ρ W a h g z₁ x t *
        res₂ f μ ρ W a h g z₁ (x + sl W a g t - sl W a g (t + z₂)) (t + z₂)) =
      momA₃ f W h g z₁ z₂ (x + sl W a (h + g) t) * res₃ f μ ρ W a h g z₁ z₂ x t := by
  have hpa (y : ℤ) : momA₂ μ W h g z₁ y = pair μ y ((g - h) * W * z₁) := rfl
  simp only [hpa, res₂, res₃, momA₃, pair_quad, change_slope, move_slope, add_sub_cancel_right]
  unfold pair
  ac_rfl

private theorem move_3 (f μ ρ : ℤ → ℝ) (W a : ℕ) (h g x t z₁ z₂ z₃ : ℤ) :
    momA₃ μ W h g z₁ z₂ (x + sl W a (h + g) t) *
      (res₃ f μ ρ W a h g z₁ z₂ x t *
        res₃ f μ ρ W a h g z₁ z₂ (x + sl W a (h + g) t - sl W a (h + g) (t + z₃)) (t + z₃)) =
      momU f W h g z₁ z₂ z₃ x * momG μ ρ W a h g z₁ z₂ z₃ x t := by
  have hq (y b c : ℤ) : quad μ y b c = pair μ y b * pair μ (y + c) b := pair_quad _ _ _ _
  simp only [res₃, change_slope, move_slope, show h - (h + g) = -g by ring,
    show g - (h + g) = -h by ring]
  simp only [momA₃, momU, momG, sl, hq]
  ac_rfl

variable {f μ ρ : ℤ → ℝ} {H T : ℕ} {C : ℝ}

theorem first_step (hf : ∀ x ∉ seg H, f x = 0) (hμ : ∀ x, 0 ≤ μ x)
    (hb : ∀ x, |f x| ≤ C * μ x) (ht : ∀ t ∉ boxT T, ρ t = 0)
    (W a : ℕ) (h g : ℤ) (S : Finset ℤ) (hS : S.Nonempty) (z : ℤ → ℤ)
    (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ (T : ℤ)) :
    Trial (2 * C ^ 2) (start H T W a f ρ h g) (𝔼 x ∈ seg H, μ x)
      (𝔼 i ∈ S, 𝔼 j ∈ S, middle₁ H T W a f μ ρ h g (z j - z i)) := by
  have he (x t : ℤ) :
      f (x + sl W a h t) * res₁ f ρ W a h g x t =
        quad f x (((W : ℤ) * t + a) * h) (((W : ℤ) * t + a) * g) * ρ t := by
    unfold quad res₁ sl
    rw [add_mul]
    ac_rfl
  have hs := shift (H := H) S hS (sl W a h) z hz f μ (res₁ f ρ W a h g) hf hμ hb
    (by intro x hx t; simp only [res₁, hf x hx, zero_mul])
    (by intro t ht' x; simp only [res₁, ht t ht', mul_zero])
  simp_rw [he, move_1] at hs
  exact hs

theorem second_step (hf : ∀ x ∉ seg H, f x = 0) (hμ : ∀ x, 0 ≤ μ x)
    (hb : ∀ x, |f x| ≤ C * μ x) (ht : ∀ t ∉ boxT T, ρ t = 0)
    (W a : ℕ) (h g z₁ : ℤ) (S : Finset ℤ) (hS : S.Nonempty)
    (hz : ∀ i ∈ S, 0 ≤ i ∧ i ≤ (T : ℤ)) :
    Trial (2 * (C ^ 2) ^ 2) (middle₁ H T W a f μ ρ h g z₁)
      (𝔼 x ∈ seg H, momA₂ μ W h g z₁ x)
      (𝔼 i ∈ S, 𝔼 j ∈ S, middle₂ H T W a f μ ρ h g z₁ (j - i)) := by
  have hc : ∀ x, |momA₂ f W h g z₁ x| ≤ C ^ 2 * momA₂ μ W h g z₁ x := by
    intro x
    rw [momA₂, abs_mul]
    refine (mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb _))).trans_eq ?_
    unfold momA₂
    ring
  have hs := shift (H := H) S hS (sl W a g) (fun i => i) hz (momA₂ f W h g z₁) (momA₂ μ W h g z₁)
    (res₂ f μ ρ W a h g z₁) (by intro x hx; simp only [momA₂, hf x hx, zero_mul])
    (fun _ => mul_nonneg (hμ _) (hμ _)) hc
    (by intro x hx t; simp only [res₂, pair, hf x hx, zero_mul])
    (by intro t ht' x; simp only [res₂, pair, ht t ht', zero_mul, mul_zero])
  simp_rw [move_2] at hs
  exact hs

theorem third_step (hf : ∀ x ∉ seg H, f x = 0) (hμ : ∀ x, 0 ≤ μ x)
    (hb : ∀ x, |f x| ≤ C * μ x) (ht : ∀ t ∉ boxT T, ρ t = 0)
    (W a : ℕ) (h g z₁ z₂ : ℤ) (S : Finset ℤ) (hS : S.Nonempty)
    (hz : ∀ i ∈ S, 0 ≤ i ∧ i ≤ (T : ℤ)) :
    Trial (2 * (C ^ 4) ^ 2) (middle₂ H T W a f μ ρ h g z₁ z₂)
      (𝔼 x ∈ seg H, momA₃ μ W h g z₁ z₂ x)
      (𝔼 i ∈ S, 𝔼 j ∈ S, last H T W a f μ ρ h g z₁ z₂ (j - i)) := by
  have hs := shift (H := H) S hS (sl W a (h + g)) (fun i => i) hz
    (momA₃ f W h g z₁ z₂) (momA₃ μ W h g z₁ z₂)
    (res₃ f μ ρ W a h g z₁ z₂) (C := C ^ 4)
    (by intro x hx; simp only [momA₃, quad, hf x hx, zero_mul])
    (fun _ => quad_nn hμ _ _ _) (fun _ => quad_dom hb _ _ _)
    (by intro x hx t; simp only [res₃, quad, hf x hx, zero_mul])
    (by intro t ht' x; simp only [res₃, quad, ht t ht', zero_mul, mul_zero])
  simp_rw [move_3] at hs
  simp only [last, mul_expect]
  exact hs

end
end GBDiag.Moment
