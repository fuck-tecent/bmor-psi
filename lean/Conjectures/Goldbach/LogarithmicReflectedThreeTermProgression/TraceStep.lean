import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.TraceSix

/-! A weighted Cauchy estimate for the midpoint operator. -/

noncomputable section
namespace ShortAP.Walk
open Finset
open scoped BigOperators

variable {q : ℕ} [NeZero q] {w : ZMod q → ℝ} {σ : ℝ}

def step (w u : ZMod q → ℝ) (x : ZMod q) : ℝ := 𝔼 y, w y * edge w x y * u y

def sqNorm (w u : ZMod q → ℝ) : ℝ := 𝔼 x, w x * (u x)^2

theorem sqNorm_nonneg (hw : ∀ x, 0 ≤ w x) (u : ZMod q → ℝ) :
    0 ≤ sqNorm w u :=
  expect_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

theorem cs (hw : ∀ x, 0 ≤ w x) (u v : ZMod q → ℝ) :
    (𝔼 x, w x * u x * v x)^2 ≤ sqNorm w u * sqNorm w v := by
  have hs (f : ZMod q → ℝ) (x : ZMod q) :
      (Real.sqrt (w x) * f x)^2 = w x * (f x)^2 := by
    rw [mul_pow, Real.sq_sqrt (hw x)]
  have hp (x : ZMod q) :
      Real.sqrt (w x) * u x * (Real.sqrt (w x) * v x) = w x * u x * v x := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw x), mul_assoc]
  simpa only [hs, hp, sqNorm] using expect_mul_sq_le_sq_mul_sq univ
    (fun x => Real.sqrt (w x) * u x) (fun x => Real.sqrt (w x) * v x)

theorem step_sq (hw : ∀ x, 0 ≤ w x) (u : ZMod q → ℝ) :
    sqNorm w (step w u)^2 ≤ sqNorm w u * sqNorm w (step w (step w u)) := by
  have h (v : ZMod q → ℝ) :
      (𝔼 x, w x * step w u x * v x) = (𝔼 y, w y * u y * step w v y) := by
    simp only [step, mul_expect, expect_mul]
    rw [expect_comm]
    refine expect_congr rfl fun y _ => expect_congr rfl fun x _ => ?_
    rw [edge_symm w x y]
    ac_rfl
  have he : sqNorm w (step w u) = (𝔼 y, w y * u y * step w (step w u) y) := by
    simpa only [sqNorm, sq, mul_assoc] using h (step w u)
  rw [he]
  exact cs hw _ _

theorem cube_step (w u : ZMod q → ℝ) (x : ZMod q) :
    step w (step w (step w u)) x = 𝔼 y, w y * cube w x y * u y := by
  simp only [step, cube, mul_expect, expect_mul]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun b _ => expect_congr rfl fun y _ => ?_
  unfold path
  ac_rfl

theorem cube_sq (hw : ∀ x, 0 ≤ w x) (u : ZMod q → ℝ) :
    sqNorm w (step w (step w (step w u))) ≤ traceSix w * sqNorm w u := by
  rw [six_eq, expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [cube_step]
  have h : (𝔼 y, w x * w y * (cube w x y)^2) = w x * sqNorm w (cube w x) := by
    simp only [sqNorm, mul_expect, mul_assoc]
  rw [h, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cs hw _ _) (hw x)

private theorem power_bound {a b c d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : b^2 ≤ a*c) (h₂ : c^2 ≤ b*d) (h₃ : d ≤ t*a) (h₄ : t ≤ σ^6) :
    b ≤ a * σ^2 := by
  rcases hb.eq_or_lt with h | h
  · exact h.symm.trans_le (by positivity)
  have h' : b^3 ≤ (a * σ^2)^3 := by
    refine le_of_mul_le_mul_right ?_ h
    calc
      b^3*b = (b^2)^2 := by ring
      _ ≤ (a*c)^2 := pow_le_pow_left₀ (by positivity) h₁ 2
      _ = a^2*c^2 := by ring
      _ ≤ a^2*(b*(σ^6*a)) := by
        refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right h₄ ha)) hb
      _ = (a*σ^2)^3*b := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h'

theorem step_bound (hw : ∀ x, 0 ≤ w x) (ht : traceSix w ≤ σ^6)
    (u : ZMod q → ℝ) :
    sqNorm w (step w u) ≤ sqNorm w u * σ^2 :=
  power_bound (sqNorm_nonneg hw _) (sqNorm_nonneg hw _)
    (step_sq hw u) (step_sq hw (step w u)) (cube_sq hw u) ht

theorem abs_step_bound (hw : ∀ x, 0 ≤ w x) (hσ : 0 ≤ σ) (ht : traceSix w ≤ σ^6)
    (u : ZMod q → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    (𝔼 x, w x * |step w u x|) ≤ density w * σ := by
  have hd : 0 ≤ density w := expect_nonneg fun x _ => hw x
  have hn : sqNorm w u ≤ density w := by
    refine expect_le_expect fun x _ => ?_
    apply mul_le_of_le_one_right (hw x)
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hu x) 2
  have h : (𝔼 x, w x * |step w u x|)^2 ≤ density w * sqNorm w (step w u) := by
    simpa only [sqNorm, density, mul_one, one_pow, sq_abs] using
      cs hw (fun _ => 1) (fun x => |step w u x|)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  refine h.trans ?_
  rw [mul_pow, sq (density w), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((step_bound hw ht u).trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))) hd

end ShortAP.Walk
