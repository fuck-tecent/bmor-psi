import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.TraceMid

/-! The sixth trace as the squared norm of a three-step kernel. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

namespace Walk

variable {q : ℕ}

def edge (w : ZMod q → ℝ) (x y : ZMod q) : ℝ := Δ w (mid x y)

theorem edge_symm (w : ZMod q → ℝ) (x y : ZMod q) : edge w x y = edge w y x := by
  rw [edge, edge, mid_comm]

def path (w : ZMod q → ℝ) (x y a b : ZMod q) : ℝ :=
  w a * edge w x a * (w b * edge w a b * edge w b y)

private def splitSix (G : Type) : (Fin 6 → G) ≃ G × G × G × G × G × G where
  toFun t := (t 0, t 3, t 1, t 2, t 5, t 4)
  invFun := fun ⟨x,y,a,b,c,d⟩ => ![x,a,b,y,d,c]
  left_inv t := by funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨x,y,a,b,c,d⟩; rfl

private theorem expect_six {G : Type} [Fintype G] (f : G → G → G → G → G → G → ℝ) :
    (𝔼 t : Fin 6 → G, f (t 0) (t 3) (t 1) (t 2) (t 5) (t 4)) =
      𝔼 x, 𝔼 y, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, f x y a b c d := by
  simp only [← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (splitSix G) _ _ fun _ => rfl

variable [NeZero q]

def cube (w : ZMod q → ℝ) (x y : ZMod q) : ℝ := 𝔼 a, 𝔼 b, path w x y a b

theorem six_eq (w : ZMod q → ℝ) :
    traceSix w = 𝔼 x, 𝔼 y, w x * w y * (cube w x y)^2 := by
  simp only [cube, sq, expect_mul, mul_expect]
  rw [← expect_six]
  apply expect_congr rfl
  intro t _
  rw [Fin.prod_univ_six]
  change (w (t 0) * edge w (t 0) (t 1)) * (w (t 1) * edge w (t 1) (t 2)) *
    (w (t 2) * edge w (t 2) (t 3)) * (w (t 3) * edge w (t 3) (t 4)) *
    (w (t 4) * edge w (t 4) (t 5)) * (w (t 5) * edge w (t 5) (t 0)) = _
  unfold path
  rw [edge_symm w (t 3) (t 4), edge_symm w (t 4) (t 5), edge_symm w (t 5) (t 0)]
  ac_rfl

end Walk

theorem traceSix_nonneg {q : ℕ} [NeZero q] {w : ZMod q → ℝ} (hw : ∀ x, 0 ≤ w x) :
    0 ≤ traceSix w := by
  rw [Walk.six_eq]
  exact expect_nonneg fun x _ => expect_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hw x) (hw y)) (sq_nonneg _)

end ShortAP
