import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Fourier
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.TraceMid

/-! Frequency identities for midpoint pairs and translated parallelograms. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q]

theorem sum_two_mul_eq (hp : q.Prime) (hq : 2 < q) (g : ZMod q → ℝ) :
    ∑ ξ, g (2*ξ) = ∑ ξ, g ξ :=
  (double_bijective hp hq).sum_comp g

theorem hat_P (hp : q.Prime) (hq : 2 < q) (f : ZMod q → ℝ) (ξ : ZMod q) :
    hat (P f) (2*ξ) = (hat f ξ)^2 := by
  rw [sq, hat, hat, expect_mul_expect, ← expect_pair_add_sub hp hq]
  simp only [P, Complex.ofReal_expect, Complex.ofReal_mul, expect_mul]
  apply expect_congr rfl
  intro z _
  apply expect_congr rfl
  intro d _
  have he : phase (2*ξ) z = phase ξ (z+d) * phase ξ (z-d) := by
    rw [← phase_add, phase, phase, show 2*ξ*z = ξ*(z+d+(z-d)) by ring]
  rw [he]
  ring

private theorem expect_triple (f : ZMod q → ZMod q → ZMod q → ℂ) :
    (𝔼 z, 𝔼 h, 𝔼 k, f (z+h) (z+k) (z+h+k)) = 𝔼 x, 𝔼 y, 𝔼 w, f x y w := by
  let e : (ZMod q × ZMod q × ZMod q) ≃ (ZMod q × ZMod q × ZMod q) :=
    { toFun := fun p => (p.1+p.2.1,p.1+p.2.2,p.1+p.2.1+p.2.2)
      invFun := fun p => (p.1+p.2.1-p.2.2,p.2.2-p.2.1,p.2.2-p.1)
      left_inv := by
        rintro ⟨z,h,k⟩
        apply Prod.ext
        · dsimp only; ring
        · apply Prod.ext <;> dsimp only <;> ring
      right_inv := by
        rintro ⟨x,y,w⟩
        apply Prod.ext
        · dsimp only; ring
        · apply Prod.ext <;> dsimp only <;> ring }
  simp only [← expect_product', univ_product_univ]
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

theorem hat_T (f : ZMod q → ℝ) (ξ : ZMod q) : hat (T f) ξ = (hat f ξ)^2 * conj (hat f ξ) := by
  rw [sq, mul_assoc (hat f ξ)]
  simp only [hat, map_expect, map_mul, Complex.conj_ofReal, expect_mul_expect]
  simp only [mul_expect]
  rw [← expect_triple]
  simp only [T, Complex.ofReal_expect, Complex.ofReal_mul, expect_mul]
  apply expect_congr rfl
  intro z _
  apply expect_congr rfl
  intro h _
  apply expect_congr rfl
  intro k _
  have he : phase ξ z = phase ξ (z+h) * phase ξ (z+k) * conj (phase ξ (z+h+k)) := by
    rw [← phase_add, ← phase_sub, show z+h+(z+k)-(z+h+k) = z by ring]
  rw [he]
  ring

theorem norm_hat_T (f : ZMod q → ℝ) (ξ : ZMod q) : ‖hat (T f) ξ‖ = ‖hat f ξ‖^3 := by
  rw [hat_T, norm_mul, norm_pow, Complex.norm_conj, pow_succ _ 2]

theorem energy_eq (f : ZMod q → ℝ) : energy f = ∑ ξ, ‖hat f ξ‖^4 := by
  apply Complex.ofReal_injective
  rw [energy, expect_mul_hat, Complex.ofReal_sum]
  apply sum_congr rfl
  intro ξ _
  rw [hat_T, show ‖hat f ξ‖^4 = (‖hat f ξ‖^2)^2 by ring, Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

theorem energy_nonneg (f : ZMod q → ℝ) : 0 ≤ energy f := by
  rw [energy_eq]
  exact sum_nonneg fun _ _ => by positivity

end ShortAP
