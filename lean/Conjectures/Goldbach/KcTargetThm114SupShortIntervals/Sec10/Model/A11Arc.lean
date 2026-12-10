import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.A13

/-! Section 10, Proposition A.11 (owner KTa3): from the third test (G3) on a grid point to the
mass of an arc.

`arc_G3`: if the sums `∑_{a ∈ C} ϖ(a) e(l P_a ξ₀ / X) e(l d a ρ)` are at most `L^(-2K₀)` for
`1 ≤ l ≤ L^(2K₀)`, and `ξ₀` is close to `ξ`, then by Lemma A.13 the `ϖ`-mass of the `a ∈ C`
with `d a ρ + P_a ξ / X` in an arc of length `λ` is at most `λ ϖ(C) + 3 L^(-K₀)`. -/

namespace KcSec10.MW

open KcSec10.Cells

noncomputable section

theorem eC_sub_le (x y : ℝ) : ‖eC x - eC y‖ ≤ 2 * Real.pi * |x - y| := by
  have hx : eC x = eC y * eC (x - y) := by rw [← eC_add]; ring_nf
  rw [hx, show eC y * eC (x - y) - eC y = eC y * (eC (x - y) - 1) by ring, norm_mul, norm_eC,
    one_mul]
  have he : eC (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [he]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

theorem arc_G3 (C : Finset ℕ) (ϖ Pa : ℕ → ℝ) (hϖ : ∀ a ∈ C, 0 ≤ ϖ a) (υ₁ : ℝ)
    (hW : ∑ a ∈ C, ϖ a ≤ υ₁) (hυ : υ₁ ≤ 1) (L K₀ : ℝ) (hL : 0 < L) (hK₀ : 0 < K₀)
    (hX100 : 100 ≤ L ^ K₀) (hlog : 20 * (1 + Real.log (L ^ (2 * K₀))) ≤ L ^ K₀)
    (d : ℕ) (ρ ξ ξ₀ X ε : ℝ) (hX : 0 < X)
    (hPa : ∀ a ∈ C, |Pa a * (ξ - ξ₀)| ≤ ε)
    (hε : 2 * Real.pi * L ^ (2 * K₀) * ε / X ≤ L ^ (-(2 * K₀)))
    (hG : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ L ^ (2 * K₀) →
      ‖∑ a ∈ C, (ϖ a : ℂ) * eC ((l : ℝ) * Pa a * ξ₀ / X) *
          eC ((((l * d * a : ℕ) : ℤ) : ℝ) * ρ)‖ ≤ L ^ (-(2 * K₀)))
    (c lam : ℝ) (hlam : 0 ≤ lam) :
    ∑ a ∈ C.filter (fun a => Int.fract (((d * a : ℕ) : ℝ) * ρ + Pa a * ξ / X - c) ≤ lam), ϖ a ≤
      lam * υ₁ + 3 * L ^ (-K₀) := by
  have hW1 : ∑ a ∈ C, ϖ a ≤ 1 := hW.trans hυ
  have hW0 : 0 ≤ ∑ a ∈ C, ϖ a := Finset.sum_nonneg hϖ
  set θ : ℕ → ℝ := fun a => ((d * a : ℕ) : ℝ) * ρ + Pa a * ξ / X with hθ
  have hL2 : 0 ≤ L ^ (-(2 * K₀)) := Real.rpow_nonneg hL.le _
  have htest : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ L ^ (2 * K₀) →
      ‖∑ a ∈ C, (ϖ a : ℂ) * eC ((l : ℝ) * θ a)‖ ≤ 2 * L ^ (-(2 * K₀)) := by
    intro l hl1 hlL
    have hsplit : ∑ a ∈ C, (ϖ a : ℂ) * eC ((l : ℝ) * θ a) =
        ∑ a ∈ C, (ϖ a : ℂ) * eC ((l : ℝ) * Pa a * ξ₀ / X) *
          eC ((((l * d * a : ℕ) : ℤ) : ℝ) * ρ) +
        ∑ a ∈ C, (ϖ a : ℂ) * (eC ((l : ℝ) * Pa a * ξ / X) - eC ((l : ℝ) * Pa a * ξ₀ / X)) *
          eC ((((l * d * a : ℕ) : ℤ) : ℝ) * ρ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e1 : (l : ℝ) * θ a = (l : ℝ) * Pa a * ξ / X + (((l * d * a : ℕ) : ℤ) : ℝ) * ρ := by
        simp only [hθ]; push_cast; ring
      rw [e1, eC_add]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 := hG l hl1 hlL
    have h2 : ‖∑ a ∈ C, (ϖ a : ℂ) * (eC ((l : ℝ) * Pa a * ξ / X) -
        eC ((l : ℝ) * Pa a * ξ₀ / X)) * eC ((((l * d * a : ℕ) : ℤ) : ℝ) * ρ)‖ ≤
        L ^ (-(2 * K₀)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ a ∈ C, ‖(ϖ a : ℂ) * (eC ((l : ℝ) * Pa a * ξ / X) -
          eC ((l : ℝ) * Pa a * ξ₀ / X)) * eC ((((l * d * a : ℕ) : ℤ) : ℝ) * ρ)‖ ≤
          ϖ a * L ^ (-(2 * K₀)) := by
        intro a ha
        rw [norm_mul, norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hϖ a ha)]
        apply mul_le_mul_of_nonneg_left _ (hϖ a ha)
        refine (eC_sub_le _ _).trans ?_
        have e2 : (l : ℝ) * Pa a * ξ / X - (l : ℝ) * Pa a * ξ₀ / X = (l : ℝ) * (Pa a * (ξ - ξ₀)) / X := by
          ring
        rw [e2, abs_div, abs_mul, abs_of_pos hX, Nat.abs_cast]
        have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        have hb : (l : ℝ) * |Pa a * (ξ - ξ₀)| ≤ L ^ (2 * K₀) * ε :=
          mul_le_mul hlL (hPa a ha) (abs_nonneg _) (le_trans hl0 hlL)
        calc 2 * Real.pi * ((l : ℝ) * |Pa a * (ξ - ξ₀)| / X)
            ≤ 2 * Real.pi * (L ^ (2 * K₀) * ε / X) := by gcongr
          _ = 2 * Real.pi * L ^ (2 * K₀) * ε / X := by ring
          _ ≤ _ := hε
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      calc (∑ a ∈ C, ϖ a) * L ^ (-(2 * K₀)) ≤ 1 * L ^ (-(2 * K₀)) :=
            mul_le_mul_of_nonneg_right hW1 hL2
        _ = _ := one_mul _
    linarith
  have hA := lemmaA13 C ϖ θ hϖ hW1 L K₀ hL hK₀ hX100 hlog htest c lam hlam
  refine hA.trans ?_
  have : lam * ∑ a ∈ C, ϖ a ≤ lam * υ₁ := mul_le_mul_of_nonneg_left hW hlam
  linarith

end

end KcSec10.MW
