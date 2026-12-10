import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardBasic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/- Adapted from the linnik-69-slab reference proof by JiangZhexin. Copyright (c) 2026 Nicholas Bulka. All rights reserved. Apache-2.0. -/
open Filter Topology Set Metric

namespace Hadamard

lemma weierstrass_E_zero' (w : ℂ) : weierstrass_E 0 w = 1 - w := weierstrass_E_zero w

lemma polynomial_eval_eq_linear_of_natDegree_le_one (p : Polynomial ℂ) (hp : p.natDegree ≤ 1) :
    ∃ a b : ℂ, ∀ z : ℂ, p.eval z = a * z + b := by
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (p := p) hp
  refine ⟨a, b, ?_⟩
  intro z
  simp

theorem exp_constraint_from_symmetry (f P : ℂ → ℂ) (c a b : ℂ)
    (h_symm : ∀ z, f z = f (c - z))
    (h_P_symm : ∀ z, P z = P (c - z))
    (h_factored : ∀ z, f z = Complex.exp (a * z + b) * P z)
    (h_P_nonzero_0 : P 0 ≠ 0) :
    Complex.exp (a * c) = 1 := by

  have h_exp_eq : ∀ z, P z ≠ 0 → Complex.exp (a * z + b) = Complex.exp (a * (c - z) + b) := by
    intro z hPz
    have h1 := h_factored z
    have h2 := h_factored (c - z)
    have h3 := h_symm z
    have h4 := h_P_symm z
    have h2' : f (c - z) = Complex.exp (a * (c - z) + b) * P z := by rw [h2, h4]
    rw [h1, h2'] at h3
    exact mul_right_cancel₀ hPz h3
  
  have h_at_0 := h_exp_eq 0 h_P_nonzero_0
  simp only [mul_zero, zero_add, sub_zero] at h_at_0

  have h_exp_ac : Complex.exp (a * c) = 1 := by
    have h := h_at_0
    
    have h' : Complex.exp (a * c + b) = Complex.exp (a * c) * Complex.exp b := Complex.exp_add _ _
    rw [h'] at h
    have hb_ne : Complex.exp b ≠ 0 := Complex.exp_ne_zero b

    have h_cancel :
        Complex.exp (a * c) * Complex.exp b = Complex.exp b → Complex.exp (a * c) = 1 := by
      intro heq
      have hmul : Complex.exp (a * c) * Complex.exp b = 1 * Complex.exp b := by
        simpa using heq
      exact mul_right_cancel₀ hb_ne hmul
    exact h_cancel h.symm
  
  exact h_exp_ac

theorem linear_coeff_zero_of_real_symmetry (f P : ℂ → ℂ) (c a : ℝ) (b : ℂ)
    (h_symm : ∀ z, f z = f ((c : ℂ) - z))
    (h_P_symm : ∀ z, P z = P ((c : ℂ) - z))
    (h_factored : ∀ z, f z = Complex.exp ((a : ℂ) * z + b) * P z)
    (h_P_nonzero_0 : P 0 ≠ 0) :
    a * c = 0 := by
  have h_exp :=
    exp_constraint_from_symmetry f P (c : ℂ) (a : ℂ) b
      h_symm h_P_symm h_factored h_P_nonzero_0

  simp only [← Complex.ofReal_mul] at h_exp

  have h_eq : Complex.exp (↑(a * c) : ℂ) = (Real.exp (a * c) : ℂ) := by
    rw [← Complex.ofReal_exp]
  rw [h_eq] at h_exp

  have h_real_exp : Real.exp (a * c) = 1 := Complex.ofReal_eq_one.mp h_exp
  
  exact (Real.exp_eq_one_iff (a * c)).mp h_real_exp

end Hadamard
