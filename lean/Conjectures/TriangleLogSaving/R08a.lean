import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Ring

open Complex in
private theorem phase_identity (a b z : ℂ) :
    2 * (exp (I * b) * z) * cos (a - b) =
      exp (I * a) * z + exp (-I * a) * (exp (2 * I * b) * z) := by
  have hp : exp (I * b) * exp ((a - b) * I) = exp (I * a) := by
    rw [← exp_add]
    congr 1
    ring
  have hm : exp (I * b) * exp (-(a - b) * I) =
      exp (-I * a) * exp (2 * I * b) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  unfold Complex.cos
  rw [← hp, ← mul_assoc (exp (-I * a)), ← hm]
  ring

theorem Conjectures.TriangleLogSaving.R08a :
∀ (K C1 C2 τ0 : ℝ) (θ Z f fstar F : ℂ → ℂ),
  10 ≤ K → 0 ≤ C1 → 0 ≤ C2 →
  let S : Set ℂ := {τ : ℂ | |τ.im| ≤ 1 / Real.log K}
  (∀ τ ∈ S,
    F τ = Complex.exp (Complex.I * θ τ) * f τ +
          Complex.exp (-Complex.I * θ τ) * fstar τ) →
  (∀ τ ∈ S,
    let w : ℂ := τ - (τ0 : ℂ)
    Z w = Complex.exp (Complex.I * θ w) * riemannZeta ((1 / 2 : ℂ) + Complex.I * w) ∧
    riemannZeta ((1 / 2 : ℂ) - Complex.I * w) =
      Complex.exp (2 * Complex.I * θ w) * riemannZeta ((1 / 2 : ℂ) + Complex.I * w) ∧
    ‖f τ - riemannZeta ((1 / 2 : ℂ) + Complex.I * w)‖ ≤ C1 / Real.sqrt K ∧
    ‖fstar τ - riemannZeta ((1 / 2 : ℂ) - Complex.I * w)‖ ≤ C1 / Real.sqrt K ∧
    ‖Complex.exp (Complex.I * θ τ)‖ ≤ C2 ∧
    ‖Complex.exp (-Complex.I * θ τ)‖ ≤ C2) →
  ∀ τ ∈ S,
    ‖F τ - 2 * Z (τ - (τ0 : ℂ)) * Complex.cos (θ τ - θ (τ - (τ0 : ℂ)))‖
      ≤ 2 * C1 * C2 / Real.sqrt K := by
  intro K C1 C2 τ0 θ Z f fstar F _ _ hC2 S hF h τ hτ
  obtain ⟨hZ, heq, hf, hs, hp, hm⟩ := h τ hτ
  rw [hF τ hτ, hZ, phase_identity, ← heq, add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hp hf (norm_nonneg _) hC2)
    (mul_le_mul hm hs (norm_nonneg _) hC2)).trans (by right; ring)

