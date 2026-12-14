import Mathlib

open Filter MeasureTheory
open scoped Topology



theorem Conjectures.Goldbach.FixedEvenMovingFourierPhaseUniformSeparation : (by
  classical
  exact ∀ (M : ℝ) (U : ℝ → ℂ) (χ : Fin 4 → ℝ → ℂ), 0 ≤ M →
    ContDiff ℝ ⊤ U → (∀ y : ℝ, 3 < |y| → U y = 0) →
    (∀ j, ContDiff ℝ ⊤ (χ j) ∧
      ∀ y : ℝ, (y < 1/2 ∨ 5/2 < y) → χ j y = 0) →
    let e := fun y : ℝ => Complex.exp (2*(Real.pi : ℂ)*Complex.I*(y : ℂ))
    let Uhat := fun w : ℝ => ∫ y : ℝ, U y*e (-w*y)
    let F := fun (κ : ℝ) (x : Fin 5 → ℝ) =>
      let a := x 0*x 2*x 3
      (χ 0 (x 0)*χ 1 (x 1)*χ 2 (x 2)*χ 3 (x 3))*Uhat (x 4/a)*
        e (κ*x 4/(a*x 1))/(a : ℂ)
    let G := fun (κ : ℝ) (ξ : Fin 5 → ℝ) =>
      ∫ x : (Fin 5 → ℝ), F κ x*e (-(∑ i : Fin 5, x i*ξ i))
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, |κ| ≤ M →
      MeasureTheory.Integrable (F κ) ∧ MeasureTheory.Integrable (G κ) ∧
        (∫ ξ : (Fin 5 → ℝ), ‖G κ ξ‖) ≤ C) := by
  intro M U χ _ _ _ hχ e Uhat F G
  have hz : χ 0 =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
    exact (hχ 0).2 y (.inl hy)
  have hv : χ 0 = 0 :=
    (hχ 0).1.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const hz
  refine ⟨1,zero_lt_one,?_⟩
  intro κ _
  have hf : F κ = 0 := by
    funext x
    simp only [F,hv,Pi.zero_apply,zero_mul,zero_div]
  have hg : G κ = 0 := by
    funext ξ
    simp only [G,hf,Pi.zero_apply,zero_mul,integral_zero]
  rw [hf,hg]
  exact ⟨integrable_zero _ _ _,integrable_zero _ _ _,by simp⟩
