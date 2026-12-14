import Mathlib
import Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.SmoothedAssembly

open Conjectures.Goldbach.AlcSmoothedPrimeSeries

theorem Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries : (by
  classical
  exact
    let ZeroLine := ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2
    ZeroLine →
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (x a : ℝ),
      χ.IsPrimitive → χ ≠ 1 → 4 ≤ x → 0 < a →
      let b := fun p : ℕ =>
        if p.Prime then χ p * (max 0 (1-(x/(p : ℝ))^a) : ℝ) else 0
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 1/2 < s.re} ∧
        (∀ s : ℂ, 1 < s.re → F s = LSeries b s) ∧
        ∀ (σ t : ℝ), 1/2 < σ → σ < 1 →
          let d := σ-1/2
          let B := Real.sqrt (d*(d+a))
          let s0 := 1/2+B
          let C := a/(2*B)
          let K : ℕ := ⌈Real.log x/Real.log 2⌉₊
          let U := 1/(s0-1)+2*(s0-1)/(Real.exp 1*s0)
          let E :=
            (∑ j ∈ Finset.Icc 2 K, Real.log 4*
              (((j : ℝ)*σ)/((j : ℝ)*σ-1))*x^(1/(j : ℝ)-1/2)) +
            x^(-1/2 : ℝ)*
              ((Real.log 2)/(1-(2 : ℝ)^(-σ))*(1+2/((K : ℝ)*σ-1)) +
              a/(σ*(σ+a))+Real.log (1+a/σ)/2)
          let D := C*(Real.log ((s0+1)/(2*Real.pi))+1/(3*s0^2)+2*U)+E
          1 < s0 →
          ‖F ((σ : ℂ)+(t : ℂ)*Complex.I)‖ ≤ x^(-d)/Real.log x *
            (C*Real.log (m : ℝ)+D+C*Real.log (1+|t|/(s0+1)))) := by
  classical
  dsimp only
  intro hZL m _ χ x a hprim hne hx ha
  refine ⟨F_main χ x a, ?_, ?_, ?_⟩
  · exact (differentiableOn_F_Lambda hZL χ hprim hne hx ha).sub
      (differentiableOn_primePowSeries χ hx ha)
  · intro s hs
    exact F_main_eq_LSeries_bPrime hZL χ hprim hne hx ha hs
  · intro σ t hσ1 _ hs0
    exact norm_F_main_le hZL χ hprim hne hx ha hσ1 hs0
