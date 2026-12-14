import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WangFinal
import Main

/-
The two-smooth-side spectrum estimate. The energy bound adapts the work of
Yafu Wang (007273247fef2a136d81eb41de5fb57f10d94e2c) and the goldbach-frontier
formalization by A. D. Droll et al. (b9a1090c996159da138958e0939535a836e49d63),
both under Apache 2.0. For the rational large sieve see also M. P. Young,
arXiv:2208.03358. The GRH input is the project theorem in Main.
-/
set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum : (by
  classical
  exact
    let T := UnitAddCircle
    letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
    let phase := fun (t : ℝ) (n : ℕ) =>
      Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
    let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
      (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
      ∀ ν : ℝ, 0 < ν →
        (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
        (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
          0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
          1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
          |t| ≤ (X : ℝ)^4 →
          ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
            c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
    ∀ a b ρ y : ℝ, 1/30 < a → a < 1/6 → 0 ≤ b → b ≤ 1-a →
      0 < ρ → ρ < min (a/2) (1/30) →
      0 < y → y < 1/4+min (3*(a+b)/38) (9*a/50) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (K₀ Kspan : ℝ), 1 ≤ K₀ → 1 ≤ Kspan →
      ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
        ∀ (A : Finset ℤ) (η Y D₁ D₂ : ℝ)
          (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
          (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
          (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
          (X : ℝ)^a ≤ (A.card : ℝ) →
          (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
          0 < η → η ≤ 1 →
          Measurable k → Measurable q → Measurable β →
          (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
            ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
            |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
          twistBound D X c →
          1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/K₀ ≤ Y*D₁*D₂ →
          Y*D₁*D₂ ≤ K₀*(X : ℝ) → Y ≤ (X : ℝ)^y →
          Y ≤ L → L ≤ U → U ≤ 2*Y →
          D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
          D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
          (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
          let S := {α : T | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧
            (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
          let F := fun α : T =>
            ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
              if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                  (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                  fourier (n*u*v : ℤ) α
              else 0
          (∫ α in S, ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
            C/η^2*(X : ℝ)^(1-δ)) :=
  WangBoxBudget.two_smooth_side_spectrum LFunction_eq_zero_re
