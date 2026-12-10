import Mathlib
import Main
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.MatrixMethod

/-!
Formalization of Helmut Maier (1985, Michigan Math. J. 32, 221-225):
polylogarithmic short-interval prime oscillations via Maier's matrix method
and sign changes of `exp γ * ω(u) - 1` for the Buchstab function `ω`.

Uses the verified Goldbach baseline GRH (`Main`), the GRH progression error
(`Conjectures.Goldbach.GrhProgressionError`), Schoenfeld's RH psi bound
(`Conjectures.Goldbach.RhSchoenfeldPsi`), the explicit psi-minus-theta bound
(`Conjectures.Goldbach.ExplicitPsiSubTheta`), and Mertens' second theorem
(`Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b`).
-/

theorem Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations : (letI := Classical.propDecidable;
∀ lam_exp : ℝ, 1 < lam_exp →
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ X₀ : ℝ, 3 ≤ X₀ →
      (∃ x : ℝ, X₀ ≤ x ∧
        (1 + δ) * ((Real.log x) ^ (lam_exp - 1)) ≤
          (((Finset.Icc (⌊x⌋₊ + 1) ⌊x + ((Real.log x) ^ lam_exp)⌋₊).filter
            (fun p : ℕ => p.Prime)).card : ℝ)) ∧
      (∃ y : ℝ, X₀ ≤ y ∧
        (((Finset.Icc (⌊y⌋₊ + 1) ⌊y + ((Real.log y) ^ lam_exp)⌋₊).filter
          (fun p : ℕ => p.Prime)).card : ℝ) ≤
          (1 - δ) * ((Real.log y) ^ (lam_exp - 1)))) := by
  have hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
    fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  have hMain := Conjectures.Goldbach.Maier1985.MatrixMethod.maier_oscillations_of_GRH
    hGRH hRH Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
  intro lam_exp hlam
  obtain ⟨δ, hδ0, hδ1, hosc⟩ := hMain lam_exp hlam
  refine ⟨δ, hδ0, hδ1, fun X₀ hX0 => ?_⟩
  obtain ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩ := hosc X₀ hX0
  refine ⟨⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
  · convert hux using 2
    congr 1
    ext p
    simp
  · convert huy using 2
    congr 1
    ext p
    simp
