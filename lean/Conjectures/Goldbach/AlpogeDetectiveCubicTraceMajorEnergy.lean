import Conjectures.Goldbach.AlpogeDetectiveCubicTraceMajorEnergy.Nonvanishing
import Conjectures.Goldbach.AlpogeDetectiveCubicTraceMajorEnergy.Perron
import Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis

/-- Over a cyclotomic extension, use the product of the already continued
twists on the open half-plane of real part greater than two thirds. This
does not invoke the general Artin holomorphy conjecture. -/
theorem CubicEnergy.twists_of_ERH (hERH : AlpogeCubic229.ERHHyp) :
    CubicEnergy.TwistBound :=
  CubicEnergy.twist_bound
    (fun q _ chi _ hs => CubicUncond.FK_hol_ne_zero q chi hERH hs)
    (fun q _ chi _ hs => CubicUncond.Frat_hol_ne_zero q chi hERH hs)


/-- Uniform in the positive modulus, with only a logarithmic dependence on it. -/
theorem CubicEnergy.cubic_twists : CubicEnergy.TwistBound :=
  CubicEnergy.twists_of_ERH Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis

/-- The same major-arc energy bound holds for every exponent above one half.
It holds at odd as well as even N. The constant is allowed to depend on s. -/
theorem CubicEnergy.major_energy_power (s : ℝ) (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      CubicEnergy.energy N ≤ C * (N : ℝ) ^ s :=
  CubicEnergy.major_estimate CubicEnergy.cubic_twists s hs

theorem Conjectures.Goldbach.AlpogeDetectiveCubicTraceMajorEnergy : (by
  classical
  exact
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let f : ℝ → ℝ := fun u => rho (4 * u - 3 / 2) / Real.sqrt (mass / 4)
    let theta : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let roots : ℕ → ℕ := fun p =>
      ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
    let phase : ℝ → ℂ := fun u => Complex.exp (Complex.ofReal (2 * Real.pi * u) * Complex.I)
    let twisted : ℕ → ℝ → ℂ := fun N α =>
      ∑ p ∈ (Finset.Ico 1 N).filter (fun p => p.Prime ∧ p.Coprime N ∧ p ≠ 229),
        Complex.ofReal (((roots p : ℝ) - 1) * f ((p : ℝ) / N)^2 * theta p) *
          phase (α * p)
    let major : ℕ → ℝ → Prop := fun N α =>
      let cutoff := Real.log (N : ℝ) ^ 2
      ∃ r a : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ cutoff ∧ a ≤ r ∧ a.Coprime r ∧
        |α - (a : ℝ) / r| ≤ cutoff / ((r : ℝ) * N)
    let energy : ℕ → ℝ := fun N =>
      ∫ α in (0 : ℝ)..1, if major N α then ‖twisted N α‖ ^ 2 else 0
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 4 ≤ N → Even N →
        energy N ≤ C * (N : ℝ) ^ (31/32 + ε)) := by
  classical
  intro rho mass f theta roots phase twisted major energy ε hε
  obtain ⟨C, hC, hc⟩ := CubicEnergy.major_energy_power (31 / 32 + ε) (by linarith)
  exact ⟨C, hC, fun N hN _ => hc N hN⟩
