import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf000.ConstraintConsequences

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The original full-P minimizer maximizes interaction at fixed local cost

Claim TfcTf000-F029, source symmetry-argument.md Sections 2--3.
This is an author draft pending root promotion and an actual guarded formal check.
Every profile and competitor below is in the unchanged real L2 / Lq domain.
Interaction positivity and restoration are proved imported consequences, not
extra finiteness assumptions. No rearrangement or symmetry theorem is assumed.
-/

noncomputable section


namespace TfcTf000

/-- At positive fixed local cost, the exact restored energy decreases strictly
when the actual interaction increases. -/
theorem Restoration.restoredEnergy_lt_of_interaction_lt {N alpha p C D₁ D₂ : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p) (hC : 0 < C)
    (hD₁ : 0 < D₁) (hD : D₁ < D₂) :
    Restoration.restoredEnergy N alpha p C D₂ <
      Restoration.restoredEnergy N alpha p C D₁ := by
  have hsum : 0 < N + alpha := add_pos hN ha
  have hnum : 0 < 2 * p * N * C := by positivity
  have hratio : Restoration.restoringRatio N alpha p C D₂ <
      Restoration.restoringRatio N alpha p C D₁ := by
    unfold Restoration.restoringRatio
    exact div_lt_div_of_pos_left hnum (mul_pos hsum hD₁)
      (mul_lt_mul_of_pos_left hD hsum)
  have hratio₂ : 0 < Restoration.restoringRatio N alpha p C D₂ :=
    Restoration.restoringRatio_pos hN ha hp hC (lt_trans hD₁ hD)
  have hpower := Real.rpow_lt_rpow hratio₂.le hratio (div_pos hN ha)
  unfold Restoration.restoredEnergy
  exact mul_lt_mul_of_pos_left hpower (mul_pos (div_pos ha hsum) hC)

/-- A profile already on its own Pohozaev manifold has restored energy exactly
equal to its original energy, at the same fixed coefficients. -/
theorem IsPohozaevCompetitor.restoredEnergy_eq_energy {params : Parameters}
    {u : Profile params.N} (hu : IsPohozaevCompetitor params u)
    (hp : params.IsAdmissible) :
    Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = energy params u := by
  have hD : 0 < interaction params u := hu.interaction_pos hp
  have hden : ((params.N : ℝ) + params.alpha) * interaction params u ≠ 0 :=
    mul_ne_zero hp.N_add_alpha_pos.ne' hD.ne'
  have hratio : Restoration.restoringRatio (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = 1 := by
    unfold Restoration.restoringRatio
    apply (div_eq_one_iff_eq hden).2
    have hbalance := (eq_div_iff (mul_ne_zero two_ne_zero hp.p_pos.ne')).1
      hu.cost_balance
    nlinarith only [hbalance]
  rw [Restoration.restoredEnergy, hratio, Real.one_rpow, mul_one,
    hu.energy_eq_local hp]

/-- The full original minimizer comparison alone forces maximal interaction at
fixed C. The compared profile may be any real, nonzero L2 / Lq profile and need
not solve the equation or already lie on P. -/
theorem IsPohozaevCompetitor.interaction_le_of_localEnergy_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsPohozaevCompetitor params u)
    (hp : params.IsAdmissible)
    (hmin : ∀ w : Profile params.N, IsPohozaevCompetitor params w →
      energy params u ≤ energy params w)
    (hv : AdmissibleFunction params v) (hvzero : NonzeroAE v)
    (hC : localEnergy params v = localEnergy params u) :
    interaction params v ≤ interaction params u := by
  by_contra! hD
  have hbound : energy params u ≤ Restoration.restoredEnergy
      (params.N : ℝ) params.alpha params.p
      (localEnergy params v) (interaction params v) := by
    have h := hmin (dilate (originalRestoringScale params v) v)
      (hv.restoration_competitor hp hvzero)
    rwa [hv.restoration_energy hp hvzero] at h
  have hstrict := Restoration.restoredEnergy_lt_of_interaction_lt
    hp.N_pos_real hp.alpha_pos hp.p_pos (hu.localEnergy_pos hp)
    (hu.interaction_pos hp) hD
  rw [hC, ← hu.restoredEnergy_eq_energy hp] at hbound
  exact (not_lt_of_ge hbound) hstrict

/-- An actual original ground state maximizes its literal Gamma-Riesz
interaction against every original real nonzero profile of the same local cost.
This is source Section 3's variational core, not a rearrangement assertion. -/
theorem IsGroundState.interaction_le_of_localEnergy_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u)
    (hv : AdmissibleFunction params v) (hvzero : NonzeroAE v)
    (hC : localEnergy params v = localEnergy params u) :
    interaction params v ≤ interaction params u :=
  hu.isPohozaevCompetitor.interaction_le_of_localEnergy_eq hu.isAdmissible
    (fun w hw => hu.minimizes w hw) hv hvzero hC

end TfcTf000
