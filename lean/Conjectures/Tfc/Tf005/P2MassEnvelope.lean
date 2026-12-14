import Conjectures.Tfc.Tf005.P2MassScaling

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual fixed-common-mass minimum

Step 3 of the existing U-P2-MASS proof.  The scalar envelope is proved
using Bernoulli's inequality for the real exponent 0 < beta < 1.  Its
stationary coefficient is derived from the original equation and own-P
identity.  No convexity or fixed-mass minimum is an input assumption.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

/-- The source fixed-mass energy, omitting only the constant mass term. -/
def fixedMassEnergy (params : Parameters) (v : Profile params.N) : ℝ :=
  localLq params.q v / params.q - interaction params v / 4

theorem rpow_tangent_ratio {z B b : ℝ} (hz : 0 ≤ z) (hB : 0 < B)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    z ^ b / B ^ b ≤ 1 + b * (z / B - 1) := by
  have hs : -1 ≤ z / B - 1 := by have := div_nonneg hz hB.le; linarith
  have h := rpow_one_add_le_one_add_mul_self hs hb0 hb1
  have hadd : 1 + (z / B - 1) = z / B := by ring
  rw [hadd, Real.div_rpow hz hB.le] at h
  exact h

/-- The precise scalar minimum, including z=0. -/
theorem scalar_envelope_minimum {q b B D z : ℝ} (hq : 0 < q)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hB : 0 < B) (hD : 0 ≤ D)
    (hz : 0 ≤ z) (hstation : q * b * D = 4 * B) :
    B / q - D / 4 ≤ z / q - D / 4 * (z ^ b / B ^ b) := by
  have ht := rpow_tangent_ratio hz hB hb0 hb1
  have hd := mul_le_mul_of_nonneg_left ht hD
  have hexpand : D * (1 + b * (z / B - 1)) = D + 4 * (z / q - B / q) := by
    field_simp [hB.ne', hq.ne']
    linear_combination (z - B) * hstation
  rw [hexpand] at hd
  nlinarith

/-- All original grounds minimize F at their derived common L2 mass against
every real L2/Lq competitor.  The competitor need not satisfy own-P or the
equation, and no prescribed mass is assumed for the original grounds. -/
theorem ground_fixed_mass_minimizes {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q)
    (hv : AdmissibleFunction params v) (hmass : massL2 v = massL2 u) :
    fixedMassEnergy params u ≤ fixedMassEnergy params v := by
  have hparams := hu.isAdmissible
  have hunz := hu.isPohozaevCompetitor.2.1
  have hAu := hu.isPohozaevCompetitor.1.massL2_pos hunz
  have hBu := localLq_pos hu.isPohozaevCompetitor.1 hparams.q_pos hunz
  have hDu := hu.isPohozaevCompetitor.interaction_pos hparams
  have hAp : 0 < massL2 u ^ massExponent params := Real.rpow_pos_of_pos hAu _
  have hBp : 0 < localLq params.q u ^ beta params := Real.rpow_pos_of_pos hBu _
  have hsharp := ground_sharp_bound hu hp hq hv
  unfold sharpConstant momentProduct at hsharp
  rw [hmass] at hsharp
  have hrewrite : interaction params u /
      (massL2 u ^ massExponent params * localLq params.q u ^ beta params) *
      (massL2 u ^ massExponent params * localLq params.q v ^ beta params) =
      interaction params u *
        (localLq params.q v ^ beta params / localLq params.q u ^ beta params) := by
    field_simp [hAp.ne', hBp.ne']
    <;> ring
  rw [hrewrite] at hsharp
  have hstation : params.q * beta params * interaction params u =
      4 * localLq params.q u := by
    have hB := ground_localLq_eq_beta_interaction hu hp
    nlinarith
  have hscalar := scalar_envelope_minimum hparams.q_pos (beta_pos hparams).le
    (beta_lt_one hparams hq).le hBu hDu.le (localLq_nonneg params.q v) hstation
  unfold fixedMassEnergy
  exact hscalar.trans (by nlinarith [hsharp])

/-- In particular the two actual grounds share the same fixed-mass minimum. -/
theorem original_pair_common_fixed_mass_minimum {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp : params.p = 2) (hq : 4 ≤ params.q) :
    massL2 u = massL2 v ∧ fixedMassEnergy params u = fixedMassEnergy params v ∧
      ∀ w : Profile params.N, AdmissibleFunction params w → massL2 w = massL2 u →
        fixedMassEnergy params u ≤ fixedMassEnergy params w := by
  refine ⟨hu.common_massL2 hv, ?_, ?_⟩
  · unfold fixedMassEnergy
    rw [hu.common_localLq hv, hu.common_interaction hv]
  · intro w hw hm
    exact ground_fixed_mass_minimizes hu hp hq hw hm

end TfcTf000.P2Mass
