import Conjectures.Tfc.Tf000.LocalIntegrability
import Conjectures.Tfc.Tf000.RestorationConsumer
import Conjectures.Tfc.Tf000.EquationEquivalence
import Conjectures.Tfc.Tf000.KernelIntegrability
import Mathlib.MeasureTheory.Integral.Prod

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Actual original-function consequences of the Pohozaev constraint

The original class, fixed coefficients and every real competitor are unchanged.
These are consumers of the already defined functionals, not existence or
uniqueness results. The universal Riesz finiteness interface remains separately
open; no undefined integral is silently asserted to be finite in this file.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000

theorem IsPohozaevCompetitor.cost_balance {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) :
    (params.N : ℝ) * localEnergy params u =
      ((params.N : ℝ) + params.alpha) * interaction params u / (2 * params.p) := by
  have hP := hu.2.2
  rw [pohozaev_eq_localEnergy] at hP
  exact sub_eq_zero.mp hP

theorem IsPohozaevCompetitor.interaction_pos {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    0 < interaction params u := by
  by_contra! hD
  have hfrac : ((params.N : ℝ) + params.alpha) * interaction params u /
      (2 * params.p) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hparams.N_add_alpha_pos.le hD)
      (mul_nonneg (by norm_num) hparams.p_pos.le)
  have hleft := mul_pos hparams.N_pos_real (hu.localEnergy_pos hparams)
  rw [hu.cost_balance] at hleft
  exact (not_lt_of_ge hfrac) hleft

theorem IsPohozaevCompetitor.outer_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    Integrable (fun x => potential params u x * absPow params.p u x) (lebesgue params.N) := by
  by_contra h
  have hz : interaction params u = 0 := integral_undef h
  exact (hu.interaction_pos hparams).ne' hz

theorem IsPohozaevCompetitor.energy_eq_local {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    energy params u = params.alpha / ((params.N : ℝ) + params.alpha) *
      localEnergy params u := by
  rw [energy_eq_localEnergy, div_mul_eq_mul_div]
  apply (eq_div_iff hparams.N_add_alpha_pos.ne').2
  calc
    (localEnergy params u - interaction params u / (2 * params.p)) *
        ((params.N : ℝ) + params.alpha) =
      ((params.N : ℝ) + params.alpha) * localEnergy params u -
        ((params.N : ℝ) + params.alpha) * interaction params u / (2 * params.p) := by ring
    _ = params.alpha * localEnergy params u := by rw [← hu.cost_balance]; ring

theorem IsPohozaevCompetitor.energy_pos {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    0 < energy params u := by
  rw [hu.energy_eq_local hparams]
  exact mul_pos (div_pos hparams.alpha_pos hparams.N_add_alpha_pos)
    (hu.localEnergy_pos hparams)

theorem IsGroundState.common_energy {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    energy params u = energy params v :=
  le_antisymm (hu.minimizes v hv.isPohozaevCompetitor)
    (hv.minimizes u hu.isPohozaevCompetitor)

theorem IsGroundState.common_localEnergy {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    localEnergy params u = localEnergy params v := by
  have he := hu.common_energy hv
  rw [hu.isPohozaevCompetitor.energy_eq_local hu.isAdmissible,
    hv.isPohozaevCompetitor.energy_eq_local hv.isAdmissible] at he
  exact (mul_left_cancel₀ (div_ne_zero hu.isAdmissible.alpha_pos.ne'
    hu.isAdmissible.N_add_alpha_pos.ne')) he

theorem IsGroundState.common_interaction {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    interaction params u = interaction params v := by
  have he := hu.common_energy hv
  simp only [energy_eq_localEnergy, hu.common_localEnergy hv] at he
  have hd : interaction params u / (2 * params.p) = interaction params v / (2 * params.p) :=
    by linarith only [he]
  exact (div_left_inj' (mul_ne_zero (by norm_num) hu.isAdmissible.p_pos.ne')).mp hd

/-- Multiplication of the original equation by u is legitimate a.e., including
its zero set. No differentiability or testing-class assumption is introduced. -/
theorem IsSolution.interaction_integrand_eq_local {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    (fun x => potential params u x * absPow params.p u x) =ᵐ[lebesgue params.N]
      (fun x => |u x| ^ 2 + absPow params.q u x) := by
  filter_upwards [hu.2.1, hu.2.2.2] with x hx heq
  have hm := congrArg (fun z : ℝ => z * u x) heq
  rw [add_mul, mul_assoc,
    rpow_sub_one_mul_of_nonneg (u x) params.q hx hparams.q_pos,
    rpow_sub_one_mul_of_nonneg (u x) params.p hx hparams.p_pos] at hm
  simpa only [absPow, abs_of_nonneg hx, pow_two] using hm.symm

theorem IsSolution.outer_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    Integrable (fun x => potential params u x * absPow params.p u x) (lebesgue params.N) :=
  (hu.1.massL2_integrable.add (hu.1.localLq_integrable hparams.q_pos)).congr
    (hu.interaction_integrand_eq_local hparams).symm

/-- The actual equation gives the original Nehari identity (GHLM (1.7)). -/
theorem IsSolution.nehari {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    interaction params u = massL2 u + localLq params.q u := by
  unfold interaction
  rw [integral_congr_ae (hu.interaction_integrand_eq_local hparams),
    integral_add hu.1.massL2_integrable (hu.1.localLq_integrable hparams.q_pos)]
  rfl

/-- All original ground states at one fixed parameter tuple have the same
L2 mass. This is not equality of their profiles. -/
theorem IsGroundState.common_massL2 {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) : massL2 u = massL2 v := by
  have hc := hu.common_localEnergy hv
  unfold localEnergy at hc
  field_simp [hu.isAdmissible.q_pos.ne'] at hc
  have hs : massL2 u + localLq params.q u = massL2 v + localLq params.q v := by
    rw [← hu.isSolution.nehari hu.isAdmissible, ← hv.isSolution.nehari hv.isAdmissible]
    exact hu.common_interaction hv
  have hprod : (params.q - 2) * (massL2 u - massL2 v) = 0 := by
    linear_combination hc - 2 * hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
    (sub_pos.mpr hu.isAdmissible.q_gt_two).ne')

theorem IsGroundState.common_localLq {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    localLq params.q u = localLq params.q v := by
  have hs : massL2 u + localLq params.q u = massL2 v + localLq params.q v := by
    rw [← hu.isSolution.nehari hu.isAdmissible, ← hv.isSolution.nehari hv.isAdmissible]
    exact hu.common_interaction hv
  rw [hu.common_massL2 hv] at hs
  exact add_left_cancel hs

/-- The equation itself excludes a totalized-zero potential wherever u is
positive. This does not assert inner finiteness on the zero set of u. -/
theorem IsSolution.potential_integrable_on_positive {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) :
    ∀ᵐ x ∂lebesgue params.N, 0 < u x →
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
        absPow params.p u y) (lebesgue params.N) := by
  filter_upwards [hu.2.2.2] with x heq hx
  by_contra hbad
  have hz : potential params u x = 0 := integral_undef hbad
  rw [hz, zero_mul] at heq
  have hpower := Real.rpow_nonneg hx.le (params.q - 1)
  linarith

/-- Every original solution has a genuinely integrable two-point Coulomb
integrand. At zero-density points the full row vanishes; at positive points
the equation pays inner integrability. This is not universal HLS on L2/Lq. -/
theorem IsSolution.coulomb_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    Integrable (fun z : Space params.N × Space params.N =>
      absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hrho : AEStronglyMeasurable (absPow params.p u) (lebesgue params.N) := by
    unfold absPow
    simpa only [Real.norm_eq_abs] using
      (Real.continuous_rpow_const hparams.p_pos.le).comp_aestronglyMeasurable
        hu.1.1.aestronglyMeasurable.norm
  have hk : Measurable (fun z : Space params.N × Space params.N =>
      rieszKernel params.N params.alpha (z.1 - z.2)) :=
    (rieszKernel_measurable params.N params.alpha).comp (measurable_fst.sub measurable_snd)
  have hmeas := hrho.comp_fst.mul (hk.aestronglyMeasurable.mul hrho.comp_snd)
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [hu.2.1, hu.potential_integrable_on_positive] with x hx hp
    by_cases hz : u x = 0
    · simp [absPow, hz, Real.zero_rpow hparams.p_pos.ne']
    · exact (hp (lt_of_le_of_ne hx (Ne.symm hz))).const_mul (absPow params.p u x)
  · have hnorm : (fun x => ∫ y,
        ‖absPow params.p u x *
          (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)‖
          ∂lebesgue params.N) =
        (fun x => potential params u x * absPow params.p u x) := by
      funext x
      calc
        (∫ y, ‖absPow params.p u x *
          (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)‖
          ∂lebesgue params.N) =
          ∫ y, absPow params.p u x *
            (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
            ∂lebesgue params.N := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun y => Real.norm_of_nonneg
                (mul_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) _)
                  (mul_nonneg (rieszKernel_nonneg hparams.alpha_pos hparams.alpha_lt_N _)
                    (Real.rpow_nonneg (abs_nonneg (u y)) _))))
        _ = absPow params.p u x * potential params u x := integral_const_mul _ _
        _ = potential params u x * absPow params.p u x := mul_comm _ _
    change Integrable (fun x => ∫ y,
      ‖absPow params.p u x *
        (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)‖
      ∂lebesgue params.N) (lebesgue params.N)
    rw [hnorm]
    exact hu.outer_integrable hparams

/-- Finite-product-integral interpretation of the original Coulomb energy on
actual solutions, with the literal kernel and no diagonal modification. -/
theorem IsSolution.interaction_eq_coulomb {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    interaction params u =
      ∫ z : Space params.N × Space params.N,
        absPow params.p u z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  rw [integral_prod _ (hu.coulomb_integrable hparams)]
  unfold interaction
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change potential params u x * absPow params.p u x =
      ∫ y, absPow params.p u x *
        (rieszKernel params.N params.alpha (x - y) * absPow params.p u y) ∂lebesgue params.N
    rw [integral_const_mul]
    exact mul_comm _ _)

end TfcTf000
