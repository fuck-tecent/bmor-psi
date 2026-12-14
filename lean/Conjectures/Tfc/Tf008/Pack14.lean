import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Conjectures.Tfc.Tf004.SolutionPotential
import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack01
import Conjectures.Tfc.Tf008.Pack13

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Genuine L2 control of the threshold volume

F040, strict shape-proof Section 2. The literal threshold is bounded by
twice the profile, so its L2 membership and finite squared mass are proved
without a support/volume premise. Cauchy--Schwarz applied to the difference
of squares gives an actual modulus for its mass difference from one. The
original every-ground L2 error then forces that mass to one. Radial ball
identification is handled separately and can consume this result.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

theorem phaseStep_norm_le_twice (v : ℝ) : ‖phaseStep v‖ ≤ 2 * ‖v‖ := by
  by_cases hv : (1 / 2 : ℝ) < v
  · have hv0 : 0 < v := by linarith
    simp only [phaseStep, if_pos hv, norm_one, Real.norm_eq_abs, abs_of_pos hv0]
    linarith
  · simp only [phaseStep, if_neg hv, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg v)

theorem phaseProfile_memLp {N : ℕ} {w : Profile N} {r : ℝ≥0∞}
    (hw : MemLp w r (lebesgue N)) : MemLp (phaseProfile w) r (lebesgue N) := by
  apply (hw.norm.const_mul (2 : ℝ)).mono'
    (phaseProfile_aestronglyMeasurable hw.aestronglyMeasurable)
  exact Eventually.of_forall fun x => phaseStep_norm_le_twice (w x)

private theorem mass_integrable_of_memLp_two {N : ℕ} {w : Profile N}
    (hw : MemLp w 2 (lebesgue N)) : Integrable (fun x => |w x| ^ 2) (lebesgue N) := by
  simpa only [Real.norm_eq_abs] using hw.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)

theorem massL2_phase_le_four {N : ℕ} {w : Profile N} (hw : MemLp w 2 (lebesgue N)) :
    massL2 (phaseProfile w) ≤ 4 * massL2 w := by
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two (phaseProfile_memLp hw)
  have hle := integral_mono_ae hIp (hIw.const_mul 4) (Eventually.of_forall fun x => by
    have hbound := phaseStep_norm_le_twice (w x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
    change |phaseStep (w x)| ^ 2 ≤ 4 * |w x| ^ 2
    nlinarith [mul_self_le_mul_self (abs_nonneg (phaseStep (w x))) hbound])
  rw [integral_const_mul] at hle
  exact hle

theorem massL2_add_phase_le {N : ℕ} {w : Profile N} (hw : MemLp w 2 (lebesgue N)) :
    massL2 (w + phaseProfile w) ≤ 2 * massL2 w + 2 * massL2 (phaseProfile w) := by
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two (phaseProfile_memLp hw)
  have hIsum := mass_integrable_of_memLp_two (hw.add (phaseProfile_memLp hw))
  have hmajor : Integrable (fun x => 2 * |w x| ^ 2 + 2 * |phaseProfile w x| ^ 2) (lebesgue N) :=
    ((hIw.const_mul 2).add (hIp.const_mul 2)).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hIsum hmajor (Eventually.of_forall fun x => by
    simp only [Pi.add_apply, sq_abs]
    nlinarith [sq_nonneg (w x - phaseProfile w x)])
  rw [integral_add (hIw.const_mul 2) (hIp.const_mul 2), integral_const_mul, integral_const_mul] at hle
  exact hle

/-- The modulus is paid from actual L2 quantities. Its universal constant
uses the derived phase bound, never a supplied finite-volume estimate. -/
theorem phase_mass_difference_bound {N : ℕ} {w : Profile N}
    (hw : MemLp w 2 (lebesgue N)) (hA : massL2 w = 1) :
    |massL2 (phaseProfile w) - 1| ≤
      massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ ((1 : ℝ) / 2) := by
  have hP := phaseProfile_memLp hw
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two hP
  have hMs := massL2_add_phase_le hw
  have hMp := massL2_phase_le_four hw
  have hM10 : massL2 (w + phaseProfile w) ≤ 10 := by rw [hA] at hMs hMp; linarith
  have hdifference : massL2 w - massL2 (phaseProfile w) =
      ∫ x, (w - phaseProfile w) x * (w + phaseProfile w) x ∂lebesgue N := by
    unfold massL2
    rw [← integral_sub hIw hIp]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change |w x| ^ 2 - |phaseProfile w x| ^ 2 =
        (w x - phaseProfile w x) * (w x + phaseProfile w x)
      rw [sq_abs, sq_abs]
      ring
  have hholder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hH : (∫ x, |(w - phaseProfile w) x| * |(w + phaseProfile w) x| ∂lebesgue N) ≤
      massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) *
        massL2 (w + phaseProfile w) ^ ((1 : ℝ) / 2) := by
    have hHraw := integral_mul_norm_le_Lp_mul_Lq (E := ℝ)
      (f := w - phaseProfile w) (g := w + phaseProfile w) hholder
      (by simpa using hw.sub hP) (by simpa using hw.add hP)
    simpa only [Real.norm_eq_abs, Real.rpow_two, massL2] using hHraw
  calc
    |massL2 (phaseProfile w) - 1| = |massL2 w - massL2 (phaseProfile w)| := by
      rw [hA]
      exact abs_sub_comm _ _
    _ = |∫ x, (w - phaseProfile w) x * (w + phaseProfile w) x ∂lebesgue N| := by rw [hdifference]
    _ ≤ ∫ x, |(w - phaseProfile w) x| * |(w + phaseProfile w) x| ∂lebesgue N := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x => (w - phaseProfile w) x * (w + phaseProfile w) x)
    _ ≤ massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) *
        massL2 (w + phaseProfile w) ^ ((1 : ℝ) / 2) := hH
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (massL2_nonneg _) hM10 (by norm_num))
      (Real.rpow_nonneg (massL2_nonneg _) _)

/-- Every original family has threshold squared mass tending to one.
With the separately derived radial ball this is its actual volume limit. -/
theorem ground_normalized_phase_mass_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
  have hE := ground_normalized_phase_massL2_tendsto hN hp hq ha hpos hu
  have hroot : Tendsto (fun i => massL2
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ^ ((1 : ℝ) / 2) *
        (10 : ℝ) ^ ((1 : ℝ) / 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      (hE.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).mul_const ((10 : ℝ) ^ ((1 : ℝ) / 2))
  have hbound : ∀ᶠ i in l, |massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) - 1| ≤
      massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ^ ((1 : ℝ) / 2) *
        (10 : ℝ) ^ ((1 : ℝ) / 2) := by
    filter_upwards [hu] with i hui
    have hparams := hui.isAdmissible
    have had := hui.isPohozaevCompetitor.1
    have hnz := hui.isPohozaevCompetitor.2.1
    exact phase_mass_difference_bound (normalizedProfile_admissible hparams had hnz).1
      (normalizedProfile_massL2 hparams had hnz)
  have habs : Tendsto (fun i => |massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) - 1|) l (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot
      (Eventually.of_forall fun _ => abs_nonneg _) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using habs

end TfcTf000.AlphaZero
end S01

section S02
/-!
# The actual radial threshold is a centered finite-radius ball

F040, strict shape-proof Section 2. The original weak radial witness is
transported through the literal positive normalization. Its actual L2
moment pays a finite outer radius through the already-proved radial tail
lemma. The supremum of the genuine threshold radii then identifies the
threshold profile away from its null sphere and the origin. Empty sets,
plateaus at the threshold, and dimension N=1 are included. Neither compact
support nor a desired threshold-ball identification is a premise.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace TfcTf000.AlphaZero
open RadialBoundary

/-- The source gauge transports the original weak witness without adding
an origin bound or any radial regularity. -/
def normalizedWeakRadialWitness {params : Parameters} {u : Profile params.N}
    (wu : WeakRadialWitness u) (hu : IsGroundState params u) :
    WeakRadialWitness (normalizedProfile params u) where
  radial := fun r => normalizingAmplitude params u * wu.radial (normalizingRadius params u * r)
  antitone := by
    have hp := hu.isAdmissible
    have had := hu.isPohozaevCompetitor.1
    have hnz := hu.isPohozaevCompetitor.2.1
    have hc := normalizingAmplitude_pos hp had hnz
    have hell := normalizingRadius_pos hp had hnz
    intro r hr s hs hrs
    exact mul_le_mul_of_nonneg_left
      (wu.antitone (mul_pos hell hr) (mul_pos hell hs)
        (mul_le_mul_of_nonneg_left hrs hell.le)) hc.le
  nonnegative := by
    have hp := hu.isAdmissible
    have had := hu.isPohozaevCompetitor.1
    have hnz := hu.isPohozaevCompetitor.2.1
    have hc := normalizingAmplitude_pos hp had hnz
    have hell := normalizingRadius_pos hp had hnz
    intro r hr
    exact mul_nonneg hc.le (wu.nonnegative _ (mul_pos hell hr))
  ae_eq := by
    have hp := hu.isAdmissible
    have had := hu.isPohozaevCompetitor.1
    have hnz := hu.isPohozaevCompetitor.2.1
    have hell := normalizingRadius_pos hp had hnz
    have hscaled := (Measure.quasiMeasurePreserving_smul
      (volume : Measure (Space params.N)) hell.ne').ae wu.ae_eq
    filter_upwards [hscaled] with x hx
    rw [normalizedProfile_apply, hx, norm_smul, Real.norm_eq_abs, abs_of_pos hell]

/-- Every genuine finite-L2 weak radial profile has a threshold ball, up to
its null sphere. The radius may be zero, which covers the empty threshold. -/
theorem weakRadial_phase_exists_ball {N : ℕ} (hN : 1 ≤ N)
    {w : Profile N} (ww : WeakRadialWitness w)
    (hw : MemLp w 2 (lebesgue N)) :
    ∃ R ≥ 0, phaseProfile w =ᵐ[lebesgue N] TfcTf000.ballIndicator N R := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hrho : Integrable (absPow (2 : ℝ) w) (lebesgue N) := by
    change Integrable (fun x => |w x| ^ (2 : ℝ)) (lebesgue N)
    simpa only [Real.norm_eq_abs, Real.rpow_two] using
      hw.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨R, hR, hRsmall⟩ := ww.exists_radius_density_lt hN hrho
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hRfloor : ww.radial R < (1 / 2 : ℝ) := by
    rw [Real.rpow_two] at hRsmall
    nlinarith [ww.nonnegative R hR]
  let S : Set ℝ := {r | 0 < r ∧ (1 / 2 : ℝ) < ww.radial r}
  have hB : BddAbove S := by
    refine ⟨R, ?_⟩
    intro r hr
    by_contra hrR
    have hle := ww.antitone hR hr.1 (lt_of_not_ge hrR).le
    linarith [hr.2]
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  by_cases hS : S.Nonempty
  · let rho : ℝ := sSup S
    obtain ⟨r, hr⟩ := hS
    have hrho : 0 < rho := hr.1.trans_le (le_csSup hB hr)
    have hnull : lebesgue N (Metric.sphere (0 : Space N) rho) = 0 :=
      Measure.addHaar_sphere_of_ne_zero (lebesgue N) 0 hrho.ne'
    have hsphere : ∀ᵐ x ∂lebesgue N, x ∉ Metric.sphere (0 : Space N) rho :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    refine ⟨rho, hrho.le, ?_⟩
    filter_upwards [ww.ae_eq, hne, hsphere] with x hx hxne hxsphere
    have hx0 := norm_pos_iff.mpr hxne
    have hxneq : ‖x‖ ≠ rho := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hxsphere
    by_cases hxin : x ∈ Metric.ball (0 : Space N) rho
    · have hxlt : ‖x‖ < rho := by
        simpa only [Metric.mem_ball, dist_zero_right] using hxin
      obtain ⟨t, ht, hxt⟩ := (lt_csSup_iff hB ⟨r, hr⟩).mp hxlt
      have hfloor : (1 / 2 : ℝ) < ww.radial ‖x‖ :=
        ht.2.trans_le (ww.antitone hx0 ht.1 hxt.le)
      simp only [phaseProfile, hx, phaseStep, if_pos hfloor,
        TfcTf000.ballIndicator, indicator_of_mem hxin]
    · have hxle : rho ≤ ‖x‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxin
      have hxgt : rho < ‖x‖ := lt_of_le_of_ne hxle hxneq.symm
      have hnot : ¬ (1 / 2 : ℝ) < ww.radial ‖x‖ := by
        intro hf
        have hsup := le_csSup hB (show ‖x‖ ∈ S from ⟨hx0, hf⟩)
        exact (not_le_of_gt hxgt) hsup
      simp only [phaseProfile, hx, phaseStep, if_neg hnot,
        TfcTf000.ballIndicator, indicator_of_notMem hxin]
  · refine ⟨0, le_refl 0, ?_⟩
    filter_upwards [ww.ae_eq, hne] with x hx hxne
    have hx0 := norm_pos_iff.mpr hxne
    have hnot : ¬ (1 / 2 : ℝ) < ww.radial ‖x‖ := by
      intro hf
      exact hS ⟨‖x‖, hx0, hf⟩
    have hxball : x ∉ Metric.ball (0 : Space N) 0 := by simp
    simp only [phaseProfile, hx, phaseStep, if_neg hnot,
      TfcTf000.ballIndicator, indicator_of_notMem hxball]

/-- Original centered states supply the radial input through their actual
weak witness. No support or phase-ball hypothesis is added to this consumer. -/
theorem ground_normalized_phase_exists_ball {params : Parameters}
    {u : Profile params.N} (wu : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ R ≥ 0, phaseProfile (normalizedProfile params u) =ᵐ[lebesgue params.N]
      TfcTf000.ballIndicator params.N R := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  exact weakRadial_phase_exists_ball hp.1 (normalizedWeakRadialWitness wu hu)
    (normalizedProfile_admissible hp had hnz).1

end TfcTf000.AlphaZero
end S02

section S03
/-!
# Original weak-radial solutions consume the exact Newton representation

F027 / G1.2. The original IsSolution and exact weak radial witness pay the
radial density equality, L1 density and local essential bounds using frozen
original solution theorems. These are outputs, not added function-space inputs.
Every original admissible p regime and all N>=3, alpha=2 are retained. The
actual potential and its Gamma normalization are unchanged. Derivative/tail
classification and full uniqueness remain separate original obligations.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonOriginal

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonConvolution

private theorem radialDensity_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    absPow params.p u =ᵐ[lebesgue params.N]
        (fun y => |w.radial ‖y‖| ^ params.p) ∧
      Integrable (fun y : Space params.N => |w.radial ‖y‖| ^ params.p) (lebesgue params.N) ∧
      ∀ x : Space params.N, ∃ R > 0, ∃ K ≥ 0,
        ∀ᵐ y ∂lebesgue params.N,
          y ∈ Metric.ball x R → ‖|w.radial ‖y‖| ^ params.p‖ ≤ K := by
  have hrep : absPow params.p u =ᵐ[lebesgue params.N]
      (fun y => |w.radial ‖y‖| ^ params.p) := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, hy]
  refine ⟨hrep, (hu.density_integrable hp).congr hrep, ?_⟩
  intro x
  obtain ⟨R, hR, K, hK, hb⟩ := hu.density_locally_bounded hp x
  refine ⟨R, hR, K, hK, ?_⟩
  filter_upwards [hb, hrep] with y hy hyeq hball
  rw [← hyeq]
  exact hy hball

/-- G1.2 at a nonzero point for an actual original weak-radial solution. -/
theorem solution_potential_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {x : Space params.N} (hx : x ≠ 0) :
    potential params u x =
      radialPotential params.N (fun r => |w.radial r| ^ params.p) ‖x‖ := by
  obtain ⟨hrep, hrho, hlocal⟩ := radialDensity_inputs hu hp w
  exact potential_eq_radialPotential_of_ae_radial (rho := fun r => |w.radial r| ^ params.p)
    hN ha hrep hrho hx (hlocal x)

/-- The origin formula is also paid by original inputs, without an origin-bound
premise or a prescribed Newton value. -/
theorem solution_potential_origin_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    potential params u 0 =
      (∫ s in Ioi (0 : ℝ), s * (|w.radial s| ^ params.p)) / ((params.N : ℝ) - 2) := by
  obtain ⟨hrep, hrho, hlocal⟩ := radialDensity_inputs hu hp w
  calc
    potential params u 0 = ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N 0 s * (|w.radial s| ^ params.p)) :=
      potential_eq_polar_of_ae_radial (rho := fun r => |w.radial r| ^ params.p)
        hN ha hrep hrho (hlocal 0)
    _ = TfcTf000.SmallSetInteraction.densityPotential params.N 2
        (fun y => |w.radial ‖y‖| ^ params.p) 0 :=
      (densityPotential_eq_polar (rho := fun r => |w.radial r| ^ params.p)
        hN hrho (hlocal 0)).symm
    _ = _ := densityPotential_origin (rho := fun s => |w.radial s| ^ params.p)
      hN hrho (hlocal 0)

/-- The original TF-002 ground class consumes G1.2 with no added analytic premise. -/
theorem ground_potential_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) {x : Space params.N} (hx : x ≠ 0) :
    potential params u x =
      radialPotential params.N (fun r => |w.radial r| ^ params.p) ‖x‖ :=
  solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx

end TfcTf000.NewtonOriginal
end S03

section S04
/-!
# Actual height-layer reconstruction and radial null levels

DYY Lemma 2.1's height-layer representation is proved from the actual
clipped-mass inverse and its primitive.  Positive level-nullness follows
from a genuine strictly decreasing radial profile and null Euclidean
spheres.  This does not yet establish strict radiality for original
grounds, nor the interpolated ball-layer interaction convexity.
-/

open MeasureTheory Set

namespace TfcTf000.P2Mass

def heightLayerDensity {N : ℕ} (sigma : Profile N) : Profile N :=
  fun x => ∫ s in Ioo (0 : ℝ) 1,
    if height sigma s < sigma x then heightSlope sigma s else 0

/-- The level condition is converted to the actual clipped mass of the
point height; it is not an assumed distribution-function identity. -/
theorem height_lt_point_iff {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    {s : ℝ} (hs : s ∈ Ioo 0 1) {x : Space params.N} (hx : 0 ≤ sigma x) :
    height sigma s < sigma x ↔ s < heightMass sigma (sigma x) := by
  have hxH : sigma x ∈ Icc 0 (sigma 0) := ⟨hx, hmax x⟩
  have hxS : heightMass sigma (sigma x) ∈ Icc 0 1 :=
    ⟨heightMass_nonnegative hsigma hx, heightMass_le_one hsigma hx⟩
  constructor
  · intro hlt
    have h := (heightMass_strictMonoOn hsigma.2.1 hcont)
      (height_mem hsigma hcont hzero hmax ⟨hs.1.le, hs.2.le⟩) hxH hlt
    rwa [heightMass_height hsigma hcont hzero hmax ⟨hs.1.le, hs.2.le⟩] at h
  · intro hlt
    have h := (height_strictMonoOn hsigma hcont hzero hmax) ⟨hs.1.le, hs.2.le⟩ hxS hlt
    rwa [height_heightMass hsigma hcont hxH] at h

/-- Literal source reconstruction by integrating the true height derivative. -/
theorem heightLayerDensity_eq {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) (x : Space params.N) (hx : 0 ≤ sigma x) :
    heightLayerDensity sigma x = sigma x := by
  let t := heightMass sigma (sigma x)
  have ht : t ∈ Icc 0 1 := ⟨heightMass_nonnegative hsigma hx, heightMass_le_one hsigma hx⟩
  unfold heightLayerDensity
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, (Iio t).indicator (heightSlope sigma) s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have heq := height_lt_point_iff hsigma hcont hzero hmax hs hx
      simp only [Set.indicator, mem_Iio, heq, t]
    _ = ∫ s in Ioo (0 : ℝ) t, heightSlope sigma s := by
      rw [setIntegral_indicator measurableSet_Iio]
      have hsets : Ioo (0 : ℝ) 1 ∩ Iio t = Ioo (0 : ℝ) t := by
        ext s
        simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        constructor
        · rintro ⟨⟨hs0, _⟩, hst⟩
          exact ⟨hs0, hst⟩
        · intro hs
          exact ⟨⟨hs.1, hs.2.trans_le ht.2⟩, hs.2⟩
      rw [hsets]
    _ = ∫ s in (0 : ℝ)..t, heightSlope sigma s := by
      rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le ht.1]
    _ = height sigma t := heightSlope_primitive hsigma hcont hzero hmax hlevels ht
    _ = sigma x := height_heightMass hsigma hcont ⟨hx, hmax x⟩

theorem nullPositiveLevels_of_strict_radial {N : ℕ} {sigma : Profile N} {f : ℝ → ℝ}
    {R : ℝ} (hR : 0 < R) (hf : StrictAntiOn f (Icc 0 R))
    (hout : ∀ r, R ≤ r → f r = 0) (hrep : ∀ x, sigma x = f ‖x‖) :
    NullPositiveLevels sigma := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  intro h hh
  by_cases hn : {x | sigma x = h}.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hn
    have hrad : ∀ x, sigma x = h → ‖x‖ ∈ Icc 0 R := by
      intro x hx
      refine ⟨norm_nonneg _, ?_⟩
      by_contra! hxr
      have hz : sigma x = 0 := (hrep x).trans (hout _ hxr.le)
      exact hh.1.ne' (hx.symm.trans hz)
    have hx₀rad := hrad x₀ hx₀
    have hrzero : ‖x₀‖ ≠ 0 := by
      intro hz
      have hxo : x₀ = 0 := norm_eq_zero.mp hz
      subst x₀
      exact hh.2.ne (hx₀.symm)
    have hsubset : {x | sigma x = h} ⊆ Metric.sphere (0 : Space N) ‖x₀‖ := by
      intro x hx
      have hfx : f ‖x‖ = h := (hrep x).symm.trans hx
      have hf₀ : f ‖x₀‖ = h := (hrep x₀).symm.trans hx₀
      have heq := hf.injOn (hrad x hx) hx₀rad (hfx.trans hf₀.symm)
      simpa only [Metric.mem_sphere, dist_zero_right] using heq
    exact measure_mono_null hsubset (Measure.addHaar_sphere_of_ne_zero (lebesgue N) 0 hrzero)
  · have hempty : {x | sigma x = h} = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [hempty, measure_empty]

end TfcTf000.P2Mass
end S04
