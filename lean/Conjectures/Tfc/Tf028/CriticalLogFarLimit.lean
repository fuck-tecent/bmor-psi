import Conjectures.Tfc.Tf028.CriticalLogUniformForm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.LiminfLimsup

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The true logarithmic far cost from the actual spatial AE subsequence

F045 / TF028, Section 3. Nonnegative Fatou is applied on the original
product measure, before the displacement/correlation shear. The spatial
AE subsequence gives both actual coordinate limits and the paid changing
far kernel gives the genuine product limit. This retains the literal
extended far energy and requires no extra correlation subsequence,
profile bound, log moment or limiting far-integrability premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem pair_nonnegative_ae {N : ℕ} {K rho : Profile N}
    (hK : ∀ z, 0 ≤ K z) (hrho : NonnegativeAE rho) :
    0 ≤ᵐ[(lebesgue N).prod (lebesgue N)] AlphaZero.pairIntegrand K rho rho := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho
  filter_upwards [hfst, hsnd] with z hx hy
  have hx0 : 0 ≤ rho z.1 := hx
  have hy0 : 0 ≤ rho z.2 := hy
  exact mul_nonneg (mul_nonneg hx0 (hK (z.1 - z.2))) hy0

/-- Literal extended Fatou for the genuine varying far pair. -/
theorem far_log_fatou {N : ℕ} {beta : ℝ} {epsilon : ℕ → ℝ}
    (he : ∀ n, 0 < epsilon n) (hlim : Tendsto epsilon atTop (𝓝 0))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N beta (f n))
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => f n x) atTop (𝓝 (rho x))) :
    extendedFarEnergy rho ≤
      liminf (fun n => ENNReal.ofReal (farDifferenceEnergy (epsilon n) (f n))) atTop := by
  let F : ℕ → Space N × Space N → ℝ := fun n z =>
    AlphaZero.pairIntegrand (farDifferenceKernel N (epsilon n)) (f n) (f n) z
  have hFi (n : ℕ) : Integrable (F n) ((lebesgue N).prod (lebesgue N)) :=
    (hclass n).farDifference_pair_integrable (he n)
  have hFn (n : ℕ) : 0 ≤ᵐ[(lebesgue N).prod (lebesgue N)] F n :=
    pair_nonnegative_ae (farDifferenceKernel_nonneg N (he n)) (hclass n).nonnegative
  have hFmeas (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal (F n z))
      ((lebesgue N).prod (lebesgue N)) := (hFi n).aemeasurable.ennreal_ofReal
  have hFint (n : ℕ) : (∫⁻ z, ENNReal.ofReal (F n z)
      ∂((lebesgue N).prod (lebesgue N))) =
      ENNReal.ofReal (farDifferenceEnergy (epsilon n) (f n)) :=
    (ofReal_integral_eq_lintegral_ofReal (hFi n) (hFn n)).symm
  have hwithin : Tendsto epsilon atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall he⟩
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hpoint
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hpoint
  have hproduct : ∀ᵐ z ∂(lebesgue N).prod (lebesgue N),
      Tendsto (fun n => ENNReal.ofReal (F n z)) atTop
        (𝓝 (ENNReal.ofReal (AlphaZero.pairIntegrand (farLogKernel N) rho rho z))) := by
    filter_upwards [hfst, hsnd] with z hx hy
    have hk : Tendsto (fun n => farDifferenceKernel N (epsilon n) (z.1 - z.2))
        atTop (𝓝 (farLogKernel N (z.1 - z.2))) := by
      simpa only [Function.comp_def] using
        (farDifferenceKernel_tendsto N (z.1 - z.2)).comp hwithin
    have hreal : Tendsto (fun n => F n z) atTop
        (𝓝 (AlphaZero.pairIntegrand (farLogKernel N) rho rho z)) := (hx.mul hk).mul hy
    exact ENNReal.tendsto_ofReal hreal
  have heq : extendedFarEnergy rho = ∫⁻ z,
      liminf (fun n => ENNReal.ofReal (F n z)) atTop
      ∂((lebesgue N).prod (lebesgue N)) := by
    apply lintegral_congr_ae
    filter_upwards [hproduct] with z hz
    exact hz.liminf_eq.symm
  calc
    extendedFarEnergy rho = _ := heq
    _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (F n z)
        ∂((lebesgue N).prod (lebesgue N))) atTop :=
      lintegral_liminf_le' (u := (atTop : Filter ℕ)) hFmeas
    _ = _ := liminf_congr (Eventually.of_forall hFint)

/-- The actual eventual common far bound pays finite limiting far energy
and its true product integrability; neither is assumed for the limit. -/
theorem finite_far_limit_of_eventual_bound {N : ℕ} {beta CF : ℝ}
    {epsilon : ℕ → ℝ} (he : ∀ n, 0 < epsilon n) (hlim : Tendsto epsilon atTop (𝓝 0))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N beta (f n)) (hrho : DensityClass N beta rho)
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => f n x) atTop (𝓝 (rho x)))
    (hCF : 0 ≤ CF) (hbound : ∀ᶠ n in atTop, farDifferenceEnergy (epsilon n) (f n) ≤ CF) :
    FiniteFarEnergy rho ∧
      Integrable (AlphaZero.pairIntegrand (farLogKernel N) rho rho)
        ((lebesgue N).prod (lebesgue N)) ∧ (extendedFarEnergy rho).toReal ≤ CF := by
  have hfatou := far_log_fatou he hlim hclass hpoint
  have hliminf : liminf (fun n => ENNReal.ofReal (farDifferenceEnergy (epsilon n) (f n)))
      atTop ≤ ENNReal.ofReal CF := by
    have h := liminf_le_liminf (f := (atTop : Filter ℕ))
      (hbound.mono fun n hn => ENNReal.ofReal_le_ofReal hn)
    simpa only [liminf_const] using h
  have hfar : extendedFarEnergy rho ≤ ENNReal.ofReal CF := hfatou.trans hliminf
  have hfinite : FiniteFarEnergy rho := ne_of_lt (hfar.trans_lt ENNReal.ofReal_lt_top)
  have hfst : AEStronglyMeasurable (fun z : Space N × Space N => rho z.1)
      ((lebesgue N).prod (lebesgue N)) :=
    hrho.memLp_one.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := lebesgue N) (ν := lebesgue N))
  have hsnd : AEStronglyMeasurable (fun z : Space N × Space N => rho z.2)
      ((lebesgue N).prod (lebesgue N)) :=
    hrho.memLp_one.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := lebesgue N) (ν := lebesgue N))
  have hK : Measurable (fun z : Space N × Space N => farLogKernel N (z.1 - z.2)) :=
    (farLogKernel_measurable N).comp (measurable_fst.sub measurable_snd)
  have hHmeas : AEStronglyMeasurable (AlphaZero.pairIntegrand (farLogKernel N) rho rho)
      ((lebesgue N).prod (lebesgue N)) := (hfst.mul hK.aestronglyMeasurable).mul hsnd
  have hHnonneg := pair_nonnegative_ae (farLogKernel_nonneg N) hrho.nonnegative
  have hHi : Integrable (AlphaZero.pairIntegrand (farLogKernel N) rho rho)
      ((lebesgue N).prod (lebesgue N)) :=
    ⟨hHmeas, (hasFiniteIntegral_iff_ofReal hHnonneg).2 (hfar.trans_lt ENNReal.ofReal_lt_top)⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfar
  rw [ENNReal.toReal_ofReal hCF] at hreal
  exact ⟨hfinite, hHi, hreal⟩

/-- Actual product finiteness identifies the finite extended branch. -/
theorem extendedFarEnergy_toReal_eq_pairEnergy {N : ℕ} {rho : Profile N}
    (hnn : NonnegativeAE rho)
    (hi : Integrable (AlphaZero.pairIntegrand (farLogKernel N) rho rho)
      ((lebesgue N).prod (lebesgue N))) :
    (extendedFarEnergy rho).toReal = AlphaZero.pairEnergy (farLogKernel N) rho rho := by
  have hnonnegative := pair_nonnegative_ae (farLogKernel_nonneg N) hnn
  exact (integral_eq_lintegral_of_nonneg_ae hnonnegative hi.1).symm

end TfcTf000.CriticalLog
