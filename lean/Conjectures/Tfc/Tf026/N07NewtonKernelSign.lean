import Conjectures.Tfc.Tf026.N07NewtonKernelCenterSigns
import Conjectures.Tfc.Tf026.N07NewtonKernelTailEndpoint
import Conjectures.Tfc.Tf026.N07NewtonKernelZeroTail
import Conjectures.Tfc.Tf026.N07NewtonSubcriticalPohozaev
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Original inverse-Jacobi sign comparison

F041 / D5. The final statements retain the actual original ground, weighted
C2 Jacobi class and normalized regular center. Last zeros are selected on
compact intervals; no finiteness of the zero set is assumed. The compact
integrating-factor and last-zero helper bodies reuse the already checked
original Newton comparison. All endpoint inputs are actual derived limits.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelSign

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalPohozaev TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelInverse TfcTf000.NewtonKernelPohozaev TfcTf000.NewtonKernelRepresentation
open TfcTf000.NewtonKernelZeroTail TfcTf000.NewtonKernelCenterEndpoint TfcTf000.NewtonKernelCenterSigns
open TfcTf000.NewtonKernelTailEndpoint

/- Literal reuse of the private compact integrating-factor proof from
NewtonComparisonPropagation; the new actual consumer has opposite forcing. -/
private theorem positive_of_linear_forcing {f A B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (A x * f x + B x) x)
    (hB : ∀ x ∈ Ioo a b, 0 < B x) (ha : 0 ≤ f a) : 0 < f b := by
  let P : ℝ → ℝ := fun x => ∫ s in a..x, A s
  let weight : ℝ → ℝ := fun x => Real.exp (-P x)
  have hi : IntervalIntegrable A volume a b := hA.intervalIntegrable_of_Icc hab.le
  have hP : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hweight : ContinuousOn weight (Icc a b) := by
    simpa only [weight, Function.comp_def, Pi.neg_apply] using Real.continuous_exp.comp_continuousOn hP.neg
  have hweighted : ∀ x ∈ Ioo a b,
      HasDerivAt (fun s : ℝ => weight s * f s) (weight x * B x) x := by
    intro x hx
    have hix : IntervalIntegrable A volume a x :=
      (hA.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hdx : HasDerivAt P (A x) x := intervalIntegral.integral_hasDerivAt_right hix
      ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hA.integrableOn_Icc.aestronglyMeasurable⟩
      ((hA x ⟨hx.1.le, hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2))
    apply (hdx.neg.exp.mul (hd x hx)).congr_deriv
    dsimp only [weight, Pi.neg_apply]
    ring
  have hm : StrictMonoOn (fun x : ℝ => weight x * f x) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hweight.mul hf)
    intro x hx
    have hxi : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
    change 0 < deriv (fun s : ℝ => weight s * f s) x
    rw [(hweighted x hxi).deriv]
    exact mul_pos (Real.exp_pos _) (hB x hxi)
  have hg : 0 < weight b * f b :=
    (mul_nonneg (Real.exp_pos (-P a)).le ha).trans_lt
      (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (-P b))).mp hg

/- Literal reuse of the private last-zero proof from
NewtonComparisonLastCritical; it uses closedness and compactness, not a
finite-zero assumption. -/
private theorem last_zero_before_negative_endpoint {g : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hcont : ContinuousOn g (Ioo a b))
    (hneg : ∀ᶠ t in 𝓝[<] b, g t < 0) (hzero : g c = 0) :
    ∃ z ∈ Ioo a b, g z = 0 ∧ ∀ t ∈ Ioo z b, g t < 0 := by
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hc.2).mp hneg
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have hcs : c < s := hl.1.trans_lt hls
  have hgs : g s < 0 := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn g (Icc c s) := hcont.mono
    (fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hsb⟩)
  let Z : Set ℝ := Icc c s ∩ g ⁻¹' {0}
  have hZclosed : IsClosed Z := hseg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hcZ : c ∈ Z := ⟨⟨le_rfl, hcs.le⟩, mem_singleton_iff.mpr hzero⟩
  obtain ⟨z, hz, hmax⟩ := hZcompact.exists_isMaxOn ⟨c, hcZ⟩ continuous_id.continuousOn
  have hzc : c ≤ z := hz.1.1
  have hzs : z ≤ s := hz.1.2
  have hgzero : g z = 0 := mem_singleton_iff.mp hz.2
  refine ⟨z, ⟨hc.1.trans_le hzc, hzs.trans_lt hsb⟩, hgzero, ?_⟩
  intro t ht
  by_cases hts : t ≤ s
  · by_contra hnt
    have hgt : 0 ≤ g t := le_of_not_gt hnt
    have htseg : ContinuousOn g (Icc t s) := hcont.mono
      (fun _ hu => ⟨(hc.1.trans_le hzc).trans_le (ht.1.le.trans hu.1), hu.2.trans_lt hsb⟩)
    obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc' hts htseg ⟨hgs.le, hgt⟩
    have hkZ : k ∈ Z := ⟨⟨hzc.trans (ht.1.le.trans hk.1), hk.2⟩, mem_singleton_iff.mpr hgk⟩
    have hkz : k ≤ z := hmax hkZ
    exact (ht.1.trans_le hk.1).not_ge hkz
  · exact hln ⟨hls.trans (lt_of_not_ge hts), ht.2⟩

private theorem derivative_nonpos_of_negative_on_right {g : ℝ → ℝ} {c b k : ℝ}
    (hcb : c < b) (hd : HasDerivAt g k c) (hzero : g c = 0)
    (hneg : ∀ t ∈ Ioo c b, g t < 0) : k ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hcb).filter_mono nhdsWithin_le_nhds] with t htc htb
  have hct : c < t := mem_Ioi.mp htc
  rw [slope_def_field, hzero, sub_zero]
  exact (div_neg_of_neg_of_pos (hneg t ⟨hct, htb⟩) (sub_pos.mpr hct)).le

private theorem pohozaev_pos_before_positive_center {S T E C : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Ioo 0 b) (hE : ContinuousOn E (Ioo 0 b)) (hT : ContinuousOn T (Ioo 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt T (E x * T x - C x * S x) x)
    (hC : ∀ x ∈ Ioo 0 b, 0 < C x)
    (hS : ∀ x ∈ Ioo a b, 0 < S x) (hcenter : ∀ᶠ t in 𝓝[<] b, 0 < T t) :
    0 < T a := by
  by_contra hnot
  have hnonpos : T a ≤ 0 := le_of_not_gt hnot
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha.2).mp hcenter
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have has : a < s := hl.1.trans_lt hls
  have hpos : 0 < T s := hln ⟨hls, hsb⟩
  have hEseg : ContinuousOn E (Icc a s) := hE.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  have hTseg : ContinuousOn (fun t : ℝ => -T t) (Icc a s) := hT.neg.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  have hneg : 0 < -T s := positive_of_linear_forcing (f := fun t : ℝ => -T t)
    (A := E) (B := fun t : ℝ => C t * S t) has hEseg hTseg
    (by
      intro x hx
      have hxi : x ∈ Ioo 0 b := ⟨ha.1.trans hx.1, hx.2.trans hsb⟩
      apply (hd x hxi).neg.congr_deriv
      ring)
    (by
      intro x hx
      exact mul_pos (hC x ⟨ha.1.trans hx.1, hx.2.trans hsb⟩)
        (hS x ⟨hx.1, hx.2.trans hsb⟩))
    (neg_nonneg.mpr hnonpos)
  linarith

private theorem slope_pos_of_source_comparison {h S T E B C : ℝ → ℝ} {b : ℝ}
    (hSc : ContinuousOn S (Ioo 0 b)) (hEc : ContinuousOn E (Ioo 0 b))
    (hTc : ContinuousOn T (Ioo 0 b))
    (hTd : ∀ x ∈ Ioo 0 b, HasDerivAt T (E x * T x - C x * S x) x)
    (hCp : ∀ x ∈ Ioo 0 b, 0 < C x) (hBp : ∀ x ∈ Ioo 0 b, 0 < B x)
    (hSd : ∀ x ∈ Ioo 0 b, S x = 0 → HasDerivAt S (-(B x * h x)) x)
    (hTcritical : ∀ x ∈ Ioo 0 b, S x = 0 → ∃ d : ℝ, 0 < d ∧ T x = h x * d)
    (hScenter : ∀ᶠ t in 𝓝[<] b, 0 < S t)
    (hTcenter : ∀ᶠ t in 𝓝[<] b, 0 < T t) : ∀ x ∈ Ioo 0 b, 0 < S x := by
  intro a ha
  by_contra hnot
  have hsa : S a ≤ 0 := le_of_not_gt hnot
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha.2).mp hScenter
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have has : a < s := hl.1.trans_lt hls
  have hss : 0 < S s := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn S (Icc a s) := hSc.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  obtain ⟨d, hd, hdzero⟩ := intermediate_value_Icc has.le hseg ⟨hsa, hss.le⟩
  have hdI : d ∈ Ioo 0 b := ⟨ha.1.trans_le hd.1, hd.2.trans_lt hsb⟩
  have hgcenter : ∀ᶠ t in 𝓝[<] b, -S t < 0 := hScenter.mono (fun _ ht => by linarith)
  have hgzero : -S d = 0 := by rw [hdzero]; ring
  obtain ⟨c, hc, hczero, hcneg⟩ := last_zero_before_negative_endpoint hdI hSc.neg hgcenter hgzero
  have hSzero : S c = 0 := neg_eq_zero.mp hczero
  have hSafter : ∀ t ∈ Ioo c b, 0 < S t := by
    intro t ht
    have hneg := hcneg t ht
    change -S t < 0 at hneg
    linarith
  have hgderiv : HasDerivAt (fun t : ℝ => -S t) (B c * h c) c := by
    apply (hSd c hc hSzero).neg.congr_deriv
    ring
  have hprod : B c * h c ≤ 0 := derivative_nonpos_of_negative_on_right hc.2 hgderiv hczero hcneg
  have hhnonpos : h c ≤ 0 := nonpos_of_mul_nonpos_right hprod (hBp c hc)
  obtain ⟨d0, hd0, hTvalue⟩ := hTcritical c hc hSzero
  have hTnonpos : T c ≤ 0 := by
    rw [hTvalue]
    exact mul_nonpos_of_nonpos_of_nonneg hhnonpos hd0.le
  have hTpos : 0 < T c :=
    pohozaev_pos_before_positive_center hc hEc hTc hTd hCp hSafter hTcenter
  linarith

private theorem actual_pohozaev_coefficient_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    ContinuousOn (fun t : ℝ => sourceReaction params t / (inverseSpeed params u theta t) ^ 2)
      (Ioo 0 (potential params u 0)) := by
  intro t ht
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht.1
  exact (((sourceReaction_hasDerivAt hu.isAdmissible hsl).continuousAt).div
    ((ground_inverseSpeed_hasDerivAt hu hN ha w theta hsl ht.2).continuousAt.pow 2)
    (pow_ne_zero 2 (ground_inverseSpeed_pos hu hN ha w theta ht.1 ht.2).ne')).continuousWithinAt

private theorem actual_pohozaev_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    ContinuousOn (inverseVariationPohozaev params u theta z) (Ioo 0 (potential params u 0)) := by
  intro t ht
  exact (ground_inverseVariationPohozaev_hasDerivAt hu hN ha w hp2 theta hz hODE ht.1 ht.2).continuousAt.continuousWithinAt

private theorem actual_pohozaev_forcing_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < 2 * sourceReaction params t * actualInverseY params u theta t / inverseSpeed params u theta t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  exact div_pos (mul_pos (mul_pos (by norm_num) (sourceReaction_pos hu.isAdmissible hsl))
    (ground_inverseY_pos hu hN ha w theta hsl htA)) (ground_inverseSpeed_pos hu hN ha w theta ht htA)

private theorem actual_pohozaev_hasDerivAt_slope {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariationPohozaev params u theta z)
      (sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
          inverseVariationPohozaev params u theta z t -
        (2 * sourceReaction params t * actualInverseY params u theta t / inverseSpeed params u theta t) *
          inverseVariationSlope params u theta z t) t := by
  have hd := ground_inverseVariationPohozaev_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv] at hd
  exact hd

/-- A normalized actual Jacobi solution has h'>0 at every original
interior level. A last zero of h' would give nonpositive T and contradict
its paid positive center limit through the exact negative forcing. -/
theorem ground_inverseVariationSlope_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariationSlope params u theta z t := by
  let h := inverseVariation params u theta z
  let S := inverseVariationSlope params u theta z
  let T := inverseVariationPohozaev params u theta z
  let E : ℝ → ℝ := fun s => sourceReaction params s / (inverseSpeed params u theta s) ^ 2
  let B : ℝ → ℝ := fun s => ((params.N : ℝ) - 1) /
    ((inverseRadius params u theta s) ^ 2 * (inverseSpeed params u theta s) ^ 2)
  let C : ℝ → ℝ := fun s => 2 * sourceReaction params s * actualInverseY params u theta s /
    inverseSpeed params u theta s
  have hSc : ContinuousOn S (Ioo 0 (potential params u 0)) := by
    intro s hs
    exact (ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).continuousAt.continuousWithinAt
  have hBp : ∀ s ∈ Ioo 0 (potential params u 0), 0 < B s := by
    intro s hs
    have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
    exact div_pos (sub_pos.mpr hn)
      (mul_pos (pow_pos (ground_inverseRadius_pos hu w theta hs.1 hs.2) 2)
        (pow_pos (ground_inverseSpeed_pos hu hN ha w theta hs.1 hs.2) 2))
  have hSd : ∀ s ∈ Ioo 0 (potential params u 0), S s = 0 → HasDerivAt S (-(B s * h s)) s := by
    intro s hs hszero
    have hd := ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2
    change HasDerivAt S (_ * S s - ((params.N : ℝ) - 1) * h s /
      ((inverseRadius params u theta s) ^ 2 * (inverseSpeed params u theta s) ^ 2)) s at hd
    rw [hszero, mul_zero, zero_sub] at hd
    apply hd.congr_deriv
    dsimp only [B]
    ring
  have hTcritical : ∀ s ∈ Ioo 0 (potential params u 0), S s = 0 →
      ∃ d : ℝ, 0 < d ∧ T s = h s * d := by
    intro s hs hszero
    have hderiv : deriv (inverseVariation params u theta z) s = 0 := by
      rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).deriv]
      exact hszero
    have hcritical := ground_inverseVariationPohozaev_at_critical hu hN ha w hp2 theta hz hODE hs.1 hs.2 hderiv
    exact ⟨inverseSpeed params u theta s / 2 + sourcePrimitive params s / inverseSpeed params u theta s,
      hcritical.2, hcritical.1⟩
  have hScenter : ∀ᶠ s in 𝓝[<] potential params u 0, 0 < S s := by
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [ground_inverseVariation_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter,
      self_mem_nhdsWithin, (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with s hs hsA hs0
    change 0 < inverseVariationSlope params u theta z s
    rw [← (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs0 hsA).deriv]
    exact hs.2
  exact slope_pos_of_source_comparison hSc
    (actual_pohozaev_coefficient_continuousOn hu hN ha w hp2 theta)
    (actual_pohozaev_continuousOn hu hN ha w hp2 theta hz hODE)
    (fun s hs => actual_pohozaev_hasDerivAt_slope hu hN ha w hp2 theta hz hODE hs.1 hs.2)
    (fun s hs => actual_pohozaev_forcing_pos hu hN ha w hp2 theta hs.1 hs.2) hBp hSd hTcritical hScenter
    (ground_inverseVariationPohozaev_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter) t ⟨ht, htA⟩

/-- Literal normalized h' positivity, with no prescribed derivative sign. -/
theorem ground_inverseVariation_deriv_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < deriv (inverseVariation params u theta z) t := by
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv]
  exact ground_inverseVariationSlope_pos hu hN ha w hp2 theta hz hODE hcenter ht htA

/-- With the actual strictly positive slope, the negative forcing and the
positive center endpoint imply T>0 on every original interior level. -/
theorem ground_inverseVariationPohozaev_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariationPohozaev params u theta z t := by
  exact pohozaev_pos_before_positive_center ⟨ht, htA⟩
    (actual_pohozaev_coefficient_continuousOn hu hN ha w hp2 theta)
    (actual_pohozaev_continuousOn hu hN ha w hp2 theta hz hODE)
    (fun s hs => actual_pohozaev_hasDerivAt_slope hu hN ha w hp2 theta hz hODE hs.1 hs.2)
    (fun s hs => actual_pohozaev_forcing_pos hu hN ha w hp2 theta hs.1 hs.2)
    (fun s hs => ground_inverseVariationSlope_pos hu hN ha w hp2 theta hz hODE hcenter (ht.trans hs.1) hs.2)
    (ground_inverseVariationPohozaev_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter)

/-- Actual D5: the normalized inverse variation is positive at every
original level. Its negative possibility would force dell<0 and the
already paid negative T tail, contradicting the previous literal T sign. -/
theorem ground_inverseVariation_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariation params u theta z t := by
  have hcont : ContinuousOn (inverseVariation params u theta z) (Ioo 0 (potential params u 0)) := by
    intro s hs
    exact (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (inverseVariation params u theta z) (Ioo 0 (potential params u 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont
    intro s hs
    have hsi : s ∈ Ioo 0 (potential params u 0) := interior_subset hs
    exact ground_inverseVariation_deriv_pos hu hN ha w hp2 theta hz hODE hcenter hsi.1 hsi.2
  by_contra hnot
  have hnonpos : inverseVariation params u theta z t ≤ 0 := le_of_not_gt hnot
  have hlead := ground_inverseVariation_div_radius_tendsto hu hN ha w hp2 theta hz hODE
  have htailnonpos : variationTailCoefficient params u theta z /
      (((params.N : ℝ) - 2) * tailCoefficient params u) ≤ 0 := by
    apply le_of_tendsto hlead
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs0 hst
    have hsp := mem_Ioi.mp hs0
    have hneg : inverseVariation params u theta z s < 0 :=
      (hmono ⟨hsp, hst.trans htA⟩ ⟨ht, htA⟩ hst).trans_le hnonpos
    exact div_nonpos_of_nonpos_of_nonneg hneg.le (ground_inverseRadius_pos hu w theta hsp (hst.trans htA)).le
  have hm : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hdle : variationTailCoefficient params u theta z ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ (mul_pos hm hell)).mp htailnonpos
  have hnonzero : ∃ r ≥ 0, z r ≠ 0 := ⟨0, le_rfl, by rw [hcenter]; norm_num⟩
  have hdne := ground_jacobi_tailCoefficient_ne_zero hu hN ha w hp2 theta hz hODE hnonzero
  have hdneg : variationTailCoefficient params u theta z < 0 := by
    rcases lt_or_eq_of_le hdle with hlt | heq
    · exact hlt
    · exact False.elim (hdne heq)
  have hTneg := ground_inverseVariationPohozaev_eventually_neg_tail hu hN ha w hp2 theta hz hODE hdneg
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  have hint : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioo 0 (potential params u 0) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with s hs0 hsA
    exact ⟨mem_Ioi.mp hs0, hsA⟩
  obtain ⟨s, hsneg, hs⟩ := (hTneg.and hint).exists
  have hspos := ground_inverseVariationPohozaev_pos hu hN ha w hp2 theta hz hODE hcenter hs.1 hs.2
  linarith

/-- The actual normalized Jacobi radial profile is positive at every
nonnegative physical radius, not merely on an abstract level interval. -/
theorem ground_normalized_jacobi_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {r : ℝ} (hr : 0 ≤ r) : 0 < z r := by
  rcases hr.eq_or_lt with hrzero | hrpos
  · rw [← hrzero, hcenter]
    norm_num
  · have ht : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
    have htA : rayPotential params u theta r < potential params u 0 :=
      ground_potential_center_gt hu hN ha w theta hrpos
    have hp := ground_inverseVariation_pos hu hN ha w hp2 theta hz hODE hcenter ht htA
    have hw := ground_inverseSpeed_pos hu hN ha w theta ht htA
    change 0 < z (inverseRadius params u theta (rayPotential params u theta r)) /
      inverseSpeed params u theta (rayPotential params u theta r) at hp
    have hzr : 0 < z (inverseRadius params u theta (rayPotential params u theta r)) := by
      simpa only [zero_mul] using (lt_div_iff₀ hw).mp hp
    simpa only [ground_inverseRadius_left hu hN ha w theta hr] using hzr

end TfcTf000.NewtonKernelSign
