import Conjectures.Tfc.Tf006.P2FractionalEnergyIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual center-matched comparison has finite gradient energy

F044 / TF006, original consumer Sections 5-6. Both center scales are defined
from the original fixed-Gamma potentials, and their positivity is proved.
The comparison retains its constant tail. Actual spatial/height chain rules
and positive-halfspace Haar transport precede its finite-energy consumer.
No homogeneous-space membership, regularity or Hamiltonian is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary OriginalPositiveInverse

def centerMatchingAmplitude (params : Parameters) (u v : Profile params.N) : ℝ :=
  (potential params v 0 - 1) / (potential params u 0 - 1)

def centerMatchingDilation (params : Parameters) (u v : Profile params.N) : ℝ :=
  centerMatchingAmplitude params u v ^ ((plasmaExponent params.q - 1) / params.alpha)

def plasmaComparisonExtension {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  (lambda * rieszExtension alpha rho (mu • x) (mu * y) -
    rieszExtension alpha sigma x y) + (1 - lambda)

def weightedComparisonGradientEnergy {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) *
    (‖fderiv ℝ (fun x : Space N => plasmaComparisonExtension alpha rho sigma lambda mu x p.2) p.1‖ ^ 2 +
      ‖deriv (fun y : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu p.1 y) p.2‖ ^ 2)

theorem centerMatchingAmplitude_pos {params : Parameters} (hp : OriginalSlice params)
    {u v : Profile params.N} (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    0 < centerMatchingAmplitude params u v := by
  have hu0 : 1 < potential params u 0 :=
    (ground_potential_gt_one_iff w hu hp.p_eq_two 0).2
      (by simpa only [norm_zero] using (ground_support_p_eq_two w hu hp.p_eq_two).1)
  have hv0 : 1 < potential params v 0 :=
    (ground_potential_gt_one_iff z hv hp.p_eq_two 0).2
      (by simpa only [norm_zero] using (ground_support_p_eq_two z hv hp.p_eq_two).1)
  exact div_pos (sub_pos.mpr hv0) (sub_pos.mpr hu0)

theorem centerMatchingDilation_pos {params : Parameters} (hp : OriginalSlice params)
    {u v : Profile params.N} (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    0 < centerMatchingDilation params u v :=
  Real.rpow_pos_of_pos (centerMatchingAmplitude_pos hp w z hu hv) _

/- Generic TVS remainder transport preserves the actual Space topology and
scalar action. It does not replace them by a norm-generated group instance. -/
private theorem generic_comparison_hasFDerivAt {N : ℕ} {f g : Space N → ℝ}
    {L M : Space N →L[ℝ] ℝ} {lambda mu c : ℝ} {x : Space N}
    (hf : HasFDerivAt f L (mu • x)) (hg : HasFDerivAt g M x) :
    HasFDerivAt (fun v : Space N => lambda * f (mu • v) - g v + c)
      ((lambda * mu) • L - M) x := by
  have hshift : Tendsto (fun v : Space N => mu • v) (𝓝 x) (𝓝 (mu • x)) :=
    (continuous_const_smul (T := Space N) mu).tendsto x
  have hrem : (fun v : Space N =>
      f (mu • v) - f (mu • x) - L (mu • v - mu • x)) =o[ℝ; 𝓝 x]
        (fun v : Space N => mu • v - mu • x) :=
    hf.isLittleOTVS.comp_tendsto hshift
  have hlinear := (mu • ContinuousLinearMap.id ℝ (Space N)).isBigOTVS_comp
    (f := fun v : Space N => v - x) (l := 𝓝 x)
  have hlinear' : (fun v : Space N => mu • v - mu • x) =O[ℝ; 𝓝 x]
      (fun v : Space N => v - x) :=
    hlinear.congr_left fun v => by
      simp only [Function.comp_def, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
      exact smul_sub mu v x
  have hrem1 := hrem.trans_isBigOTVS hlinear'
  have houtput := (lambda • ContinuousLinearMap.id ℝ ℝ).isBigOTVS_comp
    (f := fun v : Space N => f (mu • v) - f (mu • x) - L (mu • v - mu • x))
    (l := 𝓝 x)
  have hscaled := houtput.trans_isLittleOTVS hrem1
  have hcombined := hscaled.add hg.isLittleOTVS.neg_left
  apply HasFDerivAt.of_isLittleOTVS
  exact hcombined.congr_left fun v => by
    simp only [Function.comp_def, Pi.add_apply, Pi.neg_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul]
    rw [show mu • v - mu • x = mu • (v - x) from (smul_sub mu v x).symm,
      map_smul]
    simp only [smul_eq_mul]
    ring

theorem plasmaComparisonExtension_fderiv_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (lambda : ℝ) {mu : ℝ} (hmu : 0 < mu) (x : Space N) {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun v : Space N => plasmaComparisonExtension alpha rho sigma lambda mu v y) x =
      (lambda * mu) • fderiv ℝ (fun v : Space N => rieszExtension alpha rho v (mu * y)) (mu • x) -
        fderiv ℝ (fun v : Space N => rieszExtension alpha sigma v y) x := by
  have h1 := rieszExtension_hasFDerivAt_spatial ha haN hrho (mu • x) (mul_pos hmu hy)
  have h2 := rieszExtension_hasFDerivAt_spatial ha haN hsigma x hy
  have h := generic_comparison_hasFDerivAt (lambda := lambda) (c := 1 - lambda) h1 h2
  change fderiv ℝ (fun v : Space N =>
    lambda * rieszExtension alpha rho (mu • v) (mu * y) - rieszExtension alpha sigma v y +
      (1 - lambda)) x = _
  rw [h.fderiv, h1.fderiv, h2.fderiv]

theorem plasmaComparisonExtension_deriv_height {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (lambda : ℝ) {mu : ℝ} (hmu : 0 < mu) (x : Space N) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu x t) y =
      (lambda * mu) * deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y) -
        deriv (fun t : ℝ => rieszExtension alpha sigma x t) y := by
  have h1 := (rieszExtension_hasDerivAt_height ha haN hrho (mu • x) (mul_pos hmu hy)).2
  have h2 := (rieszExtension_hasDerivAt_height ha haN hsigma x hy).2
  have hinner := (hasDerivAt_id y).const_mul mu
  have h := (((h1.comp y hinner).const_mul lambda).sub h2).add_const (1 - lambda)
  have hfunction : (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu x t) =
      (fun t : ℝ => lambda * rieszExtension alpha rho (mu • x) (mu * t) -
        rieszExtension alpha sigma x t + (1 - lambda)) := by
    funext t
    rfl
  rw [hfunction]
  calc
    _ = lambda *
        ((∫ z, extendedRieszHeightDerivative N alpha (mu • x - z) (mu * y) *
          rho z ∂lebesgue N) * (mu * 1)) -
      (∫ z, extendedRieszHeightDerivative N alpha (x - z) y * sigma z ∂lebesgue N) := by
        convert h.deriv using 1 <;> rfl
    _ = _ := by
      rw [h1.deriv, h2.deriv]
      ring

/-- Actual positive-halfspace transport; no integral is declared finite by totalization. -/
theorem positive_height_integrable_comp_dilation {N : ℕ}
    {F : Space N × ℝ → ℝ}
    (hF : Integrable F ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))))
    {mu : ℝ} (hmu : 0 < mu) :
    Integrable (fun p : Space N × ℝ => F (mu • p.1, mu * p.2))
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let S : Set (Space N × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hmeasure : ((lebesgue N).prod volume).restrict S =
      (lebesgue N).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hFI : IntegrableOn F S ((lebesgue N).prod volume) := by
    change Integrable F (((lebesgue N).prod volume).restrict S)
    rwa [hmeasure]
  have hfull : Integrable (S.indicator F) ((lebesgue N).prod volume) :=
    hFI.integrable_indicator hS
  have hscaled := hfull.comp_smul hmu.ne'
  have heq : (fun p : Space N × ℝ => S.indicator F (mu • p)) =
      S.indicator (fun p : Space N × ℝ => F (mu • p.1, mu * p.2)) := by
    funext p
    by_cases hp : 0 < p.2
    · have hmp : 0 < mu * p.2 := mul_pos hmu hp
      simp only [S, indicator, mem_prod, mem_univ, mem_Ioi, true_and,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hp, hmp, if_true]
      congr 1
    · have hmp : ¬ 0 < mu * p.2 := not_lt.mpr
        (mul_nonpos_of_nonneg_of_nonpos hmu.le (le_of_not_gt hp))
      simp only [S, indicator, mem_prod, mem_univ, mem_Ioi, true_and,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hp, hmp, if_false]
  rw [heq] at hscaled
  have hresult := (integrable_indicator_iff hS).1 hscaled
  change Integrable _ (((lebesgue N).prod volume).restrict S) at hresult
  rwa [hmeasure] at hresult

/- Reuse of the already checked joint-row measurability argument is necessary
because its old helper is private. The literal finite derivative APIs below
are still invoked before substituting these totalized row expressions. -/
private theorem comparison_gradient_rows_stronglyMeasurable {N : ℕ} (alpha : ℝ)
    {rho : Profile N} (hrho : Continuous rho) :
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N) ∧
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hx : Measurable (fun p : (Space N × ℝ) × Space N => p.1.1 - p.2) :=
    measurable_fst.fst.sub measurable_snd
  have hy : Measurable (fun p : (Space N × ℝ) × Space N => p.1.2) :=
    measurable_fst.snd
  have hB : Measurable (fun p : (Space N × ℝ) × Space N =>
      ‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) :=
    (hx.norm.pow_const (2 : ℕ)).add (hy.pow_const (2 : ℕ))
  have hR : Measurable (fun p : (Space N × ℝ) × Space N => rho p.2) :=
    hrho.measurable.comp measurable_snd
  have hscale : Measurable (fun p : (Space N × ℝ) × Space N =>
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))
  have hinner : Measurable (fun p : (Space N × ℝ) × Space N =>
      innerSL ℝ (p.1.1 - p.2)) :=
    (innerSL ℝ).continuous.measurable.comp hx
  have hG : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      rho p.2 • extendedRieszSpatialGradient N alpha (p.1.1 - p.2) p.1.2) := by
    convert (hR.smul (hscale.smul hinner)).stronglyMeasurable using 1 <;> rfl
  have hD : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      extendedRieszHeightDerivative N alpha (p.1.1 - p.2) p.1.2 * rho p.2) := by
    convert (((measurable_const.mul hy).mul
      (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))).mul hR).stronglyMeasurable using 1 <;> rfl
  exact ⟨hG.integral_prod_right', hD.integral_prod_right'⟩

private theorem weightedComparisonGradientEnergy_aestronglyMeasurable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (hrhoC : Continuous rho) (hsigmaC : Continuous sigma)
    (lambda : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    AEStronglyMeasurable (weightedComparisonGradientEnergy alpha rho sigma lambda mu)
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨hG1, hD1⟩ := comparison_gradient_rows_stronglyMeasurable alpha hrhoC
  obtain ⟨hG2, hD2⟩ := comparison_gradient_rows_stronglyMeasurable alpha hsigmaC
  have hm : Measurable (fun p : Space N × ℝ => (mu • p.1, mu * p.2)) := by
    convert ((measurable_const : Measurable (fun _ : Space N × ℝ => mu)).smul
      (measurable_fst : Measurable (Prod.fst : Space N × ℝ → Space N))).prodMk
        ((measurable_const : Measurable (fun _ : Space N × ℝ => mu)).mul
          (measurable_snd : Measurable (Prod.snd : Space N × ℝ → ℝ))) using 1 <;> rfl
  have hG := ((hG1.comp_measurable hm).const_smul (lambda * mu)).sub hG2
  have hD : Measurable (fun p : Space N × ℝ =>
      (lambda * mu) * (∫ z, extendedRieszHeightDerivative N alpha (mu • p.1 - z) (mu * p.2) *
        rho z ∂lebesgue N) -
      (∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * sigma z ∂lebesgue N)) :=
    (measurable_const.mul (hD1.measurable.comp hm)).sub hD2.measurable
  have hJ := ((measurable_snd.pow_const (1 - alpha)).mul
    ((hG.norm.measurable.pow_const (2 : ℕ)).add (hD.norm.pow_const (2 : ℕ))))
  have hAE : ∀ᵐ p : Space N × ℝ ∂(lebesgue N).prod (volume.restrict (Ioi (0 : ℝ))),
      0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
  apply hJ.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [hAE] with p hp
  rw [weightedComparisonGradientEnergy,
    plasmaComparisonExtension_fderiv_spatial ha haN hrho hsigma lambda hmu p.1 hp,
    plasmaComparisonExtension_deriv_height ha haN hrho hsigma lambda hmu p.1 hp,
    rieszExtension_fderiv_spatial ha haN hrho (mu • p.1) (mul_pos hmu hp),
    rieszExtension_fderiv_spatial ha haN hsigma p.1 hp,
    rieszExtension_deriv_height ha haN hrho (mu • p.1) (mul_pos hmu hp),
    rieszExtension_deriv_height ha haN hsigma p.1 hp]
  rfl

private theorem weightedComparisonGradientEnergy_le {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho sigma : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hsigma : Integrable sigma (lebesgue N))
    (lambda : ℝ) {mu : ℝ} (hmu : 0 < mu) (x : Space N) {y : ℝ} (hy : 0 < y) :
    weightedComparisonGradientEnergy alpha rho sigma lambda mu (x, y) ≤
      (2 * (lambda * mu) ^ 2 * mu ^ (alpha - 1)) *
        weightedGradientEnergyDensity alpha rho (mu • x, mu * y) +
      2 * weightedGradientEnergyDensity alpha sigma (x, y) := by
  let G1 := fderiv ℝ (fun v : Space N => rieszExtension alpha rho v (mu * y)) (mu • x)
  let G2 := fderiv ℝ (fun v : Space N => rieszExtension alpha sigma v y) x
  let D1 := deriv (fun t : ℝ => rieszExtension alpha rho (mu • x) t) (mu * y)
  let D2 := deriv (fun t : ℝ => rieszExtension alpha sigma x t) y
  have hG : ‖(lambda * mu) • G1 - G2‖ ≤ ‖lambda * mu‖ * ‖G1‖ + ‖G2‖ := by
    simpa only [norm_smul] using norm_sub_le ((lambda * mu) • G1) G2
  have hD : ‖(lambda * mu) * D1 - D2‖ ≤ ‖lambda * mu‖ * ‖D1‖ + ‖D2‖ := by
    simpa only [norm_mul] using norm_sub_le ((lambda * mu) * D1) D2
  have hG2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
  have hD2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  have hsum : ‖(lambda * mu) • G1 - G2‖ ^ 2 + ‖(lambda * mu) * D1 - D2‖ ^ 2 ≤
      2 * (lambda * mu) ^ 2 * (‖G1‖ ^ 2 + ‖D1‖ ^ 2) + 2 * (‖G2‖ ^ 2 + ‖D2‖ ^ 2) := by
    have hnorm : ‖lambda * mu‖ ^ 2 = (lambda * mu) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (‖lambda * mu‖ * ‖G1‖ - ‖G2‖),
      sq_nonneg (‖lambda * mu‖ * ‖D1‖ - ‖D2‖)]
  have hweight : mu ^ (alpha - 1) * (mu * y) ^ (1 - alpha) = y ^ (1 - alpha) := by
    rw [Real.mul_rpow hmu.le hy.le, ← mul_assoc, ← Real.rpow_add hmu]
    rw [show alpha - 1 + (1 - alpha) = 0 by ring, Real.rpow_zero, one_mul]
  rw [weightedComparisonGradientEnergy,
    plasmaComparisonExtension_fderiv_spatial ha haN hrho hsigma lambda hmu x hy,
    plasmaComparisonExtension_deriv_height ha haN hrho hsigma lambda hmu x hy]
  have hweighted := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hy.le (1 - alpha))
  refine hweighted.trans_eq ?_
  dsimp only [weightedGradientEnergyDensity]
  rw [show 2 * (lambda * mu) ^ 2 * mu ^ (alpha - 1) *
      ((mu * y) ^ (1 - alpha) * (‖G1‖ ^ 2 + ‖D1‖ ^ 2)) =
      2 * (lambda * mu) ^ 2 * y ^ (1 - alpha) * (‖G1‖ ^ 2 + ‖D1‖ ^ 2) by
        calc
          _ = 2 * (lambda * mu) ^ 2 *
              (mu ^ (alpha - 1) * (mu * y) ^ (1 - alpha)) * (‖G1‖ ^ 2 + ‖D1‖ ^ 2) := by ring
          _ = _ := by rw [hweight]]
  ring

/-- Actual center-matched original comparison, including its possible constant tail.
The original ground hypotheses supply both finite energies and both scales. -/
theorem ground_centerMatchingComparison_gradientEnergy_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    Integrable
      (weightedComparisonGradientEnergy params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v))
      ((lebesgue params.N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_weightedGradientEnergy_integrable hp w hu
  have h2 := ground_weightedGradientEnergy_integrable hp z hv
  have hscaled := positive_height_integrable_comp_dilation h1 hmu
  have hmajorant := (hscaled.const_mul (2 * (lambda * mu) ^ 2 * mu ^ (params.alpha - 1))).add
    (h2.const_mul 2)
  have hmeas := weightedComparisonGradientEnergy_aestronglyMeasurable
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
    (plasmaDensity_continuous w hu hp.p_eq_two) (plasmaDensity_continuous z hv hp.p_eq_two)
    lambda hmu
  apply hmajorant.mono' hmeas
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂(lebesgue params.N).prod (volume.restrict (Ioi (0 : ℝ))),
      0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hAE] with p hpY
  have hnonneg : 0 ≤ weightedComparisonGradientEnergy params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z) lambda mu p :=
    mul_nonneg (Real.rpow_nonneg hpY.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [Real.norm_of_nonneg hnonneg]
  exact weightedComparisonGradientEnergy_le hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
    lambda hmu p.1 hpY

end TfcTf000.P2Fractional
