import Conjectures.Erdos.P1017.Part025
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Finset.Max
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Basic

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- FlowClassMasses
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Function
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem weightedMeasure_real_set (w : Ω → ℝ) (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (A : Set Ω) (hA : MeasurableSet A) :
    (weightedMeasure (μ := μ) w).real A = ∫ x in A, w x ∂μ := by
  calc
    _ = ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂weightedMeasure (μ := μ) w := by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x, w x * A.indicator (fun _ => (1 : ℝ)) x ∂μ :=
      integral_weightedMeasure_real w hw.aestronglyMeasurable.aemeasurable hw0 _
    _ = ∫ x in A, w x ∂μ := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        by_cases hx : x ∈ A
        · simp only [indicator_of_mem hx, mul_one]
        · simp only [indicator_of_notMem hx, mul_zero])
variable [IsProbabilityMeasure μ]
theorem integrableTilt_real_set (v : Ω → ℝ) (hv : Integrable v μ)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (A : Set Ω) (hA : MeasurableSet A) :
    (weightedMeasure (μ := μ) (integrableTiltWeight v t)).real A =
      μ.real A + t * ∫ x in A, v x ∂μ := by
  rw [weightedMeasure_real_set _ (integrableTiltWeight_integrable v hv t)
    (integrableTiltWeight_nonnegative v hbelow t ht) A hA]
  change (∫ x in A, 1 + t * v x ∂μ) = _
  rw [integral_add (integrable_const 1) (hv.restrict.const_mul t),
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
end Erdos1017.CappedModel
namespace Erdos1017.MissingFlow
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem affine_real_set (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (A : Set Ω) (hA : MeasurableSet A) :
    (weightedMeasure (μ := μ) (integrableTiltWeight (direction μ q) t)).real A =
      μ.real A + t * ((∫ x in A, receipt μ q x ∂μ) - ∫ x in A, supply μ q x ∂μ) := by
  rw [integrableTilt_real_set _ (integrable_direction hq)
    (direction_ge_neg_one hq0 hsupply) t ht A hA]
  simp only [direction]
  rw [integral_sub (integrable_marginals hq).1.restrict
    (integrable_marginals hq).2.restrict]
theorem endpoint_real_set (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1) (A : Set Ω) (hA : MeasurableSet A) :
    (missingFlowEndpointLaw μ q).real A =
      μ.real A + (∫ x in A, receipt μ q x ∂μ) - ∫ x in A, supply μ q x ∂μ := by
  have h := affine_real_set q hq hq0 hsupply 1 ⟨by norm_num, le_rfl⟩ A hA
  change (missingFlowEndpointLaw μ q).real A = _ at h
  simpa only [one_mul, add_sub_assoc] using h
theorem endpoint_real_set_eq_zero (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1) (A : Set Ω) (hA : MeasurableSet A)
    (hremoved : ∀ᵐ x ∂μ, x ∈ A → 1 + direction μ q x = 0) :
    (missingFlowEndpointLaw μ q).real A = 0 := by
  rw [missingFlowEndpointLaw, weightedMeasure_real_set _
    (integrableTiltWeight_integrable _ (integrable_direction hq) 1)
    (integrableTiltWeight_nonnegative _ (direction_ge_neg_one hq0 hsupply)
      1 ⟨by norm_num, le_rfl⟩) A hA]
  apply integral_eq_zero_of_ae
  apply (ae_restrict_iff' hA).mpr
  filter_upwards [hremoved] with x hx hmem
  simpa only [integrableTiltWeight, one_mul, Pi.zero_apply] using hx hmem
theorem endpoint_real_set_eq_add_receipt (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1) (A : Set Ω) (hA : MeasurableSet A)
    (hsupply0 : ∀ᵐ x ∂μ, x ∈ A → supply μ q x = 0) :
    (missingFlowEndpointLaw μ q).real A = μ.real A + ∫ x in A, receipt μ q x ∂μ := by
  rw [endpoint_real_set q hq hq0 hsupply A hA]
  have hz : (∫ x in A, supply μ q x ∂μ) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_iff' hA).mpr hsupply0)
  rw [hz, sub_zero]
theorem endpoint_real_set_eq_original (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1) (A : Set Ω) (hA : MeasurableSet A)
    (hreceipt0 : ∀ᵐ x ∂μ, x ∈ A → receipt μ q x = 0)
    (hsupply0 : ∀ᵐ x ∂μ, x ∈ A → supply μ q x = 0) :
    (missingFlowEndpointLaw μ q).real A = μ.real A := by
  rw [endpoint_real_set_eq_add_receipt q hq hq0 hsupply A hA hsupply0]
  have hz : (∫ x in A, receipt μ q x ∂μ) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_iff' hA).mpr hreceipt0)
  rw [hz, add_zero]
variable {ι : Type*} [Countable ι]
local instance flowClassOptionMeasurable : MeasurableSpace (Option ι) := ⊤
theorem classMass_affine (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (labels : Ω → Option ι) (hlabels : Measurable labels) (i : ι) :
    MultipartiteClassMasses.classMass
      (weightedMeasure (μ := μ) (integrableTiltWeight (direction μ q) t)) labels i =
      MultipartiteClassMasses.classMass μ labels i +
        t * ((∫ x in labels ⁻¹' {some i}, receipt μ q x ∂μ) -
          ∫ x in labels ⁻¹' {some i}, supply μ q x ∂μ) :=
  affine_real_set q hq hq0 hsupply t ht _ (hlabels (measurableSet_singleton (some i)))
theorem classMass_endpoint (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1)
    (labels : Ω → Option ι) (hlabels : Measurable labels) (i : ι) :
    MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels i =
      MultipartiteClassMasses.classMass μ labels i +
        (∫ x in labels ⁻¹' {some i}, receipt μ q x ∂μ) -
          ∫ x in labels ⁻¹' {some i}, supply μ q x ∂μ :=
  endpoint_real_set q hq hq0 hsupply _ (hlabels (measurableSet_singleton (some i)))
theorem hasSum_class_receipt (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (labels : Ω → Option ι) (hlabels : Measurable labels) :
    HasSum (fun i => ∫ x in labels ⁻¹' {some i}, receipt μ q x ∂μ)
      (∫ x in ⋃ i, labels ⁻¹' {some i}, receipt μ q x ∂μ) :=
  MultipartiteClassMasses.hasSum_integral_classes labels hlabels _ (integrable_marginals hq).1
theorem hasSum_class_supply (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (labels : Ω → Option ι) (hlabels : Measurable labels) :
    HasSum (fun i => ∫ x in labels ⁻¹' {some i}, supply μ q x ∂μ)
      (∫ x in ⋃ i, labels ⁻¹' {some i}, supply μ q x ∂μ) :=
  MultipartiteClassMasses.hasSum_integral_classes labels hlabels _ (integrable_marginals hq).2
theorem tsum_class_receipt_le_flow_mass (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (labels : Ω → Option ι) (hlabels : Measurable labels) :
    (∑' i, ∫ x in labels ⁻¹' {some i}, receipt μ q x ∂μ) ≤ ∫ p, q p ∂μ.prod μ := by
  rw [(hasSum_class_receipt q hq labels hlabels).tsum_eq]
  exact (setIntegral_le_integral (integrable_marginals hq).1
    (nonnegative_marginals hq0).1).trans_eq (integral_marginals hq).1
theorem tsum_classMass_endpoint (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1)
    (labels : Ω → Option ι) (hlabels : Measurable labels) :
    (∑' i, MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels i) =
      (∑' i, MultipartiteClassMasses.classMass μ labels i) +
        (∑' i, ∫ x in labels ⁻¹' {some i}, receipt μ q x ∂μ) -
          ∑' i, ∫ x in labels ⁻¹' {some i}, supply μ q x ∂μ := by
  have := missingFlowEndpoint_probability q hq hq0 hsupply
  calc
    _ = (missingFlowEndpointLaw μ q).real (⋃ i, labels ⁻¹' {some i}) :=
      MultipartiteClassMasses.tsum_classMass labels hlabels
    _ = μ.real (⋃ i, labels ⁻¹' {some i}) +
        (∫ x in ⋃ i, labels ⁻¹' {some i}, receipt μ q x ∂μ) -
          ∫ x in ⋃ i, labels ⁻¹' {some i}, supply μ q x ∂μ :=
      endpoint_real_set q hq hq0 hsupply _
        (MeasurableSet.iUnion (fun i => hlabels (measurableSet_singleton (some i))))
    _ = _ := by
      rw [← MultipartiteClassMasses.tsum_classMass labels hlabels,
        ← (hasSum_class_receipt q hq labels hlabels).tsum_eq,
        ← (hasSum_class_supply q hq labels hlabels).tsum_eq]
end Erdos1017.MissingFlow
end
end
-- FlowRedirection
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def redirect (μ : Measure Ω) (q : Ω × Ω → ℝ) (I N : Set Ω) (p : Ω × Ω) : ℝ :=
  if p.2 ∈ N then I.indicator (fun _ => 1 / μ.real I) p.1 else q p
theorem integrable_redirect (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (I N : Set Ω) (hI : MeasurableSet I) (hN : MeasurableSet N) :
    Integrable (redirect μ q I N) (μ.prod μ) := by
  let A : Set (Ω × Ω) := Prod.snd ⁻¹' N
  have hA : MeasurableSet A := hN.preimage measurable_snd
  have hi : Integrable (fun p : Ω × Ω => I.indicator (fun _ => 1 / μ.real I) p.1)
      (μ.prod μ) := ((integrable_const _).indicator hI).comp_fst μ
  have heq : redirect μ q I N = A.indicator
      (fun p : Ω × Ω => I.indicator (fun _ => 1 / μ.real I) p.1) + Aᶜ.indicator q := by
    funext p
    by_cases hp : p.2 ∈ N <;> simp [redirect, A, hp]
  rw [heq]
  exact (hi.indicator hA).add (hq.indicator hA.compl)
omit [IsProbabilityMeasure μ] in
theorem redirect_nonnegative (q : Ω × Ω → ℝ)
    (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (I N : Set Ω) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ redirect μ q I N p := by
  filter_upwards [hq] with p hp
  by_cases hy : p.2 ∈ N
  · simp only [redirect, ite_eq_left hy]
    exact indicator_nonneg (fun _ _ => div_nonneg zero_le_one ENNReal.toReal_nonneg) _
  · simpa only [redirect, ite_eq_right hy] using hp
omit [IsProbabilityMeasure μ] in
theorem supply_redirect (q : Ω × Ω → ℝ) (I N : Set Ω)
    (hI : MeasurableSet I) (hpos : 0 < μ.real I) (y : Ω) :
    supply μ (redirect μ q I N) y = if y ∈ N then 1 else supply μ q y := by
  unfold supply
  by_cases hy : y ∈ N
  · simp only [redirect, hy, ↓reduceIte]
    rw [integral_indicator hI, setIntegral_const, smul_eq_mul]
    exact mul_div_cancel₀ _ hpos.ne'
  · simp only [redirect, hy, ↓reduceIte]
omit [IsProbabilityMeasure μ] in
theorem full_supply_redirect (q : Ω × Ω → ℝ) (I N L : Set Ω)
    (hI : MeasurableSet I) (hpos : 0 < μ.real I)
    (hq : supply μ q =ᵐ[μ] L.indicator (fun _ => 1))
    (hNL : ∀ᵐ y ∂μ, y ∈ N → y ∈ L) :
    supply μ (redirect μ q I N) =ᵐ[μ] L.indicator (fun _ => 1) := by
  filter_upwards [hq, hNL] with y hy hNy
  rw [supply_redirect q I N hI hpos]
  by_cases hn : y ∈ N
  · rw [ite_eq_left hn, indicator_of_mem (hNy hn)]
  · rw [ite_eq_right hn, hy]
omit [IsProbabilityMeasure μ] in
theorem support_redirect (q : Ω × Ω → ℝ) (I N : Set Ω) (R : Set (Ω × Ω))
    (hq : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → p ∈ R)
    (hrect : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ N → p ∈ R) :
    ∀ᵐ p ∂μ.prod μ, redirect μ q I N p ≠ 0 → p ∈ R := by
  filter_upwards [hq, hrect] with p hp hr hne
  by_cases hn : p.2 ∈ N
  · have hi : p.1 ∈ I := by
      by_contra hi
      exact hne (by simp only [redirect, ite_eq_left hn, indicator_of_notMem hi])
    exact hr hi hn
  · exact hp (by simpa only [redirect, ite_eq_right hn] using hne)
omit [IsProbabilityMeasure μ] in
theorem avoids_redirect (q : Ω × Ω → ℝ) (I N I₀ : Set Ω) (hdis : Disjoint I I₀)
    (hq : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → p.1 ∉ I₀) :
    ∀ᵐ p ∂μ.prod μ, redirect μ q I N p ≠ 0 → p.1 ∉ I₀ := by
  apply support_redirect q I N {p | p.1 ∉ I₀} hq
  exact Eventually.of_forall (fun p hi _ => Set.disjoint_left.mp hdis hi)
theorem receipt_redirect_on_recipient (q : Ω × Ω → ℝ) (I N : Set Ω)
    (hN : MeasurableSet N)
    (hold : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → q p ≠ 0 → p.2 ∈ N) :
    ∀ᵐ x ∂μ, x ∈ I → receipt μ (redirect μ q I N) x = μ.real N / μ.real I := by
  filter_upwards [Measure.ae_ae_of_ae_prod hold] with x hx hIx
  unfold receipt
  have heq : (fun y => redirect μ q I N (x, y)) =ᵐ[μ]
      N.indicator (fun _ => 1 / μ.real I) := by
    filter_upwards [hx] with y hy
    by_cases hn : y ∈ N
    · simp only [redirect, ite_eq_left hn, indicator_of_mem hIx, indicator_of_mem hn]
    · have hz : q (x, y) = 0 := by
        by_contra hne
        exact hn (hy hIx hne)
      simp only [redirect, ite_eq_right hn, indicator_of_notMem hn, hz]
  rw [integral_congr_ae heq, integral_indicator hN, setIntegral_const, smul_eq_mul]
  ring
theorem integral_receipt_redirect (q : Ω × Ω → ℝ) (I N : Set Ω)
    (hI : MeasurableSet I) (hN : MeasurableSet N) (hpos : 0 < μ.real I)
    (hold : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → q p ≠ 0 → p.2 ∈ N) :
    (∫ x in I, receipt μ (redirect μ q I N) x ∂μ) = μ.real N := by
  rw [setIntegral_congr_ae hI (receipt_redirect_on_recipient q I N hN hold),
    setIntegral_const, smul_eq_mul, mul_div_cancel₀ _ hpos.ne']
theorem endpoint_redirect_recipient_mass (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (I N H L : Set Ω) (hI : MeasurableSet I) (hN : MeasurableSet N)
    (hpos : 0 < μ.real I) (hdis : Disjoint H L)
    (hIH : ∀ᵐ x ∂μ, x ∈ I → x ∈ H) (hNL : ∀ᵐ x ∂μ, x ∈ N → x ∈ L)
    (hsupply : supply μ q =ᵐ[μ] L.indicator (fun _ => 1))
    (hold : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → q p ≠ 0 → p.2 ∈ N) :
    (CappedModel.missingFlowEndpointLaw μ (redirect μ q I N)).real I = μ.real I + μ.real N := by
  have hs := full_supply_redirect q I N L hI hpos hsupply hNL
  have hle : ∀ᵐ x ∂μ, supply μ (redirect μ q I N) x ≤ 1 := by
    filter_upwards [hs] with x hx
    rw [hx]
    by_cases hxL : x ∈ L <;> simp [hxL]
  have hzero : ∀ᵐ x ∂μ, x ∈ I → supply μ (redirect μ q I N) x = 0 := by
    filter_upwards [hs, hIH] with x hx hi hIx
    have hn : x ∉ L := fun hl => Set.disjoint_left.mp hdis (hi hIx) hl
    rw [hx, indicator_of_notMem hn]
  rw [endpoint_real_set_eq_add_receipt _ (integrable_redirect q hq I N hI hN)
    (redirect_nonnegative q hq0 I N) hle I hI hzero,
    integral_receipt_redirect q I N hI hN hpos hold]
end Erdos1017.MissingFlow
end
end
-- FullForwardFlowClass
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
structure IsFullForwardFlow (S : SelectedHighLowStructure W m) (q : Ω × Ω → ℝ) : Prop where
  integrable : Integrable q (μ.prod μ)
  nonnegative : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p
  supply : MissingFlow.supply μ q =ᵐ[μ] S.L.indicator (fun _ => 1)
  support : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 →
    p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L
namespace IsFullForwardFlow
variable {S : SelectedHighLowStructure W m} {q r : Ω × Ω → ℝ}
theorem supply_le_one (hq : S.IsFullForwardFlow q) :
    ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1 := by
  filter_upwards [hq.supply] with x hx
  rw [hx]
  by_cases h : x ∈ S.L
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    exact zero_le_one
theorem integral_eq_low_mass (hq : S.IsFullForwardFlow q) :
    (∫ p, q p ∂μ.prod μ) = μ.real S.L := by
  rw [← (MissingFlow.integral_marginals hq.integrable).2, integral_congr_ae hq.supply,
    integral_indicator S.hpartition.2.1, setIntegral_const, smul_eq_mul, mul_one]
theorem oriented_support (hq : S.IsFullForwardFlow q) :
    ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
  filter_upwards [hq.support, S.hrelation] with p hp hr hne
  obtain ⟨hZ, hH, _⟩ := hp hne
  refine ⟨hZ.1, ?_⟩
  rcases hr hZ with h | h
  · exact sub_pos.mpr h.2.2
  · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hH h.2.1)
theorem receipt_zero_off_high (hq : S.IsFullForwardFlow q) :
    ∀ᵐ x ∂μ, x ∉ S.H → MissingFlow.receipt μ q x = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hq.support] with x hx hnot
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with y hy
  by_contra hne
  exact hnot (hy hne).2.1
theorem endpoint_removes_low (hq : S.IsFullForwardFlow q) :
    ∀ᵐ x ∂μ, x ∈ S.L → 1 + MissingFlow.direction μ q x = 0 := by
  filter_upwards [hq.supply, hq.receipt_zero_off_high] with x hs hr hx
  have hxH : x ∉ S.H := fun h => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 h hx
  change 1 + (MissingFlow.receipt μ q x - MissingFlow.supply μ q x) = 0
  rw [hr hxH, hs, indicator_of_mem hx]
  ring
theorem endpoint_weight_zero_off_half (hq : S.IsFullForwardFlow q) :
    ∀ᵐ x ∂μ, x ∉ S.half true →
      integrableTiltWeight (MissingFlow.direction μ q) 1 x = 0 := by
  filter_upwards [hq.endpoint_removes_low] with x hx hnot
  have hxL : x ∈ S.L := by
    have hc : x ∈ S.H ∪ S.L ∪ S.N := by rw [S.hpartition.2.2.2.1]; exact mem_univ x
    rcases hc with (hH | hL) | hN
    · exact False.elim (hnot (Or.inl hH))
    · exact hL
    · exact False.elim (hnot (Or.inr hN))
  simpa only [integrableTiltWeight, one_mul] using hx hxL
theorem endpointLaw_ac_half (hq : S.IsFullForwardFlow q) :
    missingFlowEndpointLaw μ q ≪ μ.restrict (S.half true) :=
  weightedMeasure_ac_restrict_of_ae_zero _ _ (S.measurableSet_half true)
    hq.endpoint_weight_zero_off_half
def endpoint (hq : S.IsFullForwardFlow q) : Model Ω (missingFlowEndpointLaw μ q) :=
  missingFlowEndpoint W q hq.integrable hq.nonnegative hq.supply_le_one
theorem endpoint_probability (hq : S.IsFullForwardFlow q) :
    IsProbabilityMeasure (missingFlowEndpointLaw μ q) :=
  missingFlowEndpoint_probability q hq.integrable hq.nonnegative hq.supply_le_one
theorem endpoint_fullFeasible (hq : S.IsFullForwardFlow q) (hW : FullFeasible W) :
    FullFeasible hq.endpoint :=
  fullFeasible_missingFlowEndpoint W hW q hq.integrable hq.nonnegative hq.supply_le_one
theorem convex (hq : S.IsFullForwardFlow q) (hr : S.IsFullForwardFlow r)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.IsFullForwardFlow (fun p => (1 - θ) * q p + θ * r p) := by
  refine ⟨(hq.integrable.const_mul _).add (hr.integrable.const_mul _), ?_, ?_, ?_⟩
  · filter_upwards [hq.nonnegative, hr.nonnegative] with p hp hpr
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hp) (mul_nonneg hθ.1 hpr)
  · filter_upwards [hq.integrable.prod_left_ae, hr.integrable.prod_left_ae,
      hq.supply, hr.supply] with x hqx hrx hqs hrs
    change (∫ y, (1 - θ) * q (y, x) + θ * r (y, x) ∂μ) = _
    rw [integral_add (hqx.const_mul _) (hrx.const_mul _), integral_const_mul, integral_const_mul]
    change (1 - θ) * MissingFlow.supply μ q x + θ * MissingFlow.supply μ r x = _
    rw [hqs, hrs]
    ring
  · filter_upwards [hq.support, hr.support] with p hp hpr hne
    by_cases hqz : q p = 0
    · have hrz : r p ≠ 0 := by intro hz; apply hne; rw [hqz, hz]; ring
      exact hpr hrz
    · exact hp hqz
theorem direction_affine (hq : S.IsFullForwardFlow q) (hr : S.IsFullForwardFlow r) (θ : ℝ) :
    MissingFlow.direction μ (fun p => (1 - θ) * q p + θ * r p) =ᵐ[μ]
      fun x => (1 - θ) * MissingFlow.direction μ q x + θ * MissingFlow.direction μ r x := by
  filter_upwards [hq.integrable.prod_right_ae, hr.integrable.prod_right_ae,
    hq.integrable.prod_left_ae, hr.integrable.prod_left_ae] with x hqx hrx hqy hry
  dsimp only [MissingFlow.direction, MissingFlow.receipt, MissingFlow.supply]
  rw [integral_add (hqx.const_mul _) (hrx.const_mul _),
    integral_add (hqy.const_mul _) (hry.const_mul _)]
  simp only [integral_const_mul]
  ring
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem integral_pos (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < ∫ p, q p ∂μ.prod μ := by
  rw [hq.integral_eq_low_mass]
  exact ENNReal.toReal_pos (S.high_low_mass_pos hW hd hgap).2.ne' (measure_ne_top _ _)
theorem endpoint_collapsed_support (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      hq.endpoint.moment CappedColor.adjacency p =
        if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
        then 1 else 0 := by
  let := hq.endpoint_probability
  exact (hq.endpointLaw_ac_half.prod hq.endpointLaw_ac_half).ae_le
    (S.ae_collapsed_half_support hW hd hgap true)
theorem endpoint_partition_support (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔
        S.atomicDustPartLabel p.1 ≠ S.atomicDustPartLabel p.2 := by
  let := hq.endpoint_probability
  exact S.ae_atomicDust_color_support_of_half_ac hW hd hgap true hq.endpointLaw_ac_half
theorem endpoint_density_gt (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    d < density hq.endpoint :=
  hW.forward_missing_flow_endpoint_density_gt_of_partition_support hd hgap q
    hq.integrable hq.nonnegative (hq.integral_pos hW hd hgap) hq.supply_le_one hq.oriented_support
    S.atomicDustPartLabel (hq.endpoint_partition_support hW hd hgap)
theorem energy_nonnegative (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) :=
  hW.missing_flow_energy_nonnegative hd hgap q hq.integrable hq.nonnegative hq.oriented_support
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem endpoint_budget (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    (2 * (c - m * d) + m) +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) =
      2 * objective hq.endpoint + m * (1 - 2 * density hq.endpoint) :=
  hW.missing_flow_endpoint_budget q hq.integrable hq.nonnegative hq.supply_le_one
end IsFullForwardFlow
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem forwardFlow_isFullForwardFlow (S : SelectedHighLowStructure W m) :
    S.IsFullForwardFlow S.forwardFlow :=
  ⟨S.integrable_flows.1, Eventually.of_forall (fun p => (S.flows_nonnegative p).1),
    S.forward_supply, S.forward_class_support⟩
theorem exists_fullForwardFlow (S : SelectedHighLowStructure W m) :
    ∃ q, S.IsFullForwardFlow q := ⟨S.forwardFlow, S.forwardFlow_isFullForwardFlow⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedAtomRedirection
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_kernel_eq_fiber_row (S : SelectedHighLowStructure W m)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r → shiftedKernel W m p.1 p.2 = r p.2 := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hK : Measurable (fun p : Ω × Ω => shiftedKernel W m p.1 p.2) :=
    (W.stronglyMeasurable_moment (continuous_shiftedColor m).measurable.stronglyMeasurable).measurable
  have hP : MeasurableSet {p : Ω × Ω |
      S.ρ p.1 = r → shiftedKernel W m p.1 p.2 = r p.2} := by
    convert (S.hρ.measurable.comp measurable_fst (measurableSet_singleton r)).compl.union
      (measurableSet_eq_fun hK ((Lp.stronglyMeasurable r).measurable.comp measurable_snd)) using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage,
      mem_singleton_iff, Function.comp_apply, imp_iff_not_or]
  apply (Measure.ae_prod_iff_ae_ae hP).mpr
  have hrows := (ae_restrict_iff' (S.hfibers r hr).1).mp
    ((S.hfibers r hr).2.2.2.rows.mono (fun _ hx => hx.1))
  filter_upwards [hrows] with x hx
  by_cases hxr : S.ρ x = r
  · exact (hx hxr).mono (fun _ hy _ => hy)
  · exact Eventually.of_forall (fun _ hy => False.elim (hxr hy))
theorem high_atom_missing_rectangle (S : SelectedHighLowStructure W m)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    (∀ᵐ y ∂μ, y ∈ KernelOperator.wholeFiberMissingSet S.ρ r → y ∈ S.L) ∧
      ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r →
        p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ r →
        p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L := by
  have hH := (ae_restrict_iff' (S.hfibers r hr).1).mp hhigh
  have hrect : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r →
      p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ r →
      p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L := by
    filter_upwards [S.ae_kernel_eq_fiber_row r hr, hnonneg, S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae hH] with p he hn hc hh hxr hy
    have hz : shiftedKernel W m p.1 p.2 = 0 :=
      le_antisymm ((he hxr).trans_le hy.2) hn
    have hZ : p ∈ actualZeroRelation W m S.ρ :=
      ⟨hz, fun h => hy.1 (h.symm.trans hxr)⟩
    refine ⟨hZ, hh hxr, ?_⟩
    rcases hc hZ with h | h
    · exact h.2.1
    · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hh hxr) h.2.1)
  refine ⟨?_, hrect⟩
  have hsections : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, S.ρ x = r →
      y ∈ KernelOperator.wholeFiberMissingSet S.ρ r →
      (x, y) ∈ actualZeroRelation W m S.ρ ∧ x ∈ S.H ∧ y ∈ S.L :=
    Measure.ae_ae_of_ae_prod hrect
  obtain ⟨x, hx, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r hr).2.1.ne' (ae_restrict_of_ae hsections)
  filter_upwards [hgood] with y hy hNy
  exact (hy hx hNy).2.2
theorem atom_receipt_sources (S : SelectedHighLowStructure W m)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I) (q : Ω × Ω → ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → p ∈ actualZeroRelation W m S.ρ) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r → q p ≠ 0 →
      p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ r := by
  filter_upwards [S.ae_kernel_eq_fiber_row r hr, hsupport] with p he hs hxr hq
  have hz := hs hq
  refine ⟨fun hy => hz.2 (hxr.trans hy.symm), ?_⟩
  rw [← he hxr, hz.1]
def atomRedirect (S : SelectedHighLowStructure W m) (r : Lp ℝ 2 μ)
    (q : Ω × Ω → ℝ) : Ω × Ω → ℝ :=
  MissingFlow.redirect μ q {x | S.ρ x = r} (KernelOperator.wholeFiberMissingSet S.ρ r)
theorem IsFullForwardFlow.atomRedirect {S : SelectedHighLowStructure W m}
    {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    S.IsFullForwardFlow (S.atomRedirect r q) := by
  have hI := (S.hfibers r hr).1
  have hpos : 0 < μ.real {x | S.ρ x = r} :=
    ENNReal.toReal_pos (S.hfibers r hr).2.1.ne' (measure_ne_top _ _)
  have hN := KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r
  have hrect := S.high_atom_missing_rectangle r hr hhigh hnonneg
  refine ⟨MissingFlow.integrable_redirect q hq.integrable _ _ hI hN,
    MissingFlow.redirect_nonnegative q hq.nonnegative _ _,
    MissingFlow.full_supply_redirect q _ _ S.L hI hpos hq.supply hrect.1, ?_⟩
  exact MissingFlow.support_redirect q _ _
    {p | p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L}
    hq.support hrect.2
theorem IsFullForwardFlow.atomRedirect_of_stationary {S : SelectedHighLowStructure W m}
    {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H) :
    S.IsFullForwardFlow (S.atomRedirect r q) :=
  hq.atomRedirect r hr hhigh (hW.moment_mem.mono (fun _ hp => hp.1))
theorem IsFullForwardFlow.atomRedirect_receipt {S : SelectedHighLowStructure W m}
    {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I) :
    (∫ x in {x | S.ρ x = r}, MissingFlow.receipt μ (S.atomRedirect r q) x ∂μ) =
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ r) := by
  apply MissingFlow.integral_receipt_redirect q _ _ (S.hfibers r hr).1
    (KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r)
    (ENNReal.toReal_pos (S.hfibers r hr).2.1.ne' (measure_ne_top _ _))
  exact S.atom_receipt_sources r hr q (hq.support.mono (fun _ hp hq => (hp hq).1))
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem atomRedirect_avoids (S : SelectedHighLowStructure W m)
    (r r₀ : Lp ℝ 2 μ) (hne : r ≠ r₀) (q : Ω × Ω → ℝ)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ r₀) :
    ∀ᵐ p ∂μ.prod μ, S.atomRedirect r q p ≠ 0 → S.ρ p.1 ≠ r₀ := by
  apply MissingFlow.avoids_redirect q _ _ {x | S.ρ x = r₀} _ havoid
  exact Set.disjoint_left.mpr (fun _ hx hy => hne (hx.symm.trans hy))
theorem IsFullForwardFlow.atomRedirect_endpoint_mass {S : SelectedHighLowStructure W m}
    {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H) :
    (missingFlowEndpointLaw μ (S.atomRedirect r q)).real {x | S.ρ x = r} =
      μ.real {x | S.ρ x = r} + μ.real (KernelOperator.wholeFiberMissingSet S.ρ r) := by
  have hrect := S.high_atom_missing_rectangle r hr hhigh
    (hW.moment_mem.mono (fun _ hp => hp.1))
  apply MissingFlow.endpoint_redirect_recipient_mass q hq.integrable hq.nonnegative
    _ _ S.H S.L (S.hfibers r hr).1
    (KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r)
    (ENNReal.toReal_pos (S.hfibers r hr).2.1.ne' (measure_ne_top _ _))
    S.hpartition.2.2.2.2.1 ((ae_restrict_iff' (S.hfibers r hr).1).mp hhigh)
    hrect.1 hq.supply
  exact S.atom_receipt_sources r hr q (hq.support.mono (fun _ hp hq => (hp hq).1))
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem IsFullForwardFlow.endpoint_mass_of_avoids_high_atom
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ r) :
    (missingFlowEndpointLaw μ q).real {x | S.ρ x = r} = μ.real {x | S.ρ x = r} := by
  have hreceipt : ∀ᵐ x ∂μ, S.ρ x = r → MissingFlow.receipt μ q x = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod havoid] with x hx hxr
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with y hy
    by_contra hne
    exact hy hne hxr
  have hsupply : ∀ᵐ x ∂μ, S.ρ x = r → MissingFlow.supply μ q x = 0 := by
    filter_upwards [hq.supply, (ae_restrict_iff' (S.hfibers r hr).1).mp hhigh]
      with x hx hh hxr
    have hn : x ∉ S.L :=
      fun hl => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hh hxr) hl
    rw [hx, indicator_of_notMem hn]
  exact MissingFlow.endpoint_real_set_eq_original q hq.integrable hq.nonnegative
    hq.supply_le_one _ (S.hfibers r hr).1 hreceipt hsupply
theorem IsFullForwardFlow.atomRedirect_avoided_endpoint_mass
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (r r₀ : Lp ℝ 2 μ) (hr : r ∈ S.I) (hr₀ : r₀ ∈ S.I) (hne : r ≠ r₀)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H)
    (hhigh₀ : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r₀}, x ∈ S.H)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ r₀) :
    (missingFlowEndpointLaw μ (S.atomRedirect r q)).real {x | S.ρ x = r₀} =
      μ.real {x | S.ρ x = r₀} :=
  (hq.atomRedirect_of_stationary hW r hr hhigh).endpoint_mass_of_avoids_high_atom
    r₀ hr₀ hhigh₀ (S.atomRedirect_avoids r r₀ hne q havoid)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- ReverseAssignmentCompactness
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace
namespace Erdos1017.ReverseAssignment
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def finitePattern (allowed : ℕ → Set Ω) (δ : Ω → ℝ) (J : Finset ℕ) : Set Ω :=
  {x | δ x = 0 ∧ ∀ i, i ∈ J ↔ x ∈ allowed i}
structure Feasible (allowed : ℕ → Set Ω) (δ : Ω → ℝ) (q : ℕ → Lp ℝ 2 μ) : Prop where
  box : ∀ i, ∀ᵐ x ∂μ, q i x ∈ Icc (0 : ℝ) 1
  support : ∀ i, ∀ᵐ x ∂μ, x ∉ allowed i → q i x = 0
  partial_sum : ∀ J : Finset ℕ, ∀ᵐ x ∂μ, ∑ i ∈ J, q i x ≤ 1
  full_pattern : ∀ J : Finset ℕ,
    ∀ᵐ x ∂μ.restrict (finitePattern allowed δ J), ∑ i ∈ J, q i x = 1
def mass (a : ℕ → ℝ) (q : ℕ → Lp ℝ 2 μ) (i : ℕ) : ℝ := a i + ∫ x, q i x ∂μ
def objective (a : ℕ → ℝ) (q : ℕ → Lp ℝ 2 μ) : ℝ := ∑' i, mass a q i ^ 2
theorem coordinate_integrable (q : ℕ → Lp ℝ 2 μ) (i : ℕ) : Integrable (q i) μ :=
  (Lp.memLp (q i)).integrable (by norm_num)
omit [IsFiniteMeasure μ] in
theorem Feasible.mass_nonneg {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℕ) : 0 ≤ mass a q i := add_nonneg (ha i) (integral_nonneg_of_ae ((hq.box i).mono fun _ h => h.1))
theorem Feasible.sum_mass_le {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a) (J : Finset ℕ) :
    ∑ i ∈ J, mass a q i ≤ (∑' i, a i) + μ.real univ := by
  have hA : (∑ i ∈ J, a i) ≤ ∑' i, a i := haSum.sum_le_tsum J (fun i _ => ha i)
  have hQ : (∑ i ∈ J, ∫ x, q i x ∂μ) ≤ μ.real univ := by
    rw [← integral_finsetSum J (fun i _ => coordinate_integrable q i)]
    have hbound := integral_mono_ae
      (integrable_finsetSum J (fun i _ => coordinate_integrable q i))
      (integrable_const (1 : ℝ)) (hq.partial_sum J)
    simpa using hbound
  simpa only [mass, Finset.sum_add_distrib] using add_le_add hA hQ
theorem Feasible.mass_summable {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a) : Summable (mass a q) :=
  summable_of_sum_le (hq.mass_nonneg ha) (hq.sum_mass_le ha haSum)
theorem Feasible.tsum_mass_le {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a) :
    (∑' i, mass a q i) ≤ (∑' i, a i) + μ.real univ :=
  (hq.mass_summable ha haSum).tsum_le_of_sum_le (hq.sum_mass_le ha haSum)
theorem Feasible.square_mass_summable {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a) :
    Summable (fun i => mass a q i ^ 2) := by
  let M : ℝ := (∑' i, a i) + μ.real univ
  have hM : 0 ≤ M := by simpa using hq.sum_mass_le ha haSum ∅
  have hi (i : ℕ) : mass a q i ≤ M := by
    simpa using hq.sum_mass_le ha haSum {i}
  have hsq (i : ℕ) : mass a q i ^ 2 ≤ M * mass a q i := by
    nlinarith [mul_nonneg (hq.mass_nonneg ha i) (sub_nonneg.mpr (hi i))]
  apply summable_of_sum_le (fun i => sq_nonneg (mass a q i))
  intro J
  calc
    ∑ i ∈ J, mass a q i ^ 2 ≤ ∑ i ∈ J, M * mass a q i :=
      Finset.sum_le_sum (fun i _ => hsq i)
    _ = M * ∑ i ∈ J, mass a q i := (Finset.mul_sum J _ M).symm
    _ ≤ M * M := mul_le_mul_of_nonneg_left (hq.sum_mass_le ha haSum J) hM
theorem measurableSet_finitePattern {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) (J : Finset ℕ) :
    MeasurableSet (finitePattern allowed δ J) := by
  have hi (i : ℕ) : MeasurableSet {x | i ∈ J ↔ x ∈ allowed i} := by
    by_cases h : i ∈ J
    · simpa only [h, true_iff, ofPred_mem_eq] using hallowed i
    · simpa only [h, false_iff, ← mem_compl_iff, ofPred_mem_eq] using (hallowed i).compl
  simp only [finitePattern, ofPred_and, ofPred_forall]
  exact (measurableSet_eq_fun hδ measurable_const).inter (MeasurableSet.iInter hi)
abbrev DualFamily (μ : Measure Ω) := ℕ → WeakDual ℝ (Lp ℝ 2 μ)
def decodeCoordinate (d : WeakDual ℝ (Lp ℝ 2 μ)) : Lp ℝ 2 μ :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (WeakDual.toStrongDual d)
def decode (d : DualFamily μ) : ℕ → Lp ℝ 2 μ := fun i => decodeCoordinate (d i)
def encode (q : ℕ → Lp ℝ 2 μ) : DualFamily μ := fun i =>
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (q i))
omit [IsFiniteMeasure μ] in
theorem decode_encode (q : ℕ → Lp ℝ 2 μ) : decode (encode q) = q := by
  funext i
  exact (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm_apply_apply (q i)
private def indicatorTest (s : Set Ω) (hs : MeasurableSet s) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
private theorem setIntegral_decodeCoordinate (d : WeakDual ℝ (Lp ℝ 2 μ))
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ x in s, decodeCoordinate d x ∂μ) = d (indicatorTest s hs) := by
  rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) (decodeCoordinate d),
    real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply
private theorem setIntegral_decode (d : DualFamily μ) (i : ℕ)
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ x in s, decode d i x ∂μ) = d i (indicatorTest s hs) :=
  setIntegral_decodeCoordinate (d i) s hs
theorem mass_decode (a : ℕ → ℝ) (d : DualFamily μ) (i : ℕ) :
    mass a (decode d) i = a i + d i (Lp.const 2 μ (1 : ℝ)) := by
  unfold mass
  congr 1
  simpa only [setIntegral_univ, indicatorTest, indicatorConstLp_univ] using
    setIntegral_decode d i univ MeasurableSet.univ
private theorem norm_le_const_of_box {f : Lp ℝ 2 μ}
    (hf : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) 1) : ‖f‖ ≤ ‖Lp.const 2 μ (1 : ℝ)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf, Lp.coeFn_const 2 μ (1 : ℝ)] with x hx hconst
  rw [hconst, Function.const_apply, Real.norm_of_nonneg hx.1, norm_one]
  exact hx.2
def dualFeasibleSet (allowed : ℕ → Set Ω) (δ : Ω → ℝ) : Set (DualFamily μ) :=
  {d | Feasible allowed δ (decode d)}
omit [IsFiniteMeasure μ] in
theorem encode_mem_dualFeasibleSet {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q) :
    encode q ∈ dualFeasibleSet allowed δ := by
  simpa only [dualFeasibleSet, mem_ofPred_eq, decode_encode] using hq
private theorem setIntegral_sum_decode (d : DualFamily μ) (J : Finset ℕ)
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ x in s, ∑ i ∈ J, decode d i x ∂μ) = ∑ i ∈ J, d i (indicatorTest s hs) := by
  rw [integral_finsetSum J (fun i _ => (coordinate_integrable (decode d) i).integrableOn)]
  exact Finset.sum_congr rfl (fun i _ => setIntegral_decode d i s hs)
private structure IntegralFeasible (allowed : ℕ → Set Ω) (δ : Ω → ℝ)
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) (d : DualFamily μ) : Prop where
  nonneg_test : ∀ (i : ℕ) (s : Set Ω) (hs : MeasurableSet s),
    0 ≤ d i (indicatorTest s hs)
  upper_test : ∀ (i : ℕ) (s : Set Ω) (hs : MeasurableSet s),
    d i (indicatorTest s hs) ≤ μ.real s
  support_test : ∀ i, d i (indicatorTest (allowed i)ᶜ (hallowed i).compl) = 0
  partial_test : ∀ (J : Finset ℕ) (s : Set Ω) (hs : MeasurableSet s),
    ∑ i ∈ J, d i (indicatorTest s hs) ≤ μ.real s
  pattern_test : ∀ J : Finset ℕ,
    ∑ i ∈ J, d i (indicatorTest (finitePattern allowed δ J)
      (measurableSet_finitePattern hallowed hδ J)) = μ.real (finitePattern allowed δ J)
private theorem feasible_of_integralFeasible {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) (d : DualFamily μ)
    (h : IntegralFeasible allowed δ hallowed hδ d) : Feasible allowed δ (decode d) := by
  have hn (i : ℕ) : ∀ᵐ x ∂μ, 0 ≤ decode d i x := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (coordinate_integrable (decode d) i)
    intro s hs _
    rw [setIntegral_decode d i s hs]
    exact h.nonneg_test i s hs
  have hu (i : ℕ) : ∀ᵐ x ∂μ, decode d i x ≤ 1 := by
    apply ae_le_of_forall_setIntegral_le (coordinate_integrable (decode d) i) (integrable_const 1)
    intro s hs _
    rw [setIntegral_decode d i s hs]
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h.upper_test i s hs
  have hp (J : Finset ℕ) : ∀ᵐ x ∂μ, ∑ i ∈ J, decode d i x ≤ 1 := by
    apply ae_le_of_forall_setIntegral_le
      (integrable_finsetSum J (fun i _ => coordinate_integrable (decode d) i)) (integrable_const 1)
    intro s hs _
    rw [setIntegral_sum_decode d J s hs]
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h.partial_test J s hs
  refine ⟨fun i => ?_, ?_, hp, ?_⟩
  · filter_upwards [hn i, hu i] with x hx hy
    exact ⟨hx, hy⟩
  · intro i
    have hzero : (∫ x in (allowed i)ᶜ, decode d i x ∂μ) = 0 :=
      (setIntegral_decode d i _ (hallowed i).compl).trans (h.support_test i)
    have heq := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (hn i))
      (coordinate_integrable (decode d) i).integrableOn).mp hzero
    have heq' := (ae_restrict_iff' (hallowed i).compl).mp heq
    simpa only [mem_compl_iff, Pi.zero_apply] using heq'
  · intro J
    let s := finitePattern allowed δ J
    have hs : MeasurableSet s := measurableSet_finitePattern hallowed hδ J
    have hi : Integrable (fun x => 1 - ∑ i ∈ J, decode d i x) μ :=
      (integrable_const 1).sub
        (integrable_finsetSum J (fun i _ => coordinate_integrable (decode d) i))
    have hnonneg : ∀ᵐ x ∂μ, 0 ≤ 1 - ∑ i ∈ J, decode d i x :=
      (hp J).mono (fun _ hx => sub_nonneg.mpr hx)
    have hzero : (∫ x in s, 1 - ∑ i ∈ J, decode d i x ∂μ) = 0 := by
      rw [integral_sub (integrable_const 1)
        (integrable_finsetSum J (fun i _ => (coordinate_integrable (decode d) i).integrableOn)),
        setIntegral_sum_decode d J s hs]
      simp only [setIntegral_const, smul_eq_mul, mul_one]
      exact sub_eq_zero.mpr (h.pattern_test J).symm
    have heq := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hnonneg)
      hi.integrableOn).mp hzero
    filter_upwards [heq] with x hx
    change 1 - ∑ i ∈ J, decode d i x = 0 at hx
    linarith
private theorem integralFeasible_of_feasible {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) (d : DualFamily μ)
    (h : Feasible allowed δ (decode d)) : IntegralFeasible allowed δ hallowed hδ d := by
  constructor
  · intro i s hs
    rw [← setIntegral_decode d i s hs]
    exact setIntegral_nonneg_of_ae ((h.box i).mono fun _ hx => hx.1)
  · intro i s hs
    rw [← setIntegral_decode d i s hs]
    have hb : (∫ x in s, decode d i x ∂μ) ≤ ∫ _ in s, (1 : ℝ) ∂μ :=
      setIntegral_mono_ae_restrict (coordinate_integrable (decode d) i).integrableOn
        (integrable_const 1) (ae_restrict_of_ae ((h.box i).mono fun _ hx => hx.2))
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hb
  · intro i
    rw [← setIntegral_decode d i _ (hallowed i).compl]
    have heq : (decode d i : Ω → ℝ) =ᵐ[μ.restrict (allowed i)ᶜ] 0 := by
      change ∀ᵐ x ∂μ.restrict (allowed i)ᶜ, decode d i x = 0
      rw [ae_restrict_iff' (hallowed i).compl]
      simpa only [mem_compl_iff, Pi.zero_apply] using h.support i
    exact (integral_congr_ae heq).trans (by simp)
  · intro J s hs
    rw [← setIntegral_sum_decode d J s hs]
    have hb : (∫ x in s, ∑ i ∈ J, decode d i x ∂μ) ≤ ∫ _ in s, (1 : ℝ) ∂μ :=
      setIntegral_mono_ae_restrict
        (integrable_finsetSum J (fun i _ => coordinate_integrable (decode d) i)).integrableOn
        (integrable_const 1) (ae_restrict_of_ae (h.partial_sum J))
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hb
  · intro J
    rw [← setIntegral_sum_decode d J _ (measurableSet_finitePattern hallowed hδ J)]
    have heq := integral_congr_ae (h.full_pattern J)
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] using heq
private theorem isClosed_integralFeasible {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) :
    IsClosed {d : DualFamily μ | IntegralFeasible allowed δ hallowed hδ d} := by
  let A : Set (DualFamily μ) := {d | ∀ (i : ℕ) (s : Set Ω) (hs : MeasurableSet s),
    0 ≤ d i (indicatorTest s hs)}
  let B : Set (DualFamily μ) := {d | ∀ (i : ℕ) (s : Set Ω) (hs : MeasurableSet s),
    d i (indicatorTest s hs) ≤ μ.real s}
  let C : Set (DualFamily μ) := {d | ∀ i,
    d i (indicatorTest (allowed i)ᶜ (hallowed i).compl) = 0}
  let D : Set (DualFamily μ) := {d | ∀ (J : Finset ℕ) (s : Set Ω) (hs : MeasurableSet s),
    ∑ i ∈ J, d i (indicatorTest s hs) ≤ μ.real s}
  let E : Set (DualFamily μ) := {d | ∀ J : Finset ℕ,
    ∑ i ∈ J, d i (indicatorTest (finitePattern allowed δ J)
      (measurableSet_finitePattern hallowed hδ J)) = μ.real (finitePattern allowed δ J)}
  have hA : IsClosed A := by
    simp only [A, ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun s => isClosed_iInter (fun hs =>
      isClosed_le continuous_const ((WeakDual.eval_continuous _).comp (continuous_apply i)))))
  have hB : IsClosed B := by
    simp only [B, ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun s => isClosed_iInter (fun hs =>
      isClosed_le ((WeakDual.eval_continuous _).comp (continuous_apply i)) continuous_const)))
  have hC : IsClosed C := by
    simp only [C, ofPred_forall]
    exact isClosed_iInter (fun i =>
      isClosed_eq ((WeakDual.eval_continuous _).comp (continuous_apply i)) continuous_const)
  have hD : IsClosed D := by
    simp only [D, ofPred_forall]
    exact isClosed_iInter (fun J => isClosed_iInter (fun s => isClosed_iInter (fun hs =>
      isClosed_le (continuous_finsetSum J (fun i _ =>
        (WeakDual.eval_continuous _).comp (continuous_apply i))) continuous_const)))
  have hE : IsClosed E := by
    simp only [E, ofPred_forall]
    exact isClosed_iInter (fun J => isClosed_eq (continuous_finsetSum J (fun i _ =>
      (WeakDual.eval_continuous _).comp (continuous_apply i))) continuous_const)
  have heq : {d : DualFamily μ | IntegralFeasible allowed δ hallowed hδ d} =
      A ∩ (B ∩ (C ∩ (D ∩ E))) := by
    ext d
    constructor
    · intro h
      exact ⟨h.nonneg_test, h.upper_test, h.support_test, h.partial_test, h.pattern_test⟩
    · intro h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  rw [heq]
  exact hA.inter (hB.inter (hC.inter (hD.inter hE)))
theorem isClosed_dualFeasibleSet {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) :
    IsClosed (dualFeasibleSet (μ := μ) allowed δ) := by
  have heq : dualFeasibleSet (μ := μ) allowed δ =
      {d | IntegralFeasible allowed δ hallowed hδ d} := by
    ext d
    exact ⟨integralFeasible_of_feasible hallowed hδ d,
      feasible_of_integralFeasible hallowed hδ d⟩
  rw [heq]
  exact isClosed_integralFeasible hallowed hδ
theorem isCompact_dualFeasibleSet {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) :
    IsCompact (dualFeasibleSet (μ := μ) allowed δ) := by
  let C : ℝ := ‖Lp.const 2 μ (1 : ℝ)‖
  apply (isCompact_pi_infinite (fun _ : ℕ =>
    WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Lp ℝ 2 μ) 0 C)).of_isClosed_subset
    (isClosed_dualFeasibleSet hallowed hδ)
  intro d hd i
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  rw [← (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm.norm_map]
  exact norm_le_const_of_box (hd.box i)
end Erdos1017.ReverseAssignment
end
end
-- NormalizedAtomicFractions
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Erdos1017.MissingFlow.NormalizedAtomicFractions
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def atomSectionMass (μ : Measure Ω) (Z : Set (Ω × Ω)) (I : ℕ → Set Ω)
    (i : ℕ) (y : Ω) : ℝ :=
  μ.real (I i ∩ {x | (x, y) ∈ Z})
def remainderSectionMass (μ : Measure Ω) (Z : Set (Ω × Ω)) (I : ℕ → Set Ω)
    (y : Ω) : ℝ :=
  μ.real ((⋃ i, I i)ᶜ ∩ {x | (x, y) ∈ Z})
def allowed (μ : Measure Ω) (Z : Set (Ω × Ω)) (I : ℕ → Set Ω) (i : ℕ) : Set Ω :=
  {y | 0 < atomSectionMass μ Z I i y}
def rawFraction (μ : Measure Ω) (Z : Set (Ω × Ω)) (I : ℕ → Set Ω)
    (i : ℕ) (y : Ω) : ℝ :=
  atomSectionMass μ Z I i y / columnMass μ Z y
omit [IsFiniteMeasure μ] in
theorem rawFraction_eq_setIntegral_normalizedDensity
    (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (I : ℕ → Set Ω) (i : ℕ) (y : Ω) :
    rawFraction μ Z I i y = ∫ x in I i, normalizedDensity μ Z (x, y) ∂μ := by
  have hs : MeasurableSet {x | (x, y) ∈ Z} := measurable_prodMk_right hZ
  change rawFraction μ Z I i y =
    ∫ x in I i, {x | (x, y) ∈ Z}.indicator (fun _ => (columnMass μ Z y)⁻¹) x ∂μ
  rw [integral_indicator hs, setIntegral_const, measureReal_restrict_apply hs]
  simp only [rawFraction, atomSectionMass, smul_eq_mul, div_eq_mul_inv]
  rw [Set.inter_comm {x | (x, y) ∈ Z} (I i)]
private theorem measurable_sectionMass (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (A : Set Ω) (hA : MeasurableSet A) :
    Measurable (fun y => μ.real (A ∩ {x | (x, y) ∈ Z})) := by
  have hm := measurable_columnMass (μ := μ) ((A ×ˢ univ) ∩ Z)
    ((hA.prod MeasurableSet.univ).inter hZ)
  convert hm using 1
  funext y
  congr 1
  ext x
  simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]
private theorem measurable_atomSectionMass (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i)) (i : ℕ) :
    Measurable (atomSectionMass μ Z I i) :=
  measurable_sectionMass Z hZ (I i) (hI i)
private theorem measurable_remainderSectionMass (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i)) :
    Measurable (remainderSectionMass μ Z I) :=
  measurable_sectionMass Z hZ _ (MeasurableSet.iUnion hI).compl
private theorem measurableSet_allowed (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i)) (i : ℕ) :
    MeasurableSet (allowed μ Z I i) :=
  measurableSet_lt measurable_const (measurable_atomSectionMass Z hZ I hI i)
private theorem measurable_rawFraction (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i)) (i : ℕ) :
    Measurable (rawFraction μ Z I i) :=
  (measurable_atomSectionMass Z hZ I hI i).div (measurable_columnMass Z hZ)
private theorem rawFraction_box (Z : Set (Ω × Ω)) (I : ℕ → Set Ω) (i : ℕ) (y : Ω) :
    rawFraction μ Z I i y ∈ Icc (0 : ℝ) 1 := by
  have hN : 0 ≤ atomSectionMass μ Z I i y := measureReal_nonneg
  have hC : 0 ≤ columnMass μ Z y := measureReal_nonneg
  have hle : atomSectionMass μ Z I i y ≤ columnMass μ Z y :=
    measureReal_mono inter_subset_right
  constructor
  · exact div_nonneg hN hC
  · by_cases hz : columnMass μ Z y = 0
    · simp only [rawFraction, hz, div_zero, zero_le_one]
    · exact (div_le_one₀ (lt_of_le_of_ne hC (Ne.symm hz))).mpr hle
omit [IsFiniteMeasure μ] in
private theorem rawFraction_zero_of_notMem (Z : Set (Ω × Ω)) (I : ℕ → Set Ω)
    (i : ℕ) (y : Ω) (hy : y ∉ allowed μ Z I i) : rawFraction μ Z I i y = 0 := by
  have hN : atomSectionMass μ Z I i y = 0 :=
    le_antisymm (le_of_not_gt hy) measureReal_nonneg
  simp only [rawFraction, hN, zero_div]
private theorem rawFraction_zero_of_null (Z : Set (Ω × Ω)) (I : ℕ → Set Ω)
    (i : ℕ) (hi : μ (I i) = 0) (y : Ω) : rawFraction μ Z I i y = 0 := by
  have hle : atomSectionMass μ Z I i y ≤ μ.real (I i) :=
    measureReal_mono inter_subset_left
  have hzero : atomSectionMass μ Z I i y = 0 := by
    have hm : μ.real (I i) = 0 := by simp only [measureReal_def, hi, ENNReal.toReal_zero]
    exact le_antisymm (hm ▸ hle) measureReal_nonneg
  simp only [rawFraction, hzero, zero_div]
private theorem atomSectionMass_sum (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (hdisjoint : Pairwise (fun i j => Disjoint (I i) (I j))) (J : Finset ℕ) (y : Ω) :
    (∑ i ∈ J, atomSectionMass μ Z I i y) =
      μ.real (⋃ i ∈ J, I i ∩ {x | (x, y) ∈ Z}) := by
  apply (measureReal_biUnion_finset ?_ ?_).symm
  · intro i hi j hj hij
    exact (hdisjoint hij).mono inter_subset_left inter_subset_left
  · intro i _
    exact (hI i).inter (measurable_prodMk_right hZ)
private theorem rawFraction_partial_sum (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (hdisjoint : Pairwise (fun i j => Disjoint (I i) (I j))) (J : Finset ℕ) (y : Ω) :
    (∑ i ∈ J, rawFraction μ Z I i y) ≤ 1 := by
  have hle : (∑ i ∈ J, atomSectionMass μ Z I i y) ≤ columnMass μ Z y := by
    rw [atomSectionMass_sum Z hZ I hI hdisjoint J y]
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i, hx⟩
    rcases mem_iUnion.mp hx with ⟨_, hx⟩
    exact hx.2
  rw [show (∑ i ∈ J, rawFraction μ Z I i y) =
    (∑ i ∈ J, atomSectionMass μ Z I i y) / columnMass μ Z y by
      simp only [rawFraction, Finset.sum_div]]
  by_cases hz : columnMass μ Z y = 0
  · simp only [hz, div_zero, zero_le_one]
  · exact (div_le_one₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr hle
omit [IsFiniteMeasure μ] in
private theorem column_partition (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (hdisjoint : Pairwise (fun i j => Disjoint (I i) (I j))) (y : Ω) :
    μ {x | (x, y) ∈ Z} = μ ((⋃ i, I i)ᶜ ∩ {x | (x, y) ∈ Z}) +
      ∑' i, μ (I i ∩ {x | (x, y) ∈ Z}) := by
  let C : Set Ω := {x | (x, y) ∈ Z}
  have hC : MeasurableSet C := measurable_prodMk_right hZ
  have hparts : Pairwise (fun i j => Disjoint (I i ∩ C) (I j ∩ C)) :=
    fun _ _ hij => (hdisjoint hij).mono inter_subset_left inter_subset_left
  have hrem : Disjoint ((⋃ i, I i)ᶜ ∩ C) (⋃ i, I i ∩ C) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hx.1 (mem_iUnion.mpr ⟨i, hi.1⟩)
  have hcover : C = ((⋃ i, I i)ᶜ ∩ C) ∪ ⋃ i, I i ∩ C := by
    ext x
    constructor
    · intro hx
      by_cases hi : x ∈ ⋃ i, I i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hi
        exact Or.inr (mem_iUnion.mpr ⟨i, hi, hx⟩)
      · exact Or.inl ⟨hi, hx⟩
    · rintro (hx | hx)
      · exact hx.2
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact hi.2
  calc
    μ C = μ (((⋃ i, I i)ᶜ ∩ C) ∪ ⋃ i, I i ∩ C) := congrArg μ hcover
    _ = μ ((⋃ i, I i)ᶜ ∩ C) + μ (⋃ i, I i ∩ C) :=
      measure_union hrem (MeasurableSet.iUnion (fun i => (hI i).inter hC))
    _ = _ := by rw [measure_iUnion hparts (fun i => (hI i).inter hC)]
private theorem rawFraction_full_pattern (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (hdisjoint : Pairwise (fun i j => Disjoint (I i) (I j))) (J : Finset ℕ) (y : Ω)
    (hyH : y ∈ positiveSources μ Z)
    (hyJ : y ∈ ReverseAssignment.finitePattern (allowed μ Z I)
      (remainderSectionMass μ Z I) J) :
    (∑ i ∈ J, rawFraction μ Z I i y) = 1 := by
  change remainderSectionMass μ Z I y = 0 ∧
    ∀ i, i ∈ J ↔ 0 < atomSectionMass μ Z I i y at hyJ
  have hrem : μ ((⋃ i, I i)ᶜ ∩ {x | (x, y) ∈ Z}) = 0 := by
    calc
      _ = ENNReal.ofReal (remainderSectionMass μ Z I y) := (ofReal_measureReal).symm
      _ = 0 := by rw [hyJ.1, ENNReal.ofReal_zero]
  have hoff (i : ℕ) (hi : i ∉ J) : μ (I i ∩ {x | (x, y) ∈ Z}) = 0 := by
    have hN : atomSectionMass μ Z I i y = 0 := by
      apply le_antisymm _ measureReal_nonneg
      apply le_of_not_gt
      exact fun hpos => hi ((hyJ.2 i).mpr hpos)
    calc
      _ = ENNReal.ofReal (atomSectionMass μ Z I i y) := (ofReal_measureReal).symm
      _ = 0 := by rw [hN, ENNReal.ofReal_zero]
  have hfinite : μ {x | (x, y) ∈ Z} = ∑ i ∈ J, μ (I i ∩ {x | (x, y) ∈ Z}) := by
    rw [column_partition Z hZ I hI hdisjoint y, hrem, zero_add, tsum_eq_sum (s := J) hoff]
  have hreal : columnMass μ Z y = ∑ i ∈ J, atomSectionMass μ Z I i y := by
    have h := congrArg ENNReal.toReal hfinite
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)] at h
    exact h
  have hC : 0 < columnMass μ Z y := hyH
  calc
    _ = (∑ i ∈ J, atomSectionMass μ Z I i y) / columnMass μ Z y := by
      simp only [rawFraction, Finset.sum_div]
    _ = columnMass μ Z y / columnMass μ Z y := by rw [← hreal]
    _ = 1 := div_self hC.ne'
theorem exists_normalized_assignment (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (hdisjoint : Pairwise (fun i j => Disjoint (I i) (I j))) :
    (∀ i, MeasurableSet (allowed μ Z I i)) ∧ Measurable (remainderSectionMass μ Z I) ∧
      ∃ q : ℕ → Lp ℝ 2 (μ.restrict (positiveSources μ Z)),
        ReverseAssignment.Feasible (allowed μ Z I) (remainderSectionMass μ Z I) q ∧
        (∀ i, (q i : Ω → ℝ) =ᵐ[μ.restrict (positiveSources μ Z)] rawFraction μ Z I i) ∧
        (∀ i, μ (I i) = 0 → (q i : Ω → ℝ) =ᵐ[μ.restrict (positiveSources μ Z)] 0) := by
  have hallowed := measurableSet_allowed (μ := μ) Z hZ I hI
  have hδ := measurable_remainderSectionMass (μ := μ) Z hZ I hI
  have hmem (i : ℕ) : MemLp (rawFraction μ Z I i) 2 (μ.restrict (positiveSources μ Z)) := by
    apply MemLp.of_bound (measurable_rawFraction (μ := μ) Z hZ I hI i).aestronglyMeasurable 1
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (rawFraction_box Z I i y).1]
      exact (rawFraction_box Z I i y).2)
  let q : ℕ → Lp ℝ 2 (μ.restrict (positiveSources μ Z)) :=
    fun i => (hmem i).toLp (rawFraction μ Z I i)
  have hcoe (i : ℕ) : (q i : Ω → ℝ) =ᵐ[μ.restrict (positiveSources μ Z)]
      rawFraction μ Z I i := (hmem i).coeFn_toLp
  have hcommon : ∀ᵐ y ∂μ.restrict (positiveSources μ Z),
      ∀ i, q i y = rawFraction μ Z I i y := ae_all_iff.mpr hcoe
  have hfeasible : ReverseAssignment.Feasible (allowed μ Z I) (remainderSectionMass μ Z I) q := by
    constructor
    · intro i
      filter_upwards [hcoe i] with y hy
      rw [hy]
      exact rawFraction_box Z I i y
    · intro i
      filter_upwards [hcoe i] with y hy hnot
      rw [hy]
      exact rawFraction_zero_of_notMem Z I i y hnot
    · intro J
      filter_upwards [hcommon] with y hy
      rw [Finset.sum_congr rfl (fun i _ => hy i)]
      exact rawFraction_partial_sum Z hZ I hI hdisjoint J y
    · intro J
      have hpattern := ReverseAssignment.measurableSet_finitePattern hallowed hδ J
      have hsource : ∀ᵐ y ∂μ.restrict (positiveSources μ Z), y ∈ positiveSources μ Z :=
        ae_restrict_mem (measurableSet_positiveSources Z hZ)
      filter_upwards [ae_restrict_of_ae hcommon, ae_restrict_of_ae hsource,
        ae_restrict_mem hpattern] with y hy hyH hyJ
      rw [Finset.sum_congr rfl (fun i _ => hy i)]
      exact rawFraction_full_pattern Z hZ I hI hdisjoint J y hyH hyJ
  refine ⟨hallowed, hδ, q, hfeasible, hcoe, ?_⟩
  intro i hi
  filter_upwards [hcoe i] with y hy
  rw [hy]
  exact rawFraction_zero_of_null Z I i hi y
end Erdos1017.MissingFlow.NormalizedAtomicFractions
end
end
-- ReverseAssignmentCongruence
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.ReverseAssignment
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
private theorem feasible_of_congr {allowed allowed' : ℕ → Set Ω} {δ δ' : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ}
    (hallowed : ∀ i, ∀ᵐ x ∂μ, x ∈ allowed i ↔ x ∈ allowed' i)
    (hδ : ∀ᵐ x ∂μ, δ x = 0 ↔ δ' x = 0) (hq : Feasible allowed δ q) :
    Feasible allowed' δ' q := by
  have hcommon : ∀ᵐ x ∂μ, ∀ i, x ∈ allowed i ↔ x ∈ allowed' i :=
    ae_all_iff.mpr hallowed
  have hpattern (J : Finset ℕ) :
      finitePattern allowed δ J =ᵐ[μ] finitePattern allowed' δ' J := by
    filter_upwards [hcommon, hδ] with x hx hδx

    constructor
    · rintro ⟨hz, hJ⟩
      exact ⟨hδx.mp hz, fun i => (hJ i).trans (hx i)⟩
    · rintro ⟨hz, hJ⟩
      exact ⟨hδx.mpr hz, fun i => (hJ i).trans (hx i).symm⟩
  refine ⟨hq.box, ?_, hq.partial_sum, ?_⟩
  · intro i
    filter_upwards [hq.support i, hallowed i] with x hs hx hnot
    exact hs (fun hi => hnot (hx.mp hi))
  · intro J
    rw [← Measure.restrict_congr_set (hpattern J)]
    exact hq.full_pattern J
theorem feasible_congr {allowed allowed' : ℕ → Set Ω} {δ δ' : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ}
    (hallowed : ∀ i, ∀ᵐ x ∂μ, x ∈ allowed i ↔ x ∈ allowed' i)
    (hδ : ∀ᵐ x ∂μ, δ x = 0 ↔ δ' x = 0) :
    Feasible allowed δ q ↔ Feasible allowed' δ' q :=
  ⟨feasible_of_congr hallowed hδ,
    feasible_of_congr (fun i => (hallowed i).mono (fun _ hx => hx.symm))
      (hδ.mono (fun _ hx => hx.symm))⟩
end Erdos1017.ReverseAssignment
end
end
-- SelectedReverseAssignment
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
namespace SelectedHighLowStructure
def eligibleReverseAtom (S : SelectedHighLowStructure W m) : Set S.I :=
  {r | ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∉ S.H}
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem eligibleReverseAtom_low_or_neutral (S : SelectedHighLowStructure W m)
    (r : S.I) (hr : r ∈ S.eligibleReverseAtom) :
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.L) ∨
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) := by
  rcases S.hfiberClass r.val r.property with hH | hL | hN
  · obtain ⟨x, _, _, hxH, hxnotH⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers r.val r.property).2.1.ne'
      ((ae_restrict_mem (S.hfibers r.val r.property).1).and (hH.and hr))
    exact False.elim (hxnotH hxH)
  · exact Or.inl hL
  · exact Or.inr hN
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_high_of_not_eligibleReverseAtom (S : SelectedHighLowStructure W m)
    (r : S.I) (hr : r ∉ S.eligibleReverseAtom) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H := by
  rcases S.hfiberClass r.val r.property with hH | hL | hN
  · exact hH
  · exact False.elim (hr (hL.mono (fun _ hx hy =>
      Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hy hx)))
  · exact False.elim (hr (hN.mono (fun _ hx hy =>
      Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hy hx)))
def reverseAtomLabel (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i : ℕ) : Option S.I :=
  if h : ∃ r : S.I, e r = i ∧ r ∈ S.eligibleReverseAtom
  then some (Classical.choose h) else none
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAtomLabel_eq_some (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (r : S.I) (hr : r ∈ S.eligibleReverseAtom) :
    S.reverseAtomLabel e (e r) = some r := by
  classical
  have h : ∃ u : S.I, e u = e r ∧ u ∈ S.eligibleReverseAtom := ⟨r, rfl, hr⟩
  simp only [reverseAtomLabel, dite_eq_left h, Option.some.injEq]
  exact e.injective (Classical.choose_spec h).1
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAtomLabel_eligible (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i : ℕ) (r : S.I)
    (h : S.reverseAtomLabel e i = some r) : r ∈ S.eligibleReverseAtom := by
  classical
  by_cases hex : ∃ u : S.I, e u = i ∧ u ∈ S.eligibleReverseAtom
  · have heq : Classical.choose hex = r := by
      simpa only [reverseAtomLabel, dite_eq_left hex, Option.some.injEq] using h
    exact heq ▸ (Classical.choose_spec hex).2
  · simp only [reverseAtomLabel, dite_eq_right hex, reduceCtorEq] at h
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAtomLabel_unique (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i j : ℕ) (r : S.I)
    (hi : S.reverseAtomLabel e i = some r)
    (hj : S.reverseAtomLabel e j = some r) : i = j := by
  classical
  have hcode (k : ℕ) (hk : S.reverseAtomLabel e k = some r) : e r = k := by
    by_cases hex : ∃ u : S.I, e u = k ∧ u ∈ S.eligibleReverseAtom
    · have heq : Classical.choose hex = r := by
        simpa only [reverseAtomLabel, dite_eq_left hex, Option.some.injEq] using hk
      simpa only [heq] using (Classical.choose_spec hex).1
    · simp only [reverseAtomLabel, dite_eq_right hex, reduceCtorEq] at hk
  exact (hcode i hi).symm.trans (hcode j hj)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAtomLabel_eq_none_of_not_eligible (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (r : S.I) (hr : r ∉ S.eligibleReverseAtom) :
    S.reverseAtomLabel e (e r) = none := by
  classical
  have h : ¬∃ u : S.I, e u = e r ∧ u ∈ S.eligibleReverseAtom := by
    rintro ⟨u, hu, heligible⟩
    exact hr (e.injective hu ▸ heligible)
  simp only [reverseAtomLabel, dite_eq_right h]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAtomLabel_eq_none_of_hole (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i : ℕ) (hi : ¬∃ r : S.I, e r = i) :
    S.reverseAtomLabel e i = none := by
  classical
  have h : ¬∃ r : S.I, e r = i ∧ r ∈ S.eligibleReverseAtom := by
    rintro ⟨r, hr, _⟩
    exact hi ⟨r, hr⟩
  simp only [reverseAtomLabel, dite_eq_right h]
def reverseAllAtomFiber (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i : ℕ) : Set Ω :=
  if h : ∃ r : S.I, e r = i then {x | S.ρ x = (Classical.choose h).val} else ∅
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAllAtomFiber_code (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (r : S.I) :
    S.reverseAllAtomFiber e (e r) = {x | S.ρ x = r.val} := by
  classical
  have h : ∃ u : S.I, e u = e r := ⟨r, rfl⟩
  simp only [reverseAllAtomFiber, dite_eq_left h]
  exact congrArg (fun u : S.I => {x | S.ρ x = u.val}) (e.injective (Classical.choose_spec h))
theorem measurableSet_reverseAllAtomFiber (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i : ℕ) : MeasurableSet (S.reverseAllAtomFiber e i) := by
  classical
  unfold reverseAllAtomFiber
  split
  · let : MeasurableSpace (Lp ℝ 2 μ) := borel _
    let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
    exact S.hρ.measurable (measurableSet_singleton _)
  · exact MeasurableSet.empty
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAllAtomFiber_pairwise (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) :
    Pairwise (fun i j => Disjoint (S.reverseAllAtomFiber e i) (S.reverseAllAtomFiber e j)) := by
  classical
  intro i j hij
  by_cases hi : ∃ r : S.I, e r = i
  · by_cases hj : ∃ r : S.I, e r = j
    · have hne : Classical.choose hi ≠ Classical.choose hj := by
        intro heq
        exact hij ((Classical.choose_spec hi).symm.trans
          (heq ▸ Classical.choose_spec hj))
      have hne' : (Classical.choose hi).val ≠ (Classical.choose hj).val := by
        intro heq
        exact hne (Subtype.ext heq)
      simpa only [reverseAllAtomFiber, dite_eq_left hi, dite_eq_left hj] using
        S.hdisjoint (Classical.choose hi).property (Classical.choose hj).property hne'
    · simp only [reverseAllAtomFiber, dite_eq_left hi, dite_eq_right hj]
      exact disjoint_empty _
  · simp only [reverseAllAtomFiber, dite_eq_right hi]
    exact empty_disjoint _
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAllAtomFiber_union (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) :
    (⋃ i, S.reverseAllAtomFiber e i) = ⋃ r ∈ S.I, {x | S.ρ x = r} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases hex : ∃ r : S.I, e r = i
    · have hr : S.ρ x = (Classical.choose hex).val := by
        simpa only [reverseAllAtomFiber, dite_eq_left hex, Set.mem_ofPred_eq] using hi
      exact mem_iUnion.mpr ⟨(Classical.choose hex).val,
        mem_iUnion.mpr ⟨(Classical.choose hex).property, hr⟩⟩
    · simp only [reverseAllAtomFiber, dite_eq_right hex] at hi
      simp at hi
  · intro hx
    obtain ⟨r, hr⟩ := mem_iUnion.mp hx
    obtain ⟨hrI, hrx⟩ := mem_iUnion.mp hr
    exact mem_iUnion.mpr ⟨e ⟨r, hrI⟩, by
      rw [S.reverseAllAtomFiber_code e ⟨r, hrI⟩]
      exact hrx⟩
def reverseAtomMass (S : SelectedHighLowStructure W m)
    (label : ℕ → Option S.I) (i : ℕ) : ℝ :=
  match label i with
  | some r => μ.real {x | S.ρ x = r.val}
  | none => 0
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAtomMass_nonneg (S : SelectedHighLowStructure W m)
    (label : ℕ → Option S.I) (i : ℕ) : 0 ≤ S.reverseAtomMass label i := by
  cases h : label i with
  | none => simp only [reverseAtomMass, h, le_refl]
  | some r =>
    simp only [reverseAtomMass, h]
    exact measureReal_nonneg
theorem reverseAtomMass_summable (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) : Summable (S.reverseAtomMass (S.reverseAtomLabel e)) := by
  classical
  have hfull : Summable (fun i => μ.real (S.reverseAllAtomFiber e i)) := by
    apply ENNReal.summable_toReal
    rw [← measure_iUnion (S.reverseAllAtomFiber_pairwise e)
      (S.measurableSet_reverseAllAtomFiber e)]
    exact measure_ne_top _ _
  apply Summable.of_nonneg_of_le (S.reverseAtomMass_nonneg (S.reverseAtomLabel e))
    (fun i => ?_) hfull
  by_cases hi : ∃ r : S.I, e r = i ∧ r ∈ S.eligibleReverseAtom
  · have hAll : ∃ r : S.I, e r = i := ⟨Classical.choose hi, (Classical.choose_spec hi).1⟩
    simp only [reverseAtomMass, reverseAtomLabel, dite_eq_left hi,
      reverseAllAtomFiber, dite_eq_left hAll]
    have heq : Classical.choose hi = Classical.choose hAll :=
      e.injective ((Classical.choose_spec hi).1.trans (Classical.choose_spec hAll).symm)
    rw [heq]
  · simp only [reverseAtomMass, reverseAtomLabel, dite_eq_right hi]
    exact measureReal_nonneg
def reverseAllowed (S : SelectedHighLowStructure W m)
    (label : ℕ → Option S.I) (i : ℕ) : Set Ω :=
  match label i with
  | some r => KernelOperator.wholeFiberMissingSet S.ρ r.val
  | none => ∅
def reverseDiffuseSupply (S : SelectedHighLowStructure W m) (x : Ω) : ℝ :=
  μ.real {y | y ∈ S.D ∩ S.L ∧ (y, x) ∈ actualZeroRelation W m S.ρ}
def reverseAssignmentRelation (S : SelectedHighLowStructure W m) : Set (Ω × Ω) :=
  MissingFlow.reverseRelation (actualZeroRelation W m S.ρ)
    (adjacencyOperator W (Lp.const 2 μ (1 : ℝ)))
def reverseCellMass (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i : ℕ) (x : Ω) : ℝ :=
  μ.real {y | y ∈ S.reverseAllAtomFiber e i ∧
    (y, x) ∈ S.reverseAssignmentRelation}
theorem measurable_reverseCellMass (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i : ℕ) : Measurable (S.reverseCellMass e i) := by
  have hset : MeasurableSet
      {p : Ω × Ω | p.1 ∈ S.reverseAllAtomFiber e i ∧
        p ∈ S.reverseAssignmentRelation} :=
    ((S.measurableSet_reverseAllAtomFiber e i).preimage measurable_fst).inter
      S.measurable_oriented_relations.2
  exact (measurable_measure_prodMk_right (μ := μ) hset).ennreal_toReal
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseCellMass_code (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (r : S.I) (x : Ω) :
    S.reverseCellMass e (e r) x =
      μ.real {y | S.ρ y = r.val ∧ (y, x) ∈ S.reverseAssignmentRelation} := by
  simp only [reverseCellMass, S.reverseAllAtomFiber_code e r, Set.mem_ofPred_eq]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseFlow_eq_normalizedDensity (S : SelectedHighLowStructure W m) :
    S.reverseFlow = MissingFlow.normalizedDensity μ S.reverseAssignmentRelation := rfl
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverseAssignment_positiveSources (S : SelectedHighLowStructure W m) :
    MissingFlow.positiveSources μ S.reverseAssignmentRelation = S.H := by
  rw [reverseAssignmentRelation, MissingFlow.positiveSources_reverseRelation, ← S.hH]
theorem ae_reverse_fiber_relation_iff_missing (S : SelectedHighLowStructure W m)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r → p.2 ∈ S.H →
      (p ∈ S.reverseAssignmentRelation ↔
        p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ r) := by
  filter_upwards [S.ae_kernel_eq_fiber_row r hr, hnonneg, S.hrelation]
    with p hrow hK0 hrel hrec hsrc
  constructor
  · intro hrev
    have hZ : p ∈ actualZeroRelation W m S.ρ := hrev.1
    exact ⟨fun h => hZ.2 (hrec.trans h.symm), by rw [← hrow hrec, hZ.1]⟩
  · intro hN
    have hKzero : shiftedKernel W m p.1 p.2 = 0 :=
      le_antisymm ((hrow hrec).trans_le hN.2) hK0
    have hZ : p ∈ actualZeroRelation W m S.ρ :=
      ⟨hKzero, fun h => hN.1 (h.symm.trans hrec)⟩
    have hdegree : adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
      rcases hrel hZ with h | h
      · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hsrc h.2.1)
      · exact h.2.2
    exact ⟨hZ, hdegree⟩
theorem ae_reverseCellMass_code (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (r : S.I)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    ∀ᵐ x ∂μ.restrict S.H,
      S.reverseCellMass e (e r) x =
        if x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val
        then μ.real {y | S.ρ y = r.val} else 0 := by
  classical
  let Br := {y | S.ρ y = r.val}
  let N := KernelOperator.wholeFiberMissingSet S.ρ r.val
  have hpair := S.ae_reverse_fiber_relation_iff_missing r.val r.property hnonneg
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hpair
  have hsections := Measure.ae_ae_of_ae_prod hswap
  have hsectionsH := ae_restrict_of_ae (s := S.H) hsections
  filter_upwards [hsectionsH, ae_restrict_mem S.hpartition.1] with x hx hHx
  rw [S.reverseCellMass_code e r x]
  by_cases hN : x ∈ N
  · have heq : μ {y | S.ρ y = r.val ∧ (y, x) ∈ S.reverseAssignmentRelation} = μ Br := by
      apply measure_congr
      filter_upwards [hx] with y hy

      constructor
      · intro h
        exact h.1
      · intro hyBr
        exact ⟨hyBr, (hy hyBr hHx).mpr hN⟩
    change (μ {y | S.ρ y = r.val ∧ (y, x) ∈ S.reverseAssignmentRelation}).toReal = _
    rw [heq, ite_eq_left hN]
    rfl
  · have hzero : μ {y | S.ρ y = r.val ∧ (y, x) ∈ S.reverseAssignmentRelation} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hx] with y hy hz
      exact hN ((hy hz.1 hHx).mp hz.2)
    change (μ {y | S.ρ y = r.val ∧ (y, x) ∈ S.reverseAssignmentRelation}).toReal = _
    rw [hzero, ite_eq_right hN]
    simp
theorem ae_reverseCellMass_code_pos_iff_missing (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (r : S.I)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    ∀ᵐ x ∂μ.restrict S.H,
      0 < S.reverseCellMass e (e r) x ↔
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val := by
  have hBrpos : 0 < μ.real {y | S.ρ y = r.val} :=
    ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top _ _)
  filter_upwards [S.ae_reverseCellMass_code e r hnonneg] with x hx
  rw [hx]
  by_cases hN : x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val
  · simp only [ite_eq_left hN, hBrpos]
    exact ⟨fun _ => hN, fun _ => trivial⟩
  · simp only [ite_eq_right hN, lt_irrefl, false_iff]
    exact hN
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_reverseCellMass_zero_of_not_eligible (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (r : S.I) (hr : r ∉ S.eligibleReverseAtom) :
    ∀ᵐ x ∂μ.restrict S.H, S.reverseCellMass e (e r) x = 0 := by
  let Br := {y | S.ρ y = r.val}
  have hHigh := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp
    (S.ae_high_of_not_eligibleReverseAtom r hr)
  have hLow : ∀ᵐ p ∂μ.prod μ, p ∈ S.reverseAssignmentRelation → p.1 ∈ S.L := by
    filter_upwards [S.hrelation] with p hp hR
    rcases hp hR.1 with h | h
    · exact False.elim ((not_lt_of_ge h.2.2.le) hR.2)
    · exact h.2.1
  have hno : ∀ᵐ p ∂μ.prod μ,
      ¬(S.ρ p.1 = r.val ∧ p ∈ S.reverseAssignmentRelation) := by
    filter_upwards [hLow, Measure.quasiMeasurePreserving_fst.ae hHigh]
      with p hL hH hp
    exact Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hH hp.1) (hL hp.2)
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hno
  have hsections := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [ae_restrict_of_ae hsections] with x hx
  rw [S.reverseCellMass_code e r x]
  have hzero : μ {y | S.ρ y = r.val ∧ (y, x) ∈ S.reverseAssignmentRelation} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hx] with y hy hmem
    exact hy hmem
  change (μ {y | S.ρ y = r.val ∧ (y, x) ∈ S.reverseAssignmentRelation}).toReal = 0
  rw [hzero]
  simp
theorem ae_reverseAllowed_iff_cellMass_pos (S : SelectedHighLowStructure W m)
    {d c : ℝ}
    (hW : FullStationaryClass d c W m) (e : S.I ↪ ℕ) (i : ℕ) :
    ∀ᵐ x ∂μ.restrict S.H,
      x ∈ S.reverseAllowed (S.reverseAtomLabel e) i ↔
        0 < S.reverseCellMass e i x := by
  classical
  by_cases hi : ∃ r : S.I, e r = i
  · let r := Classical.choose hi
    have hr : e r = i := Classical.choose_spec hi
    rw [← hr]
    by_cases hactive : r ∈ S.eligibleReverseAtom
    · have hlabel := S.reverseAtomLabel_eq_some e r hactive
      filter_upwards [S.ae_reverseCellMass_code_pos_iff_missing e r
        (hW.moment_mem.mono fun _ hp => hp.1)] with x hx
      simpa only [reverseAllowed, hlabel] using hx.symm
    · have hlabel := S.reverseAtomLabel_eq_none_of_not_eligible e r hactive
      filter_upwards [S.ae_reverseCellMass_zero_of_not_eligible e r hactive]
        with x hx
      simp [reverseAllowed, hlabel, hx]
  · have hlabel := S.reverseAtomLabel_eq_none_of_hole e i hi
    have hzero (x : Ω) : S.reverseCellMass e i x = 0 := by
      simp [reverseCellMass, reverseAllAtomFiber, hi]
    exact Eventually.of_forall (fun x => by
      simp [reverseAllowed, hlabel, hzero x])
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_reverseRawDiffuse_eq_reverseDiffuseSupply (S : SelectedHighLowStructure W m) :
    ∀ᵐ x ∂μ.restrict S.H,
      μ.real {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} =
        S.reverseDiffuseSupply x := by
  let Z := actualZeroRelation W m S.ρ
  let g : Ω → ℝ := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hrel : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (y, x) ∈ Z → (y ∈ S.H ∧ x ∈ S.L ∧ g x < g y) ∨
        (x ∈ S.H ∧ y ∈ S.L ∧ g y < g x) := by
    simpa only [Prod.swap, Prod.fst_swap, Prod.snd_swap] using
      (Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae S.hrelation))
  filter_upwards [ae_restrict_mem S.hpartition.1, ae_restrict_of_ae hrel]
    with x hxH hrelx
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hrelx] with y hy

  change (y ∈ S.D ∧ (y, x) ∈ Z ∧ g y < g x) ↔
    (y ∈ S.D ∩ S.L ∧ (y, x) ∈ Z)
  constructor
  · rintro ⟨hyD, hyZ, hylt⟩
    rcases hy hyZ with h | h
    · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hxH h.2.1)
    · exact ⟨⟨hyD, h.2.1⟩, hyZ⟩
  · rintro ⟨⟨hyD, hyL⟩, hyZ⟩
    rcases hy hyZ with h | h
    · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hxH h.2.1)
    · exact ⟨hyD, hyZ, h.2.2⟩
def reverseAtomicReceipt (S : SelectedHighLowStructure W m)
    (label : ℕ → Option S.I) (i : ℕ) (x : Ω) : ℝ :=
  match label i with
  | some r => ∫ y in {y | S.ρ y = r.val}, S.reverseFlow (y, x) ∂μ
  | none => 0
theorem ae_reverse_rawFraction_eq_atomicReceipt (S : SelectedHighLowStructure W m)
    (e : S.I ↪ ℕ) (i : ℕ) :
    MissingFlow.NormalizedAtomicFractions.rawFraction μ
      S.reverseAssignmentRelation (S.reverseAllAtomFiber e) i =ᵐ[μ.restrict S.H]
        S.reverseAtomicReceipt (S.reverseAtomLabel e) i := by
  classical
  let Z := S.reverseAssignmentRelation
  let I := S.reverseAllAtomFiber e
  by_cases hi : ∃ r : S.I, e r = i
  · let r := Classical.choose hi
    have hr : e r = i := Classical.choose_spec hi
    rw [← hr]
    by_cases hactive : r ∈ S.eligibleReverseAtom
    · have hlabel := S.reverseAtomLabel_eq_some e r hactive
      exact Eventually.of_forall (fun x => by
        rw [MissingFlow.NormalizedAtomicFractions.rawFraction_eq_setIntegral_normalizedDensity
          Z S.measurable_oriented_relations.2 I (e r) x]
        simp only [reverseAtomicReceipt, hlabel, S.reverseFlow_eq_normalizedDensity]
        change (∫ y in S.reverseAllAtomFiber e (e r),
          MissingFlow.normalizedDensity μ S.reverseAssignmentRelation (y, x) ∂μ) = _
        rw [S.reverseAllAtomFiber_code e r])
    · have hlabel := S.reverseAtomLabel_eq_none_of_not_eligible e r hactive
      filter_upwards [S.ae_reverseCellMass_zero_of_not_eligible e r hactive]
        with x hx
      simp only [reverseAtomicReceipt, hlabel]
      change MissingFlow.NormalizedAtomicFractions.rawFraction μ Z I (e r) x = 0
      have hN : MissingFlow.NormalizedAtomicFractions.atomSectionMass μ Z I (e r) x = 0 := by
        simpa only [reverseCellMass, MissingFlow.NormalizedAtomicFractions.atomSectionMass,
          Set.inter_def, Set.mem_ofPred_eq] using hx
      simp only [MissingFlow.NormalizedAtomicFractions.rawFraction, hN, zero_div]
  · have hlabel := S.reverseAtomLabel_eq_none_of_hole e i hi
    exact Eventually.of_forall (fun x => by
      simp only [reverseAtomicReceipt, hlabel]
      simp [MissingFlow.NormalizedAtomicFractions.rawFraction,
        MissingFlow.NormalizedAtomicFractions.atomSectionMass,
        reverseAllAtomFiber, hi])
theorem measurable_reverseDiffuseSupply (S : SelectedHighLowStructure W m) :
    Measurable S.reverseDiffuseSupply := by
  have hset : MeasurableSet
      {p : Ω × Ω | p.1 ∈ S.D ∩ S.L ∧ p ∈ actualZeroRelation W m S.ρ} :=
    ((S.hD.inter S.hpartition.2.1).preimage measurable_fst).inter
      (measurableSet_actualZeroRelation W m S.ρ S.hρ)
  exact (measurable_measure_prodMk_right (μ := μ) hset).ennreal_toReal
theorem measurableSet_reverseAllowed (S : SelectedHighLowStructure W m)
    (label : ℕ → Option S.I) (i : ℕ) :
    MeasurableSet (S.reverseAllowed label i) := by
  cases h : label i with
  | none =>
    simp only [reverseAllowed, h]
    exact MeasurableSet.empty
  | some r =>
    simpa only [reverseAllowed, h] using
      KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r.val
structure ReverseAssignmentData (S : SelectedHighLowStructure W m) where
  code : S.I ↪ ℕ
  label : ℕ → Option S.I
  hlabel : label = S.reverseAtomLabel code
  label_unique : ∀ i j r, label i = some r → label j = some r → i = j
  label_eligible : ∀ i r, label i = some r → r ∈ S.eligibleReverseAtom
  label_exhaustive : ∀ r ∈ S.eligibleReverseAtom, ∃ i, label i = some r
  a : ℕ → ℝ
  allowed : ℕ → Set Ω
  δ : Ω → ℝ
  q0 : ℕ → Lp ℝ 2 (μ.restrict S.H)
  ha : a = S.reverseAtomMass label
  hallowed : allowed = S.reverseAllowed label
  hδ : δ = S.reverseDiffuseSupply
  hq0 : ∀ i, q0 i =ᵐ[μ.restrict S.H] S.reverseAtomicReceipt label i
  hmeasurableAllowed : ∀ i, MeasurableSet (allowed i)
  hmeasurableδ : Measurable δ
  hmassNonneg : ∀ i, 0 ≤ a i
  hmassSummable : Summable a
  feasible : ReverseAssignment.Feasible allowed δ q0
theorem exists_reverseAssignmentData (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    Nonempty S.ReverseAssignmentData := by
  classical
  let : Countable S.I := S.hI.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S.I
  let e : S.I ↪ ℕ := ⟨f, hf⟩
  let Z := S.reverseAssignmentRelation
  let I := S.reverseAllAtomFiber e
  have hZ : MeasurableSet Z := S.measurable_oriented_relations.2
  have hI : ∀ i, MeasurableSet (I i) := S.measurableSet_reverseAllAtomFiber e
  have hdisjoint : Pairwise (fun i j => Disjoint (I i) (I j)) :=
    S.reverseAllAtomFiber_pairwise e
  have hsource : MissingFlow.positiveSources μ Z = S.H :=
    S.reverseAssignment_positiveSources
  have hbase := MissingFlow.NormalizedAtomicFractions.exists_normalized_assignment (μ := μ)
    Z hZ I hI hdisjoint
  rw [hsource] at hbase
  obtain ⟨_, _, q, hq, hqRaw, _⟩ := hbase
  let label := S.reverseAtomLabel e
  let allowed := S.reverseAllowed label
  let δ := S.reverseDiffuseSupply
  have hAllowed : ∀ i, ∀ᵐ x ∂μ.restrict S.H,
      x ∈ MissingFlow.NormalizedAtomicFractions.allowed μ Z I i ↔ x ∈ allowed i := by
    intro i
    have h := S.ae_reverseAllowed_iff_cellMass_pos hW e i
    filter_upwards [h] with x hx
    exact hx.symm
  have hD : (⋃ i, I i)ᶜ = S.D := by
    dsimp only [I]
    rw [S.reverseAllAtomFiber_union e]
    exact S.hDeq.symm
  have hRawDiffuse : ∀ᵐ x ∂μ.restrict S.H,
      MissingFlow.NormalizedAtomicFractions.remainderSectionMass μ Z I x = δ x := by
    filter_upwards [S.ae_reverseRawDiffuse_eq_reverseDiffuseSupply] with x hx
    change μ.real (((⋃ i, I i)ᶜ) ∩ {y | (y, x) ∈ Z}) = δ x
    rw [hD]
    exact hx
  have hδzero : ∀ᵐ x ∂μ.restrict S.H,
      MissingFlow.NormalizedAtomicFractions.remainderSectionMass μ Z I x = 0 ↔ δ x = 0 :=
    hRawDiffuse.mono (fun _ hx => by rw [hx])
  have hfeasible : ReverseAssignment.Feasible allowed δ q :=
    (ReverseAssignment.feasible_congr hAllowed hδzero).mp hq
  refine ⟨{
    code := e
    label := label
    hlabel := rfl
    label_unique := S.reverseAtomLabel_unique e
    label_eligible := S.reverseAtomLabel_eligible e
    label_exhaustive := fun r hr => ⟨e r, S.reverseAtomLabel_eq_some e r hr⟩
    a := S.reverseAtomMass label
    allowed := allowed
    δ := δ
    q0 := q
    ha := rfl
    hallowed := rfl
    hδ := rfl
    hq0 := ?_
    hmeasurableAllowed := S.measurableSet_reverseAllowed label
    hmeasurableδ := S.measurable_reverseDiffuseSupply
    hmassNonneg := S.reverseAtomMass_nonneg label
    hmassSummable := S.reverseAtomMass_summable e
    feasible := hfeasible
  }⟩
  intro i
  exact (hqRaw i).trans (S.ae_reverse_rawFraction_eq_atomicReceipt e i)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem exists_eligibleReverseAtom (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ r : S.I, r ∈ S.eligibleReverseAtom := by
  classical
  let : Countable S.I := S.hI.to_subtype
  let ν := missingFlowEndpointLaw μ S.reverseFlow
  have : IsProbabilityMeasure ν := S.endpoint_probabilities.2
  have hprofile : 1 - 2 * density S.reverseEndpoint =
      ∑' r : S.I, (MultipartiteClassMasses.classMass ν S.collapsedPartLabel r) ^ 2 := by
    apply MultipartiteClassMasses.one_sub_two_density_eq_tsum_classMass_sq
      S.reverseEndpoint S.collapsedPartLabel S.measurable_collapsedPartLabel
    filter_upwards [(S.endpoint_collapsed_support hW hd hgap).2] with p hp
    by_cases h : S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨
        S.collapsedPartLabel p.1 = none
    · simpa only [h, ↓reduceIte] using hp
    · simpa only [h, ↓reduceIte] using hp
  have hpositive : 0 < ∑' r : S.I,
      (MultipartiteClassMasses.classMass ν S.collapsedPartLabel r) ^ 2 := by
    rw [← hprofile]
    have hdR := (S.endpoint_densities_strict hW hd hgap).2
    have hdHalf := hd.2
    linarith
  have hexists : ∃ r : S.I,
      0 < MultipartiteClassMasses.classMass ν S.collapsedPartLabel r := by
    by_contra h
    have hzero : ∀ r : S.I, MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = 0 :=
      fun r => le_antisymm (le_of_not_gt (fun hr => h ⟨r, hr⟩))
        (MultipartiteClassMasses.classMass_nonneg ν S.collapsedPartLabel r)
    simp [hzero] at hpositive
  obtain ⟨r, hr⟩ := hexists
  rcases S.hfiberClass r.val r.property with hH | hL | hN
  · have hnot : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∉ S.half false := by
      filter_upwards [hH] with x hx hhalf
      change x ∈ S.L ∪ S.N at hhalf
      rcases hhalf with hLow | hNeutral
      · exact Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hLow
      · exact Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hx hNeutral
    have hzero : (μ.restrict (S.half false)) {x | S.ρ x = r.val} = 0 := by
      rw [Measure.restrict_apply (S.hfibers r.val r.property).1,
        Set.inter_comm, ← Measure.restrict_apply (S.measurableSet_half false)]
      exact measure_eq_zero_iff_ae_notMem.mpr hnot
    have hνzero : ν {x | S.ρ x = r.val} = 0 := S.endpoint_laws_ac_halves.2 hzero
    have hcmzero : MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = 0 := by
      have hfiber : S.collapsedPartLabel ⁻¹' {some r} = {x | S.ρ x = r.val} := by
        ext x
        change (if h : S.ρ x ∈ S.I then some ⟨S.ρ x, h⟩ else none) = some r ↔
          S.ρ x = r.val
        by_cases hx : S.ρ x ∈ S.I
        · simp only [hx, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff]
        · simp only [hx, ↓reduceDIte, reduceCtorEq, false_iff]
          exact fun he => hx (he ▸ r.property)
      rw [MultipartiteClassMasses.classMass, hfiber]
      exact congrArg ENNReal.toReal hνzero
    exact False.elim ((ne_of_gt hr) hcmzero)
  · exact ⟨r, hL.mono (fun _ hx hy =>
      Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hy hx)⟩
  · exact ⟨r, hN.mono (fun _ hx hy =>
      Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hy hx)⟩
theorem ReverseAssignmentData.exists_positive_mass
    (S : SelectedHighLowStructure W m) (A : S.ReverseAssignmentData)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ i, 0 < A.a i := by
  obtain ⟨r, hr⟩ := S.exists_eligibleReverseAtom hW hd hgap
  obtain ⟨i, hi⟩ := A.label_exhaustive r hr
  refine ⟨i, ?_⟩
  rw [A.ha]
  simp only [reverseAtomMass, hi]
  exact ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top _ _)
end SelectedHighLowStructure
end Erdos1017.CappedModel
end
end
-- FullReverseFlowClass
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
structure IsFullReverseFlow (S : SelectedHighLowStructure W m) (q : Ω × Ω → ℝ) : Prop where
  integrable : Integrable q (μ.prod μ)
  nonnegative : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p
  supply : MissingFlow.supply μ q =ᵐ[μ] S.H.indicator (fun _ => 1)
  support : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 →
    p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.L ∧ p.2 ∈ S.H
namespace IsFullReverseFlow
variable {S : SelectedHighLowStructure W m} {q r : Ω × Ω → ℝ}
theorem supply_le_one (hq : S.IsFullReverseFlow q) :
    ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1 := by
  filter_upwards [hq.supply] with x hx
  rw [hx]
  by_cases h : x ∈ S.H
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    exact zero_le_one
theorem integral_eq_high_mass (hq : S.IsFullReverseFlow q) :
    (∫ p, q p ∂μ.prod μ) = μ.real S.H := by
  rw [← (MissingFlow.integral_marginals hq.integrable).2, integral_congr_ae hq.supply,
    integral_indicator S.hpartition.1, setIntegral_const, smul_eq_mul, mul_one]
theorem oriented_support (hq : S.IsFullReverseFlow q) :
    ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
  filter_upwards [hq.support, S.hrelation] with p hp hr hne
  obtain ⟨hZ, hL, _⟩ := hp hne
  refine ⟨hZ.1, ?_⟩
  rcases hr hZ with h | h
  · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 h.1 hL)
  · exact h.2.2
theorem receipt_zero_off_low (hq : S.IsFullReverseFlow q) :
    ∀ᵐ x ∂μ, x ∉ S.L → MissingFlow.receipt μ q x = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hq.support] with x hx hnot
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with y hy
  by_contra hne
  exact hnot (hy hne).2.1
theorem endpoint_removes_high (hq : S.IsFullReverseFlow q) :
    ∀ᵐ x ∂μ, x ∈ S.H → 1 + MissingFlow.direction μ q x = 0 := by
  filter_upwards [hq.supply, hq.receipt_zero_off_low] with x hs hr hx
  have hxH : x ∉ S.L := fun h => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx h
  change 1 + (MissingFlow.receipt μ q x - MissingFlow.supply μ q x) = 0
  rw [hr hxH, hs, indicator_of_mem hx]
  ring
theorem endpoint_weight_zero_off_half (hq : S.IsFullReverseFlow q) :
    ∀ᵐ x ∂μ, x ∉ S.half false →
      integrableTiltWeight (MissingFlow.direction μ q) 1 x = 0 := by
  filter_upwards [hq.endpoint_removes_high] with x hx hnot
  have hxL : x ∈ S.H := by
    have hc : x ∈ S.H ∪ S.L ∪ S.N := by rw [S.hpartition.2.2.2.1]; exact mem_univ x
    rcases hc with (hH | hL) | hN
    · exact hH
    · exact False.elim (hnot (Or.inl hL))
    · exact False.elim (hnot (Or.inr hN))
  simpa only [integrableTiltWeight, one_mul] using hx hxL
theorem endpointLaw_ac_half (hq : S.IsFullReverseFlow q) :
    missingFlowEndpointLaw μ q ≪ μ.restrict (S.half false) :=
  weightedMeasure_ac_restrict_of_ae_zero _ _ (S.measurableSet_half false)
    hq.endpoint_weight_zero_off_half
def endpoint (hq : S.IsFullReverseFlow q) : Model Ω (missingFlowEndpointLaw μ q) :=
  missingFlowEndpoint W q hq.integrable hq.nonnegative hq.supply_le_one
theorem endpoint_probability (hq : S.IsFullReverseFlow q) :
    IsProbabilityMeasure (missingFlowEndpointLaw μ q) :=
  missingFlowEndpoint_probability q hq.integrable hq.nonnegative hq.supply_le_one
theorem endpoint_fullFeasible (hq : S.IsFullReverseFlow q) (hW : FullFeasible W) :
    FullFeasible hq.endpoint :=
  fullFeasible_missingFlowEndpoint W hW q hq.integrable hq.nonnegative hq.supply_le_one
theorem convex (hq : S.IsFullReverseFlow q) (hr : S.IsFullReverseFlow r)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.IsFullReverseFlow (fun p => (1 - θ) * q p + θ * r p) := by
  refine ⟨(hq.integrable.const_mul _).add (hr.integrable.const_mul _), ?_, ?_, ?_⟩
  · filter_upwards [hq.nonnegative, hr.nonnegative] with p hp hpr
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hp) (mul_nonneg hθ.1 hpr)
  · filter_upwards [hq.integrable.prod_left_ae, hr.integrable.prod_left_ae,
      hq.supply, hr.supply] with x hqx hrx hqs hrs
    change (∫ y, (1 - θ) * q (y, x) + θ * r (y, x) ∂μ) = _
    rw [integral_add (hqx.const_mul _) (hrx.const_mul _), integral_const_mul, integral_const_mul]
    change (1 - θ) * MissingFlow.supply μ q x + θ * MissingFlow.supply μ r x = _
    rw [hqs, hrs]
    ring
  · filter_upwards [hq.support, hr.support] with p hp hpr hne
    by_cases hqz : q p = 0
    · have hrz : r p ≠ 0 := by intro hz; apply hne; rw [hqz, hz]; ring
      exact hpr hrz
    · exact hp hqz
theorem direction_affine (hq : S.IsFullReverseFlow q) (hr : S.IsFullReverseFlow r) (θ : ℝ) :
    MissingFlow.direction μ (fun p => (1 - θ) * q p + θ * r p) =ᵐ[μ]
      fun x => (1 - θ) * MissingFlow.direction μ q x + θ * MissingFlow.direction μ r x := by
  filter_upwards [hq.integrable.prod_right_ae, hr.integrable.prod_right_ae,
    hq.integrable.prod_left_ae, hr.integrable.prod_left_ae] with x hqx hrx hqy hry
  dsimp only [MissingFlow.direction, MissingFlow.receipt, MissingFlow.supply]
  rw [integral_add (hqx.const_mul _) (hrx.const_mul _),
    integral_add (hqy.const_mul _) (hry.const_mul _)]
  simp only [integral_const_mul]
  ring
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem integral_pos (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < ∫ p, q p ∂μ.prod μ := by
  rw [hq.integral_eq_high_mass]
  exact ENNReal.toReal_pos (S.high_low_mass_pos hW hd hgap).1.ne' (measure_ne_top _ _)
theorem endpoint_collapsed_support (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      hq.endpoint.moment CappedColor.adjacency p =
        if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
        then 1 else 0 := by
  let := hq.endpoint_probability
  exact (hq.endpointLaw_ac_half.prod hq.endpointLaw_ac_half).ae_le
    (S.ae_collapsed_half_support hW hd hgap false)
theorem endpoint_collapsed_color_support (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔
        S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none := by
  let := hq.endpoint_probability
  exact S.ae_collapsed_color_support_of_half_ac hW hd hgap false hq.endpointLaw_ac_half
theorem endpoint_partition_support (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔
        S.atomicDustPartLabel p.1 ≠ S.atomicDustPartLabel p.2 := by
  let := hq.endpoint_probability
  exact S.ae_atomicDust_color_support_of_half_ac hW hd hgap false hq.endpointLaw_ac_half
theorem endpoint_density_lt (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    density hq.endpoint < d :=
  hW.reverse_missing_flow_endpoint_density_lt_of_partition_support hd hgap q
    hq.integrable hq.nonnegative (hq.integral_pos hW hd hgap) hq.supply_le_one hq.oriented_support
    S.atomicDustPartLabel (hq.endpoint_partition_support hW hd hgap)
theorem energy_nonnegative (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) :=
  hW.reverse_missing_flow_energy_nonnegative hd hgap q hq.integrable hq.nonnegative hq.oriented_support
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem endpoint_budget (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    (2 * (c - m * d) + m) +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) =
      2 * objective hq.endpoint + m * (1 - 2 * density hq.endpoint) :=
  hW.missing_flow_endpoint_budget q hq.integrable hq.nonnegative hq.supply_le_one
end IsFullReverseFlow
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem reverseFlow_isFullReverseFlow (S : SelectedHighLowStructure W m) :
    S.IsFullReverseFlow S.reverseFlow :=
  ⟨S.integrable_flows.2, Eventually.of_forall (fun p => (S.flows_nonnegative p).2),
    Eventually.of_forall (congrFun S.reverse_supply), S.reverse_class_support⟩
theorem exists_fullReverseFlow (S : SelectedHighLowStructure W m) :
    ∃ q, S.IsFullReverseFlow q := ⟨S.reverseFlow, S.reverseFlow_isFullReverseFlow⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- FullReversePlateau
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def reverseClassMass (S : SelectedHighLowStructure W m) (q : Ω × Ω → ℝ) (i : S.I) : ℝ :=
  (missingFlowEndpointLaw μ q).real (S.collapsedPartLabel ⁻¹' {some i})
namespace IsFullReverseFlow
variable {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem classMass_properties (hq : S.IsFullReverseFlow q) :
    (∀ i, S.reverseClassMass q i ∈ Icc (0 : ℝ) 1) ∧
      Summable (S.reverseClassMass q) ∧ (∑' i, S.reverseClassMass q i) ≤ 1 := by
  let := hq.endpoint_probability
  let : Countable S.I := S.hI.to_subtype
  exact ⟨fun i => ⟨MultipartiteClassMasses.classMass_nonneg _ _ i,
      MultipartiteClassMasses.classMass_le_one _ i⟩,
    MultipartiteClassMasses.classMass_summable _ S.measurable_collapsedPartLabel,
    MultipartiteClassMasses.tsum_classMass_le_one _ S.measurable_collapsedPartLabel⟩
theorem classMass_sq_summable (hq : S.IsFullReverseFlow q) :
    Summable (fun i => (S.reverseClassMass q i) ^ 2) := by
  let := hq.endpoint_probability
  let : Countable S.I := S.hI.to_subtype
  exact MultipartiteClassMasses.classMass_sq_summable _ S.measurable_collapsedPartLabel
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem missing_density_eq_classMass_sq (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    1 - 2 * density hq.endpoint = ∑' i, (S.reverseClassMass q i) ^ 2 := by
  let := hq.endpoint_probability
  let : Countable S.I := S.hI.to_subtype
  apply MultipartiteClassMasses.one_sub_two_density_eq_tsum_classMass_sq
    hq.endpoint S.collapsedPartLabel S.measurable_collapsedPartLabel
  filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
  split_ifs at hp ⊢ <;> exact hp
theorem objective_le_mass_bound_sq (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (t : ℝ) (hbound : ∀ i, S.reverseClassMass q i ≤ t) : objective hq.endpoint ≤ t ^ 2 := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  apply MultipartiteClassMasses.objective_le_class_bound_sq hq.endpoint (hq.endpoint_fullFeasible hW.full)
    S.collapsedPartLabel S.measurable_collapsedPartLabel
  · filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
    split_ifs at hp ⊢ <;> exact hp
  · exact hbound
theorem plateau_mass_bounds (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (P : Finset S.I) (t : ℝ) (hplateau : ∀ i ∈ P, S.reverseClassMass q i = t) :
    (P.card : ℝ) * t ≤ 1 ∧ (P.card : ℝ) * t ^ 2 ≤ 1 - 2 * density hq.endpoint := by
  have hsum : (∑ i ∈ P, S.reverseClassMass q i) = (P.card : ℝ) * t := by
    calc
      _ = ∑ _i ∈ P, t := Finset.sum_congr rfl hplateau
      _ = _ := by simp
  have hsq : (∑ i ∈ P, (S.reverseClassMass q i) ^ 2) = (P.card : ℝ) * t ^ 2 := by
    calc
      _ = ∑ _i ∈ P, t ^ 2 := Finset.sum_congr rfl (fun i hi => congrArg (fun x : ℝ => x ^ 2) (hplateau i hi))
      _ = _ := by simp
  refine ⟨?_, ?_⟩
  · rw [← hsum]
    exact (hq.classMass_properties.2.1.sum_le_tsum P
      (fun i _ => (hq.classMass_properties.1 i).1)).trans hq.classMass_properties.2.2
  · rw [hq.missing_density_eq_classMass_sq hW hd hgap, ← hsq]
    exact hq.classMass_sq_summable.sum_le_tsum P (fun i _ => sq_nonneg _)
theorem plateau_budget (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (P : Finset S.I) (t : ℝ) (hbound : ∀ i, S.reverseClassMass q i ≤ t)
    (hplateau : ∀ i ∈ P, S.reverseClassMass q i = t) :
    (2 * (c - m * d) + m) +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) ≤
      2 * t ^ 2 + m * (1 - 2 * density hq.endpoint) ∧
      2 * t ^ 2 + m * (1 - 2 * density hq.endpoint) ≤ (2 + m * P.card) * t ^ 2 := by
  have hcost := hq.objective_le_mass_bound_sq hW hd hgap t hbound
  have hbudget := hq.endpoint_budget hW
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hsq := (hq.plateau_mass_bounds hW hd hgap P t hplateau).2
  refine ⟨by linarith, ?_⟩
  have hmul := mul_le_mul_of_nonpos_left hsq hm.le
  nlinarith
theorem plateau_card_lt_two_div_neg_multiplier (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (P : Finset S.I) (t : ℝ) (ht : 0 < t)
    (hbound : ∀ i, S.reverseClassMass q i ≤ t)
    (hplateau : ∀ i ∈ P, S.reverseClassMass q i = t) :
    (P.card : ℝ) < 2 / (-m) := by
  have hs := hW.strict_gap_structure hd hgap
  have hE := hq.energy_nonnegative hW hd hgap
  have hb := hq.plateau_budget hW hd hgap P t hbound hplateau
  have hprod : 0 < (2 + m * P.card) * t ^ 2 := lt_of_lt_of_le
    (lt_of_lt_of_le hs.gamma_pos (le_add_of_nonneg_right hE)) (hb.1.trans hb.2)
  have hcoef : 0 < 2 + m * P.card := (mul_pos_iff.mp hprod).elim And.left
    (fun h => False.elim ((not_lt_of_ge (sq_pos_of_pos ht).le) h.2))
  apply (lt_div_iff₀ (neg_pos.mpr hs.multiplier_neg)).mpr
  nlinarith
theorem endpoint_credit (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (t : ℝ) (hbound : ∀ i, S.reverseClassMass q i ≤ t) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) ∧
      density hq.endpoint < d ∧
      c + KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) / 2 +
          (-m) * (d - density hq.endpoint) ≤ t ^ 2 ∧ c < t ^ 2 := by
  have hE := hq.energy_nonnegative hW hd hgap
  have hdend := hq.endpoint_density_lt hW hd hgap
  have hcost := hq.objective_le_mass_bound_sq hW hd hgap t hbound
  have hbudget := hq.endpoint_budget hW
  have hcredit : 0 < (-m) * (d - density hq.endpoint) :=
    mul_pos (neg_pos.mpr (hW.strict_gap_structure hd hgap).multiplier_neg) (sub_pos.mpr hdend)
  refine ⟨hE, hdend, ?_, ?_⟩ <;> nlinarith
theorem plateau_card_le_two_of_neg_multiplier_ge_two_thirds (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (P : Finset S.I) (t : ℝ) (ht : 0 < t)
    (hbound : ∀ i, S.reverseClassMass q i ≤ t)
    (hplateau : ∀ i ∈ P, S.reverseClassMass q i = t)
    (hslope : (2 / 3 : ℝ) ≤ -m) : P.card ≤ 2 := by
  have hcard := hq.plateau_card_lt_two_div_neg_multiplier hW hd hgap P t ht hbound hplateau
  have hm := neg_pos.mpr (hW.strict_gap_structure hd hgap).multiplier_neg
  have hmul := (lt_div_iff₀ hm).mp hcard
  by_contra hn
  have hn' : (3 : ℝ) ≤ P.card := by exact_mod_cast (show 3 ≤ P.card by omega)
  have hmono := mul_le_mul_of_nonneg_left hslope (show (0 : ℝ) ≤ P.card by positivity)
  nlinarith
theorem plateau_card_le_two_of_half_lt_neg_multiplier (hq : S.IsFullReverseFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (P : Finset S.I) (t : ℝ) (ht : 0 < t)
    (hbound : ∀ i, S.reverseClassMass q i ≤ t)
    (hplateau : ∀ i ∈ P, S.reverseClassMass q i = t)
    (hslope : (1 / 2 : ℝ) < -m) (hmissing : (1 / 12 : ℝ) < 1 / 2 - d) :
    P.card ≤ 2 := by
  by_cases hlarge : (2 / 3 : ℝ) ≤ -m
  · exact hq.plateau_card_le_two_of_neg_multiplier_ge_two_thirds hW hd hgap P t ht hbound hplateau hlarge
  have hsmall : -m < 2 / 3 := lt_of_not_ge hlarge
  have hc : 1 / 2 - d < c :=
    (Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩).trans_lt hgap
  have hprod := mul_lt_mul_of_pos_right (show (1 / 3 : ℝ) < 1 + m by linarith)
    (show 0 < 1 / 2 - d by linarith)
  have hprod' := mul_lt_mul_of_pos_left hmissing (show (0 : ℝ) < 1 / 3 by norm_num)
  have hgamma : (1 / 18 : ℝ) < 2 * (c - m * d) + m := by nlinarith
  by_contra hn
  have hn' : (3 : ℝ) ≤ P.card := by exact_mod_cast (show 3 ≤ P.card by omega)
  have hmass := (hq.plateau_mass_bounds hW hd hgap P t hplateau).1
  have htbound : t ≤ 1 / 3 := by nlinarith
  have hsq : t ^ 2 ≤ 1 / 9 := by nlinarith
  have hb := hq.plateau_budget hW hd hgap P t hbound hplateau
  have hE := hq.energy_nonnegative hW hd hgap
  have hcoeff : 2 + m * P.card ≤ 2 + 3 * m := by
    nlinarith [mul_le_mul_of_nonpos_left hn' (by linarith : m ≤ 0)]
  have hfirst := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg t)
  have hsecond := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2 + 3 * m)
  nlinarith
end IsFullReverseFlow
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- ForwardPeakSeparation
section
noncomputable section
open Filter Set
open scoped BigOperators
namespace Erdos1017.ForwardPeak
def IsSeparatedPeak {ι : Type*} (a : ι → ℝ) (Δ : ℝ) (i : ι) : Prop :=
  ∀ j, j ≠ i → a j + Δ ≤ a i
def massPeak {ι : Type*} (a : ι → ℝ) : ℝ := sSup (insert 0 (range a))
theorem square_gap_le_mass_gap {T b : ℝ} (hbT : b ≤ T) (htotal : T + b ≤ 1) :
    T ^ 2 - b ^ 2 ≤ T - b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hbT) (sub_nonneg.mpr htotal)]
theorem gamma_le_peak_sub {T b ell hF gamma : ℝ}
    (hbT : b ≤ T) (htotal : T + b ≤ 1) (hsquares : T ^ 2 + b ^ 2 ≤ hF)
    (hell : 1 ≤ ell) (hbudget : gamma ≤ 2 * T ^ 2 - ell * hF) :
    gamma ≤ T - b := by
  have hF0 : 0 ≤ hF := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hsquares
  have hprod : hF ≤ ell * hF := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hell) hF0]
  have hgap : gamma ≤ T ^ 2 - b ^ 2 := by linarith
  exact hgap.trans (square_gap_le_mass_gap hbT htotal)
theorem delta_lt_peak_sub {T b ell h hF gamma delta : ℝ}
    (hbT : b ≤ T) (htotal : T + b ≤ 1) (hsquares : T ^ 2 + b ^ 2 ≤ hF)
    (hell : ell < 1) (hreturn : hF < h)
    (hidentity : gamma = (1 - ell) * h + delta)
    (hbudget : gamma ≤ 2 * T ^ 2 - ell * hF) :
    delta < T - b := by
  have hslack : 0 < (1 - ell) * (h - hF) :=
    mul_pos (sub_pos.mpr hell) (sub_pos.mpr hreturn)
  have hgap : delta < T ^ 2 - b ^ 2 := by nlinarith
  exact hgap.trans_le (square_gap_le_mass_gap hbT htotal)
def peakGap (ell gamma delta : ℝ) : ℝ := if 1 ≤ ell then gamma else delta
theorem peakGap_pos {ell gamma delta : ℝ} (hgamma : 0 < gamma) (hdelta : 0 < delta) :
    0 < peakGap ell gamma delta := by
  unfold peakGap
  split_ifs <;> assumption
theorem peakGap_le_peak_sub {T b ell h hF gamma delta : ℝ}
    (hbT : b ≤ T) (htotal : T + b ≤ 1) (hsquares : T ^ 2 + b ^ 2 ≤ hF)
    (hreturn : hF < h) (hidentity : gamma = (1 - ell) * h + delta)
    (hbudget : gamma ≤ 2 * T ^ 2 - ell * hF) :
    peakGap ell gamma delta ≤ T - b := by
  unfold peakGap
  split_ifs with hell
  · exact gamma_le_peak_sub hbT htotal hsquares hell hbudget
  · exact (delta_lt_peak_sub hbT htotal hsquares (lt_of_not_ge hell) hreturn hidentity hbudget).le
theorem exists_positive_max_of_summable {ι : Type*} (a : ι → ℝ) (hsum : Summable a)
    (hpositive : ∃ i, 0 < a i) :
    ∃ j, 0 < a j ∧ ∀ i, a i ≤ a j := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpositive
  have hsmall : ∀ᶠ i in cofinite, a i < a i₀ :=
    hsum.tendsto_cofinite_zero.eventually_lt_const hi₀
  have hfinite : {i | a i₀ ≤ a i}.Finite := by
    simpa only [eventually_cofinite, not_lt] using hsmall
  let s := hfinite.toFinset
  have hi₀s : i₀ ∈ s := by simp [s]
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image a ⟨i₀, hi₀s⟩
  have hij : a i₀ ≤ a j := hmax i₀ hi₀s
  refine ⟨j, hi₀.trans_le hij, ?_⟩
  intro i
  by_cases hi : a i₀ ≤ a i
  · exact hmax i (by simpa [s] using hi)
  · exact (le_of_not_ge hi).trans hij
theorem exists_positive_peak_of_budget {ι : Type*} (a : ι → ℝ) (hsum : Summable a)
    (ha : ∀ i, 0 ≤ a i) {gamma ell hF : ℝ} (hgamma : 0 < gamma)
    (hell : 0 ≤ ell) (hF0 : 0 ≤ hF)
    (hbudget : gamma ≤ 2 * (massPeak a) ^ 2 - ell * hF) :
    ∃ j, 0 < a j ∧ (∀ i, a i ≤ a j) ∧ massPeak a = a j := by
  have hpositive : ∃ i, 0 < a i := by
    by_contra hn
    have hzero (i : ι) : a i = 0 :=
      le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩)) (ha i)
    have hset : insert (0 : ℝ) (range a) = {0} := by
      ext x
      simp only [mem_insert_iff, mem_range, mem_singleton_iff]
      constructor
      · rintro (hx | ⟨i, hx⟩)
        · exact hx
        · exact hx.symm.trans (hzero i)
      · intro hx
        exact Or.inl hx
    have hp : massPeak a = 0 := by rw [massPeak, hset, csSup_singleton]
    rw [hp] at hbudget
    nlinarith [mul_nonneg hell hF0]
  obtain ⟨j, hj, hmax⟩ := exists_positive_max_of_summable a hsum hpositive
  have hbdd : BddAbove (insert 0 (range a)) := by
    refine ⟨a j, ?_⟩
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hj.le
    · exact hmax i
  have heq : massPeak a = a j := by
    apply le_antisymm
    · apply csSup_le (by exact ⟨0, mem_insert _ _⟩)
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hj.le
      · exact hmax i
    · exact le_csSup hbdd (Or.inr (mem_range_self j))
  exact ⟨j, hj, hmax, heq⟩
theorem exists_separated_peak_of_summable_budget {ι : Type*}
    (a : ι → ℝ) (hsum : Summable a) (ha : ∀ i, 0 ≤ a i) (htotal : (∑' i, a i) ≤ 1)
    {gamma delta ell h hF : ℝ} (hgamma : 0 < gamma) (hdelta : 0 < delta) (hell : 0 ≤ ell)
    (hsquares : (∑' i, (a i) ^ 2) ≤ hF) (hreturn : hF < h)
    (hidentity : gamma = (1 - ell) * h + delta)
    (hbudget : gamma ≤ 2 * (massPeak a) ^ 2 - ell * hF) :
    ∃ j, 0 < a j ∧ massPeak a = a j ∧ 0 < peakGap ell gamma delta ∧
      IsSeparatedPeak a (peakGap ell gamma delta) j := by
  classical
  have hF0 : 0 ≤ hF := (tsum_nonneg (fun i => sq_nonneg (a i))).trans hsquares
  obtain ⟨j, hj, hmax, hpeak⟩ := exists_positive_peak_of_budget a hsum ha hgamma hell hF0 hbudget
  have hone (i : ι) : a i ≤ 1 := (hsum.le_tsum i (fun k _ => ha k)).trans htotal
  have hsq : Summable (fun i => (a i) ^ 2) :=
    hsum.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by nlinarith [ha i, hone i])
  refine ⟨j, hj, hpeak, peakGap_pos hgamma hdelta, ?_⟩
  intro i hij
  have hmass : a j + a i ≤ 1 := by
    simpa only [Finset.sum_pair hij.symm] using
      (hsum.sum_le_tsum {j, i} (fun k _ => ha k)).trans htotal
  have hpair : (a j) ^ 2 + (a i) ^ 2 ≤ hF := by
    simpa only [Finset.sum_pair hij.symm] using
      (hsq.sum_le_tsum {j, i} (fun k _ => sq_nonneg (a k))).trans hsquares
  have hb : gamma ≤ 2 * (a j) ^ 2 - ell * hF := by simpa only [hpeak] using hbudget
  have hg := peakGap_le_peak_sub (hmax i) hmass hpair hreturn hidentity hb
  linarith
theorem IsSeparatedPeak.unique {ι : Type*} {a : ι → ℝ} {Δ : ℝ} {i j : ι}
    (hi : IsSeparatedPeak a Δ i) (hj : IsSeparatedPeak a Δ j) (hΔ : 0 < Δ) : i = j := by
  by_contra hne
  have h₁ := hi j (fun he => hne he.symm)
  have h₂ := hj i hne
  linarith
end Erdos1017.ForwardPeak
end
end
-- SeparatedPeakInterpolation
section
noncomputable section
open Set Filter
open scoped Topology
namespace Erdos1017.ForwardPeak
def affineMass {ι : Type*} (a b : ι → ℝ) (θ : ℝ) (i : ι) : ℝ :=
  (1 - θ) * a i + θ * b i
theorem affineMass_abs_sub_le {ι : Type*} (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (s t : ℝ) (i : ι) : |affineMass a b s i - affineMass a b t i| ≤ |s - t| := by
  have hslope : |b i - a i| ≤ 1 := abs_le.mpr ⟨by linarith [(ha i).2, (hb i).1],
    by linarith [(hb i).2, (ha i).1]⟩
  calc
    |affineMass a b s i - affineMass a b t i| = |(s - t) * (b i - a i)| := by
      congr 1
      unfold affineMass
      ring
    _ = |s - t| * |b i - a i| := abs_mul _ _
    _ ≤ |s - t| * 1 := mul_le_mul_of_nonneg_left hslope (abs_nonneg _)
    _ = |s - t| := mul_one _
theorem separatedPeak_eq_of_abs_sub_lt {ι : Type*} (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    {Δ s t : ℝ} {i j : ι}
    (hi : IsSeparatedPeak (affineMass a b s) Δ i)
    (hj : IsSeparatedPeak (affineMass a b t) Δ j) (hst : |s - t| < Δ) : i = j := by
  by_contra hne
  have hsi := hi j (fun he => hne he.symm)
  have htj := hj i hne
  have hdi := abs_le.mp (affineMass_abs_sub_le a b ha hb s t i)
  have hdj := abs_le.mp (affineMass_abs_sub_le a b ha hb s t j)
  linarith [hdi.2, hdj.1]
theorem exists_common_separated_peak {ι : Type*} (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hpeak : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ i, IsSeparatedPeak (affineMass a b θ) Δ i) :
    ∃ i, ∀ θ ∈ Icc (0 : ℝ) 1, IsSeparatedPeak (affineMass a b θ) Δ i := by
  classical
  choose p hp using fun θ : Icc (0 : ℝ) 1 => hpeak θ θ.property
  have hlocal : IsLocallyConstant p := by
    apply (IsLocallyConstant.iff_eventually_eq p).mpr
    intro t
    filter_upwards [Metric.ball_mem_nhds t hΔ] with s hs
    apply separatedPeak_eq_of_abs_sub_lt a b ha hb (hp s) (hp t)
    simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hs
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  refine ⟨p t₀, ?_⟩
  intro θ hθ
  have heq := hlocal.apply_eq_of_preconnectedSpace (⟨θ, hθ⟩ : Icc (0 : ℝ) 1) t₀
  rw [← heq]
  exact hp ⟨θ, hθ⟩
theorem separated_peak_label_eq {ι : Type*} (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hpeak : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ i, IsSeparatedPeak (affineMass a b θ) Δ i)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {i j : ι}
    (hi : IsSeparatedPeak (affineMass a b s) Δ i)
    (hj : IsSeparatedPeak (affineMass a b t) Δ j) : i = j := by
  obtain ⟨k, hk⟩ := exists_common_separated_peak a b ha hb Δ hΔ hpeak
  exact (hi.unique (hk s hs) hΔ).trans (hj.unique (hk t ht) hΔ).symm
end Erdos1017.ForwardPeak
end
end
