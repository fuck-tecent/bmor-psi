import Conjectures.Erdos.P1017.Part004
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Basic.Real.Pointwise
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.Order.LeftRightNhds

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SpectralEnergy
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
theorem negative_partial_quadratic_bound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (T : E →L[ℝ] E)
    (hs : T.toLinearMap.IsSymmetric) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) (s j : Finset ι)
    (houtside : ∀ i ∉ s, t i ≤ 0) (hdisj : Disjoint s j) (x : E) :
    (∑ i ∈ j, -t i * ⟪b i, x⟫ ^ 2) ≤
      (∑ i ∈ s, t i * ⟪b i, x⟫ ^ 2) - ⟪T x, x⟫ := by
  classical
  let p : ι → ℝ := fun i => if i ∈ s then t i * ⟪b i, x⟫ ^ 2 else 0
  let q : ι → ℝ := fun i => p i - t i * ⟪b i, x⟫ ^ 2
  have hpzero : ∀ i ∉ s, p i = 0 := fun i hi => by simp [p, hi]
  have hp : Summable p := summable_of_ne_finset_zero hpzero
  have hspec := hasSum_eigen_quadratic b T hs t heigen x
  have hq : Summable q := hp.sub hspec.summable
  have hqnonneg (i : ι) : 0 ≤ q i := by
    by_cases hi : i ∈ s
    · simp [q, p, hi]
    · simpa [q, p, hi] using neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg (houtside i hi) (sq_nonneg _))
  have hsum := hq.sum_le_tsum j (fun i _ => hqnonneg i)
  have hj : (∑ i ∈ j, q i) = ∑ i ∈ j, -t i * ⟪b i, x⟫ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn : i ∉ s := fun his => Finset.disjoint_left.mp hdisj his hi
    simp [q, p, hn]
  have htotal : (∑' i, q i) = (∑ i ∈ s, t i * ⟪b i, x⟫ ^ 2) - ⟪T x, x⟫ := by
    rw [show q = (fun i => p i - t i * ⟪b i, x⟫ ^ 2) from rfl,
      hp.tsum_sub hspec.summable, hspec.tsum_eq, tsum_eq_sum hpzero]
    simp [p]
  rwa [hj, htotal] at hsum
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem indicator_quadratic_le (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (s : Set Ω) (hs : MeasurableSet s) :
    ⟪operator K hB0 hK hB (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)),
      indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)⟫ ≤ B * (μ.real s) ^ 2 := by
  rw [indicator_quadratic_eq]
  have hi : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ) :=
    (show MemLp (fun z : Ω × Ω => K z.1 z.2) 1 (μ.prod μ) from
      MemLp.of_bound hK B hB).integrable le_rfl
  have hle : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 ≤ B :=
    hB.mono (fun z hz => (le_abs_self _).trans hz)
  have hh := setIntegral_mono_ae (s := s ×ˢ s) hi.integrableOn
    (integrable_const B).integrableOn hle
  refine hh.trans_eq ?_
  rw [setIntegral_const]
  simp [measureReal_def, Measure.prod_prod, smul_eq_mul, pow_two, mul_comm]
theorem negative_partial_cell_energy_le {ι : Type*}
    (K : Ω → Ω → ℝ) {B D : ℝ} (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (s j : Finset ι) (houtside : ∀ i ∉ s, t i ≤ 0) (hdisj : Disjoint s j)
    (hP : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ≤ D)
    (A : Set Ω) (hA : MeasurableSet A) :
    (∑ i ∈ j, -t i * (∫ x in A, b i x ∂μ) ^ 2) ≤ D * (μ.real A) ^ 2 := by
  let u := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
  have hi (i : ι) : ⟪b i, u⟫ = ∫ x in A, b i x ∂μ := by
    rw [real_inner_comm]
    exact L2.inner_indicatorConstLp_one hA (measure_ne_top μ A) (b i)
  have hn : 0 ≤ ⟪operator K hB0 hK hB u, u⟫ := by
    rw [show u = indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ) from rfl,
      indicator_quadratic_eq]
    exact integral_nonneg_of_ae (ae_restrict_of_ae hK0)
  have hneg := negative_partial_quadratic_bound b (operator K hB0 hK hB)
    (operator_symmetric K hB0 hK hB hsym) t heigen s j houtside hdisj u
  simp_rw [hi] at hneg
  have hpositive : (∑ i ∈ s, t i * (∫ x in A, b i x ∂μ) ^ 2) ≤ D * (μ.real A) ^ 2 := by
    have h := indicator_quadratic_le (finiteSpectralKernel (μ := μ) b t s) hD0
      (finiteSpectralKernel_measurable b t s) hP A hA
    rw [operator_finiteSpectralKernel, finiteSpectralOperator_quadratic] at h
    simpa only [← hi] using h
  linarith
theorem negative_partial_energy_ae_le {ι : Type*}
    (K : Ω → Ω → ℝ) {B D : ℝ} (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (s j : Finset ι) (houtside : ∀ i ∉ s, t i ≤ 0) (hdisj : Disjoint s j)
    (hP : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ≤ D) :
    ∀ᵐ x ∂μ, (∑ i ∈ j, -t i * (b i x) ^ 2) ≤ D := by
  classical
  have hweight (i : j) : 0 ≤ -t i := by
    apply neg_nonneg.mpr
    exact houtside i (fun hi => Finset.disjoint_left.mp hdisj hi i.property)
  have h := ae_weighted_sum_sq_le_of_setIntegral_sum_sq_le
    (fun i : j => (b i : Ω → ℝ))
    (fun i => (Lp.memLp (b i)).integrable (by norm_num))
    (fun i : j => -t i) hweight D hD0 (by
      intro A hA
      rw [Finset.sum_coe_sort j (fun i => -t i * (∫ x in A, b i x ∂μ) ^ 2)]
      exact negative_partial_cell_energy_le K hB0 hD0 hK hB hK0 hsym b t heigen s j houtside hdisj hP A hA)
  filter_upwards [h] with x hx
  rwa [Finset.sum_coe_sort j (fun i => -t i * (b i x) ^ 2)] at hx
theorem negative_energy_summable_ae {ι : Type*} [Countable ι]
    (K : Ω → Ω → ℝ) {B D : ℝ} (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (s : Finset ι) (hinside : ∀ i ∈ s, 0 ≤ t i) (houtside : ∀ i ∉ s, t i ≤ 0)
    (hP : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ≤ D) :
    ∀ᵐ x ∂μ, Summable (fun i => max (-t i) 0 * (b i x) ^ 2) ∧
      (∑' i, max (-t i) 0 * (b i x) ^ 2) ≤ D := by
  classical
  have hfinite (j : Finset ι) :
      ∀ᵐ x ∂μ, (∑ i ∈ j, max (-t i) 0 * (b i x) ^ 2) ≤ D := by
    have hd : Disjoint s (j.filter (fun i => i ∉ s)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_filter.mp hj).2 hi
    filter_upwards [negative_partial_energy_ae_le K hB0 hD0 hK hB hK0 hsym b t heigen
      s (j.filter (fun i => i ∉ s)) houtside hd hP] with x hx
    have heq : (∑ i ∈ j, max (-t i) 0 * (b i x) ^ 2) =
        ∑ i ∈ j.filter (fun i => i ∉ s), -t i * (b i x) ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · simp [hi, max_eq_right (neg_nonpos.mpr (hinside i hi))]
      · simp [hi, max_eq_left (neg_nonneg.mpr (houtside i hi))]
    rwa [heq]
  have hall : ∀ᵐ x ∂μ, ∀ j : Finset ι,
      (∑ i ∈ j, max (-t i) 0 * (b i x) ^ 2) ≤ D := ae_all_iff.mpr hfinite
  filter_upwards [hall] with x hx
  have hn (i : ι) : 0 ≤ max (-t i) 0 * (b i x) ^ 2 :=
    mul_nonneg (le_max_right _ _) (sq_nonneg _)
  exact ⟨summable_of_sum_le hn hx, Real.tsum_le_of_sum_le hn hx⟩
end Erdos1017.KernelOperator
end
end
-- SpectralFeatureExistence
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
def positiveEnergyBound {ι : Type*} (B : ℝ) (t : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, ‖t i‖ * (B / t i) ^ 2
theorem positiveEnergyBound_nonneg {ι : Type*} (B : ℝ) (t : ι → ℝ) (s : Finset ι) :
    0 ≤ positiveEnergyBound B t s :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
theorem absolute_energy_bound {ι : Type*} (t a : ι → ℝ) (s : Finset ι)
    (hinside : ∀ i ∈ s, 0 ≤ t i) (houtside : ∀ i ∉ s, t i ≤ 0)
    (D : ℝ) (hpos : (∑ i ∈ s, t i * (a i) ^ 2) ≤ D)
    (hneg : Summable (fun i => max (-t i) 0 * (a i) ^ 2) ∧
      (∑' i, max (-t i) 0 * (a i) ^ 2) ≤ D) :
    Summable (fun i => |t i| * (a i) ^ 2) ∧ (∑' i, |t i| * (a i) ^ 2) ≤ 2 * D := by
  have hpzero : ∀ i ∉ s, max (t i) 0 * (a i) ^ 2 = 0 := by
    intro i hi
    simp [max_eq_right (houtside i hi)]
  have hp : Summable (fun i => max (t i) 0 * (a i) ^ 2) :=
    summable_of_ne_finset_zero hpzero
  have hpsum : (∑' i, max (t i) 0 * (a i) ^ 2) ≤ D := by
    rw [tsum_eq_sum hpzero]
    convert hpos using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [max_eq_left (hinside i hi)]
  have heq : (fun i => |t i| * (a i) ^ 2) =
      (fun i => max (t i) 0 * (a i) ^ 2 + max (-t i) 0 * (a i) ^ 2) := by
    funext i
    by_cases hi : 0 ≤ t i
    · simp [abs_of_nonneg hi, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    · have hn := le_of_lt (lt_of_not_ge hi)
      simp [abs_of_nonpos hn, max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
  rw [heq]
  exact ⟨hp.add hneg.1, (hp.tsum_add hneg.1).trans_le (by linarith [hneg.2])⟩
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem positive_energy_and_kernel_bound
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (s : Finset ι) (hpos : ∀ i ∈ s, 0 < t i) :
    (∀ᵐ x ∂μ, (∑ i ∈ s, t i * (b i x) ^ 2) ≤ positiveEnergyBound B t s) ∧
    (∀ᵐ z : Ω × Ω ∂μ.prod μ,
      ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ≤ positiveEnergyBound B t s) := by
  have hb (i : ι) (hi : i ∈ s) : ∀ᵐ x ∂μ, ‖b i x‖ ≤ B / t i := by
    simpa [b.orthonormal.norm_eq_one i, Real.norm_of_nonneg (hpos i hi).le] using
      eigenfunction_bound K hB0 hK hB (b i) (t i) (hpos i hi).ne' (heigen i)
  constructor
  · filter_upwards [s.eventually_all.mpr hb] with x hx
    apply Finset.sum_le_sum
    intro i hi
    have hs : (b i x) ^ 2 ≤ (B / t i) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hx i hi) 2
    rw [Real.norm_of_nonneg (hpos i hi).le]
    exact mul_le_mul_of_nonneg_left hs (hpos i hi).le
  · exact finiteSpectralKernel_bound b t s (fun i => B / t i) hb
theorem exists_bounded_spectral_feature [Countable ι]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (s : Finset ι) (hinside : ∀ i ∈ s, 0 < t i)
    (houtside : ∀ i ∉ s, t i ≤ 0) :
    ∃ F : Ω → lp (fun _ : ι => ℝ) 2, AEStronglyMeasurable F μ ∧
      (∀ᵐ x ∂μ, ‖F x‖ ≤ Real.sqrt (2 * positiveEnergyBound B t s)) ∧
      (∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt |t i| * b i x) ∧
      ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = ⟪spectralSign t (F z.1), F z.2⟫ := by
  have hD := positiveEnergyBound_nonneg B t s
  obtain ⟨hpos, hP⟩ := positive_energy_and_kernel_bound K hB0 hK hB b t heigen s hinside
  have hneg := negative_energy_summable_ae K hB0 hD hK hB hK0 hsym b t heigen
    s (fun i hi => (hinside i hi).le) houtside hP
  have henergy : ∀ᵐ x ∂μ, Summable (fun i => |t i| * (b i x) ^ 2) ∧
      (∑' i, |t i| * (b i x) ^ 2) ≤ 2 * positiveEnergyBound B t s := by
    filter_upwards [hpos, hneg] with x hp hn
    exact absolute_energy_bound t (fun i => b i x) s
      (fun i hi => (hinside i hi).le) houtside _ hp hn
  obtain ⟨F, hF, hcoord, hnorm⟩ := exists_weighted_l2Feature
    (fun i x => b i x) (fun i => (Lp.memLp (b i)).aestronglyMeasurable)
    (fun i => |t i|) (fun i => abs_nonneg _) _ henergy
  have hR : ∀ᵐ x ∂μ, ‖F x‖ ≤ Real.sqrt (2 * positiveEnergyBound B t s) := by
    filter_upwards [hnorm] with x hx
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hx
  exact ⟨F, hF, hR, hcoord,
    featureKernel_represents K hB0 hK hB b t heigen F hF (Real.sqrt_nonneg _) hR hcoord⟩
end Erdos1017.KernelOperator
end
end
-- PositiveSpectralSubspace
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
def positiveSpectralSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : Submodule ℝ E :=
  ⨆ t : ℝ, ⨆ (_ : 0 < t), Module.End.eigenspace T.toLinearMap t
theorem finite_positive_basis_indices {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E)
    [FiniteDimensional ℝ (positiveSpectralSubspace T)]
    (b : HilbertBasis ι ℝ E) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) :
    {i | 0 < t i}.Finite := by
  have hmem (i : {i // 0 < t i}) : b i ∈ positiveSpectralSubspace T := by
    have hle : Module.End.eigenspace T.toLinearMap (t i) ≤ positiveSpectralSubspace T :=
      le_iSup_of_le (t i) (le_iSup_of_le i.property le_rfl)
    exact hle (show b i ∈ Module.End.eigenspace T.toLinearMap (t i) from Module.End.mem_eigenspace_iff.mpr (heigen i))
  let v : {i // 0 < t i} → positiveSpectralSubspace T := fun i => ⟨b i, hmem i⟩
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (positiveSpectralSubspace T).subtype
    exact b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hf : Finite {i // 0 < t i} := hv.finite
  exact Set.finite_coe_iff.mp hf
universe u
theorem exists_bounded_feature_of_finite_positive_subspace
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (hfinite : FiniteDimensional ℝ (positiveSpectralSubspace (operator K hB0 hK hB))) :
    ∃ (ι : Type u) (_ : Countable ι) (R : ℝ) (F : Ω → lp (fun _ : ι => ℝ) 2)
      (J : lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 2),
      0 ≤ R ∧ AEStronglyMeasurable F μ ∧ (∀ᵐ x ∂μ, ‖F x‖ ≤ R) ∧
      (∀ f g, ⟪J f, g⟫ = ⟪f, J g⟫) ∧
      ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = ⟪J (F z.1), F z.2⟫ := by
  classical
  let := hfinite
  obtain ⟨ι, hcount, b, t, heigen⟩ := exists_countable_eigen_hilbertBasis
    (operator K hB0 hK hB) (operator_isCompact K hB0 hK hB)
    (operator_symmetric K hB0 hK hB hsym)
  let := hcount
  have hs := finite_positive_basis_indices (operator K hB0 hK hB) b t heigen
  let s := hs.toFinset
  have hinside (i : ι) (hi : i ∈ s) : 0 < t i := hs.mem_toFinset.mp hi
  have houtside (i : ι) (hi : i ∉ s) : t i ≤ 0 :=
    le_of_not_gt (fun hp => hi (hs.mem_toFinset.mpr hp))
  obtain ⟨F, hF, hR, _, hrep⟩ := exists_bounded_spectral_feature
    K hB0 hK hB hK0 hsym b t heigen s hinside houtside
  exact ⟨ι, hcount, Real.sqrt (2 * positiveEnergyBound B t s), F, spectralSign t,
    Real.sqrt_nonneg _, hF, hR, spectralSign_self_adjoint t, hrep⟩
end Erdos1017.KernelOperator
end
end
-- PositiveIndexBound
section
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
theorem positive_eigen_constraint_independent_on_submodule
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (T : E →L[ℝ] E) (C : E →ₗ[ℝ] F)
    (D : Submodule ℝ E) (hquadratic : ∀ x ∈ D, C x = 0 → ⟪T x, x⟫ ≤ 0)
    (v : ι → E) (hv : Orthonormal ℝ v) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (heigen : ∀ i, T (v i) = t i • v i) (hmem : ∀ i, v i ∈ D) :
    LinearIndependent ℝ (fun i => C (v i)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g hsum i hi
  have hc : C (∑ j ∈ s, g j • v j) = 0 := by simpa only [map_sum, map_smul] using hsum
  have hq := hquadratic (∑ j ∈ s, g j • v j)
    (D.sum_mem (fun j _ => D.smul_mem _ (hmem j))) hc
  have heq : ⟪T (∑ j ∈ s, g j • v j), ∑ j ∈ s, g j • v j⟫ =
      ∑ j ∈ s, t j * (g j) ^ 2 := by
    simp only [map_sum, map_smul, heigen, smul_smul]
    rw [hv.inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [conj_trivial]
    ring
  rw [heq] at hq
  have hn (j : ι) (_ : j ∈ s) : 0 ≤ t j * (g j) ^ 2 := mul_nonneg (ht j).le (sq_nonneg _)
  have hz : (∑ j ∈ s, t j * (g j) ^ 2) = 0 := le_antisymm hq (Finset.sum_nonneg hn)
  have hzi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i hi
  have hsq : (g i) ^ 2 = 0 := (mul_eq_zero.mp hzi).resolve_left (ht i).ne'
  exact sq_eq_zero_iff.mp hsq
theorem positive_eigen_constraint_independent
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (T : E →L[ℝ] E) (C : E →ₗ[ℝ] F)
    (hquadratic : ∀ x, C x = 0 → ⟪T x, x⟫ ≤ 0)
    (v : ι → E) (hv : Orthonormal ℝ v) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (heigen : ∀ i, T (v i) = t i • v i) :
    LinearIndependent ℝ (fun i => C (v i)) :=
  positive_eigen_constraint_independent_on_submodule T C ⊤ (fun x _ => hquadratic x)
    v hv t ht heigen (fun _ => Submodule.mem_top)
theorem finite_positive_indices_of_constraints_on_submodule
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] E) (C : E →ₗ[ℝ] F)
    (D : Submodule ℝ E) (hquadratic : ∀ x ∈ D, C x = 0 → ⟪T x, x⟫ ≤ 0)
    (b : HilbertBasis ι ℝ E) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) (hmem : ∀ i, 0 < t i → b i ∈ D) :
    ∃ s : Finset ι, (∀ i, i ∈ s ↔ 0 < t i) ∧ s.card ≤ Module.finrank ℝ F := by
  classical
  have hind := positive_eigen_constraint_independent_on_submodule T C D hquadratic
    (fun i : {i // 0 < t i} => b i)
    (b.orthonormal.comp _ Subtype.val_injective) (fun i => t i)
    (fun i => i.property) (fun i => heigen i) (fun i => hmem i i.property)
  have hf : Finite {i // 0 < t i} := hind.finite
  have hs : {i | 0 < t i}.Finite := Set.finite_coe_iff.mp hf
  let : Fintype {i // 0 < t i} := @Fintype.ofFinite _ hf
  let : Fintype {i | 0 < t i} := hs.fintype
  refine ⟨hs.toFinset, fun i => hs.mem_toFinset, ?_⟩
  have hcard : hs.toFinset.card = Fintype.card {i // 0 < t i} :=
    (Fintype.card_of_finset' hs.toFinset (fun i => hs.mem_toFinset)).symm
  rw [hcard]
  exact hind.fintype_card_le_finrank
theorem finite_positive_indices_of_constraints
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] E) (C : E →ₗ[ℝ] F)
    (hquadratic : ∀ x, C x = 0 → ⟪T x, x⟫ ≤ 0)
    (b : HilbertBasis ι ℝ E) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) :
    ∃ s : Finset ι, (∀ i, i ∈ s ↔ 0 < t i) ∧ s.card ≤ Module.finrank ℝ F :=
  finite_positive_indices_of_constraints_on_submodule T C ⊤ (fun x _ => hquadratic x)
    b t heigen (fun _ _ => Submodule.mem_top)
theorem positiveSpectralSubspace_le_finite_span
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hsym : T.toLinearMap.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i)
    (s : Finset ι) (houtside : ∀ i ∉ s, t i ≤ 0) :
    positiveSpectralSubspace T ≤ Submodule.span ℝ (b '' (s : Set ι)) := by
  classical
  apply iSup_le
  intro r
  apply iSup_le
  intro hr x hx
  have hx' : T x = r • x := Module.End.mem_eigenspace_iff.mp hx
  have hz (i : ι) (hi : i ∉ s) : b.repr x i • b i = 0 := by
    have hinner := hsym (b i) x
    change ⟪T (b i), x⟫ = ⟪b i, T x⟫ at hinner
    rw [heigen i, hx', real_inner_smul_left, real_inner_smul_right] at hinner
    have hzero : ⟪b i, x⟫ = 0 := by
      have hne : t i ≠ r := ne_of_lt ((houtside i hi).trans_lt hr)
      exact (mul_eq_mul_right_iff.mp hinner).resolve_left hne
    simp [b.repr_apply_apply, hzero]
  have hsum : x = ∑ i ∈ s, b.repr x i • b i :=
    (b.hasSum_repr x).tsum_eq.symm.trans (tsum_eq_sum hz)
  rw [hsum]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
theorem positive_subspace_dimension_le_constraints
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] E) (hcompact : IsCompactOperator T)
    (hsym : T.toLinearMap.IsSymmetric) (C : E →ₗ[ℝ] F)
    (hquadratic : ∀ x, C x = 0 → ⟪T x, x⟫ ≤ 0) :
    FiniteDimensional ℝ (positiveSpectralSubspace T) ∧
      Module.finrank ℝ (positiveSpectralSubspace T) ≤ Module.finrank ℝ F := by
  classical
  obtain ⟨ι, b, t, heigen⟩ := exists_eigen_hilbertBasis T hcompact hsym
  obtain ⟨s, hs, hcard⟩ := finite_positive_indices_of_constraints T C hquadratic b t heigen
  have hout (i : ι) (hi : i ∉ s) : t i ≤ 0 := le_of_not_gt (fun hp => hi ((hs i).mpr hp))
  have hsub : positiveSpectralSubspace T ≤ Submodule.span ℝ (↑(s.image b) : Set E) := by
    simpa only [Finset.coe_image] using positiveSpectralSubspace_le_finite_span T hsym b t heigen s hout
  have hfinite := Submodule.finiteDimensional_of_le hsub
  refine ⟨hfinite, ?_⟩
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_span_finset_le_card (R := ℝ) (s.image b)).trans ((Finset.card_image_le).trans hcard))
end Erdos1017.KernelOperator
end
end
-- BoundedPositiveIndex
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
def boundedL2Submodule {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  { carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ C}, add_mem' := by
      rintro f g ⟨B, hB, hb⟩ ⟨C, hC, hc⟩
      refine ⟨B + C, add_nonneg hB hC, ?_⟩
      filter_upwards [hb, hc, Lp.coeFn_add f g] with x hx hy heq
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add hx hy)
    zero_mem' := by
      change ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖(0 : Lp ℝ 2 μ) x‖ ≤ C
      refine ⟨0, le_rfl, ?_⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      change (0 : Lp ℝ 2 μ) x = 0 at hx
      rw [hx]
      norm_num
    smul_mem' := by
      rintro c f ⟨B, hB, hb⟩
      refine ⟨‖c‖ * B, mul_nonneg (norm_nonneg _) hB, ?_⟩
      filter_upwards [hb, Lp.coeFn_smul c f] with x hx heq
      rw [heq]
      change ‖c • f x‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  }
theorem positive_subspace_dimension_le_bounded_constraints
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (C : Lp ℝ 2 μ →ₗ[ℝ] F)
    (hquadratic : ∀ f ∈ boundedL2Submodule μ, C f = 0 →
      ⟪operator K hB0 hK hB f, f⟫ ≤ 0) :
    FiniteDimensional ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ∧
      Module.finrank ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ≤
        Module.finrank ℝ F := by
  classical
  let T := operator K hB0 hK hB
  have hsymmetric := operator_symmetric K hB0 hK hB hsym
  obtain ⟨ι, b, t, heigen⟩ := exists_eigen_hilbertBasis T (operator_isCompact K hB0 hK hB) hsymmetric
  have hmem (i : ι) (hi : 0 < t i) : b i ∈ boundedL2Submodule μ := by
    refine ⟨B * ‖b i‖ / |t i|, by positivity, ?_⟩
    exact eigenfunction_bound K hB0 hK hB (b i) (t i) hi.ne' (heigen i)
  obtain ⟨s, hs, hcard⟩ := finite_positive_indices_of_constraints_on_submodule
    T C (boundedL2Submodule μ) hquadratic b t heigen hmem
  have hout (i : ι) (hi : i ∉ s) : t i ≤ 0 := le_of_not_gt (fun hp => hi ((hs i).mpr hp))
  have hsub : positiveSpectralSubspace T ≤ Submodule.span ℝ (↑(s.image b) : Set (Lp ℝ 2 μ)) := by
    simpa only [Finset.coe_image] using
      positiveSpectralSubspace_le_finite_span T hsymmetric b t heigen s hout
  have hfinite := Submodule.finiteDimensional_of_le hsub
  refine ⟨hfinite, ?_⟩
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_span_finset_le_card (R := ℝ) (s.image b)).trans ((Finset.card_image_le).trans hcard))
theorem positive_index_le_two_of_bounded_tangent_tests
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (u v : Lp ℝ 2 μ)
    (hquadratic : ∀ f ∈ boundedL2Submodule μ, ⟪u, f⟫ = 0 → ⟪v, f⟫ = 0 →
      ⟪operator K hB0 hK hB f, f⟫ ≤ 0) :
    FiniteDimensional ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ∧
      Module.finrank ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ≤ 2 := by
  let C := (innerSL ℝ u).toLinearMap.prod (innerSL ℝ v).toLinearMap
  have hq (f : Lp ℝ 2 μ) (hf : f ∈ boundedL2Submodule μ) (hc : C f = 0) :
      ⟪operator K hB0 hK hB f, f⟫ ≤ 0 := by
    exact hquadratic f hf (congrArg Prod.fst hc) (congrArg Prod.snd hc)
  simpa using positive_subspace_dimension_le_bounded_constraints K hB0 hK hB hsym C hq
theorem positive_index_le_one_of_bounded_tangent_tests
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (u : Lp ℝ 2 μ)
    (hquadratic : ∀ f ∈ boundedL2Submodule μ, ⟪u, f⟫ = 0 →
      ⟪operator K hB0 hK hB f, f⟫ ≤ 0) :
    FiniteDimensional ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ∧
      Module.finrank ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ≤ 1 := by
  simpa using positive_subspace_dimension_le_bounded_constraints
    K hB0 hK hB hsym (innerSL ℝ u).toLinearMap hquadratic
end Erdos1017.KernelOperator
end
end
-- StationaryKernel
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem constant_one_norm : ‖Lp.const 2 μ (1 : ℝ)‖ = 1 := by
  simp [Lp.norm_const 2 μ (1 : ℝ) (by norm_num)]
theorem inner_constant_one (f : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ (1 : ℝ), f⟫ = ∫ x, f x ∂μ := by
  simpa using L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) f
theorem constant_one_eigenvector_of_stationary
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (ν : ℝ) (hstationary : ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = ν) :
    operator K hB0 hK hB (Lp.const 2 μ (1 : ℝ)) = ν • Lp.const 2 μ (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [onL2_coe K hK hB (Lp.const 2 μ (1 : ℝ)), hstationary,
    Lp.coeFn_smul ν (Lp.const 2 μ (1 : ℝ)), Lp.coeFn_const 2 μ (1 : ℝ)] with x hx hs hm hc
  change onL2 K hK hB (Lp.const 2 μ (1 : ℝ)) x = _
  rw [hx, hm]
  change applyKernel (μ := μ) K (Lp.const 2 μ (1 : ℝ)) x = ν * (Lp.const 2 μ (1 : ℝ)) x
  rw [hc]
  have heq : applyKernel (μ := μ) K (Lp.const 2 μ (1 : ℝ)) x = ∫ y, K x y ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
    rw [hy]
    simp
  simpa using heq.trans hs
theorem stationary_value_abs_le
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (ν : ℝ) (hstationary : ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = ν) : |ν| ≤ B := by
  have he := constant_one_eigenvector_of_stationary K hB0 hK hB ν hstationary
  have hn := onL2_norm_le K hB0 hK hB (Lp.const 2 μ (1 : ℝ))
  change ‖operator K hB0 hK hB (Lp.const 2 μ (1 : ℝ))‖ ≤ _ at hn
  simpa only [he, norm_smul, constant_one_norm, mul_one, Real.norm_eq_abs] using hn
end Erdos1017.KernelOperator
end
end
-- BoundedWeightSpace
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def boundedToL2Linear : Lp ℝ ∞ μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := ⟨f.val, Lp.antitone (by simp : (2 : ENNReal) ≤ ∞) f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [IsProbabilityMeasure μ] in
theorem bounded_ae_norm_le (f : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have h := ae_le_lpNorm_exponent_top (Lp.memLp f)
  simpa only [← toReal_eLpNorm, Lp.norm_def] using h
theorem boundedToL2_norm_le (f : Lp ℝ ∞ μ) : ‖boundedToL2Linear f‖ ≤ ‖f‖ := by
  have h := Lp.norm_le_of_ae_bound (f := boundedToL2Linear f) (norm_nonneg f)
    (bounded_ae_norm_le f)
  simpa [measureUnivNNReal] using h
def boundedToL2 : Lp ℝ ∞ μ →L[ℝ] Lp ℝ 2 μ :=
  boundedToL2Linear.mkContinuous 1 (fun f => by simpa using boundedToL2_norm_le f)
def boundedMean : Lp ℝ ∞ μ →L[ℝ] ℝ :=
  (innerSL ℝ (Lp.const 2 μ (1 : ℝ))).comp boundedToL2
theorem boundedMean_eq_integral (f : Lp ℝ ∞ μ) : boundedMean f = ∫ x, f x ∂μ := by
  exact KernelOperator.inner_constant_one (boundedToL2 f)
def WeightDirections (μ : Measure Ω) [IsProbabilityMeasure μ] :=
  (boundedMean (μ := μ)).ker
omit [IsProbabilityMeasure μ] in
theorem weight_nonnegative_of_norm_lt_one (f : Lp ℝ ∞ μ) (hf : ‖f‖ < 1) :
    ∀ᵐ x ∂μ, 0 ≤ 1 + f x := by
  filter_upwards [bounded_ae_norm_le f] with x hx
  have h := neg_abs_le (f x)
  rw [Real.norm_eq_abs] at hx
  linarith
end Erdos1017.Variation
end
end
-- QuadraticConstraint
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
def correctionFactor (a b c d t : ℝ) : ℝ :=
  -2 * a / (b + 2 * c * t + Real.sqrt ((b + 2 * c * t) ^ 2 - 4 * d * a * t ^ 2))
theorem correctionFactor_zero (a b c d : ℝ) (hb : 0 < b) :
    correctionFactor a b c d 0 = -a / b := by
  simp only [correctionFactor, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
    Real.sqrt_sq hb.le]
  field_simp
  ring
set_option maxHeartbeats 1500000 in
theorem correctionFactor_continuousAt_zero (a b c d : ℝ) (hb : 0 < b) :
    ContinuousAt (correctionFactor a b c d) 0 := by
  have hc : ContinuousAt (fun t : ℝ => b + 2*c*t +
        Real.sqrt ((b+2*c*t)^2-4*d*a*t^2)) 0 := by fun_prop
  have hn : b + 2*c*0 + Real.sqrt ((b+2*c*0)^2-4*d*a*0^2) ≠ 0 := by
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_sq hb.le]
    linarith
  exact (continuousAt_const (y := -2*a)).div hc hn
theorem correctionFactor_solves_eventually (a b c d : ℝ) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      a * t ^ 2 + (b + 2 * c * t) * (t ^ 2 * correctionFactor a b c d t) +
        d * (t ^ 2 * correctionFactor a b c d t) ^ 2 = 0 := by
  have hdisc : Continuous (fun t : ℝ => (b + 2 * c * t) ^ 2 - 4 * d * a * t ^ 2) := by fun_prop
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (b + 2 * c * t) ^ 2 - 4 * d * a * t ^ 2 := by
    exact hdisc.continuousAt.eventually (lt_mem_nhds (by simpa using sq_pos_of_pos hb))
  have hden : Continuous (fun t : ℝ => b + 2 * c * t +
      Real.sqrt ((b + 2 * c * t) ^ 2 - 4 * d * a * t ^ 2)) := by fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), b + 2 * c * t +
      Real.sqrt ((b + 2 * c * t) ^ 2 - 4 * d * a * t ^ 2) ≠ 0 := by
    apply hden.continuousAt.eventually_ne
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_sq hb.le]
    linarith
  filter_upwards [hd, hn] with t ht hne
  have hs := Real.sq_sqrt ht.le
  dsimp [correctionFactor]
  generalize hr : Real.sqrt ((b + 2 * c * t) ^ 2 - 4 * d * a * t ^ 2) = r at hs hne ⊢
  generalize hq : b + 2 * c * t = q at hs hne ⊢
  field_simp [hne]
  linear_combination a * t ^ 2 * hs
theorem tangent_quadratic_nonpos_of_local_max
    (a b c d A C D : ℝ) (hb : 0 < b)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ t s : ℝ, |t| < ε → |s| < ε →
      a * t ^ 2 + (b + 2 * c * t) * s + d * s ^ 2 = 0 →
      A * t ^ 2 + 2 * C * t * s + D * s ^ 2 ≤ 0) : A ≤ 0 := by
  let q := correctionFactor a b c d
  have hq : ContinuousAt q 0 := correctionFactor_continuousAt_zero a b c d hb
  have hs : ContinuousAt (fun t : ℝ => t ^ 2 * q t) 0 := by fun_prop
  have hsmallt : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hsmalls : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * q t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  have hcost : ContinuousAt (fun t : ℝ => A + 2 * C * t * q t + D * t ^ 2 * (q t) ^ 2) 0 := by
    fun_prop
  have hlim : Tendsto (fun t : ℝ => A + 2 * C * t * q t + D * t ^ 2 * (q t) ^ 2)
      (𝓝[>] 0) (𝓝 A) := by
    simpa using hcost.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply le_of_tendsto hlim
  filter_upwards [hpos, hsmallt.filter_mono nhdsWithin_le_nhds,
    hsmalls.filter_mono nhdsWithin_le_nhds,
    (correctionFactor_solves_eventually a b c d hb).filter_mono nhdsWithin_le_nhds]
    with t ht hsmallt hsmalls hroot
  have h := hmax t (t ^ 2 * q t) hsmallt hsmalls hroot
  have hm : t ^ 2 * (A + 2 * C * t * q t + D * t ^ 2 * (q t) ^ 2) ≤ 0 := by
    convert h using 1
    ring
  exact nonpos_of_mul_nonpos_right hm (sq_pos_of_pos ht)
theorem tangent_linear_nonpos_of_local_max
    (a b c d L M A C D : ℝ) (hb : 0 < b)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ t s : ℝ, |t| < ε → |s| < ε →
      a * t ^ 2 + (b + 2 * c * t) * s + d * s ^ 2 = 0 →
      L * t + M * s + A * t ^ 2 + 2 * C * t * s + D * s ^ 2 ≤ 0) : L ≤ 0 := by
  let q := correctionFactor a b c d
  have hq : ContinuousAt q 0 := correctionFactor_continuousAt_zero a b c d hb
  have hs : ContinuousAt (fun t : ℝ => t ^ 2 * q t) 0 := by fun_prop
  have hsmallt : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hsmalls : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * q t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  have hcost : ContinuousAt
      (fun t : ℝ => L + M * t * q t + A * t + 2 * C * t ^ 2 * q t + D * t ^ 3 * (q t) ^ 2) 0 := by
    fun_prop
  have hlim : Tendsto
      (fun t : ℝ => L + M * t * q t + A * t + 2 * C * t ^ 2 * q t + D * t ^ 3 * (q t) ^ 2)
      (𝓝[>] 0) (𝓝 L) := by
    simpa using hcost.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply le_of_tendsto hlim
  filter_upwards [hpos, hsmallt.filter_mono nhdsWithin_le_nhds,
    hsmalls.filter_mono nhdsWithin_le_nhds,
    (correctionFactor_solves_eventually a b c d hb).filter_mono nhdsWithin_le_nhds]
    with t ht hsmallt hsmalls hroot
  have h := hmax t (t ^ 2 * q t) hsmallt hsmalls hroot
  have hm : t * (L + M * t * q t + A * t + 2 * C * t ^ 2 * q t + D * t ^ 3 * (q t) ^ 2) ≤ 0 := by
    convert h using 1
    ring
  exact nonpos_of_mul_nonpos_right hm ht
theorem lagrange_tangent_conditions_of_local_max
    (a b c d L M A C D : ℝ) (hb : 0 < b)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ t s : ℝ, |t| < ε → |s| < ε →
      a * t ^ 2 + (b + 2 * c * t) * s + d * s ^ 2 = 0 →
      L * t + M * s + A * t ^ 2 + 2 * C * t * s + D * s ^ 2 ≤ 0) :
    L = 0 ∧ A - M * a / b ≤ 0 := by
  have hL := tangent_linear_nonpos_of_local_max a b c d L M A C D hb ε hε hmax
  have hneg := tangent_linear_nonpos_of_local_max a b (-c) d (-L) M A (-C) D hb ε hε (by
    intro t s ht hs hroot
    have hr : a * (-t) ^ 2 + (b + 2 * c * (-t)) * s + d * s ^ 2 = 0 := by
      convert hroot using 1
      ring
    have h := hmax (-t) s (by simpa using ht) hs hr
    convert h using 1
    ring)
  have hzero : L = 0 := by linarith
  refine ⟨hzero, ?_⟩
  apply tangent_quadratic_nonpos_of_local_max a b c d (A - M * a / b)
    (C - M * c / b) (D - M * d / b) hb ε hε
  intro t s ht hs hroot
  have h := hmax t s ht hs hroot
  rw [hzero] at h
  have heq : (A - M * a / b) * t ^ 2 + 2 * (C - M * c / b) * t * s +
      (D - M * d / b) * s ^ 2 =
      M * s + A * t ^ 2 + 2 * C * t * s + D * s ^ 2 -
        (M / b) * (a * t ^ 2 + (b + 2 * c * t) * s + d * s ^ 2) := by
    field_simp
    ring
  rw [heq, hroot, mul_zero, sub_zero]
  simpa using h
end Erdos1017.Variation
end
end
-- QuadraticLagrange
section
noncomputable section
namespace Erdos1017.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem tangent_conditions_on_plane
    (D C : E →ₗ[ℝ] ℝ) (A B : LinearMap.BilinForm ℝ E)
    (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ x : E, ‖x‖ < ε → D x + A x x = 0 → C x + B x x ≤ 0)
    (u v : E) (hu : 0 < D u) (hv : D v = 0) :
    C v = 0 ∧ B v v - C u * A v v / D u ≤ 0 := by
  let η := ε / (‖v‖ + ‖u‖ + 1)
  have hden : 0 < ‖v‖ + ‖u‖ + 1 := by positivity
  have hη : 0 < η := div_pos hε hden
  have hηeq : η * (‖v‖ + ‖u‖ + 1) = ε := div_mul_cancel₀ _ hden.ne'
  apply lagrange_tangent_conditions_of_local_max (A v v) (D u) (A v u) (A u u)
    (C v) (C u) (B v v) (B v u) (B u u) hu η hη
  intro t s ht hs hroot
  have hnorm : ‖t • v + s • u‖ < ε := by
    have hn := norm_add_le (t • v) (s • u)
    simp only [norm_smul, Real.norm_eq_abs] at hn
    have hvbound := mul_le_mul_of_nonneg_right ht.le (norm_nonneg v)
    have hubound := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
    nlinarith
  have hconstraint : D (t • v + s • u) + A (t • v + s • u) (t • v + s • u) =
      A v v * t ^ 2 + (D u + 2 * A v u * t) * s + A u u * s ^ 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv]
    rw [hA u v]
    ring
  have h := hmax (t • v + s • u) hnorm (hconstraint.trans hroot)
  have hcost : C (t • v + s • u) + B (t • v + s • u) (t • v + s • u) =
      C v * t + C u * s + B v v * t ^ 2 + 2 * B v u * t * s + B u u * s ^ 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hB u v]
    ring
  rwa [hcost] at h
theorem exists_multiplier_of_quadratic_local_max
    (D C : E →ₗ[ℝ] ℝ) (A B : LinearMap.BilinForm ℝ E)
    (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hregular : D ≠ 0) (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ x : E, ‖x‖ < ε → D x + A x x = 0 → C x + B x x ≤ 0) :
    ∃ m : ℝ, C = m • D ∧ ∀ v, D v = 0 → B v v - m * A v v ≤ 0 := by
  have hex : ∃ u, D u ≠ 0 := by
    by_contra h
    push Not at h
    exact hregular (LinearMap.ext h)
  obtain ⟨w, hw⟩ := hex
  have hexpos : ∃ u, 0 < D u := by
    rcases lt_or_gt_of_ne hw with hn | hp
    · exact ⟨-w, by simpa using neg_pos.mpr hn⟩
    · exact ⟨w, hp⟩
  obtain ⟨u, hu⟩ := hexpos
  let m := C u / D u
  have htangent (v : E) (hv : D v = 0) :
      C v = 0 ∧ B v v - C u * A v v / D u ≤ 0 :=
    tangent_conditions_on_plane D C A B hA hB ε hε hmax u v hu hv
  refine ⟨m, ?_, ?_⟩
  · ext v
    have hv : D (v - (D v / D u) • u) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hu.ne', sub_self]
    have hc := (htangent _ hv).1
    simp only [map_sub, map_smul, smul_eq_mul] at hc
    change C v = m * D v
    calc
      C v = (D v / D u) * C u := sub_eq_zero.mp hc
      _ = m * D v := by dsimp [m]; ring
  · intro v hv
    convert (htangent v hv).2 using 1
    dsimp [m]
    ring
end Erdos1017.Variation
end
end
-- WeightMultiplier
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def directionToL2 : WeightDirections μ →L[ℝ] Lp ℝ 2 μ :=
  boundedToL2.comp (WeightDirections μ).subtypeL
theorem direction_integral_zero (f : WeightDirections μ) :
    (∫ x, directionToL2 f x ∂μ) = 0 := by
  exact (boundedMean_eq_integral f.val).symm.trans f.property
def weightFirstVariation (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : WeightDirections μ →ₗ[ℝ] ℝ :=
  (2 : ℝ) • ((innerSL ℝ (T (Lp.const 2 μ (1 : ℝ)))).comp directionToL2).toLinearMap
def weightSecondVariation (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    LinearMap.BilinForm ℝ (WeightDirections μ) where
  toFun f :=
    { toFun := fun g => ⟪T (directionToL2 f), directionToL2 g⟫
      map_add' := by intro g h; simp [inner_add_right]
      map_smul' := by intro c g; simp [real_inner_smul_right] }
  map_add' := by intro f g; ext h; simp [inner_add_left]
  map_smul' := by intro c f; ext h; simp [real_inner_smul_left]
theorem weightSecondVariation_symm (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hsym : T.toLinearMap.IsSymmetric) (f g : WeightDirections μ) :
    weightSecondVariation T f g = weightSecondVariation T g f := by
  change ⟪T (directionToL2 f), directionToL2 g⟫ = ⟪T (directionToL2 g), directionToL2 f⟫
  exact (hsym _ _).trans (real_inner_comm _ _)
theorem weighted_quadratic_expansion (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hsym : T.toLinearMap.IsSymmetric) (f : WeightDirections μ) :
    ⟪T (Lp.const 2 μ (1 : ℝ) + directionToL2 f), Lp.const 2 μ (1 : ℝ) + directionToL2 f⟫ =
      ⟪T (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ +
        weightFirstVariation T f + weightSecondVariation T f f := by
  have hs : ⟪T (directionToL2 f), Lp.const 2 μ (1 : ℝ)⟫ =
      ⟪T (Lp.const 2 μ (1 : ℝ)), directionToL2 f⟫ :=
    (hsym _ _).trans (real_inner_comm _ _)
  simp only [map_add, inner_add_left, inner_add_right, hs]
  change _ = _ + 2 * ⟪T (Lp.const 2 μ (1 : ℝ)), directionToL2 f⟫ +
    ⟪T (directionToL2 f), directionToL2 f⟫
  ring
theorem exists_multiplier_of_weight_local_max
    (A Y : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA : A.toLinearMap.IsSymmetric) (hY : Y.toLinearMap.IsSymmetric)
    (hregular : weightFirstVariation A ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1)
    (hmax : ∀ f : WeightDirections μ, ‖f‖ < ε →
      ⟪A (Lp.const 2 μ (1 : ℝ) + directionToL2 f), Lp.const 2 μ (1 : ℝ) + directionToL2 f⟫ =
        ⟪A (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ →
      ⟪Y (Lp.const 2 μ (1 : ℝ) + directionToL2 f), Lp.const 2 μ (1 : ℝ) + directionToL2 f⟫ ≤
        ⟪Y (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫) :
    ∃ m : ℝ, weightFirstVariation Y = m • weightFirstVariation A ∧
      (∀ f : WeightDirections μ, weightFirstVariation A f = 0 →
        ⟪(Y - m • A) (directionToL2 f), directionToL2 f⟫ ≤ 0) ∧
      ∀ f : WeightDirections μ, ‖f‖ < ε → ∀ᵐ x ∂μ, 0 ≤ 1 + directionToL2 f x := by
  obtain ⟨m, hm, hquad⟩ := exists_multiplier_of_quadratic_local_max
    (weightFirstVariation A) (weightFirstVariation Y)
    (weightSecondVariation A) (weightSecondVariation Y)
    (weightSecondVariation_symm A hA) (weightSecondVariation_symm Y hY)
    hregular ε hε (by
      intro f hf hconstraint
      have h := hmax f hf (by rw [weighted_quadratic_expansion A hA]; linarith)
      rw [weighted_quadratic_expansion Y hY] at h
      linarith)
  refine ⟨m, hm, ?_, ?_⟩
  · intro f hf
    have h := hquad f hf
    change ⟪Y (directionToL2 f), directionToL2 f⟫ - m * ⟪A (directionToL2 f), directionToL2 f⟫ ≤ 0 at h
    simpa only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left] using h
  · intro f hf
    exact weight_nonnegative_of_norm_lt_one f.val (hf.trans_le hεone)
end Erdos1017.Variation
end
end
-- BoundedDirections
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_direction_of_bounded_mean_zero (f : Lp ℝ 2 μ)
    (hf : f ∈ KernelOperator.boundedL2Submodule μ) (hmean : (∫ x, f x ∂μ) = 0) :
    ∃ g : WeightDirections μ, directionToL2 g = f := by
  obtain ⟨C, hC, hbound⟩ := hf
  have htop : MemLp (fun x => f x) ∞ μ := MemLp.of_bound (Lp.memLp f).aestronglyMeasurable C hbound
  let g := htop.toLp (fun x => f x)
  have heq : boundedToL2 g = f := by
    apply Lp.ext
    exact htop.coeFn_toLp
  have hzero : boundedMean g = 0 := by
    change ⟪Lp.const 2 μ (1 : ℝ), boundedToL2 g⟫ = 0
    rw [heq, KernelOperator.inner_constant_one, hmean]
  exact ⟨⟨g, hzero⟩, heq⟩
theorem constant_one_bounded : Lp.const 2 μ (1 : ℝ) ∈ KernelOperator.boundedL2Submodule μ := by
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
  rw [hx]
  norm_num
theorem bounded_row_constant_of_annihilates_directions
    (v : Lp ℝ 2 μ) (hv : v ∈ KernelOperator.boundedL2Submodule μ)
    (hann : ∀ f : WeightDirections μ, ⟪v, directionToL2 f⟫ = 0) :
    v = (∫ x, v x ∂μ) • Lp.const 2 μ (1 : ℝ) := by
  let c := ∫ x, v x ∂μ
  let u := Lp.const 2 μ (1 : ℝ)
  have hu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  have hcenter : v - c • u ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem hv
      ((KernelOperator.boundedL2Submodule μ).smul_mem c constant_one_bounded)
  have hmean : (∫ x, (v - c • u) x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one, inner_sub_right, real_inner_smul_right]
    change ⟪u, v⟫ - c * ⟪u, u⟫ = 0
    rw [hu]
    rw [KernelOperator.inner_constant_one]
    simp [c]
  obtain ⟨f, hf⟩ := exists_direction_of_bounded_mean_zero (v - c • u) hcenter hmean
  have horth : ⟪v, v - c • u⟫ = 0 := by rw [← hf]; exact hann f
  have hunit : ⟪u, v - c • u⟫ = 0 := by
    rw [KernelOperator.inner_constant_one]
    exact hmean
  have hz : ⟪v - c • u, v - c • u⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, horth, hunit, mul_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
end Erdos1017.Variation
end
end
-- KernelBoundedRange
section
noncomputable section
open MeasureTheory
namespace Erdos1017.KernelOperator
theorem operator_range_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (f : Lp ℝ 2 μ) :
    operator K hB0 hK hB f ∈ boundedL2Submodule μ := by
  refine ⟨B * (∫ x, ‖f x‖ ∂μ), mul_nonneg hB0 (integral_nonneg (fun _ => norm_nonneg _)), ?_⟩
  filter_upwards [onL2_coe K hK hB f,
    applyKernel_bound hB ((Lp.memLp f).integrable (by norm_num))] with x hx hb
  change ‖onL2 K hK hB f x‖ ≤ _
  rwa [hx]
end Erdos1017.KernelOperator
end
end
-- RangePositiveIndex
section
noncomputable section
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
theorem positive_subspace_dimension_le_range_constraints
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] E) (hcompact : IsCompactOperator T)
    (hsym : T.toLinearMap.IsSymmetric) (C : E →ₗ[ℝ] F)
    (D : Submodule ℝ E) (hrange : ∀ x, T x ∈ D)
    (hquadratic : ∀ x ∈ D, C x = 0 → ⟪T x, x⟫ ≤ 0) :
    FiniteDimensional ℝ (positiveSpectralSubspace T) ∧
      Module.finrank ℝ (positiveSpectralSubspace T) ≤ Module.finrank ℝ F := by
  classical
  obtain ⟨ι, b, t, heigen⟩ := exists_eigen_hilbertBasis T hcompact hsym
  have hmem (i : ι) (hi : 0 < t i) : b i ∈ D := by
    have h := D.smul_mem ((t i)⁻¹) (hrange (b i))
    rwa [heigen i, inv_smul_smul₀ hi.ne'] at h
  obtain ⟨s, hs, hcard⟩ := finite_positive_indices_of_constraints_on_submodule
    T C D hquadratic b t heigen hmem
  have hout (i : ι) (hi : i ∉ s) : t i ≤ 0 := le_of_not_gt (fun hp => hi ((hs i).mpr hp))
  have hsub : positiveSpectralSubspace T ≤ Submodule.span ℝ (↑(s.image b) : Set E) := by
    simpa only [Finset.coe_image] using positiveSpectralSubspace_le_finite_span T hsym b t heigen s hout
  have hfinite := Submodule.finiteDimensional_of_le hsub
  refine ⟨hfinite, ?_⟩
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_span_finset_le_card (R := ℝ) (s.image b)).trans ((Finset.card_image_le).trans hcard))
end Erdos1017.KernelOperator
end
end
-- RegularWeightVariation
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_stationary_shift_of_weight_local_max
    (A Y : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hAcompact : IsCompactOperator A) (hYcompact : IsCompactOperator Y)
    (hA : A.toLinearMap.IsSymmetric) (hY : Y.toLinearMap.IsSymmetric)
    (hArange : ∀ f, A f ∈ KernelOperator.boundedL2Submodule μ)
    (hYrange : ∀ f, Y f ∈ KernelOperator.boundedL2Submodule μ)
    (hregular : weightFirstVariation A ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1)
    (hmax : ∀ f : WeightDirections μ, ‖f‖ < ε →
      ⟪A (Lp.const 2 μ (1 : ℝ) + directionToL2 f), Lp.const 2 μ (1 : ℝ) + directionToL2 f⟫ =
        ⟪A (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ →
      ⟪Y (Lp.const 2 μ (1 : ℝ) + directionToL2 f), Lp.const 2 μ (1 : ℝ) + directionToL2 f⟫ ≤
        ⟪Y (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫) :
    ∃ m ν : ℝ, weightFirstVariation Y = m • weightFirstVariation A ∧
      (Y - m • A) (Lp.const 2 μ (1 : ℝ)) = ν • Lp.const 2 μ (1 : ℝ) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (Y - m • A)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (Y - m • A)) ≤ 2 := by
  obtain ⟨m, hm, hquad, _⟩ := exists_multiplier_of_weight_local_max A Y hA hY hregular ε hε hεone hmax
  let M := Y - m • A
  let u := Lp.const 2 μ (1 : ℝ)
  have hMrange (f : Lp ℝ 2 μ) : M f ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem (hYrange f)
      ((KernelOperator.boundedL2Submodule μ).smul_mem m (hArange f))
  have hann (f : WeightDirections μ) : ⟪M u, directionToL2 f⟫ = 0 := by
    have h := LinearMap.congr_fun hm f
    change 2 * ⟪Y u, directionToL2 f⟫ = m * (2 * ⟪A u, directionToL2 f⟫) at h
    change ⟪Y u - m • A u, directionToL2 f⟫ = 0
    rw [inner_sub_left, real_inner_smul_left]
    linarith
  have hrow := bounded_row_constant_of_annihilates_directions (M u) (hMrange u) hann
  let C := (innerSL ℝ u).toLinearMap.prod (innerSL ℝ (A u)).toLinearMap
  have htest (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ) (hc : C f = 0) :
      ⟪M f, f⟫ ≤ 0 := by
    have hmean : (∫ x, f x ∂μ) = 0 := by
      rw [← KernelOperator.inner_constant_one]
      exact congrArg Prod.fst hc
    obtain ⟨g, hg⟩ := exists_direction_of_bounded_mean_zero f hf hmean
    have hz : weightFirstVariation A g = 0 := by
      change 2 * ⟪A u, directionToL2 g⟫ = 0
      rw [hg]
      have hh : ⟪A u, f⟫ = 0 := congrArg Prod.snd hc
      rw [hh, mul_zero]
    have h := hquad g hz
    rwa [hg] at h
  have hMcompact : IsCompactOperator M := hYcompact.sub (hAcompact.smul m)
  have hMsym : M.toLinearMap.IsSymmetric := hY.sub (hA.smul (by simp))
  have hindex := KernelOperator.positive_subspace_dimension_le_range_constraints
    M hMcompact hMsym C (KernelOperator.boundedL2Submodule μ) hMrange htest
  refine ⟨m, ∫ x, M u x ∂μ, hm, hrow, hindex.1, ?_⟩
  simpa using hindex.2
end Erdos1017.Variation
end
end
-- KernelLinearCombination
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem kernel_smul_bound {K : Ω → Ω → ℝ} {B : ℝ}
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (m : ℝ) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖m * K z.1 z.2‖ ≤ ‖m‖ * B := by
  filter_upwards [hB] with z hz
  simpa only [norm_mul] using mul_le_mul_of_nonneg_left hz (norm_nonneg m)
theorem operator_smul_kernel (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (m : ℝ) :
    operator (fun x y => m * K x y) (mul_nonneg (norm_nonneg m) hB0)
      (hK.const_mul m) (kernel_smul_bound hB m) = m • operator K hB0 hK hB := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw [smul_apply, real_inner_smul_left, operator_inner, operator_inner]
  simp_rw [mul_assoc]
  exact integral_const_mul m _
theorem stationary_of_constant_one_eigenvector
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (ν : ℝ) (heigen : operator K hB0 hK hB (Lp.const 2 μ (1 : ℝ)) =
      ν • Lp.const 2 μ (1 : ℝ)) :
    ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = ν := by
  have hrep := onL2_coe K hK hB (Lp.const 2 μ (1 : ℝ))
  change ∀ᵐ x ∂μ, operator K hB0 hK hB (Lp.const 2 μ (1 : ℝ)) x = _ at hrep
  rw [heigen] at hrep
  filter_upwards [hrep, Lp.coeFn_smul ν (Lp.const 2 μ (1 : ℝ)),
    Lp.coeFn_const 2 μ (1 : ℝ)] with x hx hm hc
  have heq : applyKernel (μ := μ) K (Lp.const 2 μ (1 : ℝ)) x = ∫ y, K x y ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
    rw [hy]
    simp
  rw [hm] at hx
  change ν * (Lp.const 2 μ (1 : ℝ)) x = _ at hx
  simpa only [hc, Function.const_apply, mul_one, heq] using hx.symm
end Erdos1017.KernelOperator
end
end
-- KernelWeightVariation
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def vertexWeight (f : WeightDirections μ) : Lp ℝ 2 μ :=
  Lp.const 2 μ (1 : ℝ) + directionToL2 f
theorem vertexWeight_integral (f : WeightDirections μ) :
    (∫ x, vertexWeight f x ∂μ) = 1 := by
  rw [← KernelOperator.inner_constant_one]
  change ⟪Lp.const 2 μ (1 : ℝ), Lp.const 2 μ (1 : ℝ) + directionToL2 f⟫ = 1
  rw [inner_add_right, KernelOperator.inner_constant_one (directionToL2 f),
    direction_integral_zero, add_zero, real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
  norm_num
theorem vertexWeight_nonnegative (f : WeightDirections μ) (hf : ‖f‖ < 1) :
    ∀ᵐ x ∂μ, 0 ≤ vertexWeight f x := by
  have hp := weight_nonnegative_of_norm_lt_one f.val hf
  filter_upwards [Lp.coeFn_add (Lp.const 2 μ (1 : ℝ)) (directionToL2 f),
    Lp.coeFn_const 2 μ (1 : ℝ), hp] with x ha hc hp
  change 0 ≤ (Lp.const 2 μ (1 : ℝ) + directionToL2 f) x
  rw [ha]
  change 0 ≤ (Lp.const 2 μ (1 : ℝ)) x + directionToL2 f x
  rw [hc]
  exact hp
def weightedPairIntegral (K : Ω → Ω → ℝ) (f : Lp ℝ 2 μ) : ℝ :=
  ∫ z : Ω × Ω, K z.1 z.2 * f z.2 * f z.1 ∂μ.prod μ
theorem weightedPairIntegral_eq (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (f : Lp ℝ 2 μ) :
    weightedPairIntegral K f = ⟪KernelOperator.operator K hB0 hK hB f, f⟫ :=
  (KernelOperator.operator_inner K hB0 hK hB f f).symm
theorem exists_stationary_kernel_of_weight_local_max
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (A Y : Ω → Ω → ℝ) {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hA : AEStronglyMeasurable (fun z : Ω × Ω => A z.1 z.2) (μ.prod μ))
    (hY : AEStronglyMeasurable (fun z : Ω × Ω => Y z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖A z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖Y z.1 z.2‖ ≤ C)
    (hAsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, A z.1 z.2 = A z.2 z.1)
    (hYsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, Y z.1 z.2 = Y z.2 z.1)
    (hregular : weightFirstVariation (KernelOperator.operator A hB0 hA hB) ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1)
    (hmax : ∀ f : WeightDirections μ, ‖f‖ < ε →
      weightedPairIntegral A (vertexWeight f) = weightedPairIntegral A (Lp.const 2 μ (1 : ℝ)) →
      weightedPairIntegral Y (vertexWeight f) ≤ weightedPairIntegral Y (Lp.const 2 μ (1 : ℝ))) :
    ∃ m ν D : ℝ, ∃ hD0 : 0 ≤ D,
      ∃ hM : AEStronglyMeasurable (fun z : Ω × Ω => Y z.1 z.2 - m * A z.1 z.2) (μ.prod μ),
      ∃ hD : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖Y z.1 z.2 - m * A z.1 z.2‖ ≤ D,
      (∀ᵐ x ∂μ, (∫ y, Y x y - m * A x y ∂μ) = ν) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace
        (KernelOperator.operator (fun x y => Y x y - m * A x y) hD0 hM hD)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace
        (KernelOperator.operator (fun x y => Y x y - m * A x y) hD0 hM hD)) ≤ 2 := by
  let TA := KernelOperator.operator A hB0 hA hB
  let TY := KernelOperator.operator Y hC0 hY hC
  have hmax' : ∀ f : WeightDirections μ, ‖f‖ < ε →
      ⟪TA (Lp.const 2 μ (1 : ℝ) + directionToL2 f), Lp.const 2 μ (1 : ℝ) + directionToL2 f⟫ =
        ⟪TA (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ →
      ⟪TY (Lp.const 2 μ (1 : ℝ) + directionToL2 f), Lp.const 2 μ (1 : ℝ) + directionToL2 f⟫ ≤
        ⟪TY (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ := by
    intro f hf he
    have hh := hmax f hf
    simp only [weightedPairIntegral_eq A hB0 hA hB, weightedPairIntegral_eq Y hC0 hY hC,
      vertexWeight] at hh
    exact hh he
  obtain ⟨m, ν, _, hrow, hfinite, hindex⟩ := exists_stationary_shift_of_weight_local_max TA TY
    (KernelOperator.operator_isCompact A hB0 hA hB) (KernelOperator.operator_isCompact Y hC0 hY hC)
    (KernelOperator.operator_symmetric A hB0 hA hB hAsym)
    (KernelOperator.operator_symmetric Y hC0 hY hC hYsym)
    (KernelOperator.operator_range_bounded A hB0 hA hB)
    (KernelOperator.operator_range_bounded Y hC0 hY hC) hregular ε hε hεone hmax'
  let D := C + ‖m‖ * B
  have hD0 : 0 ≤ D := add_nonneg hC0 (mul_nonneg (norm_nonneg m) hB0)
  have hM := hY.sub (hA.const_mul m)
  have hD := KernelOperator.kernel_sub_bound (K := Y) (L := fun x y => m * A x y)
    hC (KernelOperator.kernel_smul_bound hB m)
  have hop : KernelOperator.operator (fun x y => Y x y - m * A x y) hD0 hM hD = TY - m • TA := by
    rw [KernelOperator.operator_sub Y (fun x y => m * A x y) hC0
      (mul_nonneg (norm_nonneg m) hB0) hY (hA.const_mul m) hC (KernelOperator.kernel_smul_bound hB m),
      KernelOperator.operator_smul_kernel A hB0 hA hB m]
  refine ⟨m, ν, D, hD0, hM, hD, ?_, ?_, ?_⟩
  · apply KernelOperator.stationary_of_constant_one_eigenvector _ hD0 hM hD ν
    rwa [hop]
  · rwa [hop]
  · rwa [hop]
end Erdos1017.Variation
end
end
-- CappedWeightEdits
section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def weightedMeasure (w : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (w x))
omit [IsProbabilityMeasure μ] in
theorem weightedMeasure_probability {w : Ω → ℝ} (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hmean : ∫ x, w x ∂μ = 1) :
    IsProbabilityMeasure (weightedMeasure (μ := μ) w) := by
  constructor
  rw [weightedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw hw0, hmean]
  norm_num
theorem integral_weightedMeasure_prod (w : Ω → ℝ) (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (K : Ω → Ω → ℝ) :
    (∫ p : Ω × Ω, K p.1 p.2 ∂(weightedMeasure (μ := μ) w).prod
      (weightedMeasure (μ := μ) w)) =
      ∫ p : Ω × Ω, K p.1 p.2 * w p.2 * w p.1 ∂μ.prod μ := by
  rw [weightedMeasure, prod_withDensity₀ hw.ennreal_ofReal hw.ennreal_ofReal]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (f := fun p : Ω × Ω => ENNReal.ofReal (w p.1) * ENNReal.ofReal (w p.2))
    (hw.ennreal_ofReal.comp_fst.mul hw.ennreal_ofReal.comp_snd)]
  · apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw0,
      Measure.quasiMeasurePreserving_snd.ae hw0] with p hp1 hp2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp1,
      ENNReal.toReal_ofReal hp2, smul_eq_mul]
    ring
  · exact Filter.Eventually.of_forall (fun p => ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
def reweight (W : Model Ω μ) (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    Model Ω (weightedMeasure (μ := μ) (Variation.vertexWeight f)) := by
  haveI := weightedMeasure_probability ((Lp.memLp (Variation.vertexWeight f)).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative f hf) (Variation.vertexWeight_integral f)
  exact W.changeMeasure (withDensity_absolutelyContinuous _ _)
theorem feasible_reweight (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) : Feasible r (reweight W f hf) := by
  have := weightedMeasure_probability ((Lp.memLp (Variation.vertexWeight f)).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative f hf) (Variation.vertexWeight_integral f)
  exact feasible_changeMeasure W (withDensity_absolutelyContinuous _ _) hW
theorem density_reweight (W : Model Ω μ) (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    density (reweight W f hf) = Variation.weightedPairIntegral
      (fun x y => W.moment CappedColor.adjacency (x, y)) (Variation.vertexWeight f) / 2 := by
  unfold density Variation.weightedPairIntegral
  simpa only [reweight, DecoratedKernel.changeMeasure, DecoratedKernel.moment] using
    congrArg (fun a : ℝ => a / 2)
      (integral_weightedMeasure_prod _ (Lp.aestronglyMeasurable _).aemeasurable
        (Variation.vertexWeight_nonnegative f hf)
        (fun x y => W.moment CappedColor.adjacency (x, y)))
theorem objective_reweight (W : Model Ω μ) (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    objective (reweight W f hf) = Variation.weightedPairIntegral
      (fun x y => W.moment CappedColor.charge (x, y)) (Variation.vertexWeight f) / 2 := by
  unfold objective Variation.weightedPairIntegral
  simpa only [reweight, DecoratedKernel.changeMeasure, DecoratedKernel.moment] using
    congrArg (fun a : ℝ => a / 2)
      (integral_weightedMeasure_prod _ (Lp.aestronglyMeasurable _).aemeasurable
        (Variation.vertexWeight_nonnegative f hf)
        (fun x y => W.moment CappedColor.charge (x, y)))
theorem weightedPairIntegral_one (K : Ω → Ω → ℝ) :
    Variation.weightedPairIntegral K (Lp.const 2 μ (1 : ℝ)) =
      ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ := by
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_const 2 μ (1 : ℝ)),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_const 2 μ (1 : ℝ))] with p hp1 hp2
  simp
theorem weight_local_max (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1)
    (hd : Variation.weightedPairIntegral (fun x y => W.moment CappedColor.adjacency (x, y))
        (Variation.vertexWeight f) =
      Variation.weightedPairIntegral (fun x y => W.moment CappedColor.adjacency (x, y))
        (Lp.const 2 μ (1 : ℝ))) :
    Variation.weightedPairIntegral (fun x y => W.moment CappedColor.charge (x, y))
        (Variation.vertexWeight f) ≤
      Variation.weightedPairIntegral (fun x y => W.moment CappedColor.charge (x, y))
        (Lp.const 2 μ (1 : ℝ)) := by
  have := weightedMeasure_probability ((Lp.memLp (Variation.vertexWeight f)).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative f hf) (Variation.vertexWeight_integral f)
  have hd' := density_reweight W f hf
  rw [hd, weightedPairIntegral_one] at hd'
  have ho := hW.2 (weightedMeasure (μ := μ) (Variation.vertexWeight f))
    (withDensity_absolutelyContinuous _ _) (reweight W f hf)
    (feasible_reweight W hW.1 f hf) hd'
  rw [objective_reweight W f hf] at ho
  rw [weightedPairIntegral_one]
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp ho
end Erdos1017.CappedModel
end
end
-- DecoratedPullback
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.DecoratedKernel
variable {Ω Λ C : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace C]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ]
def pullback (W : DecoratedKernel Λ C ν) (h : Ω → Λ) (hh : MeasurePreserving h μ ν) :
    DecoratedKernel Ω C μ where
  kernel := W.kernel.comap (Prod.map h h) (hh.measurable.prodMap hh.measurable)
  markov := by infer_instance
  symm := by
    have hsym := (hh.prod hh).quasiMeasurePreserving.ae W.symm
    filter_upwards [hsym] with p hp
    exact hp
@[simp] theorem pullback_kernel (W : DecoratedKernel Λ C ν) (h : Ω → Λ)
    (hh : MeasurePreserving h μ ν) (p : Ω × Ω) :
    (W.pullback h hh).kernel p = W.kernel (h p.1, h p.2) := rfl
@[simp] theorem moment_pullback (W : DecoratedKernel Λ C ν) (h : Ω → Λ)
    (hh : MeasurePreserving h μ ν) (f : C → ℝ) (p : Ω × Ω) :
    (W.pullback h hh).moment f p = W.moment f (h p.1, h p.2) := rfl
theorem sampleLaw_pullback {ι : Type*} [Fintype ι] (W : DecoratedKernel Λ C ν)
    (h : Ω → Λ) (hh : MeasurePreserving h μ ν) (pairs : ι → Ω × Ω) :
    (W.pullback h hh).sampleLaw pairs =
      W.sampleLaw (fun i => (h (pairs i).1, h (pairs i).2)) := rfl
theorem integral_moment_pullback (W : DecoratedKernel Λ C ν) (h : Ω → Λ)
    (hh : MeasurePreserving h μ ν) (f : C → ℝ) (hf : StronglyMeasurable f) :
    (∫ p, (W.pullback h hh).moment f p ∂μ.prod μ) =
      ∫ p, W.moment f p ∂ν.prod ν := by
  have he := integral_map_of_stronglyMeasurable (μ := μ.prod μ) (hh.prod hh).measurable
    (W.stronglyMeasurable_moment hf)
  rw [(hh.prod hh).map_eq] at he
  exact he.symm
end Erdos1017.DecoratedKernel
end
end
-- CappedTransport
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem feasible_pullback (W : Model Λ ν) {r : ℕ} (hW : Feasible r W)
    (h : Ω → Λ) (hh : MeasurePreserving h μ ν) : Feasible r (W.pullback h hh) := by
  intro n hn hnr
  have hpi := measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => ν) (fun _ => hh)
  have he := hpi.quasiMeasurePreserving.ae (hW n hn hnr)
  exact he
omit [IsProbabilityMeasure ν] in
theorem density_pullback (W : Model Λ ν) (h : Ω → Λ) (hh : MeasurePreserving h μ ν) :
    density (W.pullback h hh) = density W := by
  unfold density
  rw [DecoratedKernel.integral_moment_pullback W h hh _
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable]
omit [IsProbabilityMeasure ν] in
theorem objective_pullback (W : Model Λ ν) (h : Ω → Λ) (hh : MeasurePreserving h μ ν) :
    objective (W.pullback h hh) = objective W := by
  unfold objective
  rw [DecoratedKernel.integral_moment_pullback W h hh _
    CappedColor.continuous_charge.measurable.stronglyMeasurable]
theorem exists_measurePreserving [StandardBorelSpace Ω] [StandardBorelSpace Λ]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    ∃ h : Ω → Λ, MeasurePreserving h μ ν := by
  obtain ⟨e⟩ := Graphon.MeasureIso.atomless_standardBorel_mod0MeasureIso_unitInterval Ω μ
  obtain ⟨f⟩ := Graphon.MeasureIso.atomless_standardBorel_mod0MeasureIso_unitInterval Λ ν
  refine ⟨f.invFun ∘ e.toFun, ?_⟩
  exact (show MeasurePreserving f.invFun _ ν from ⟨f.measurable_invFun, f.map_invFun⟩).comp
    (show MeasurePreserving e.toFun μ _ from ⟨e.measurable_toFun, e.map_toFun⟩)
theorem isMaximizer_of_isFixedMeasureMaximizer [StandardBorelSpace Ω] [NullSingletonClass μ]
    (W : Model Ω μ) {r : ℕ} (hW : IsFixedMeasureMaximizer r W) : IsMaximizer r W := by
  refine ⟨hW.1, ?_⟩
  intro ξ hξ hξμ V hV hd
  have : NullSingletonClass ξ := ⟨fun x => hξμ (measure_singleton x)⟩
  obtain ⟨h, hh⟩ := exists_measurePreserving (μ := μ) (ν := ξ)
  have hc := hW.2 (V.pullback h hh) (feasible_pullback V hV h hh)
    ((density_pullback V h hh).trans hd)
  rwa [objective_pullback V h hh] at hc
end Erdos1017.CappedModel
end
end
-- CappedDensityRestoration
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem adjacency_moment_mem (W : Model Ω μ) (p : Ω × Ω) :
    W.moment CappedColor.adjacency p ∈ Icc 0 1 :=
  W.moment_mem_Icc CappedColor.continuous_adjacency.measurable.stronglyMeasurable
    CappedColor.adjacency_mem p
theorem charge_le_adjacency (c : CappedColor) : CappedColor.charge c ≤ CappedColor.adjacency c := by
  change c.val.2 ≤ c.val.1
  rcases c.property with h | h
  · have h0 : c.val.1 = 0 := h.1
    have hy0 : c.val.2 = 0 := h.2
    rw [h0, hy0]
  · have h1 : c.val.1 = 1 := h.1
    rw [h1]
    exact h.2.2
theorem charge_moment_le_adjacency (W : Model Ω μ) (p : Ω × Ω) :
    W.moment CappedColor.charge p ≤ W.moment CappedColor.adjacency p := by
  have ha : Integrable CappedColor.adjacency (W.kernel p) :=
    Integrable.of_bound CappedColor.continuous_adjacency.measurable.stronglyMeasurable.aestronglyMeasurable
      1 (Filter.Eventually.of_forall (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2))
  have hy : Integrable CappedColor.charge (W.kernel p) :=
    Integrable.of_bound CappedColor.continuous_charge.measurable.stronglyMeasurable.aestronglyMeasurable
      3 (Filter.Eventually.of_forall (fun c => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
          (CappedColor.charge_mem c).2.trans (by norm_num)⟩))
  exact integral_mono hy ha charge_le_adjacency
variable [IsProbabilityMeasure μ]
theorem density_mem (W : Model Ω μ) : density W ∈ Icc 0 (1 / 2) := by
  have ha := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  have hlo := integral_nonneg (μ := μ.prod μ) (fun p => (adjacency_moment_mem W p).1)
  have hhi := integral_mono ha (integrable_const 1) (fun p => (adjacency_moment_mem W p).2)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hhi
  constructor <;> unfold density <;> linarith
theorem objective_le_density (W : Model Ω μ) : objective W ≤ density W := by
  have ha := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  have hy := integrable_bounded_moment W CappedColor.charge
    CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
  exact div_le_div_of_nonneg_right (integral_mono hy ha (charge_moment_le_adjacency W)) (by norm_num)
theorem exists_density_restoration (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (d : ℝ) (hd : d ∈ Icc 0 (1 / 2)) :
    ∃ V : Model Ω μ, Feasible r V ∧ density V = d ∧
      objective W - 3 * |density W - d| ≤ objective V := by
  by_cases hle : d ≤ density W
  · by_cases hz : density W = 0
    · have hd0 : d = 0 := le_antisymm (by simpa [hz] using hle) hd.1
      refine ⟨W, hW, hz.trans hd0.symm, ?_⟩
      simp [hz, hd0]
    · have hpos : 0 < density W := lt_of_le_of_ne (density_mem W).1 (Ne.symm hz)
      let t : unitInterval := ⟨(density W - d) / density W,
        div_nonneg (sub_nonneg.mpr hle) hpos.le,
        (div_le_one hpos).mpr (by linarith [hd.1])⟩
      have ht : (t : ℝ) * density W = density W - d := div_mul_cancel₀ _ hpos.ne'
      refine ⟨thin W t, feasible_thin W hW t, ?_, ?_⟩
      · rw [density_thin]
        nlinarith
      · rw [objective_thin, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hc := mul_le_mul_of_nonneg_left (objective_le_density W) t.property.1
        nlinarith [sub_nonneg.mpr hle]
  · have hlt : density W < d := lt_of_not_ge hle
    have hroom : 0 < 1 / 2 - density W := by linarith [hd.2]
    let t : unitInterval := ⟨(d - density W) / (1 / 2 - density W),
      div_nonneg (sub_nonneg.mpr hlt.le) hroom.le,
      (div_le_one hroom).mpr (by linarith [hd.2])⟩
    have ht : (t : ℝ) * (1 / 2 - density W) = d - density W := div_mul_cancel₀ _ hroom.ne'
    refine ⟨sprinkle W t, feasible_sprinkle W hW t, ?_, ?_⟩
    · rw [density_sprinkle]
      linarith
    · rw [objective_sprinkle, abs_of_nonpos (sub_nonpos.mpr hlt.le)]
      linarith
theorem objective_le_max_add_three_density (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hν : ν ≪ μ) (V : Model Ω ν) (hV : Feasible r V) :
    objective V ≤ objective W + 3 * |density V - density W| := by
  obtain ⟨U, hU, hd, hc⟩ := exists_density_restoration V hV (density W) (density_mem W)
  have hm := hW.2 ν hν U hU hd
  linarith
theorem weight_lipschitz_max (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    Variation.weightedPairIntegral (fun x y => W.moment CappedColor.charge (x, y))
        (Variation.vertexWeight f) -
      Variation.weightedPairIntegral (fun x y => W.moment CappedColor.charge (x, y))
        (Lp.const 2 μ (1 : ℝ)) ≤
      3 * |Variation.weightedPairIntegral (fun x y => W.moment CappedColor.adjacency (x, y))
          (Variation.vertexWeight f) -
        Variation.weightedPairIntegral (fun x y => W.moment CappedColor.adjacency (x, y))
          (Lp.const 2 μ (1 : ℝ))| := by
  have := weightedMeasure_probability ((Lp.memLp (Variation.vertexWeight f)).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative f hf) (Variation.vertexWeight_integral f)
  have he := objective_le_max_add_three_density W hW
    (weightedMeasure (μ := μ) (Variation.vertexWeight f)) (withDensity_absolutelyContinuous _ _)
    (reweight W f hf) (feasible_reweight W hW.1 f hf)
  have hd : density W = Variation.weightedPairIntegral
      (fun x y => W.moment CappedColor.adjacency (x, y)) (Lp.const 2 μ (1 : ℝ)) / 2 := by
    rw [weightedPairIntegral_one]
    rfl
  have hc : objective W = Variation.weightedPairIntegral
      (fun x y => W.moment CappedColor.charge (x, y)) (Lp.const 2 μ (1 : ℝ)) / 2 := by
    rw [weightedPairIntegral_one]
    rfl
  rw [objective_reweight W f hf, density_reweight W f hf, hd, hc, ← sub_div, abs_div] at he
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  linarith
theorem weight_lipschitz_max_of_fixed [StandardBorelSpace Ω] [NullSingletonClass μ]
    (W : Model Ω μ) {r : ℕ} (hW : IsFixedMeasureMaximizer r W)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    Variation.weightedPairIntegral (fun x y => W.moment CappedColor.charge (x, y))
        (Variation.vertexWeight f) -
      Variation.weightedPairIntegral (fun x y => W.moment CappedColor.charge (x, y))
        (Lp.const 2 μ (1 : ℝ)) ≤
      3 * |Variation.weightedPairIntegral (fun x y => W.moment CappedColor.adjacency (x, y))
          (Variation.vertexWeight f) -
        Variation.weightedPairIntegral (fun x y => W.moment CappedColor.adjacency (x, y))
          (Lp.const 2 μ (1 : ℝ))| :=
  weight_lipschitz_max W (isMaximizer_of_isFixedMeasureMaximizer W hW) f hf
end Erdos1017.CappedModel
end
end
-- DecoratedSamplingConcentration
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def pairOverlap {n : ℕ} (e f : CliquePair n) : Prop :=
  e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 ∨ e.val.2 = f.val.1 ∨ e.val.2 = f.val.2
instance {n : ℕ} : DecidableRel (pairOverlap (n := n)) := fun e f => by
  unfold pairOverlap
  infer_instance
private theorem card_left_endpoint (n : ℕ) (v : Fin n) :
    ((Finset.univ : Finset (CliquePair n)).filter (fun f => f.val.1 = v)).card ≤ n := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := (Finset.univ : Finset (CliquePair n)).filter (fun f => f.val.1 = v))
    (t := Finset.univ) (fun f : CliquePair n => f.val.2)
    (by intro f hf; simp)
    (by
      intro f hf g hg h
      apply Subtype.ext
      apply Prod.ext
      · exact (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm
      · exact h)
  simpa using h
private theorem card_right_endpoint (n : ℕ) (v : Fin n) :
    ((Finset.univ : Finset (CliquePair n)).filter (fun f => f.val.2 = v)).card ≤ n := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := (Finset.univ : Finset (CliquePair n)).filter (fun f => f.val.2 = v))
    (t := Finset.univ) (fun f : CliquePair n => f.val.1)
    (by intro f hf; simp)
    (by
      intro f hf g hg h
      apply Subtype.ext
      apply Prod.ext
      · exact h
      · exact (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm)
  simpa using h
theorem card_overlap_le (n : ℕ) (e : CliquePair n) :
    ((Finset.univ : Finset (CliquePair n)).filter (pairOverlap e)).card ≤ 4 * n := by
  classical
  let A := (Finset.univ : Finset (CliquePair n)).filter (fun f => f.val.1 = e.val.1)
  let B := (Finset.univ : Finset (CliquePair n)).filter (fun f => f.val.2 = e.val.1)
  let C := (Finset.univ : Finset (CliquePair n)).filter (fun f => f.val.1 = e.val.2)
  let D := (Finset.univ : Finset (CliquePair n)).filter (fun f => f.val.2 = e.val.2)
  have hsub : (Finset.univ : Finset (CliquePair n)).filter (pairOverlap e) ⊆
      A ∪ B ∪ C ∪ D := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with h | h | h | h
    · simp [A, h.symm]
    · simp [B, h.symm]
    · simp [C, h.symm]
    · simp [D, h.symm]
  have hA : A.card ≤ n := card_left_endpoint n e.val.1
  have hB : B.card ≤ n := card_right_endpoint n e.val.1
  have hC : C.card ≤ n := card_left_endpoint n e.val.2
  have hD : D.card ≤ n := card_right_endpoint n e.val.2
  have hcard := Finset.card_le_card hsub
  have hAB := Finset.card_union_le A B
  have hABC := Finset.card_union_le (A ∪ B) C
  have hABCD := Finset.card_union_le (A ∪ B ∪ C) D
  omega
theorem overlap_count_le (n : ℕ) :
    (∑ e : CliquePair n,
      ((Finset.univ : Finset (CliquePair n)).filter (pairOverlap e)).card) ≤ 4 * n ^ 3 := by
  classical
  have hcard : Fintype.card (CliquePair n) ≤ n * n := by
    have h := Fintype.card_subtype_le
      (fun p : Fin n × Fin n => p.1 < p.2)
    simpa using h
  calc
    (∑ e : CliquePair n,
      ((Finset.univ : Finset (CliquePair n)).filter (pairOverlap e)).card) ≤
        ∑ _e : CliquePair n, 4 * n :=
      Finset.sum_le_sum (fun e _ => card_overlap_le n e)
    _ = Fintype.card (CliquePair n) * (4 * n) := by simp
    _ ≤ (n * n) * (4 * n) := Nat.mul_le_mul_right _ hcard
    _ = 4 * n ^ 3 := by ring
theorem integral_adjacency_sum_sq_le (W : Model Ω μ) (n : ℕ) :
    (∫ c : CliquePair n → CappedColor,
      (∑ e : CliquePair n, CappedColor.adjacency (c e)) ^ 2
        ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) ≤
      (Fintype.card (CliquePair n) : ℝ) ^ 2 *
        (∫ p, W.moment CappedColor.adjacency p ∂μ.prod μ) ^ 2 + (4 * n ^ 3 : ℕ) := by
  let ν := sampledColorLaw W n
  let m : ℝ := ∫ p, W.moment CappedColor.adjacency p ∂μ.prod μ
  have hint (e f : CliquePair n) : Integrable
      (fun c : CliquePair n → CappedColor =>
        CappedColor.adjacency (c e) * CappedColor.adjacency (c f)) (ν : Measure _) := by
    let F : C(CliquePair n → CappedColor, ℝ) :=
      ⟨fun c => CappedColor.adjacency (c e) * CappedColor.adjacency (c f), by unfold CappedColor.adjacency; fun_prop⟩
    exact Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
  have hterm (e f : CliquePair n) :
      (∫ c : CliquePair n → CappedColor,
        CappedColor.adjacency (c e) * CappedColor.adjacency (c f) ∂(ν : Measure _)) ≤
        m ^ 2 + if pairOverlap e f then 1 else 0 := by
    by_cases h : pairOverlap e f
    · simp only [ite_eq_left h]
      have hle : (∫ c : CliquePair n → CappedColor,
          CappedColor.adjacency (c e) * CappedColor.adjacency (c f) ∂(ν : Measure _)) ≤ 1 := by
        have hi := integral_mono (hint e f) (integrable_const 1) (fun c => by
          have he := CappedColor.adjacency_mem (c e)
          have hf := CappedColor.adjacency_mem (c f)
          calc
            CappedColor.adjacency (c e) * CappedColor.adjacency (c f) ≤
                1 * CappedColor.adjacency (c f) :=
              mul_le_mul_of_nonneg_right he.2 hf.1
            _ ≤ 1 := by simpa using hf.2)
        simpa using hi
      nlinarith [sq_nonneg m]
    · simp only [ite_eq_right h, add_zero]
      have hdis : e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
          e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2 := by
        simp only [pairOverlap, not_or] at h
        exact h
      have heq := integral_sampledColorLaw_disjoint_pairs W n e f
        hdis.1 hdis.2.1 hdis.2.2.1 hdis.2.2.2
        ⟨CappedColor.adjacency, CappedColor.continuous_adjacency⟩
        ⟨CappedColor.adjacency, CappedColor.continuous_adjacency⟩
      change (∫ c : CliquePair n → CappedColor,
        CappedColor.adjacency (c e) * CappedColor.adjacency (c f)
        ∂(ν : Measure _)) = m * m at heq
      nlinarith [heq]
  have hsum_sq (c : CliquePair n → CappedColor) :
      (∑ e : CliquePair n, CappedColor.adjacency (c e)) ^ 2 =
        ∑ e : CliquePair n, ∑ f : CliquePair n,
          CappedColor.adjacency (c e) * CappedColor.adjacency (c f) := by
    rw [sq, Finset.sum_mul_sum]
  have hcount : (∑ e : CliquePair n, ∑ f : CliquePair n,
      if pairOverlap e f then (1 : ℝ) else 0) ≤ (4 * n ^ 3 : ℕ) := by
    have h := overlap_count_le n
    have heq : (∑ e : CliquePair n, ∑ f : CliquePair n,
        if pairOverlap e f then (1 : ℝ) else 0) =
        (∑ e : CliquePair n,
          ((Finset.univ : Finset (CliquePair n)).filter (pairOverlap e)).card : ℕ) := by
      simp
    rw [heq]
    exact_mod_cast h
  calc
    (∫ c : CliquePair n → CappedColor,
      (∑ e : CliquePair n, CappedColor.adjacency (c e)) ^ 2 ∂(ν : Measure _)) =
        ∑ e : CliquePair n, ∑ f : CliquePair n,
          ∫ c : CliquePair n → CappedColor,
            CappedColor.adjacency (c e) * CappedColor.adjacency (c f) ∂(ν : Measure _) := by
      simp_rw [hsum_sq]
      rw [integral_finsetSum Finset.univ (fun e _ =>
        integrable_finsetSum _ (fun f _ => hint e f))]
      apply Finset.sum_congr rfl
      intro e _
      rw [integral_finsetSum Finset.univ (fun f _ => hint e f)]
    _ ≤ ∑ e : CliquePair n, ∑ f : CliquePair n,
        (m ^ 2 + if pairOverlap e f then 1 else 0) := by
      apply Finset.sum_le_sum
      intro e _
      exact Finset.sum_le_sum (fun f _ => hterm e f)
    _ = (Fintype.card (CliquePair n) : ℝ) ^ 2 * m ^ 2 +
        ∑ e : CliquePair n, ∑ f : CliquePair n,
          if pairOverlap e f then (1 : ℝ) else 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      dsimp [m]
      linarith
theorem sampleDensity_sq_error_le (W : Model Ω μ) (n : ℕ) (hn : 0 < n) :
    (∫ c : CliquePair n → CappedColor, (sampleDensity c - density W) ^ 2
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) ≤ 5 / (n : ℝ) := by
  let ν := sampledColorLaw W n
  let d := density W
  let S : C(CliquePair n → CappedColor, ℝ) :=
    ⟨fun c => ∑ e : CliquePair n, CappedColor.adjacency (c e), by unfold CappedColor.adjacency; fun_prop⟩
  let A : C(CliquePair n → CappedColor, ℝ) :=
    ⟨sampleDensity, by unfold sampleDensity CappedColor.adjacency; fun_prop⟩
  have hSsq : Integrable (fun c => (S c) ^ 2) (ν : Measure _) := by
    let F : C(CliquePair n → CappedColor, ℝ) := S ^ 2
    exact Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
  have hAsq : Integrable (fun c => (A c) ^ 2) (ν : Measure _) := by
    let F : C(CliquePair n → CappedColor, ℝ) := A ^ 2
    exact Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
  have hA : Integrable (fun c => A c) (ν : Measure _) := by
    exact Integrable.of_bound A.continuous.aestronglyMeasurable ‖A‖
      (Filter.Eventually.of_forall fun c => A.norm_coe_le_norm c)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean := integral_sampleDensity W n hn
  change (∫ c, A c ∂(ν : Measure _)) = (1 - 1 / (n : ℝ)) * d at hmean
  have hsecond := integral_adjacency_sum_sq_le W n
  have hm : (∫ p, W.moment CappedColor.adjacency p ∂μ.prod μ) = 2 * d := by
    dsimp [d, density]
    ring
  rw [hm] at hsecond
  change (∫ c, (S c) ^ 2 ∂(ν : Measure _)) ≤
    (Fintype.card (CliquePair n) : ℝ) ^ 2 * (2 * d) ^ 2 + (4 * n ^ 3 : ℕ) at hsecond
  have hAsq_bound : (∫ c, (A c) ^ 2 ∂(ν : Measure _)) ≤
      ((Fintype.card (CliquePair n) : ℝ) ^ 2 * (2 * d) ^ 2 + (4 * n ^ 3 : ℕ)) /
        (n : ℝ) ^ 4 := by
    have hAeq (c : CliquePair n → CappedColor) : (A c) ^ 2 =
        (S c) ^ 2 / (n : ℝ) ^ 4 := by
      dsimp [A, S, sampleDensity]
      ring
    simp_rw [hAeq, div_eq_mul_inv, integral_mul_const]
    exact mul_le_mul_of_nonneg_right hsecond (by positivity)
  have hexpand : (∫ c : CliquePair n → CappedColor, (A c - d) ^ 2 ∂(ν : Measure _)) =
      (∫ c, (A c) ^ 2 ∂(ν : Measure _)) -
        2 * d * (∫ c, A c ∂(ν : Measure _)) + d ^ 2 := by
    have heq (c : CliquePair n → CappedColor) : (A c - d) ^ 2 =
        (A c) ^ 2 - 2 * d * A c + d ^ 2 := by ring
    simp_rw [heq]
    rw [integral_add, integral_sub, integral_const_mul, integral_const]
    · simp
    · exact hAsq
    · exact hA.const_mul _
    · exact (hAsq.sub (hA.const_mul _))
    · exact integrable_const _
  have hcard : (Fintype.card (CliquePair n) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [card_cliquePair]
    exact Nat.cast_choose_two ℝ n
  have hdal : 0 ≤ d ∧ d ≤ 1 / 2 := density_mem W
  change (∫ c : CliquePair n → CappedColor, (A c - d) ^ 2 ∂(ν : Measure _)) ≤ _
  rw [hexpand]
  calc
    (∫ c, (A c) ^ 2 ∂(ν : Measure _)) -
        2 * d * (∫ c, A c ∂(ν : Measure _)) + d ^ 2 ≤
        ((Fintype.card (CliquePair n) : ℝ) ^ 2 * (2 * d) ^ 2 + (4 * n ^ 3 : ℕ)) /
          (n : ℝ) ^ 4 - 2 * d * ((1 - 1 / (n : ℝ)) * d) + d ^ 2 := by
      rw [hmean]
      linarith [hAsq_bound]
    _ = 4 / (n : ℝ) + d ^ 2 / (n : ℝ) ^ 2 := by
      rw [hcard]
      push_cast
      field_simp
      ring
    _ ≤ 5 / (n : ℝ) := by
      have hd2 : d ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (d - 1 / 2)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn2 : (0 : ℝ) < n ^ 2 := by positivity
      have hfrac : d ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        apply (div_le_iff₀ hn2).mpr
        have heq : (1 / (n : ℝ)) * (n : ℝ) ^ 2 = n := by
          field_simp
        rw [heq]
        linarith
      calc
        4 / (n : ℝ) + d ^ 2 / (n : ℝ) ^ 2 ≤
            4 / (n : ℝ) + 1 / (n : ℝ) := by linarith
        _ = 5 / (n : ℝ) := by ring
theorem sampleDensity_sq_error_tendsto (W : Model Ω μ) :
    Tendsto (fun n => ∫ c : CliquePair n → CappedColor,
      (sampleDensity c - density W) ^ 2
        ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)))
      atTop (𝓝 0) := by
  apply squeeze_zero'
    (Filter.Eventually.of_forall fun n => integral_nonneg (fun c => sq_nonneg _))
    (Filter.eventually_ge_atTop 1 |>.mono fun n hn =>
      sampleDensity_sq_error_le W n (by omega))
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 5
theorem sampleDensity_abs_error_tendsto (W : Model Ω μ) :
    Tendsto (fun n => ∫ c : CliquePair n → CappedColor,
      |sampleDensity c - density W|
        ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (sampleDensity_sq_error_tendsto W)
    (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  let ν := sampledColorLaw W n
  let A : C(CliquePair n → CappedColor, ℝ) :=
    ⟨sampleDensity, by unfold sampleDensity CappedColor.adjacency; fun_prop⟩
  let F : C(CliquePair n → CappedColor, ℝ) :=
    ⟨fun c => |A c - density W|, by fun_prop⟩
  let G : C(CliquePair n → CappedColor, ℝ) :=
    ⟨fun c => (A c - density W) ^ 2, by fun_prop⟩
  have hF : Integrable (fun c => F c) (ν : Measure _) :=
    Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
  have hG : Integrable (fun c => G c) (ν : Measure _) :=
    Integrable.of_bound G.continuous.aestronglyMeasurable ‖G‖
      (Filter.Eventually.of_forall fun c => G.norm_coe_le_norm c)
  have hpoint (c : CliquePair n → CappedColor) :
      F c ≤ ε / 2 + G c / (2 * ε) := by
    dsimp [F, G]
    calc
      |A c - density W| ≤
          (ε ^ 2 + (A c - density W) ^ 2) / (2 * ε) := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mpr
        nlinarith [sq_nonneg (|A c - density W| - ε),
          sq_abs (A c - density W)]
      _ = ε / 2 + (A c - density W) ^ 2 / (2 * ε) := by
        field_simp
  have hupper : (∫ c, F c ∂(ν : Measure _)) ≤
      ε / 2 + (∫ c, G c ∂(ν : Measure _)) / (2 * ε) := by
    calc
      (∫ c, F c ∂(ν : Measure _)) ≤
          ∫ c, ε / 2 + G c / (2 * ε) ∂(ν : Measure _) := by
        apply integral_mono hF
          ((integrable_const _).add (hG.div_const _))
        exact hpoint
      _ = ε / 2 + (∫ c, G c ∂(ν : Measure _)) / (2 * ε) := by
        rw [integral_add (integrable_const _) (hG.div_const _)]
        simp only [integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hGsmall : (∫ c, G c ∂(ν : Measure _)) < ε ^ 2 := by
    have h := hN n hn
    change |(∫ c, G c ∂(ν : Measure _)) - 0| < ε ^ 2 at h
    rw [sub_zero, abs_of_nonneg (integral_nonneg (fun c => sq_nonneg _))] at h
    exact h
  have hfrac : (∫ c, G c ∂(ν : Measure _)) / (2 * ε) < ε / 2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  change |(∫ c, F c ∂(ν : Measure _)) - 0| < ε
  have hFnonneg : 0 ≤ ∫ c, F c ∂(ν : Measure _) :=
    integral_nonneg (fun c => by dsimp [F]; exact abs_nonneg _)
  rw [sub_zero, abs_of_nonneg hFnonneg]
  linarith
end Erdos1017.CappedModel
end
end
-- DecoratedCompactnessLaw
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory
namespace Erdos1017.DecoratedKernel
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
def jointLaw (W : DecoratedKernel Ω C μ) : ProbabilityMeasure ((Ω × Ω) × C) :=
  ⟨μ.prod μ ⊗ₘ W.kernel, inferInstance⟩
@[simp] theorem toMeasure_jointLaw (W : DecoratedKernel Ω C μ) :
    (W.jointLaw : Measure ((Ω × Ω) × C)) = μ.prod μ ⊗ₘ W.kernel := rfl
@[simp] theorem jointLaw_fst (W : DecoratedKernel Ω C μ) :
    (W.jointLaw : Measure ((Ω × Ω) × C)).fst = μ.prod μ :=
  Measure.fst_compProd _ _
theorem integral_jointLaw (W : DecoratedKernel Ω C μ)
    {F : ((Ω × Ω) × C) → ℝ} (hF : Integrable F (W.jointLaw : Measure _)) :
    ∫ z, F z ∂(W.jointLaw : Measure _) =
      ∫ p, ∫ c, F (p, c) ∂W.kernel p ∂μ.prod μ :=
  Measure.integral_compProd hF
def swapPairColor (z : (Ω × Ω) × C) : (Ω × Ω) × C := (z.1.swap, z.2)
theorem measurable_swapPairColor : Measurable (swapPairColor (Ω := Ω) (C := C)) :=
  (measurable_swap.comp measurable_fst).prodMk measurable_snd
theorem map_swapPairColor_compProd (κ : Kernel (Ω × Ω) C) [IsSFiniteKernel κ] :
    (μ.prod μ ⊗ₘ κ).map swapPairColor =
      μ.prod μ ⊗ₘ κ.comap Prod.swap measurable_swap := by
  ext s hs
  rw [Measure.map_apply measurable_swapPairColor hs,
    Measure.compProd_apply (hs.preimage measurable_swapPairColor), Measure.compProd_apply hs]
  have h := lintegral_map
    (Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.swap measurable_swap) hs)
    (μ := μ.prod μ) measurable_swap
  rw [Measure.prod_swap] at h
  have hpre (p : Ω × Ω) :
      Prod.mk p ⁻¹' (swapPairColor ⁻¹' s) = Prod.mk p.swap ⁻¹' s := rfl
  simpa only [hpre, Kernel.comap_apply, Prod.swap_swap] using h.symm
theorem jointLaw_swapPairColor (W : DecoratedKernel Ω C μ) :
    W.jointLaw.map swapPairColor = W.jointLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.prod μ ⊗ₘ W.kernel).map swapPairColor = μ.prod μ ⊗ₘ W.kernel
  rw [map_swapPairColor_compProd]
  exact Measure.compProd_congr W.symm
omit [MeasurableSpace Ω] [MeasurableSpace C] in
theorem continuous_swapPairColor [TopologicalSpace Ω] [TopologicalSpace C] : Continuous (swapPairColor (Ω := Ω) (C := C)) :=
  (continuous_swap.comp continuous_fst).prodMk continuous_snd
section Compact
variable [MetricSpace Ω] [MetricSpace C] [CompactSpace Ω] [CompactSpace C]
  [BorelSpace Ω] [BorelSpace C]
theorem exists_jointLaw_subsequence (W : ℕ → DecoratedKernel Ω C μ) :
    ∃ (ρ : ProbabilityMeasure ((Ω × Ω) × C)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => (W (φ n)).jointLaw) atTop (𝓝 ρ) ∧
      (ρ : Measure ((Ω × Ω) × C)).fst = μ.prod μ ∧
      ρ.map swapPairColor = ρ := by
  obtain ⟨ρ, φ, hφ, hconv⟩ := CompactSpace.tendsto_subseq (fun n => (W n).jointLaw)
  change Tendsto (fun n => (W (φ n)).jointLaw) atTop (𝓝 ρ) at hconv
  let base : ProbabilityMeasure (Ω × Ω) := ⟨μ.prod μ, inferInstance⟩
  have hfst : ρ.map Prod.fst = base := by
    apply tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hconv continuous_fst)
    have hconst (n : ℕ) : (W (φ n)).jointLaw.map Prod.fst =
        base := by
      apply ProbabilityMeasure.toMeasure_injective
      exact jointLaw_fst (W (φ n))
    simpa only [Function.comp_apply, hconst] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        base) atTop (𝓝 base))
  refine ⟨ρ, φ, hφ, hconv, congrArg ProbabilityMeasure.toMeasure hfst, ?_⟩
  apply tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hconv continuous_swapPairColor)
  simpa only [Function.comp_apply, jointLaw_swapPairColor] using hconv
end Compact
end Erdos1017.DecoratedKernel
end
end
-- DecoratedCompactnessDisintegration
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory
namespace Erdos1017.DecoratedKernel
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
def ofJointLaw [StandardBorelSpace C] [Nonempty C]
    (ρ : ProbabilityMeasure ((Ω × Ω) × C))
    (hmarg : (ρ : Measure ((Ω × Ω) × C)).fst = μ.prod μ)
    (hsymm : ρ.map swapPairColor = ρ) : DecoratedKernel Ω C μ where
  kernel := (ρ : Measure ((Ω × Ω) × C)).condKernel
  markov := inferInstance
  symm := by
    have hdis : μ.prod μ ⊗ₘ (ρ : Measure ((Ω × Ω) × C)).condKernel =
        (ρ : Measure ((Ω × Ω) × C)) := by
      rw [← hmarg]
      exact Measure.disintegrate (ρ : Measure ((Ω × Ω) × C))
        (ρ : Measure ((Ω × Ω) × C)).condKernel
    have hswap : μ.prod μ ⊗ₘ
        ((ρ : Measure ((Ω × Ω) × C)).condKernel.comap Prod.swap measurable_swap) =
        μ.prod μ ⊗ₘ (ρ : Measure ((Ω × Ω) × C)).condKernel := by
      rw [← map_swapPairColor_compProd, hdis]
      exact congrArg ProbabilityMeasure.toMeasure hsymm
    have h := Kernel.ae_eq_of_compProd_eq hswap
    filter_upwards [h] with p hp
    exact hp
@[simp] theorem jointLaw_ofJointLaw [StandardBorelSpace C] [Nonempty C]
    (ρ : ProbabilityMeasure ((Ω × Ω) × C))
    (hmarg : (ρ : Measure ((Ω × Ω) × C)).fst = μ.prod μ)
    (hsymm : ρ.map swapPairColor = ρ) :
    (ofJointLaw ρ hmarg hsymm).jointLaw = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  change μ.prod μ ⊗ₘ (ρ : Measure ((Ω × Ω) × C)).condKernel = _
  rw [← hmarg]
  exact Measure.disintegrate (ρ : Measure ((Ω × Ω) × C))
    (ρ : Measure ((Ω × Ω) × C)).condKernel
section Compact
variable [MetricSpace Ω] [MetricSpace C] [CompactSpace Ω] [CompactSpace C]
  [BorelSpace Ω] [BorelSpace C] [Nonempty C]
theorem exists_jointLaw_limit (W : ℕ → DecoratedKernel Ω C μ) :
    ∃ (V : DecoratedKernel Ω C μ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => (W (φ n)).jointLaw) atTop (𝓝 V.jointLaw) := by
  obtain ⟨ρ, φ, hφ, hconv, hmarg, hsymm⟩ := exists_jointLaw_subsequence W
  exact ⟨ofJointLaw ρ hmarg hsymm, φ, hφ,
    (jointLaw_ofJointLaw ρ hmarg hsymm).symm ▸ hconv⟩
end Compact
end Erdos1017.DecoratedKernel
end
end
-- KernelCutOperator
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
def graphonDifference (U W : Graphon Ω μ) (x y : Ω) : ℝ :=
  U.toAEEqFun (x, y) - W.toAEEqFun (x, y)
omit [IsProbabilityMeasure μ] in
theorem graphonDifference_measurable (U W : Graphon Ω μ) :
    AEStronglyMeasurable
      (fun z : Ω × Ω => graphonDifference U W z.1 z.2) (μ.prod μ) :=
  U.toAEEqFun.aestronglyMeasurable.sub W.toAEEqFun.aestronglyMeasurable
omit [IsProbabilityMeasure μ] in
theorem graphonDifference_bound (U W : Graphon Ω μ) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖graphonDifference U W z.1 z.2‖ ≤ 1 := by
  filter_upwards [U.ae_mem_Icc, W.ae_mem_Icc] with z hu hw
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> dsimp [graphonDifference] <;> linarith [hu.1, hu.2, hw.1, hw.2]
omit [IsProbabilityMeasure μ] in
theorem graphonDifference_symmetric (U W : Graphon Ω μ) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ,
      graphonDifference U W z.1 z.2 = graphonDifference U W z.2 z.1 := by
  filter_upwards [U.symm_ae, W.symm_ae] with z hu hw
  exact congrArg₂ (· - ·) hu.symm hw.symm
private theorem weighted_integrable (U W : Graphon Ω μ) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfbound : ∀ x, |f x| ≤ 1) (hgbound : ∀ x, |g x| ≤ 1) :
    Integrable (fun z : Ω × Ω => f z.1 * g z.2 * graphonDifference U W z.1 z.2)
      (μ.prod μ) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((hf.comp measurable_fst).aestronglyMeasurable.mul
      (hg.comp measurable_snd).aestronglyMeasurable |>.mul
        (graphonDifference_measurable U W))
  filter_upwards [graphonDifference_bound U W] with z hz
  change ‖f z.1 * g z.2 * graphonDifference U W z.1 z.2‖ ≤ 1
  simp only [norm_mul, Real.norm_eq_abs] at hz ⊢
  calc
    |f z.1| * |g z.2| * |graphonDifference U W z.1 z.2| ≤ (1 * 1) * 1 :=
      mul_le_mul (mul_le_mul (hfbound z.1) (hgbound z.2)
        (abs_nonneg _) (by norm_num)) hz (abs_nonneg _) (by norm_num)
    _ = 1 := by norm_num
private theorem positive_weighted_le (U W : Graphon Ω μ) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfbound : ∀ x, f x ∈ Set.Icc 0 1) (hgbound : ∀ x, g x ∈ Set.Icc 0 1) :
    |∫ z : Ω × Ω, f z.1 * g z.2 * graphonDifference U W z.1 z.2 ∂μ.prod μ| ≤
      Graphon.cutNormDiff U W := by
  rw [integral_prod _ (weighted_integrable U W f g hf hg
    (fun x => by rw [abs_of_nonneg (hfbound x).1]; exact (hfbound x).2)
    (fun x => by rw [abs_of_nonneg (hgbound x).1]; exact (hgbound x).2))]
  exact Graphon.abs_weighted_integral_diff_le U W f g hf hg hfbound hgbound
theorem abs_signed_weighted_graphonDifference_le (U W : Graphon Ω μ) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfbound : ∀ x, |f x| ≤ 1) (hgbound : ∀ x, |g x| ≤ 1) :
    |∫ z : Ω × Ω, f z.1 * g z.2 * graphonDifference U W z.1 z.2 ∂μ.prod μ| ≤
      4 * Graphon.cutNormDiff U W := by
  let fp := fun x => max (f x) 0
  let fn := fun x => max (-f x) 0
  let gp := fun x => max (g x) 0
  let gn := fun x => max (-g x) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfn : Measurable fn := hf.neg.max measurable_const
  have hgp : Measurable gp := hg.max measurable_const
  have hgn : Measurable gn := hg.neg.max measurable_const
  have hfpb (x) : fp x ∈ Set.Icc 0 1 :=
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hfbound x)) (by norm_num)⟩
  have hfnb (x) : fn x ∈ Set.Icc 0 1 :=
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hfbound x)) (by norm_num)⟩
  have hgpb (x) : gp x ∈ Set.Icc 0 1 :=
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hgbound x)) (by norm_num)⟩
  have hgnb (x) : gn x ∈ Set.Icc 0 1 :=
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hgbound x)) (by norm_num)⟩
  let J := fun a b : Ω → ℝ =>
    ∫ z : Ω × Ω, a z.1 * b z.2 * graphonDifference U W z.1 z.2 ∂μ.prod μ
  have hi a b (ha : Measurable a) (hb : Measurable b)
      (hab : ∀ x, a x ∈ Set.Icc 0 1) (hbb : ∀ x, b x ∈ Set.Icc 0 1) :=
    weighted_integrable U W a b ha hb
      (fun x => by rw [abs_of_nonneg (hab x).1]; exact (hab x).2)
      (fun x => by rw [abs_of_nonneg (hbb x).1]; exact (hbb x).2)
  have heq : J f g = (J fp gp - J fp gn) - (J fn gp - J fn gn) := by
    have hf' (x) : f x = fp x - fn x := by
      dsimp [fp, fn]
      simp only [max_def]
      split_ifs <;> linarith
    have hg' (x) : g x = gp x - gn x := by
      dsimp [gp, gn]
      simp only [max_def]
      split_ifs <;> linarith
    have heq : (fun z : Ω × Ω => f z.1 * g z.2 * graphonDifference U W z.1 z.2) =
        (fun z => (fp z.1 * gp z.2 * graphonDifference U W z.1 z.2 -
          fp z.1 * gn z.2 * graphonDifference U W z.1 z.2) -
          (fn z.1 * gp z.2 * graphonDifference U W z.1 z.2 -
          fn z.1 * gn z.2 * graphonDifference U W z.1 z.2)) := by
      funext z
      rw [hf' z.1, hg' z.2]
      ring
    dsimp only [J]
    rw [heq]
    simpa only [Pi.sub_apply] using
      (integral_sub
        ((hi fp gp hfp hgp hfpb hgpb).sub (hi fp gn hfp hgn hfpb hgnb))
        ((hi fn gp hfn hgp hfnb hgpb).sub (hi fn gn hfn hgn hfnb hgnb))).trans
        (congrArg₂ (· - ·)
          (integral_sub (hi fp gp hfp hgp hfpb hgpb) (hi fp gn hfp hgn hfpb hgnb))
          (integral_sub (hi fn gp hfn hgp hfnb hgpb) (hi fn gn hfn hgn hfnb hgnb)))
  change |J f g| ≤ _
  rw [heq]
  have h1 := positive_weighted_le U W fp gp hfp hgp hfpb hgpb
  have h2 := positive_weighted_le U W fp gn hfp hgn hfpb hgnb
  have h3 := positive_weighted_le U W fn gp hfn hgp hfnb hgpb
  have h4 := positive_weighted_le U W fn gn hfn hgn hfnb hgnb
  exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans (by
    change |J fp gp| + |J fp gn| + (|J fn gp| + |J fn gn|) ≤ _
    linarith))
def graphonDifferenceOperator (U W : Graphon Ω μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  operator (graphonDifference U W) (by norm_num)
    (graphonDifference_measurable U W) (graphonDifference_bound U W)
theorem graphonDifference_eigenvalue_cube_le (U W : Graphon Ω μ)
    (f : Lp ℝ 2 μ) (t : ℝ) (ht : t ≠ 0) (hnorm : ‖f‖ = 1)
    (heigen : graphonDifferenceOperator U W f = t • f) :
    |t| ^ 3 ≤ 4 * Graphon.cutNormDiff U W := by
  let u := fun x => max (-1 : ℝ) (min 1 (|t| * f x))
  have hum : Measurable u := measurable_const.max
    (measurable_const.min ((Lp.stronglyMeasurable f).measurable.const_mul |t|))
  have hub (x) : |u x| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hueq : ∀ᵐ x ∂μ, u x = |t| * f x := by
    have hb := eigenfunction_bound (graphonDifference U W) (by norm_num)
      (graphonDifference_measurable U W) (graphonDifference_bound U W)
      f t ht heigen
    filter_upwards [hb] with x hx
    have hx' : |t| * |f x| ≤ 1 := by
      have := (le_div_iff₀ (norm_pos_iff.mpr ht)).mp hx
      simpa [hnorm, Real.norm_eq_abs, mul_comm] using this
    have hval : abs (|t| * f x) ≤ 1 := by
      simpa only [abs_mul, abs_abs] using hx'
    dsimp [u]
    rw [min_eq_right (abs_le.mp hval).2, max_eq_right (abs_le.mp hval).1]
  have hinner : ⟪graphonDifferenceOperator U W f, f⟫ = t := by
    rw [heigen, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
    ring
  have heq : (∫ z : Ω × Ω, u z.1 * u z.2 * graphonDifference U W z.1 z.2 ∂μ.prod μ) =
      |t| ^ 2 * t := by
    calc
      _ = ∫ z : Ω × Ω, |t| ^ 2 *
          (graphonDifference U W z.1 z.2 * f z.2 * f z.1) ∂μ.prod μ := by
        apply integral_congr_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hueq,
          Measure.quasiMeasurePreserving_snd.ae hueq] with z hx hy
        rw [hx, hy]
        ring
      _ = |t| ^ 2 * t := by
        rw [integral_const_mul, ← operator_inner (graphonDifference U W) (by norm_num)
          (graphonDifference_measurable U W) (graphonDifference_bound U W)]
        exact congrArg (|t| ^ 2 * ·) hinner
  have h := abs_signed_weighted_graphonDifference_le U W u u hum hum hub hub
  rw [heq] at h
  convert h using 1
  rw [abs_mul, abs_pow, abs_abs]
  ring
theorem graphonDifferenceOperator_norm_cube_le
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] (U W : Graphon Ω μ) :
    ‖graphonDifferenceOperator U W‖ ^ 3 ≤ 4 * Graphon.cutNormDiff U W := by
  let T := graphonDifferenceOperator U W
  have hs : T.IsSymmetric := operator_symmetric (graphonDifference U W) (by norm_num)
    (graphonDifference_measurable U W) (graphonDifference_bound U W)
    (graphonDifference_symmetric U W)
  have hc : IsCompactOperator T := operator_isCompact (graphonDifference U W) (by norm_num)
    (graphonDifference_measurable U W) (graphonDifference_bound U W)
  by_cases hT : ‖T‖ = 0
  · change ‖T‖ ^ 3 ≤ _
    rw [hT]
    simpa only [zero_pow (show (3 : ℕ) ≠ 0 by decide)] using
      mul_nonneg (show 0 ≤ (4 : ℝ) by norm_num) (Graphon.cutNormDiff_nonneg U W)
  have : Nontrivial (Lp ℝ 2 μ) := by
    by_contra h
    have : Subsingleton (Lp ℝ 2 μ) := not_nontrivial_iff_subsingleton.mp h
    exact hT (by simp)
  have hspec : ‖T‖ ∈ spectrum ℝ T ∨ -‖T‖ ∈ spectrum ℝ T := by
    by_contra! h
    have h1 : algebraMap ℝ ℝ ‖T‖ ∈ resolventSet ℝ T := by
      simpa only [spectrum, Set.mem_compl_iff, not_not,
        Algebra.algebraMap_self, RingHom.id_apply] using h.1
    have h2 : -algebraMap ℝ ℝ ‖T‖ ∈ resolventSet ℝ T := by
      simpa only [spectrum, Set.mem_compl_iff, not_not,
        Algebra.algebraMap_self, RingHom.id_apply] using h.2
    obtain ⟨c, hc0, hcle⟩ := T.abs_rayleighQuotient_le_of_norm_mem_resolventSet h1 h2
    have hle : ‖T‖ ≤ ‖T‖ - c := by
      calc
        ‖T‖ = ⨆ x, |T.rayleighQuotient x| := T.norm_eq_iSup_rayleighQuotient hs
        _ ≤ ‖T‖ - c := ciSup_le hcle
    linarith
  have heigen (t : ℝ) (ht : t ≠ 0) (htspec : t ∈ spectrum ℝ T) :
      |t| ^ 3 ≤ 4 * Graphon.cutNormDiff U W := by
    obtain ⟨v, hv⟩ := ((hc.hasEigenvalue_iff_mem_spectrum ht).mpr htspec).exists_hasEigenvector
    let f := ‖v‖⁻¹ • v
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.2
    have hfnorm : ‖f‖ = 1 := by
      simp [f, norm_smul, hv0]
    apply graphonDifference_eigenvalue_cube_le U W f t ht hfnorm
    change T (‖v‖⁻¹ • v) = t • (‖v‖⁻¹ • v)
    have hveq : T v = t • v := hv.apply_eq_smul
    rw [map_smul, hveq, smul_smul, smul_smul, mul_comm]
  rcases hspec with h | h
  · simpa only [abs_of_nonneg (norm_nonneg T)] using heigen ‖T‖ hT h
  · simpa only [abs_neg, abs_of_nonneg (norm_nonneg T)] using
      heigen (-‖T‖) (neg_ne_zero.mpr hT) h
def kernelCutNorm (K : Ω → Ω → ℝ) : ℝ :=
  ⨆ (S : Set Ω) (_ : MeasurableSet S) (T : Set Ω) (_ : MeasurableSet T),
    |∫ z in S ×ˢ T, K z.1 z.2 ∂μ.prod μ|
omit [IsProbabilityMeasure μ] in
theorem kernelCutNorm_nonneg (K : Ω → Ω → ℝ) : 0 ≤ kernelCutNorm (μ := μ) K := by
  apply Real.iSup_nonneg
  intro S
  apply Real.iSup_nonneg
  intro _
  apply Real.iSup_nonneg
  intro T
  apply Real.iSup_nonneg
  intro _
  exact abs_nonneg _
omit [IsProbabilityMeasure μ] in
theorem kernelCutNorm_congr {K L : Ω → Ω → ℝ}
    (h : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = L z.1 z.2) :
    kernelCutNorm (μ := μ) K = kernelCutNorm (μ := μ) L := by
  unfold kernelCutNorm
  congr 1
  funext S
  congr 1
  funext hS
  congr 1
  funext T
  congr 1
  funext hT
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae h)
omit [IsProbabilityMeasure μ] in
theorem kernelCutNorm_const_mul (K : Ω → Ω → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    kernelCutNorm (μ := μ) (fun x y => c * K x y) = c * kernelCutNorm (μ := μ) K := by
  unfold kernelCutNorm
  simp_rw [integral_const_mul, abs_mul, abs_of_nonneg hc,
    Real.mul_iSup_of_nonneg hc]
private def graphonOfKernel (K : Ω → Ω → ℝ)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (hbound : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 ∈ Set.Icc 0 1) : Graphon Ω μ where
  toAEEqFun := AEEqFun.mk (fun z : Ω × Ω => K z.1 z.2) hK
  symm' := by
    have heq := AEEqFun.coeFn_mk (fun z : Ω × Ω => K z.1 z.2) hK
    filter_upwards [heq, ae_prod_swap heq, hsym] with z hz hswap hs
    exact hswap.trans (hs.symm.trans hz.symm)
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_mk (fun z : Ω × Ω => K z.1 z.2) hK, hbound] with z hz hb
    rwa [hz]
private theorem graphonOfKernel_coe (K : Ω → Ω → ℝ)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (hbound : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 ∈ Set.Icc 0 1) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, (graphonOfKernel K hK hsym hbound).toAEEqFun z = K z.1 z.2 :=
  AEEqFun.coeFn_mk _ _
theorem operator_norm_cube_le_cutNorm
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 < B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1) :
    ‖operator K hB0.le hK hB‖ ^ 3 ≤ 4 * B ^ 2 * kernelCutNorm (μ := μ) K := by
  let P := fun x y => (K x y / B + 1) / 2
  let Q := fun x y => (1 - K x y / B) / 2
  have hP : AEStronglyMeasurable (fun z : Ω × Ω => P z.1 z.2) (μ.prod μ) := by
    simpa only [P, div_eq_mul_inv] using ((hK.mul_const B⁻¹).add_const 1).mul_const (2⁻¹ : ℝ)
  have hQ : AEStronglyMeasurable (fun z : Ω × Ω => Q z.1 z.2) (μ.prod μ) := by
    simpa only [Q, div_eq_mul_inv, sub_eq_neg_add, Pi.neg_apply] using
      ((hK.mul_const B⁻¹).neg.add_const 1).mul_const (2⁻¹ : ℝ)
  have hPs : ∀ᵐ z : Ω × Ω ∂μ.prod μ, P z.1 z.2 = P z.2 z.1 := by
    filter_upwards [hsym] with z hz
    simp only [P, hz]
  have hQs : ∀ᵐ z : Ω × Ω ∂μ.prod μ, Q z.1 z.2 = Q z.2 z.1 := by
    filter_upwards [hsym] with z hz
    simp only [Q, hz]
  have hPb : ∀ᵐ z : Ω × Ω ∂μ.prod μ, P z.1 z.2 ∈ Set.Icc 0 1 := by
    filter_upwards [hB] with z hz
    have h : |K z.1 z.2 / B| ≤ 1 := by
      rw [abs_div, abs_of_pos hB0]
      exact (div_le_one hB0).mpr (by simpa only [Real.norm_eq_abs] using hz)
    dsimp [P]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have hQb : ∀ᵐ z : Ω × Ω ∂μ.prod μ, Q z.1 z.2 ∈ Set.Icc 0 1 := by
    filter_upwards [hB] with z hz
    have h : |K z.1 z.2 / B| ≤ 1 := by
      rw [abs_div, abs_of_pos hB0]
      exact (div_le_one hB0).mpr (by simpa only [Real.norm_eq_abs] using hz)
    dsimp [Q]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  let U := graphonOfKernel P hP hPs hPb
  let W := graphonOfKernel Q hQ hQs hQb
  have heq : ∀ᵐ z : Ω × Ω ∂μ.prod μ,
      K z.1 z.2 = B * graphonDifference U W z.1 z.2 := by
    filter_upwards [graphonOfKernel_coe P hP hPs hPb,
      graphonOfKernel_coe Q hQ hQs hQb] with z hp hq
    change K z.1 z.2 = B * (U.toAEEqFun z - W.toAEEqFun z)
    rw [hp, hq]
    dsimp [P, Q]
    field_simp
    ring
  have hop : operator K hB0.le hK hB = B • graphonDifferenceOperator U W := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_right ℝ
    intro g
    rw [smul_apply, real_inner_smul_left,
      operator_inner K hB0.le hK hB]
    change _ = B * ⟪operator (graphonDifference U W) (by norm_num)
      (graphonDifference_measurable U W) (graphonDifference_bound U W) f, g⟫
    rw [operator_inner, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [heq] with z hz
    rw [hz]
    ring
  have hcut : kernelCutNorm (μ := μ) K = B * Graphon.cutNormDiff U W := by
    calc
      _ = kernelCutNorm (μ := μ) (fun x y => B * graphonDifference U W x y) :=
        kernelCutNorm_congr heq
      _ = B * kernelCutNorm (μ := μ) (graphonDifference U W) :=
        kernelCutNorm_const_mul _ B hB0.le
      _ = B * Graphon.cutNormDiff U W := rfl
  rw [hop, norm_smul, Real.norm_eq_abs, abs_of_pos hB0, mul_pow, hcut]
  have h := mul_le_mul_of_nonneg_left
    (graphonDifferenceOperator_norm_cube_le U W) (pow_nonneg hB0.le 3)
  nlinarith
end Erdos1017.KernelOperator
end
end
-- DecoratedMomentTesting
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace Erdos1017.DecoratedKernel
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [BorelSpace Ω]
  [SecondCountableTopology Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
def weightedIntegral (U : Graphon Ω μ) (g h : Ω →ᵇ ℝ) : ℝ :=
  ∫ p : Ω × Ω, g p.1 * h p.2 * U.toAEEqFun p ∂μ.prod μ
theorem integrable_weighted (U : Graphon Ω μ) (g h : Ω →ᵇ ℝ) :
    Integrable (fun p : Ω × Ω => g p.1 * h p.2 * U.toAEEqFun p) (μ.prod μ) := by
  apply (SymmKernel.graphon_integrable U).bdd_mul (c := ‖g‖ * ‖h‖)
    ((g.continuous.comp continuous_fst).mul
      (h.continuous.comp continuous_snd)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by
    change ‖g p.1 * h p.2‖ ≤ ‖g‖ * ‖h‖
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm p.1) (h.norm_coe_le_norm p.2)
      (norm_nonneg _) (norm_nonneg _))
theorem abs_weightedIntegral_sub_le (U V : Graphon Ω μ) (g h : Ω →ᵇ ℝ) :
    |weightedIntegral U g h - weightedIntegral V g h| ≤
      4 * (‖g‖ + 1) * (‖h‖ + 1) * Graphon.cutNormDiff U V := by
  let a := ‖g‖ + 1
  let b := ‖h‖ + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let g' : Ω → ℝ := fun x => g x / a
  let h' : Ω → ℝ := fun x => h x / b
  have hg' : Measurable g' := g.continuous.measurable.div_const a
  have hh' : Measurable h' := h.continuous.measurable.div_const b
  have hgb (x) : |g' x| ≤ 1 := by
    dsimp [g']
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    have hx : |g x| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
    exact hx.trans (by dsimp [a]; linarith)
  have hhb (x) : |h' x| ≤ 1 := by
    dsimp [h']
    rw [abs_div, abs_of_pos hb, div_le_one hb]
    have hx : |h x| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm x
    exact hx.trans (by dsimp [b]; linarith)
  have hcut := KernelOperator.abs_signed_weighted_graphonDifference_le U V g' h' hg' hh' hgb hhb
  have heq : weightedIntegral U g h - weightedIntegral V g h =
      a * b * ∫ p : Ω × Ω, g' p.1 * h' p.2 *
        KernelOperator.graphonDifference U V p.1 p.2 ∂μ.prod μ := by
    rw [weightedIntegral, weightedIntegral, ← integral_sub (integrable_weighted U g h)
      (integrable_weighted V g h), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    dsimp [g', h', KernelOperator.graphonDifference]
    field_simp
  rw [heq, abs_mul, abs_of_pos (mul_pos ha hb)]
  have hmul := mul_le_mul_of_nonneg_left hcut (mul_nonneg ha.le hb.le)
  dsimp [a, b] at hmul ⊢
  nlinarith
theorem weightedIntegral_tendsto (U : ℕ → Graphon Ω μ) (V : Graphon Ω μ)
    (hcut : ∀ ε > 0, ∃ N, ∀ n ≥ N, Graphon.cutNormDiff (U n) V < ε)
    (g h : Ω →ᵇ ℝ) :
    Tendsto (fun n => weightedIntegral (U n) g h) atTop (𝓝 (weightedIntegral V g h)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let K := 4 * (‖g‖ + 1) * (‖h‖ + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨N, hN⟩ := hcut (ε / K) (div_pos hε hK)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  calc
    _ ≤ K * Graphon.cutNormDiff (U n) V := abs_weightedIntegral_sub_le (U n) V g h
    _ < K * (ε / K) := mul_lt_mul_of_pos_left (hN n hn) hK
    _ = ε := mul_div_cancel₀ ε hK.ne'
theorem graphon_eq_of_weightedIntegral_eq (U V : Graphon Ω μ)
    (htest : ∀ g h : Ω →ᵇ ℝ, weightedIntegral U g h = weightedIntegral V g h) : U = V := by
  let ρ (W : Graphon Ω μ) : Measure (Ω × Ω) :=
    (μ.prod μ).withDensity (fun p => ENNReal.ofReal (W.toAEEqFun p))
  have hρ (W : Graphon Ω μ) : ρ W ≤ μ.prod μ := by
    calc
      ρ W ≤ (μ.prod μ).withDensity 1 := withDensity_mono (by
        filter_upwards [W.ae_mem_Icc] with p hp
        exact (ENNReal.ofReal_le_ofReal hp.2).trans_eq (by simp))
      _ = μ.prod μ := withDensity_one
  have hfinite (W : Graphon Ω μ) : IsFiniteMeasure (ρ W) :=
    isFiniteMeasure_of_le (μ.prod μ) (hρ W)
  have htestρ (W : Graphon Ω μ) (g h : Ω →ᵇ ℝ) :
      (∫ p : Ω × Ω, g p.1 * h p.2 ∂ρ W) = weightedIntegral W g h := by
    dsimp only [ρ]
    rw [integral_withDensity_eq_integral_toReal_smul₀
      W.toAEEqFun.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [W.ae_mem_Icc] with p hp
    simp only [ENNReal.toReal_ofReal hp.1, smul_eq_mul]
    ring
  have hmeasure : ρ U = ρ V := by
    let := hfinite U
    let := hfinite V
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro g h
    rw [htestρ, htestρ]
    exact htest g h
  have hae := (withDensity_eq_iff_of_sigmaFinite
    U.toAEEqFun.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    V.toAEEqFun.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp hmeasure
  apply Graphon.ext
  apply SymmKernel.ext
  apply AEEqFun.ext
  filter_upwards [hae, U.ae_mem_Icc, V.ae_mem_Icc] with p hp hu hv
  have hp' := congrArg ENNReal.toReal hp
  simpa only [ENNReal.toReal_ofReal hu.1, ENNReal.toReal_ofReal hv.1] using hp'
end Erdos1017.DecoratedKernel
end
end
-- DecoratedMomentIdentification
section
noncomputable section
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace Erdos1017.DecoratedKernel
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  [MetricSpace Ω] [MetricSpace C] [CompactSpace Ω] [CompactSpace C]
  [BorelSpace Ω] [BorelSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]
def jointMomentTest (g h : Ω →ᵇ ℝ) (f : C(C, ℝ)) : ((Ω × Ω) × C) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => g z.1.1 * h z.1.2 * f z.2,
      ((g.continuous.comp (continuous_fst.comp continuous_fst)).mul
        (h.continuous.comp (continuous_snd.comp continuous_fst))).mul
          (f.continuous.comp continuous_snd)⟩
theorem weightedIntegral_eq_jointMomentTest (W : DecoratedKernel Ω C μ)
    (f : C(C, ℝ)) (hbound : ∀ c, f c ∈ Set.Icc 0 1) (g h : Ω →ᵇ ℝ) :
    weightedIntegral (W.momentGraphon f f.continuous.stronglyMeasurable hbound) g h =
      ∫ z, jointMomentTest g h f z ∂(W.jointLaw : Measure _) := by
  rw [W.integral_jointLaw ((jointMomentTest g h f).integrable _)]
  simp only [jointMomentTest, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk, integral_const_mul]
  unfold weightedIntegral
  apply integral_congr_ae
  filter_upwards [AEEqFun.coeFn_mk (W.moment f)
    (W.stronglyMeasurable_moment f.continuous.stronglyMeasurable).aestronglyMeasurable]
    with p hp
  simpa only [momentGraphon, moment] using congrArg (fun r : ℝ => g p.1 * h p.2 * r) hp
theorem momentGraphon_eq_of_jointLaw_tendsto
    (W : ℕ → DecoratedKernel Ω C μ) (V : DecoratedKernel Ω C μ)
    (f : C(C, ℝ)) (hbound : ∀ c, f c ∈ Set.Icc 0 1) (L : Graphon Ω μ)
    (hweak : Tendsto (fun n => (W n).jointLaw) atTop (𝓝 V.jointLaw))
    (hcut : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff ((W n).momentGraphon f f.continuous.stronglyMeasurable hbound) L < ε) :
    L = V.momentGraphon f f.continuous.stronglyMeasurable hbound := by
  apply graphon_eq_of_weightedIntegral_eq
  intro g h
  have hscalar := weightedIntegral_tendsto
    (fun n => (W n).momentGraphon f f.continuous.stronglyMeasurable hbound) L hcut g h
  have hjoint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak)
    (jointMomentTest g h f)
  simp_rw [← weightedIntegral_eq_jointMomentTest _ f hbound g h] at hjoint
  exact tendsto_nhds_unique hscalar hjoint
theorem moment_ae_eq_of_jointLaw_tendsto
    (W : ℕ → DecoratedKernel Ω C μ) (V : DecoratedKernel Ω C μ)
    (f : C(C, ℝ)) (hbound : ∀ c, f c ∈ Set.Icc 0 1) (L : Graphon Ω μ)
    (hweak : Tendsto (fun n => (W n).jointLaw) atTop (𝓝 V.jointLaw))
    (hcut : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff ((W n).momentGraphon f f.continuous.stronglyMeasurable hbound) L < ε) :
    ∀ᵐ p ∂μ.prod μ, L.toAEEqFun p = V.moment f p := by
  rw [momentGraphon_eq_of_jointLaw_tendsto W V f hbound L hweak hcut]
  exact AEEqFun.coeFn_mk (V.moment f)
    (V.stronglyMeasurable_moment f.continuous.stronglyMeasurable).aestronglyMeasurable
theorem momentGraphon_converges_of_jointLaw_tendsto
    (W : ℕ → DecoratedKernel Ω C μ) (V : DecoratedKernel Ω C μ)
    (f : C(C, ℝ)) (hbound : ∀ c, f c ∈ Set.Icc 0 1) (L : Graphon Ω μ)
    (hweak : Tendsto (fun n => (W n).jointLaw) atTop (𝓝 V.jointLaw))
    (hcut : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff ((W n).momentGraphon f f.continuous.stronglyMeasurable hbound) L < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff ((W n).momentGraphon f f.continuous.stronglyMeasurable hbound)
        (V.momentGraphon f f.continuous.stronglyMeasurable hbound) < ε := by
  rw [← momentGraphon_eq_of_jointLaw_tendsto W V f hbound L hweak hcut]
  exact hcut
end Erdos1017.DecoratedKernel
end
end
