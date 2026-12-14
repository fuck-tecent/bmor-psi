import Conjectures.Erdos.P1017.Part019
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.Restrict

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- QuadraticMomentResidual
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
omit [IsFiniteMeasure μ] in
theorem ae_two_values_of_quadratic_relation (φ : Ω → ℝ) (a b : ℝ)
    (hφ : ∀ᵐ x ∂μ, φ x ^ 2 = a + b * φ x) :
    ∃ s t : ℝ, ∀ᵐ x ∂μ, φ x = s ∨ φ x = t := by
  by_cases hμ : μ = 0
  · exact ⟨0, 0, by simp [hμ]⟩
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x, hx⟩ := hφ.exists
  refine ⟨φ x, b - φ x, ?_⟩
  filter_upwards [hφ] with y hy
  have hfactor : (φ y - φ x) * (φ y - (b - φ x)) = 0 := by nlinarith
  exact (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp
theorem exists_quadratic_moment_residual (φ : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B) :
    ∃ (f : Lp ℝ 2 μ) (a b : ℝ), f ∈ boundedL2Submodule μ ∧
      (∀ᵐ x ∂μ, f x = φ x ^ 2 - (a + b * φ x)) ∧
      (∫ x, f x ∂μ) = 0 ∧ (∫ x, φ x * f x ∂μ) = 0 ∧
      (∫ x, φ x ^ 2 * f x ∂μ) = ‖f‖ ^ 2 := by
  classical
  have hv : MemLp φ 2 μ := MemLp.of_bound hφ B hB
  have hqB : ∀ᵐ x ∂μ, ‖φ x ^ 2‖ ≤ B ^ 2 := by
    filter_upwards [hB] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hq : MemLp (fun x => φ x ^ 2) 2 μ := MemLp.of_bound (hφ.pow 2) (B ^ 2) hqB
  let one := Lp.const 2 μ (1 : ℝ)
  let v := hv.toLp φ
  let q := hq.toLp (fun x => φ x ^ 2)
  let S := Submodule.span ℝ ({one, v} : Set (Lp ℝ 2 μ))
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  let p := S.starProjection q
  let f := q - p
  have hone : one ∈ boundedL2Submodule μ := by
    refine ⟨1, by norm_num, ?_⟩
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
    rw [hx]
    norm_num
  have hvbound : v ∈ boundedL2Submodule μ := by
    refine ⟨B, hB0, ?_⟩
    filter_upwards [hv.coeFn_toLp, hB] with x hx hbound
    rw [hx]
    exact hbound
  have hqbound : q ∈ boundedL2Submodule μ := by
    refine ⟨B ^ 2, sq_nonneg _, ?_⟩
    filter_upwards [hq.coeFn_toLp, hqB] with x hx hbound
    rw [hx]
    exact hbound
  have hS : S ≤ boundedL2Submodule μ := by
    apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hone
    · exact hvbound
  have hp : p ∈ S := S.starProjection_apply_mem q
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hp
  have hf : f ∈ boundedL2Submodule μ := (boundedL2Submodule μ).sub_mem hqbound (hS hp)
  have horth (z : Lp ℝ 2 μ) (hz : z ∈ S) : ⟪f, z⟫ = 0 :=
    S.starProjection_inner_eq_zero q z hz
  have hfone : ⟪one, f⟫ = 0 := by
    rw [real_inner_comm]
    exact horth one (Submodule.subset_span (by simp))
  have hfv : ⟪v, f⟫ = 0 := by
    rw [real_inner_comm]
    exact horth v (Submodule.subset_span (by simp))
  have hfq : ⟪q, f⟫ = ‖f‖ ^ 2 := by
    have hporth := horth p hp
    have hporth' : ⟪p, f⟫ = 0 := (real_inner_comm f p).trans hporth
    have hself : ⟪f, f⟫ = ⟪q, f⟫ := by
      change ⟪q - p, f⟫ = _
      rw [inner_sub_left, hporth', sub_zero]
    rw [real_inner_self_eq_norm_sq] at hself
    exact hself.symm
  refine ⟨f, a, b, hf, ?_, ?_, ?_, ?_⟩
  · have heq : f = q - (a • one + b • v) := by rw [hab]
    rw [heq]
    filter_upwards [Lp.coeFn_sub q (a • one + b • v),
      Lp.coeFn_add (a • one) (b • v), Lp.coeFn_smul a one,
      Lp.coeFn_smul b v, Lp.coeFn_const 2 μ (1 : ℝ), hv.coeFn_toLp,
      hq.coeFn_toLp] with x hsub hadd ha hb hone hvx hqx
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hadd]
    simp only [Pi.add_apply]
    rw [ha, hb]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [Function.const_apply] at hone
    rw [hone, hvx, hqx, mul_one]
  · have honeinner : ⟪one, f⟫ = ∫ x, f x ∂μ := by
      simpa [one] using L2.inner_indicatorConstLp_one
        MeasurableSet.univ (measure_ne_top μ Set.univ) f
    rwa [honeinner] at hfone
  · rw [L2.inner_def] at hfv
    rw [← hfv]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    change v x = φ x at hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  · rw [L2.inner_def] at hfq
    rw [← hfq]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp] with x hx
    change q x = φ x ^ 2 at hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
theorem exists_positive_quadratic_moment_residual (φ : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B)
    (hnot : ¬∃ s t : ℝ, ∀ᵐ x ∂μ, φ x = s ∨ φ x = t) :
    ∃ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ ∧
      (∫ x, f x ∂μ) = 0 ∧ (∫ x, φ x * f x ∂μ) = 0 ∧
      0 < ∫ x, φ x ^ 2 * f x ∂μ := by
  obtain ⟨f, a, b, hf, hrepr, hmean, hmoment, hsquare⟩ :=
    exists_quadratic_moment_residual φ hφ hB0 hB
  have hne : f ≠ 0 := by
    intro hz
    have hfzero : ∀ᵐ x ∂μ, f x = 0 := by
      rw [hz]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      exact hx
    have hrelation : ∀ᵐ x ∂μ, φ x ^ 2 = a + b * φ x := by
      filter_upwards [hrepr, hfzero] with x hx hzero
      linarith
    exact hnot (ae_two_values_of_quadratic_relation φ a b hrelation)
  refine ⟨f, hf, hmean, hmoment, ?_⟩
  rw [hsquare]
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)
theorem ae_two_values_of_orthogonal_quadratic_moment_zero (φ : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B)
    (hzero : ∀ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ →
      (∫ x, f x ∂μ) = 0 → (∫ x, φ x * f x ∂μ) = 0 →
      (∫ x, φ x ^ 2 * f x ∂μ) = 0) :
    ∃ s t : ℝ, ∀ᵐ x ∂μ, φ x = s ∨ φ x = t := by
  by_contra hnot
  obtain ⟨f, hf, hmean, hmoment, hpositive⟩ :=
    exists_positive_quadratic_moment_residual φ hφ hB0 hB hnot
  rw [hzero f hf hmean hmoment] at hpositive
  exact (lt_irrefl 0) hpositive
theorem exists_supported_positive_quadratic_moment_residual
    (E : Set Ω) (hE : MeasurableSet E) (φ : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B)
    (hnot : ¬∃ s t : ℝ, ∀ᵐ x ∂μ.restrict E, φ x = s ∨ φ x = t) :
    ∃ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ ∧
      (∀ᵐ x ∂μ, x ∉ E → f x = 0) ∧
      (∫ x, f x ∂μ) = 0 ∧ (∫ x, φ x * f x ∂μ) = 0 ∧
      0 < ∫ x, φ x ^ 2 * f x ∂μ := by
  classical
  obtain ⟨g, hg, hmean, hmoment, hpositive⟩ :=
    exists_positive_quadratic_moment_residual φ hφ.restrict hB0 (ae_restrict_of_ae hB) hnot
  have hmem : MemLp (E.indicator (fun x => g x)) 2 μ :=
    (memLp_indicator_iff_restrict hE.nullMeasurableSet).mpr (Lp.memLp g)
  let f := hmem.toLp (E.indicator (fun x => g x))
  obtain ⟨C, hC, hbound⟩ := hg
  have hf : f ∈ boundedL2Submodule μ := by
    refine ⟨C, hC, ?_⟩
    filter_upwards [hmem.coeFn_toLp, (ae_restrict_iff' hE).mp hbound] with x hx hbound
    rw [hx]
    by_cases hxe : x ∈ E
    · simpa only [Set.indicator_of_mem hxe] using hbound hxe
    · simpa only [Set.indicator_of_notMem hxe, norm_zero] using hC
  have hmeanf : (∫ x, f x ∂μ) = 0 := by
    calc
      (∫ x, f x ∂μ) = ∫ x, E.indicator (fun x => g x) x ∂μ :=
        integral_congr_ae hmem.coeFn_toLp
      _ = ∫ x, g x ∂μ.restrict E := integral_indicator hE
      _ = 0 := hmean
  have hintegral (ψ : Ω → ℝ) : (∫ x, ψ x * f x ∂μ) =
      ∫ x, ψ x * g x ∂μ.restrict E := by
    calc
      (∫ x, ψ x * f x ∂μ) = ∫ x, E.indicator (fun x => ψ x * g x) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hmem.coeFn_toLp] with x hx
        rw [hx]
        by_cases hxe : x ∈ E <;> simp [hxe]
      _ = _ := integral_indicator hE
  refine ⟨f, hf, ?_, hmeanf, ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with x hx hxe
    rw [hx, Set.indicator_of_notMem hxe]
  · rw [hintegral φ]
    exact hmoment
  · rw [hintegral (fun x => φ x ^ 2)]
    exact hpositive
end Erdos1017.KernelOperator
end
end
-- ZeroBlockAffineRows
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal ProbabilityTheory
namespace Erdos1017.KernelOperator
variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure Ω}
theorem ae_zero_of_ae_pair_inner_zero (F : Ω → H) (hF : Integrable F μ)
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪F x, F y⟫ = 0) : F =ᵐ[μ] 0 := by
  apply hF.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s _ _
  let w := ∫ x in s, F x ∂μ
  have hrow : ∀ᵐ x ∂μ, ⟪F x, w⟫ = 0 := by
    filter_upwards [hzero] with x hx
    dsimp only [w]
    rw [← integral_inner hF.integrableOn]
    exact integral_eq_zero_of_ae
      (hx.filter_mono ae_restrict_le)
  have hw : ⟪w, w⟫ = 0 := by
    dsimp only [w]
    rw [← integral_inner hF.integrableOn]
    apply integral_eq_zero_of_ae
    filter_upwards [hrow.filter_mono ae_restrict_le] with x hx
    simpa only [w, real_inner_comm, Pi.zero_apply] using hx
  exact inner_self_eq_zero.mp hw
private theorem gram_row_integral
    (V : Ω → H) (φ : Ω → ℝ) (ν σ : ℝ)
    (hgram : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪V x, V y⟫ = ν + σ * φ x * φ y)
    (f : Ω → ℝ) (hf : Integrable f μ)
    (hφf : Integrable (fun x => φ x * f x) μ)
    (hfV : Integrable (fun x => f x • V x) μ) :
    ∀ᵐ x ∂μ, ⟪V x, ∫ y, f y • V y ∂μ⟫ =
      ν * (∫ y, f y ∂μ) + (σ * φ x) * (∫ y, φ y * f y ∂μ) := by
  filter_upwards [hgram] with x hx
  calc
    ⟪V x, ∫ y, f y • V y ∂μ⟫ = ∫ y, ⟪V x, f y • V y⟫ ∂μ :=
      (integral_inner hfV _).symm
    _ = ∫ y, ν * f y + (σ * φ x) * (φ y * f y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hx] with y hy
      rw [real_inner_smul_right, hy]
      ring
    _ = ν * (∫ y, f y ∂μ) + (σ * φ x) * (∫ y, φ y * f y ∂μ) := by
      rw [integral_add (hf.const_mul _) (hφf.const_mul _),
        integral_const_mul, integral_const_mul]
variable [IsProbabilityMeasure μ]
theorem exists_affine_feature_of_ae_gram
    (V : Ω → H) (hV : AEStronglyMeasurable V μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖V x‖ ≤ B)
    (φ : Ω → ℝ) (hφ : AEStronglyMeasurable φ μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (ν σ : ℝ)
    (hgram : ∀ᵐ p ∂μ.prod μ, ⟪V p.1, V p.2⟫ = ν + σ * φ p.1 * φ p.2) :
    ∃ a b : H, ∀ᵐ x ∂μ, V x = a + φ x • b := by
  have hiV : Integrable V μ := (MemLp.of_bound hV B hB (p := 1)).integrable le_rfl
  have hiφ : Integrable φ μ := (MemLp.of_bound hφ C hC (p := 1)).integrable le_rfl
  let q := ∫ x, φ x ∂μ
  let ψ := fun x => φ x - q
  let a := ∫ x, V x ∂μ
  have hψ : AEStronglyMeasurable ψ μ := hφ.sub aestronglyMeasurable_const
  have hψB : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C + ‖q‖ := by
    filter_upwards [hC] with x hx
    exact (norm_sub_le _ _).trans (add_le_add hx le_rfl)
  have hiψ : Integrable ψ μ := hiφ.sub (integrable_const q)
  have hiψsq : Integrable (fun x => ψ x ^ 2) μ :=
    (MemLp.of_bound hψ _ hψB (p := 2)).integrable_sq
  have hiφψ : Integrable (fun x => φ x * ψ x) μ := hiψ.bdd_mul hφ hC
  have hiψV : Integrable (fun x => ψ x • V x) μ := hiV.bdd_smul _ hψ hψB
  have hψzero : (∫ x, ψ x ∂μ) = 0 := by
    dsimp only [ψ, q]
    rw [integral_sub hiφ (integrable_const _)]
    simp
  let s := ∫ x, ψ x ^ 2 ∂μ
  have hmoment : (∫ x, φ x * ψ x ∂μ) = s := by
    calc
      (∫ x, φ x * ψ x ∂μ) = ∫ x, ψ x ^ 2 + q * ψ x ∂μ := by
        apply integral_congr_ae
        exact .of_forall (fun x => by
          dsimp only [ψ]
          ring)
      _ = s := by
        rw [integral_add hiψsq (hiψ.const_mul _), integral_const_mul, hψzero]
        simp only [mul_zero, add_zero, s]
  have hgram' := Measure.ae_ae_of_ae_prod hgram
  have harow : ∀ᵐ x ∂μ, ⟪V x, a⟫ = ν + σ * φ x * q := by
    simpa [a, q, measureReal_def]
      using gram_row_integral V φ ν σ hgram' (fun _ => 1) (integrable_const 1)
        (by simpa only [mul_one] using hiφ) (by simpa only [one_smul] using hiV)
  by_cases hs : s = 0
  · have hψae : ∀ᵐ x ∂μ, ψ x = 0 := by
      have hz := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall (fun x => sq_nonneg (ψ x))) hiψsq).mp hs
      exact hz.mono (fun x hx => sq_eq_zero_iff.mp hx)
    let F := fun x => V x - a
    have hiF : Integrable F μ := hiV.sub (integrable_const a)
    have hFV : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪F x, V y⟫ = 0 := by
      filter_upwards [hgram', hψae] with x hx hψx
      filter_upwards [hx, harow] with y hxy hay
      dsimp only [F]
      rw [inner_sub_left, real_inner_comm (V y) a, hay, hxy]
      have hφx : φ x = q := sub_eq_zero.mp hψx
      rw [hφx]
      ring
    have hFa : ∀ᵐ x ∂μ, ⟪F x, a⟫ = 0 := by
      filter_upwards [hFV] with x hx
      dsimp only [a]
      rw [← integral_inner hiV]
      exact integral_eq_zero_of_ae hx
    have hFF : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪F x, F y⟫ = 0 := by
      filter_upwards [hFV, hFa] with x hx ha
      filter_upwards [hx] with y hy
      simpa only [F, inner_sub_right, ha, sub_zero] using hy
    have hFzero := ae_zero_of_ae_pair_inner_zero F hiF hFF
    refine ⟨a, 0, ?_⟩
    filter_upwards [hFzero] with x hx
    simpa only [smul_zero, add_zero] using sub_eq_zero.mp hx
  · let b := s⁻¹ • (∫ x, ψ x • V x ∂μ)
    have hbrow : ∀ᵐ x ∂μ, ⟪V x, b⟫ = σ * φ x := by
      have hrow := gram_row_integral V φ ν σ hgram' ψ hiψ hiφψ hiψV
      filter_upwards [hrow] with x hx
      dsimp only [b]
      rw [real_inner_smul_right, hx, hψzero, hmoment]
      field_simp
      ring
    let F := fun x => V x - a - ψ x • b
    have hiF : Integrable F μ := (hiV.sub (integrable_const a)).sub (hiψ.smul_const b)
    have hFV : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪F x, V y⟫ = 0 := by
      filter_upwards [hgram'] with x hx
      filter_upwards [hx, harow, hbrow] with y hxy hay hby
      dsimp only [F]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_comm (V y) a, hay, real_inner_comm (V y) b, hby, hxy]
      dsimp only [ψ]
      ring
    have hFa : ∀ᵐ x ∂μ, ⟪F x, a⟫ = 0 := by
      filter_upwards [hFV] with x hx
      dsimp only [a]
      rw [← integral_inner hiV]
      exact integral_eq_zero_of_ae hx
    have hFb : ∀ᵐ x ∂μ, ⟪F x, b⟫ = 0 := by
      filter_upwards [hFV] with x hx
      dsimp only [b]
      rw [real_inner_smul_right, ← integral_inner hiψV]
      have hz : (∫ y, ⟪F x, ψ y • V y⟫ ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hx] with y hy
        simp only [real_inner_smul_right, hy, mul_zero, Pi.zero_apply]
      rw [hz, mul_zero]
    have hFF : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪F x, F y⟫ = 0 := by
      filter_upwards [hFV, hFa, hFb] with x hx ha hb
      filter_upwards [hx] with y hy
      dsimp only [F]
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, ha, hb]
      simpa only [mul_zero, sub_zero] using hy
    have hFzero := ae_zero_of_ae_pair_inner_zero F hiF hFF
    refine ⟨a - q • b, b, ?_⟩
    filter_upwards [hFzero] with x hx
    have heq : V x = a + ψ x • b := by
      have heq : V x - a = ψ x • b := sub_eq_zero.mp hx
      exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)
    rw [heq]
    dsimp only [ψ]
    module
theorem exists_affine_feature_on_set_of_ae_gram
    (E : Set Ω) (hE : MeasurableSet E) (hEpos : μ E ≠ 0)
    (V : Ω → H) (hV : AEStronglyMeasurable V μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖V x‖ ≤ B)
    (φ : Ω → ℝ) (hφ : AEStronglyMeasurable φ μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (ν σ : ℝ)
    (hgram : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict E),
      ⟪V p.1, V p.2⟫ = ν + σ * φ p.1 * φ p.2) :
    ∃ a b : H, ∀ᵐ x ∂μ, x ∈ E → V x = a + φ x • b := by
  let η := ProbabilityTheory.cond μ E
  have : IsProbabilityMeasure η := ProbabilityTheory.cond_isProbabilityMeasure hEpos
  have hac : η ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
  have hacE : η ≪ μ.restrict E := Measure.smul_absolutelyContinuous
  obtain ⟨a, b, hab⟩ := exists_affine_feature_of_ae_gram (μ := η)
    V (AEStronglyMeasurable.mono_ac hac hV) (hac.ae_le hB)
    φ (AEStronglyMeasurable.mono_ac hac hφ) (hac.ae_le hC) ν σ
    ((hacE.prod hacE).ae_le hgram)
  refine ⟨a, b, (ae_restrict_iff' hE).mp ?_⟩
  exact (Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.mpr (measure_ne_top μ E))).mp hab
theorem exists_affine_rows_of_zero_block
    (K : Ω → Ω → ℝ) (E : Set Ω) (hE : MeasurableSet E) (hEpos : μ E ≠ 0)
    (V : Ω → H) (hV : AEStronglyMeasurable V μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖V x‖ ≤ B)
    (φ : Ω → ℝ) (hφ : AEStronglyMeasurable φ μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (ν σ : ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      K p.1 p.2 = ν + σ * φ p.1 * φ p.2 - ⟪V p.1, V p.2⟫)
    (hzero : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict E), K p.1 p.2 = 0) :
    ∃ P R : Lp ℝ 2 μ, P ∈ boundedL2Submodule μ ∧ R ∈ boundedL2Submodule μ ∧
      ∀ᵐ x ∂μ, x ∈ E → ∀ᵐ y ∂μ, K x y = P y + φ x * R y := by
  have hac : μ.restrict E ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  have hgram : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict E),
      ⟪V p.1, V p.2⟫ = ν + σ * φ p.1 * φ p.2 := by
    filter_upwards [(hac.prod hac).ae_le hrep, hzero] with p hp hz
    linarith
  obtain ⟨a, b, hab⟩ := exists_affine_feature_on_set_of_ae_gram
    E hE hEpos V hV hB φ hφ hC ν σ hgram
  let p := fun y => ν - ⟪a, V y⟫
  let r := fun y => σ * φ y - ⟪b, V y⟫
  let Bp := ‖ν‖ + ‖a‖ * |B|
  let Br := ‖σ‖ * |C| + ‖b‖ * |B|
  have hp : AEStronglyMeasurable p μ :=
    aestronglyMeasurable_const.sub (aestronglyMeasurable_const.inner hV)
  have hr : AEStronglyMeasurable r μ :=
    (hφ.const_mul σ).sub (aestronglyMeasurable_const.inner hV)
  have hpB : ∀ᵐ y ∂μ, ‖p y‖ ≤ Bp := by
    filter_upwards [hB] with y hy
    calc
      ‖p y‖ ≤ ‖ν‖ + ‖⟪a, V y⟫‖ := norm_sub_le _ _
      _ ≤ ‖ν‖ + ‖a‖ * |B| := by
        gcongr
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hy.trans (le_abs_self B)) (norm_nonneg a))
  have hrB : ∀ᵐ y ∂μ, ‖r y‖ ≤ Br := by
    filter_upwards [hB, hC] with y hy hφy
    calc
      ‖r y‖ ≤ ‖σ * φ y‖ + ‖⟪b, V y⟫‖ := norm_sub_le _ _
      _ ≤ ‖σ‖ * |C| + ‖b‖ * |B| := by
        apply add_le_add
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hφy.trans (le_abs_self C)) (norm_nonneg σ)
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hy.trans (le_abs_self B)) (norm_nonneg b))
  have hpmem : MemLp p 2 μ := MemLp.of_bound hp Bp hpB
  have hrmem : MemLp r 2 μ := MemLp.of_bound hr Br hrB
  let P := hpmem.toLp p
  let R := hrmem.toLp r
  refine ⟨P, R, ?_, ?_, ?_⟩
  · refine ⟨Bp, by positivity, ?_⟩
    filter_upwards [hpmem.coeFn_toLp, hpB] with y hy hbound
    rwa [hy]
  · refine ⟨Br, by positivity, ?_⟩
    filter_upwards [hrmem.coeFn_toLp, hrB] with y hy hbound
    rwa [hy]
  · filter_upwards [hab, Measure.ae_ae_of_ae_prod hrep] with x hx hrow hxe
    filter_upwards [hrow, hpmem.coeFn_toLp, hrmem.coeFn_toLp] with y hxy hpy hry
    rw [hpy, hry, hxy, hx hxe]
    dsimp only [p, r]
    rw [inner_add_left, real_inner_smul_left]
    ring
end Erdos1017.KernelOperator
end
end
-- IndexTwoKernelGeometry
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
theorem spectralSign_inner_eq_two_positive_sub
    {ι : Type*} [DecidableEq ι] (t : ι → ℝ) (j k : ι) (hne : k ≠ j)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ) (htj : t j = ν) (htk : t k = σ)
    (hout : ∀ i, i ≠ j → i ≠ k → t i ≤ 0)
    (F G : lp (fun _ : ι => ℝ) 2) (a b : ℝ)
    (hFj : F j = Real.sqrt ν) (hGj : G j = Real.sqrt ν)
    (hFk : F k = Real.sqrt σ * a) (hGk : G k = Real.sqrt σ * b)
    (hFzero : ∀ i, t i = 0 → F i = 0) :
    ⟪spectralSign t F, G⟫ = ν + σ * a * b -
      ⟪F - lp.single 2 j (Real.sqrt ν) - lp.single 2 k (Real.sqrt σ * a),
        G - lp.single 2 j (Real.sqrt ν) - lp.single 2 k (Real.sqrt σ * b)⟫ := by
  classical
  let c : lp (fun _ : ι => ℝ) 2 := lp.single 2 j (Real.sqrt ν)
  let d (a : ℝ) : lp (fun _ : ι => ℝ) 2 := lp.single 2 k (Real.sqrt σ * a)
  let V := F - c - d a
  let W := G - c - d b
  have hVj : V j = 0 := by simp [V, c, d, hFj, hne.symm]
  have hVk : V k = 0 := by simp [V, c, d, hFk, hne]
  have hWj : W j = 0 := by simp [W, c, d, hGj, hne.symm]
  have hWk : W k = 0 := by simp [W, c, d, hGk, hne]
  have hSV : spectralSign t V = -V := by
    apply lp.ext
    funext i
    by_cases hij : i = j
    · subst i
      simp [spectralSign, signChange, hVj, htj, hν.not_gt]
    by_cases hik : i = k
    · subst i
      simp [spectralSign, signChange, hVk, htk, hσ.not_gt]
    have hti := hout i hij hik
    by_cases hi : t i < 0
    · simp [spectralSign, signChange, hi]
    have hz : t i = 0 := le_antisymm hti (le_of_not_gt hi)
    have hVi : V i = 0 := by simp [V, c, d, lp.single_apply, hij, hik, hFzero i hz]
    simp [spectralSign, signChange, hi, hVi]
  have hSc : spectralSign t c = c := by
    apply lp.ext
    funext i
    by_cases hij : i = j
    · subst i
      simp [spectralSign, signChange, c, htj, hν.not_gt]
    · simp [spectralSign, signChange, c, lp.single_apply, hij]
  have hSd : spectralSign t (d a) = d a := by
    apply lp.ext
    funext i
    by_cases hik : i = k
    · subst i
      simp [spectralSign, signChange, d, htk, hσ.not_gt]
    · simp [spectralSign, signChange, d, lp.single_apply, hik]
  have hVc : ⟪V, c⟫ = 0 := by
    rw [lp.inner_single_right, RCLike.inner_apply, hVj]; simp
  have hVd : ⟪V, d b⟫ = 0 := by
    rw [lp.inner_single_right, RCLike.inner_apply, hVk]; simp
  have hcW : ⟪c, W⟫ = 0 := by
    rw [lp.inner_single_left, RCLike.inner_apply, hWj]; simp
  have hdW : ⟪d a, W⟫ = 0 := by
    rw [lp.inner_single_left, RCLike.inner_apply, hWk]; simp
  have hcd : ⟪c, d b⟫ = 0 := by
    simp [c, d, lp.inner_single_left, RCLike.inner_apply, lp.single_apply, hne.symm]
  have hdc : ⟪d a, c⟫ = 0 := by
    simp [c, d, lp.inner_single_left, RCLike.inner_apply, lp.single_apply, hne]
  have hcc : ⟪c, c⟫ = ν := by
    simp only [c, lp.inner_single_left, RCLike.inner_apply, lp.single_apply,
      Pi.single_eq_same, conj_trivial]
    nlinarith [Real.sq_sqrt hν.le]
  have hdd : ⟪d a, d b⟫ = σ * a * b := by
    simp only [d, lp.inner_single_left, RCLike.inner_apply, lp.single_apply,
      Pi.single_eq_same, conj_trivial]
    calc
      Real.sqrt σ * b * (Real.sqrt σ * a) = (Real.sqrt σ) ^ 2 * a * b := by ring
      _ = σ * a * b := by rw [Real.sq_sqrt hσ.le]
  have hF : F = V + c + d a := by dsimp [V]; abel
  have hG : G = W + c + d b := by dsimp [W]; abel
  calc
    ⟪spectralSign t F, G⟫ = ⟪-V + c + d a, W + c + d b⟫ := by
      rw [hF, hG, map_add, map_add, hSV, hSc, hSd]
    _ = ν + σ * a * b - ⟪V, W⟫ := by
      simp only [inner_add_left, inner_add_right, inner_neg_left, hVc, hVd,
        hcW, hdW, hcd, hdc, hcc, hdd]
      ring
    _ = _ := rfl
universe u
structure CanonicalIndexTwoFeature
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type u}
    (K : Ω → Ω → ℝ) (B ν σ : ℝ) (φ : Ω → ℝ)
    (V : Ω → lp (fun _ : ι => ℝ) 2) : Prop where
  scalar_measurable : StronglyMeasurable φ
  feature_measurable : StronglyMeasurable V
  scalar_bound : ∀ x, |φ x| ≤ B / σ
  feature_bound : ∀ x, ‖V x‖ ≤ Real.sqrt (ν + B ^ 2 / σ)
  mean_zero : (∫ x, φ x ∂μ) = 0
  square_integral : (∫ x, (φ x) ^ 2 ∂μ) = 1
  eigen_equation : ∀ᵐ x ∂μ, (∫ y, K x y * φ y ∂μ) = σ * φ x
  representation : ∀ᵐ z : Ω × Ω ∂μ.prod μ,
    K z.1 z.2 = ν + σ * φ z.1 * φ z.2 - ⟪V z.1, V z.2⟫
  diagonal : ∀ᵐ x ∂μ, ‖V x‖ ^ 2 ≤ ν + σ * (φ x) ^ 2
theorem exists_index_two_feature
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (ν : ℝ) (hν : 0 < ν) (hstationary : ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = ν)
    (hfinite : FiniteDimensional ℝ (positiveSpectralSubspace (operator K hB0 hK hB)))
    (hindex : Module.finrank ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ≤ 2)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hmean : (∫ x, w x ∂μ) = 0)
    (σ : ℝ) (hσ : 0 < σ) (hweigen : operator K hB0 hK hB w = σ • w) :
    ∃ (ι : Type u) (_ : Countable ι) (φ : Ω → ℝ) (V : Ω → lp (fun _ : ι => ℝ) 2),
      CanonicalIndexTwoFeature μ K B ν σ φ V := by
  classical
  let T := operator K hB0 hK hB
  let := hfinite
  have hsymmetric := operator_symmetric K hB0 hK hB hsym
  obtain ⟨ι, b, t, j, heigen, hb₀, ht₀⟩ := exists_eigen_hilbertBasis_containing T
    (operator_isCompact K hB0 hK hB) hsymmetric (Lp.const 2 μ (1 : ℝ))
    constant_one_norm ν (constant_one_eigenvector_of_stationary K hB0 hK hB ν hstationary)
  have hcount := orthonormal_countable b.orthonormal
  let := hcount
  have horth : ⟪b j, w⟫ = 0 := by rw [hb₀, inner_constant_one, hmean]
  obtain ⟨k, hne, htk⟩ := exists_eigenbasis_index_of_orthogonal_eigenvector
    T hsymmetric b t heigen j w hw horth σ hweigen
  have hout (i : ι) (hij : i ≠ j) (hik : i ≠ k) : t i ≤ 0 := by
    by_contra hi
    have hcard := positive_basis_finset_card_le T b t heigen {j, k, i} (by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · simpa [ht₀] using hν
      · simpa [htk] using hσ
      · exact lt_of_not_ge hi)
    have hthree : ({j, k, i} : Finset ι).card = 3 := by simp [hne.symm, hij.symm, hik.symm]
    change Module.finrank ℝ (positiveSpectralSubspace T) ≤ 2 at hindex
    omega
  obtain ⟨F, hF, _, hcoord, hrep⟩ := exists_bounded_spectral_feature
    K hB0 hK hB hK0 hsym b t heigen {j, k} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simpa [ht₀] using hν
      · simpa [htk] using hσ) (by
      intro i hi
      exact hout i (by aesop) (by aesop))
  have hconstant : ∀ᵐ x ∂μ, b j x = 1 := by
    rw [hb₀]
    exact Lp.coeFn_const 2 μ (1 : ℝ)
  let φ₀ : Ω → ℝ := b k
  have hφ₀ : AEStronglyMeasurable φ₀ μ := (Lp.memLp (b k)).aestronglyMeasurable
  let V₀ : Ω → lp (fun _ : ι => ℝ) 2 := fun x =>
    F x - lp.single 2 j (Real.sqrt ν) - lp.single 2 k (Real.sqrt σ * φ₀ x)
  have hV₀ : AEStronglyMeasurable V₀ μ :=
    (hF.sub aestronglyMeasurable_const).sub
      ((lp.singleContinuousLinearMap (𝕜 := ℝ) (E := fun _ : ι => ℝ) 2 k).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul hφ₀))
  have hsign (x y : Ω) (hx : (∀ i, F x i = Real.sqrt |t i| * b i x) ∧ b j x = 1)
      (hy : (∀ i, F y i = Real.sqrt |t i| * b i y) ∧ b j y = 1) :
      ⟪spectralSign t (F x), F y⟫ = ν + σ * φ₀ x * φ₀ y - ⟪V₀ x, V₀ y⟫ := by
    apply spectralSign_inner_eq_two_positive_sub t j k hne ν σ hν hσ ht₀ htk hout
    · simp [hx.1 j, hx.2, ht₀, hν.le]
    · simp [hy.1 j, hy.2, ht₀, hν.le]
    · simp [hx.1 k, htk, hσ.le, φ₀]
    · simp [hy.1 k, htk, hσ.le, φ₀]
    · intro i hi
      simp [hx.1 i, hi]
  have hrep₀ : ∀ᵐ z : Ω × Ω ∂μ.prod μ,
      K z.1 z.2 = ν + σ * φ₀ z.1 * φ₀ z.2 - ⟪V₀ z.1, V₀ z.2⟫ := by
    filter_upwards [hrep,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (hcoord.and hconstant),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (hcoord.and hconstant)]
      with z hz hx hy
    exact hz.trans (hsign _ _ hx hy)
  let e : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, e.dense_span, Submodule.top_coe] at hsep
  let := TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  have hpair : ∀ᵐ z : Ω × Ω ∂μ.prod μ,
      0 ≤ ⟪spectralSign t (F z.1), F z.2⟫ ∧ ⟪spectralSign t (F z.1), F z.2⟫ ≤ B := by
    filter_upwards [hrep, hB, hK0] with z hz hb hk
    rw [← hz]
    exact ⟨hk, (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)⟩
  have hdiag := feature_diagonal_bounds F hF (spectralSign t) 0 B hpair
  have hdiag₀ : ∀ᵐ x ∂μ, ‖V₀ x‖ ^ 2 ≤ ν + σ * (φ₀ x) ^ 2 := by
    filter_upwards [hdiag, hcoord.and hconstant] with x hx hc
    rw [hsign x x hc hc, real_inner_self_eq_norm_sq] at hx
    nlinarith [hx.1]
  have hφbound₀ : ∀ᵐ x ∂μ, |φ₀ x| ≤ B / σ := by
    simpa [φ₀, b.orthonormal.norm_eq_one k, htk, Real.norm_of_nonneg hσ.le] using
      eigenfunction_bound K hB0 hK hB (b k) (t k) (by rw [htk]; exact hσ.ne') (heigen k)
  have hbound₀ : ∀ᵐ x ∂μ, ‖V₀ x‖ ≤ Real.sqrt (ν + B ^ 2 / σ) := by
    filter_upwards [hdiag₀, hφbound₀] with x hx hb
    have hs : (φ₀ x) ^ 2 ≤ (B / σ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    have he : σ * (B / σ) ^ 2 = B ^ 2 / σ := by field_simp
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hσ.le]
  let φ₁ := hφ₀.mk φ₀
  let V₁ := hV₀.mk V₀
  have hφ₁ : StronglyMeasurable φ₁ := hφ₀.stronglyMeasurable_mk
  have hV₁ : StronglyMeasurable V₁ := hV₀.stronglyMeasurable_mk
  let good : Set Ω := {x | ‖φ₁ x‖ ≤ B / σ ∧ ‖V₁ x‖ ≤ Real.sqrt (ν + B ^ 2 / σ)}
  have hgood : MeasurableSet good :=
    (measurableSet_le hφ₁.measurable.norm measurable_const).inter
      (measurableSet_le hV₁.measurable.norm measurable_const)
  have hgood_ae : ∀ᵐ x ∂μ, x ∈ good := by
    filter_upwards [hφ₀.ae_eq_mk, hV₀.ae_eq_mk, hφbound₀, hbound₀] with x hp hv hb hc
    exact ⟨by simpa [good, φ₁, ← hp, Real.norm_eq_abs] using hb, by simpa [good, V₁, ← hv] using hc⟩
  let φ := good.indicator φ₁
  let V := good.indicator V₁
  have hφe : φ₀ =ᵐ[μ] φ := by
    filter_upwards [hφ₀.ae_eq_mk, hgood_ae] with x hx hg
    simpa [φ, Set.indicator_of_mem hg] using hx
  have hVe : V₀ =ᵐ[μ] V := by
    filter_upwards [hV₀.ae_eq_mk, hgood_ae] with x hx hg
    simpa [V, Set.indicator_of_mem hg] using hx
  refine ⟨ι, hcount, φ, V, hφ₁.indicator hgood, hV₁.indicator hgood,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ good
    · simpa [φ, Set.indicator_of_mem hx, Real.norm_eq_abs] using hx.1
    · simp [φ, Set.indicator_of_notMem hx, div_nonneg hB0 hσ.le]
  · intro x
    by_cases hx : x ∈ good
    · simpa [V, Set.indicator_of_mem hx] using hx.2
    · simp [V, Set.indicator_of_notMem hx, Real.sqrt_nonneg]
  · rw [← integral_congr_ae hφe, ← inner_constant_one, ← hb₀]
    exact b.orthonormal.inner_eq_zero hne.symm
  · have hsq : (∫ x, (φ x) ^ 2 ∂μ) = ∫ x, (φ₀ x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hφe] with x hx
      rw [hx]
    rw [hsq]
    have hi : ⟪b k, b k⟫ = (1 : ℝ) := by simp [b.orthonormal.norm_eq_one]
    rw [L2.inner_def] at hi
    simpa [φ₀, RCLike.inner_apply, pow_two] using hi
  · have he : T (b k) = σ • b k := by simpa [htk] using heigen k
    have hcoe : ⇑(onL2 K hK hB (b k)) =ᵐ[μ] σ • ⇑(b k) := by
      change ⇑(T (b k)) =ᵐ[μ] _
      rw [he]
      exact Lp.coeFn_smul σ (b k)
    have hrow : applyKernel K φ₀ = applyKernel K φ := applyKernel_congr hφe
    filter_upwards [onL2_coe K hK hB (b k), hcoe, hφe] with x hx hy hz
    change applyKernel K φ x = σ * φ x
    rw [← hrow, ← hx, hy]
    simp [φ₀, hz]
  · filter_upwards [hrep₀,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (hφe.and hVe),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (hφe.and hVe)] with z hz hx hy
    simpa [← hx.1, ← hx.2, ← hy.1, ← hy.2] using hz
  · filter_upwards [hdiag₀, hφe, hVe] with x hx hp hv
    simpa [← hp, ← hv] using hx
end Erdos1017.KernelOperator
end
end
-- FullIndexTwoKernelGeometry
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
universe u
variable {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_canonical_index_two_feature
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ (σ : ℝ), 0 < σ ∧ ∃ (ι : Type u) (_ : Countable ι)
      (φ : Ω → ℝ) (V : Ω → lp (fun _ : ι => ℝ) 2),
      KernelOperator.CanonicalIndexTwoFeature μ (shiftedKernel W m) 4
        (2 * (c - m * d)) σ φ V := by
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := hs.positive_eigenvector
  have hbound : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 4 := by
    filter_upwards [hW.moment_mem] with p hp
    change ‖shiftedMoment W m p‖ ≤ 4
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hfour := shiftedOperator_eq_of_bound W m (by norm_num : (0 : ℝ) ≤ 4) hbound
  have hfinite : FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (KernelOperator.operator (shiftedKernel W m)
        (by norm_num) (shiftedKernel_measurable W m) hbound)) := by
    rw [← hfour]
    exact hW.finite_positive
  have hindex : Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (KernelOperator.operator (shiftedKernel W m)
        (by norm_num) (shiftedKernel_measurable W m) hbound)) ≤ 2 := by
    rw [← hfour]
    exact hW.index_le_two
  have heigenFour : KernelOperator.operator (shiftedKernel W m)
      (by norm_num) (shiftedKernel_measurable W m) hbound w = σ • w := by
    rw [← hfour]
    exact heigen
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  obtain ⟨ι, hcount, φ, V, hcanonical⟩ := KernelOperator.exists_index_two_feature
    (shiftedKernel W m) (by norm_num) (shiftedKernel_measurable W m) hbound
    (hW.moment_mem.mono (fun _ hp => hp.1)) hsym (2 * (c - m * d))
    hs.stationary_pos hW.stationary hfinite hindex w hw hmean σ hσ heigenFour
  exact ⟨σ, hσ, ι, hcount, φ, V, hcanonical⟩
end Erdos1017.CappedModel
end
end
-- SelectedZeroBlockRigidity
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.affine_rows_two_values_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ V : Model Ω μ, FullStationaryClass d c V m →
      stationaryEnergy V m ≤ stationaryEnergy W m)
    (E : Set Ω) (hE : MeasurableSet E) (P R : Lp ℝ 2 μ) (φ : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B)
    (hrows : ∀ᵐ x ∂μ, x ∈ E → ∀ᵐ y ∂μ,
      shiftedKernel W m x y = P y + φ x * R y) :
    ∃ Q₁ Q₂ : Lp ℝ 2 μ, ∀ᵐ x ∂μ, x ∈ E →
      (∀ᵐ y ∂μ, shiftedKernel W m x y = Q₁ y) ∨
      (∀ᵐ y ∂μ, shiftedKernel W m x y = Q₂ y) := by
  rcases eq_or_ne R 0 with rfl | hR
  · refine ⟨P, P, ?_⟩
    filter_upwards [hrows] with x hx hxe
    left
    filter_upwards [hx hxe, Lp.coeFn_zero ℝ 2 μ] with y hy hz
    change (0 : Lp ℝ 2 μ) y = 0 at hz
    simpa only [hz, mul_zero, add_zero] using hy
  · have hvalues : ∃ a b : ℝ, ∀ᵐ x ∂μ.restrict E, φ x = a ∨ φ x = b := by
      by_contra hnot
      obtain ⟨f, hf, hsupport, hmean, hmoment, hpositive⟩ :=
        KernelOperator.exists_supported_positive_quadratic_moment_residual
          E hE φ hφ hB0 hB hnot
      have hzero := hW.affine_rows_quadratic_moment_eq_zero_of_strict_gap
        hd hgap hmax E P R hR φ hφ hB hrows f hf hsupport hmean hmoment
      rw [hzero] at hpositive
      exact (lt_irrefl 0) hpositive
    obtain ⟨a, b, hvalues⟩ := hvalues
    refine ⟨P + a • R, P + b • R, ?_⟩
    filter_upwards [hrows, (ae_restrict_iff' hE).mp hvalues] with x hx hvalue hxe
    rcases hvalue hxe with hxa | hxb
    · left
      filter_upwards [hx hxe, Lp.coeFn_add P (a • R), Lp.coeFn_smul a R]
        with y hy hadd hsmul
      rw [hy, hxa, hadd]
      simp only [Pi.add_apply]
      rw [hsmul]
      rfl
    · right
      filter_upwards [hx hxe, Lp.coeFn_add P (b • R), Lp.coeFn_smul b R]
        with y hy hadd hsmul
      rw [hy, hxb, hadd]
      simp only [Pi.add_apply]
      rw [hsmul]
      rfl
theorem FullStationaryClass.zero_block_two_rows_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ V : Model Ω μ, FullStationaryClass d c V m →
      stationaryEnergy V m ≤ stationaryEnergy W m)
    (E : Set Ω) (hE : MeasurableSet E) (hEpos : μ E ≠ 0)
    (hzero : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict E),
      shiftedKernel W m p.1 p.2 = 0) :
    ∃ Q₁ Q₂ : Lp ℝ 2 μ, ∀ᵐ x ∂μ, x ∈ E →
      (∀ᵐ y ∂μ, shiftedKernel W m x y = Q₁ y) ∨
      (∀ᵐ y ∂μ, shiftedKernel W m x y = Q₂ y) := by
  obtain ⟨σ, hσ, ι, hcount, φ, V, hfeature⟩ := hW.exists_canonical_index_two_feature hd hgap
  have : Countable ι := hcount
  have hφB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 4 / σ :=
    Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hfeature.scalar_bound x
  obtain ⟨P, R, _, _, hrows⟩ := KernelOperator.exists_affine_rows_of_zero_block
    (shiftedKernel W m) E hE hEpos V hfeature.feature_measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall hfeature.feature_bound) φ
    hfeature.scalar_measurable.aestronglyMeasurable hφB
    (2 * (c - m * d)) σ hfeature.representation hzero
  exact hW.affine_rows_two_values_of_strict_gap hd hgap hmax E hE P R φ
    hfeature.scalar_measurable.aestronglyMeasurable (by positivity) hφB hrows
end Erdos1017.CappedModel
end
end
-- OrderedZeroTripleGeometry
section
noncomputable section
open scoped RealInnerProductSpace
namespace Erdos1017.OrderedZeroTripleGeometry
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
theorem affine_zero_triple (Ux Uy Uz : H) (Vx Vy Vz : K) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hUy : Uy = α • Ux + β • Uz)
    (hx : ‖Vx‖ ^ 2 ≤ ‖Ux‖ ^ 2)
    (hy : ‖Vy‖ ^ 2 ≤ ‖Uy‖ ^ 2)
    (hz : ‖Vz‖ ^ 2 ≤ ‖Uz‖ ^ 2)
    (hxy : ⟪Ux, Uy⟫ = ⟪Vx, Vy⟫)
    (hyz : ⟪Uy, Uz⟫ = ⟪Vy, Vz⟫)
    (hxz : ⟪Vx, Vz⟫ ≤ ⟪Ux, Uz⟫) :
    ⟪Ux, Uz⟫ = ⟪Vx, Vz⟫ ∧
      ‖Vx‖ ^ 2 = ‖Ux‖ ^ 2 ∧ ‖Vy‖ ^ 2 = ‖Uy‖ ^ 2 ∧
        ‖Vz‖ ^ 2 = ‖Uz‖ ^ 2 ∧ Vy = α • Vx + β • Vz := by
  have hUnorm : ‖Uy‖ ^ 2 = α ^ 2 * ‖Ux‖ ^ 2 + β ^ 2 * ‖Uz‖ ^ 2 +
      2 * α * β * ⟪Ux, Uz⟫ := by
    rw [hUy, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hVnorm : ‖Vy - (α • Vx + β • Vz)‖ ^ 2 =
      ‖Vy‖ ^ 2 - 2 * α * ⟪Vx, Vy⟫ - 2 * β * ⟪Vy, Vz⟫ +
        α ^ 2 * ‖Vx‖ ^ 2 + β ^ 2 * ‖Vz‖ ^ 2 +
          2 * α * β * ⟪Vx, Vz⟫ := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [real_inner_comm Vx Vy]
    ring
  have hUyInner : α * ⟪Ux, Uy⟫ + β * ⟪Uy, Uz⟫ = ‖Uy‖ ^ 2 := by
    calc
      α * ⟪Ux, Uy⟫ + β * ⟪Uy, Uz⟫ = ⟪α • Ux + β • Uz, Uy⟫ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm Uy Uz]
      _ = ‖Uy‖ ^ 2 := by rw [← hUy, real_inner_self_eq_norm_sq]
  have hdiff : ‖Vy - (α • Vx + β • Vz)‖ ^ 2 =
      -(‖Uy‖ ^ 2 - ‖Vy‖ ^ 2) -
        α ^ 2 * (‖Ux‖ ^ 2 - ‖Vx‖ ^ 2) -
          β ^ 2 * (‖Uz‖ ^ 2 - ‖Vz‖ ^ 2) -
            2 * α * β * (⟪Ux, Uz⟫ - ⟪Vx, Vz⟫) := by
    rw [hVnorm, ← hxy, ← hyz]
    nlinarith [hUnorm, hUyInner]
  have hαsq : 0 < α ^ 2 := sq_pos_of_pos hα
  have hβsq : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hnorm : 0 ≤ ‖Vy - (α • Vx + β • Vz)‖ ^ 2 := sq_nonneg _
  have htermx : 0 ≤ α ^ 2 * (‖Ux‖ ^ 2 - ‖Vx‖ ^ 2) :=
    mul_nonneg hαsq.le (sub_nonneg.mpr hx)
  have htermy : 0 ≤ ‖Uy‖ ^ 2 - ‖Vy‖ ^ 2 := sub_nonneg.mpr hy
  have htermz : 0 ≤ β ^ 2 * (‖Uz‖ ^ 2 - ‖Vz‖ ^ 2) :=
    mul_nonneg hβsq.le (sub_nonneg.mpr hz)
  have htermxz : 0 ≤ 2 * α * β * (⟪Ux, Uz⟫ - ⟪Vx, Vz⟫) := by
    apply mul_nonneg
    · positivity
    · exact sub_nonneg.mpr hxz
  have hzero : ‖Vy - (α • Vx + β • Vz)‖ ^ 2 = 0 := by linarith
  have hδy : ‖Uy‖ ^ 2 - ‖Vy‖ ^ 2 = 0 := by linarith
  have htermxzero : α ^ 2 * (‖Ux‖ ^ 2 - ‖Vx‖ ^ 2) = 0 := by linarith
  have htermzzero : β ^ 2 * (‖Uz‖ ^ 2 - ‖Vz‖ ^ 2) = 0 := by linarith
  have htermxzzero : 2 * α * β * (⟪Ux, Uz⟫ - ⟪Vx, Vz⟫) = 0 := by linarith
  have hδx : ‖Ux‖ ^ 2 - ‖Vx‖ ^ 2 = 0 :=
    (mul_eq_zero.mp htermxzero).resolve_left hαsq.ne'
  have hδz : ‖Uz‖ ^ 2 - ‖Vz‖ ^ 2 = 0 :=
    (mul_eq_zero.mp htermzzero).resolve_left hβsq.ne'
  have hMxz : ⟪Ux, Uz⟫ - ⟪Vx, Vz⟫ = 0 := by
    have hcoef : 2 * α * β ≠ 0 := ne_of_gt (by positivity)
    exact (mul_eq_zero.mp htermxzzero).resolve_left hcoef
  have hV : Vy = α • Vx + β • Vz := by
    have hn : ‖Vy - (α • Vx + β • Vz)‖ = 0 := by
      nlinarith [norm_nonneg (Vy - (α • Vx + β • Vz))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  exact ⟨by linarith, by linarith, by linarith, by linarith, hV⟩
theorem equal_positive_zero_pair (Ux Uy : H) (Vx Vy : K)
    (hU : Ux = Uy) (hx : ‖Vx‖ ^ 2 ≤ ‖Ux‖ ^ 2)
    (hy : ‖Vy‖ ^ 2 ≤ ‖Uy‖ ^ 2)
    (hxy : ⟪Ux, Uy⟫ = ⟪Vx, Vy⟫) :
    Vx = Vy ∧ ‖Vx‖ ^ 2 = ‖Ux‖ ^ 2 ∧ ‖Vy‖ ^ 2 = ‖Uy‖ ^ 2 := by
  have hinner : ⟪Vx, Vy⟫ = ‖Ux‖ ^ 2 := by
    rw [← hxy, hU, real_inner_self_eq_norm_sq]
  have hdist := norm_sub_sq_real Vx Vy
  have hdistnonpos : ‖Vx - Vy‖ ^ 2 ≤ 0 := by
    rw [hU] at hx
    rw [hU] at hinner
    rw [hdist, hinner]
    linarith
  have hnorm : ‖Vx - Vy‖ = 0 := by
    nlinarith [norm_nonneg (Vx - Vy)]
  have hV : Vx = Vy := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  subst Vy
  have hxEq : ‖Vx‖ ^ 2 = ‖Ux‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hinner
  exact ⟨rfl, hxEq, by simpa only [← hU] using hxEq⟩
private def scalarFeature (a t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, t]
private theorem scalarFeature_norm_sq (a t : ℝ) :
    ‖scalarFeature a t‖ ^ 2 = a ^ 2 + t ^ 2 := by
  simp [scalarFeature, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private theorem scalarFeature_inner (a s t : ℝ) :
    ⟪scalarFeature a s, scalarFeature a t⟫ = a ^ 2 + s * t := by
  simp [scalarFeature, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  ring
theorem scalar_strict_zero_triple (a x y z : ℝ) (Vx Vy Vz : K)
    (hxyOrder : x < y) (hyzOrder : y < z)
    (hx : ‖Vx‖ ^ 2 ≤ a ^ 2 + x ^ 2)
    (hy : ‖Vy‖ ^ 2 ≤ a ^ 2 + y ^ 2)
    (hz : ‖Vz‖ ^ 2 ≤ a ^ 2 + z ^ 2)
    (hxy : ⟪Vx, Vy⟫ = a ^ 2 + x * y)
    (hyz : ⟪Vy, Vz⟫ = a ^ 2 + y * z)
    (hxz : ⟪Vx, Vz⟫ ≤ a ^ 2 + x * z) :
    ⟪Vx, Vz⟫ = a ^ 2 + x * z ∧
      ‖Vx‖ ^ 2 = a ^ 2 + x ^ 2 ∧
        ‖Vy‖ ^ 2 = a ^ 2 + y ^ 2 ∧
          ‖Vz‖ ^ 2 = a ^ 2 + z ^ 2 ∧
            Vy = ((z - y) / (z - x)) • Vx + ((y - x) / (z - x)) • Vz := by
  let α : ℝ := (z - y) / (z - x)
  let β : ℝ := (y - x) / (z - x)
  have hden : 0 < z - x := sub_pos.mpr (hxyOrder.trans hyzOrder)
  have hα : 0 < α := div_pos (sub_pos.mpr hyzOrder) hden
  have hβ : 0 < β := div_pos (sub_pos.mpr hxyOrder) hden
  have hsum : α + β = 1 := by
    dsimp [α, β]
    field_simp
    ring
  have hyaff : y = α * x + β * z := by
    dsimp [α, β]
    field_simp
    ring
  have hUaff : scalarFeature a y =
      α • scalarFeature a x + β • scalarFeature a z := by
    ext i
    fin_cases i
    · simp [scalarFeature, ← add_mul, hsum]
    · simp [scalarFeature, hyaff]
  have h := affine_zero_triple
    (scalarFeature a x) (scalarFeature a y) (scalarFeature a z)
    Vx Vy Vz α β hα hβ hUaff
    (by simpa only [scalarFeature_norm_sq] using hx)
    (by simpa only [scalarFeature_norm_sq] using hy)
    (by simpa only [scalarFeature_norm_sq] using hz)
    (by simpa only [scalarFeature_inner] using hxy.symm)
    (by simpa only [scalarFeature_inner] using hyz.symm)
    (by simpa only [scalarFeature_inner] using hxz)
  rcases h with ⟨hinner, hnx, hny, hnz, hV⟩
  exact ⟨by simpa only [scalarFeature_inner] using hinner.symm,
    by simpa only [scalarFeature_norm_sq] using hnx,
    by simpa only [scalarFeature_norm_sq] using hny,
    by simpa only [scalarFeature_norm_sq] using hnz, hV⟩
theorem scalar_ordered_zero_endpoint (a x y z : ℝ) (Vx Vy Vz : K)
    (hxyOrder : x ≤ y) (hyzOrder : y ≤ z)
    (hx : ‖Vx‖ ^ 2 ≤ a ^ 2 + x ^ 2)
    (hy : ‖Vy‖ ^ 2 ≤ a ^ 2 + y ^ 2)
    (hz : ‖Vz‖ ^ 2 ≤ a ^ 2 + z ^ 2)
    (hxy : ⟪Vx, Vy⟫ = a ^ 2 + x * y)
    (hyz : ⟪Vy, Vz⟫ = a ^ 2 + y * z)
    (hxz : ⟪Vx, Vz⟫ ≤ a ^ 2 + x * z) :
    ⟪Vx, Vz⟫ = a ^ 2 + x * z := by
  by_cases hxyStrict : x < y
  · by_cases hyzStrict : y < z
    · exact (scalar_strict_zero_triple a x y z Vx Vy Vz
        hxyStrict hyzStrict hx hy hz hxy hyz hxz).1
    · have hyzEq : y = z := le_antisymm hyzOrder (le_of_not_gt hyzStrict)
      subst z
      have hpair := equal_positive_zero_pair
        (scalarFeature a y) (scalarFeature a y) Vy Vz rfl
        (by simpa only [scalarFeature_norm_sq] using hy)
        (by simpa only [scalarFeature_norm_sq] using hz)
        (by simpa only [scalarFeature_inner] using hyz.symm)
      simpa only [hpair.1] using hxy
  · have hxyEq : x = y := le_antisymm hxyOrder (le_of_not_gt hxyStrict)
    subst y
    have hpair := equal_positive_zero_pair
      (scalarFeature a x) (scalarFeature a x) Vx Vy rfl
      (by simpa only [scalarFeature_norm_sq] using hx)
      (by simpa only [scalarFeature_norm_sq] using hy)
      (by simpa only [scalarFeature_inner] using hxy.symm)
    simpa only [hpair.1] using hyz
end Erdos1017.OrderedZeroTripleGeometry
end
end
-- AffineIsotropicLine
section
noncomputable section
open scoped RealInnerProductSpace
namespace Erdos1017.OrderedZeroTripleGeometry
variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def affineLine (x z : ℝ) (Vx Vz : H) (t : ℝ) : H :=
  ((z - t) / (z - x)) • Vx + ((t - x) / (z - x)) • Vz
def affinePlane (φ : Ω → ℝ) (V : Ω → H) (x z : Ω) : Set Ω :=
  {w | V w = affineLine (φ x) (φ z) (V x) (V z) (φ w)}
structure IsotropicPair (ν σ : ℝ) (φ : Ω → ℝ) (V : Ω → H) (x z : Ω) : Prop where
  scalar_ne : φ x ≠ φ z
  left_norm : ‖V x‖ ^ 2 = ν + σ * (φ x) ^ 2
  right_norm : ‖V z‖ ^ 2 = ν + σ * (φ z) ^ 2
  inner_eq : ⟪V x, V z⟫ = ν + σ * φ x * φ z
theorem affineLine_apply_left (x z : ℝ) (Vx Vz : H) (hxz : x ≠ z) :
    affineLine x z Vx Vz x = Vx := by
  simp [affineLine, sub_ne_zero.mpr hxz.symm]
theorem affineLine_apply_right (x z : ℝ) (Vx Vz : H) (hxz : x ≠ z) :
    affineLine x z Vx Vz z = Vz := by
  simp [affineLine, sub_ne_zero.mpr hxz.symm]
theorem affineLine_reanchor (x z u v : ℝ) (Vx Vz : H) (huv : u ≠ v) (t : ℝ) :
    affineLine u v (affineLine x z Vx Vz u) (affineLine x z Vx Vz v) t =
      affineLine x z Vx Vz t := by
  by_cases hxz : x = z
  · subst z
    simp [affineLine]
  · have hleft : ((v - t) / (v - u)) * ((z - u) / (z - x)) +
        ((t - u) / (v - u)) * ((z - v) / (z - x)) = (z - t) / (z - x) := by
      field_simp
      ring
    have hright : ((v - t) / (v - u)) * ((u - x) / (z - x)) +
        ((t - u) / (v - u)) * ((v - x) / (z - x)) = (t - x) / (z - x) := by
      field_simp
      ring
    unfold affineLine
    calc
      _ = (((v - t) / (v - u)) * ((z - u) / (z - x)) +
          ((t - u) / (v - u)) * ((z - v) / (z - x))) • Vx +
          (((v - t) / (v - u)) * ((u - x) / (z - x)) +
          ((t - u) / (v - u)) * ((v - x) / (z - x))) • Vz := by module
      _ = _ := by rw [hleft, hright]
theorem affineLine_left_of_middle {x y z : ℝ} {Vx Vy Vz : H}
    (hxz : x ≠ z) (hyz : y ≠ z) (hmid : Vy = affineLine x z Vx Vz y) :
    Vx = affineLine y z Vy Vz x := by
  have h := affineLine_reanchor x z y z Vx Vz hyz x
  rw [affineLine_apply_right x z Vx Vz hxz, ← hmid,
    affineLine_apply_left x z Vx Vz hxz] at h
  exact h.symm
theorem affineLine_right_of_middle {x y z : ℝ} {Vx Vy Vz : H}
    (hxz : x ≠ z) (hxy : x ≠ y) (hmid : Vy = affineLine x z Vx Vz y) :
    Vz = affineLine x y Vx Vy z := by
  have h := affineLine_reanchor x z x y Vx Vz hxy z
  rw [affineLine_apply_left x z Vx Vz hxz, ← hmid,
    affineLine_apply_right x z Vx Vz hxz] at h
  exact h.symm
theorem left_mem_affinePlane (φ : Ω → ℝ) (V : Ω → H) (x z : Ω)
    (hxz : φ x ≠ φ z) : x ∈ affinePlane φ V x z :=
  (affineLine_apply_left (φ x) (φ z) (V x) (V z) hxz).symm
theorem right_mem_affinePlane (φ : Ω → ℝ) (V : Ω → H) (x z : Ω)
    (hxz : φ x ≠ φ z) : z ∈ affinePlane φ V x z :=
  (affineLine_apply_right (φ x) (φ z) (V x) (V z) hxz).symm
theorem affinePlane_reanchor {φ : Ω → ℝ} {V : Ω → H} {x z u v : Ω}
    (hu : u ∈ affinePlane φ V x z) (hv : v ∈ affinePlane φ V x z)
    (huv : φ u ≠ φ v) : affinePlane φ V u v = affinePlane φ V x z := by
  ext w
  change (V w = affineLine (φ u) (φ v) (V u) (V v) (φ w)) ↔
    V w = affineLine (φ x) (φ z) (V x) (V z) (φ w)
  change V u = affineLine (φ x) (φ z) (V x) (V z) (φ u) at hu
  change V v = affineLine (φ x) (φ z) (V x) (V z) (φ v) at hv
  rw [hu, hv, affineLine_reanchor _ _ _ _ _ _ huv]
theorem affinePlane_eq_of_endpoint_coordinates
    {φ : Ω → ℝ} {V : Ω → H} {x z x' z' : Ω}
    (hx : φ x = φ x') (hVx : V x = V x')
    (hz : φ z = φ z') (hVz : V z = V z') :
    affinePlane φ V x z = affinePlane φ V x' z' := by
  simp only [affinePlane, hx, hVx, hz, hVz]
theorem mem_affinePlane_iff_of_coordinates
    {φ : Ω → ℝ} {V : Ω → H} {x z u v : Ω}
    (hφ : φ u = φ v) (hV : V u = V v) :
    u ∈ affinePlane φ V x z ↔ v ∈ affinePlane φ V x z := by
  simp only [affinePlane, Set.mem_ofPred_eq, hφ, hV]
theorem affineLine_gram (ν σ x z : ℝ) (Vx Vz : H) (hxz : x ≠ z)
    (hx : ‖Vx‖ ^ 2 = ν + σ * x ^ 2)
    (hz : ‖Vz‖ ^ 2 = ν + σ * z ^ 2)
    (hcross : ⟪Vx, Vz⟫ = ν + σ * x * z) (s t : ℝ) :
    ⟪affineLine x z Vx Vz s, affineLine x z Vx Vz t⟫ = ν + σ * s * t := by
  have hreverse : ⟪Vz, Vx⟫ = ν + σ * x * z :=
    (real_inner_comm Vx Vz).trans hcross
  simp only [affineLine, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx, hz, hcross, hreverse]
  field_simp
  ring
theorem affinePlane_gram {φ : Ω → ℝ} {V : Ω → H} {x z u v : Ω}
    (ν σ : ℝ) (hxz : φ x ≠ φ z)
    (hx : ‖V x‖ ^ 2 = ν + σ * (φ x) ^ 2)
    (hz : ‖V z‖ ^ 2 = ν + σ * (φ z) ^ 2)
    (hcross : ⟪V x, V z⟫ = ν + σ * φ x * φ z)
    (hu : u ∈ affinePlane φ V x z) (hv : v ∈ affinePlane φ V x z) :
    ⟪V u, V v⟫ = ν + σ * φ u * φ v := by
  change V u = affineLine (φ x) (φ z) (V x) (V z) (φ u) at hu
  change V v = affineLine (φ x) (φ z) (V x) (V z) (φ v) at hv
  rw [hu, hv]
  exact affineLine_gram ν σ _ _ _ _ hxz hx hz hcross _ _
theorem IsotropicPair.gram {ν σ : ℝ} {φ : Ω → ℝ} {V : Ω → H} {x z u v : Ω}
    (h : IsotropicPair ν σ φ V x z)
    (hu : u ∈ affinePlane φ V x z) (hv : v ∈ affinePlane φ V x z) :
    ⟪V u, V v⟫ = ν + σ * φ u * φ v :=
  affinePlane_gram ν σ h.scalar_ne h.left_norm h.right_norm h.inner_eq hu hv
theorem IsotropicPair.reanchor {ν σ : ℝ} {φ : Ω → ℝ} {V : Ω → H} {x z u v : Ω}
    (h : IsotropicPair ν σ φ V x z)
    (hu : u ∈ affinePlane φ V x z) (hv : v ∈ affinePlane φ V x z)
    (huv : φ u ≠ φ v) : IsotropicPair ν σ φ V u v := by
  refine ⟨huv, ?_, ?_, h.gram hu hv⟩
  · simpa only [real_inner_self_eq_norm_sq, pow_two, mul_assoc] using h.gram hu hu
  · simpa only [real_inner_self_eq_norm_sq, pow_two, mul_assoc] using h.gram hv hv
end Erdos1017.OrderedZeroTripleGeometry
end
end
-- SelectedZeroPlaneRows
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.zero_block_two_rowMap_values_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ V : Model Ω μ, FullStationaryClass d c V m →
      stationaryEnergy V m ≤ stationaryEnergy W m)
    (ρ : Ω → Lp ℝ 2 μ)
    (hrow : ∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x)
    (E : Set Ω) (hE : MeasurableSet E)
    (hzero : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict E),
      shiftedKernel W m p.1 p.2 = 0) :
    ∃ Q₁ Q₂ : Lp ℝ 2 μ, ∀ᵐ x ∂μ, x ∈ E → ρ x = Q₁ ∨ ρ x = Q₂ := by
  by_cases hEzero : μ E = 0
  · have hnot : ∀ᵐ x ∂μ, x ∉ E := measure_eq_zero_iff_ae_notMem.mp hEzero
    refine ⟨0, 0, ?_⟩
    filter_upwards [hnot] with x hx hxe
    exact False.elim (hx hxe)
  · obtain ⟨Q₁, Q₂, htwo⟩ := hW.zero_block_two_rows_of_strict_gap hd hgap hmax E hE hEzero hzero
    refine ⟨Q₁, Q₂, ?_⟩
    filter_upwards [htwo, hrow] with x hx hr hxe
    rcases hx hxe with h₁ | h₂
    · exact Or.inl (Lp.ext (hr.trans h₁))
    · exact Or.inr (Lp.ext (hr.trans h₂))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem FullStationaryClass.isotropic_plane_two_rowMap_values_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m)
    (ρ : Ω → Lp ℝ 2 μ)
    (hrow : ∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x)
    (φ : Ω → ℝ) (V : Ω → H) (ν σ : ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedKernel W m p.1 p.2 = ν + σ * φ p.1 * φ p.2 - ⟪V p.1, V p.2⟫)
    (x z : Ω) (hpair : OrderedZeroTripleGeometry.IsotropicPair ν σ φ V x z)
    (hE : MeasurableSet (OrderedZeroTripleGeometry.affinePlane φ V x z)) :
    ∃ Q₁ Q₂ : Lp ℝ 2 μ, ∀ᵐ w ∂μ,
      w ∈ OrderedZeroTripleGeometry.affinePlane φ V x z → ρ w = Q₁ ∨ ρ w = Q₂ := by
  let E := OrderedZeroTripleGeometry.affinePlane φ V x z
  have hac : μ.restrict E ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  have hzero : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict E),
      shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [(hac.prod hac).ae_le hrep,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hE),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)] with p hp hx hz
    have hgram := hpair.gram hx hz
    rw [hp, hgram]
    ring
  exact hW.zero_block_two_rowMap_values_of_strict_gap hd hgap hmax ρ hrow E hE hzero
end Erdos1017.CappedModel
end
end
-- KernelRowMap
section
noncomputable section
open MeasureTheory Set
open scoped Topology RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_stronglyMeasurable_rowMap_of_bound
    (K : Ω → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hK : StronglyMeasurable (fun p : Ω × Ω => K p.1 p.2))
    (hbound : ∀ x y, ‖K x y‖ ≤ B) :
    ∃ R : Ω → Lp ℝ 2 μ, StronglyMeasurable R ∧
      (∀ x, (R x : Ω → ℝ) =ᵐ[μ] K x) ∧ (∀ x, ‖R x‖ ≤ B) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hmem (x : Ω) : MemLp (K x) 2 μ :=
    MemLp.of_bound (hK.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B (Filter.Eventually.of_forall (hbound x))
  let R : Ω → Lp ℝ 2 μ := fun x => (hmem x).toLp (K x)
  have hrow (x : Ω) : (R x : Ω → ℝ) =ᵐ[μ] K x := (hmem x).coeFn_toLp
  have hdist (f : Lp ℝ 2 μ) : Measurable (fun x => dist (R x) f) := by
    have hi : StronglyMeasurable (fun x => ∫ y, (K x y - f y) ^ 2 ∂μ) :=
      ((hK.sub ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)).pow 2).integral_prod_right'
    have heq (x : Ω) : (∫ y, (K x y - f y) ^ 2 ∂μ) = ‖R x - f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hrow x, Lp.coeFn_sub (R x) f] with y hy hsub
      simp only [hsub, Pi.sub_apply, hy, RCLike.inner_apply, conj_trivial]
      ring
    have hs := (Real.continuous_sqrt.comp_stronglyMeasurable hi).measurable
    simpa only [heq, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hs
  have hb : TopologicalSpace.IsTopologicalBasis
      {s : Set (Lp ℝ 2 μ) | ∃ f r, s = Metric.ball f r} := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro s ⟨f, r, rfl⟩
      exact Metric.isOpen_ball
    · intro f s hf hs
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hs f hf
      exact ⟨Metric.ball f r, ⟨f, r, rfl⟩, Metric.mem_ball_self hr, hrs⟩
  have hR : Measurable R := by
    change @Measurable _ _ _ (borel (Lp ℝ 2 μ)) R
    rw [hb.borel_eq_generateFrom]
    apply measurable_generateFrom
    rintro s ⟨f, r, rfl⟩
    exact (hdist f) measurableSet_Iio
  refine ⟨R, hR.stronglyMeasurable, hrow, ?_⟩
  intro x
  have hb : ∀ᵐ y ∂μ, ‖R x y‖ ≤ B := by
    filter_upwards [hrow x] with y hy
    rw [hy]
    exact hbound x y
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB hb
theorem exists_stronglyMeasurable_rowMap
    (K : Ω → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hbound : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) :
    ∃ R : Ω → Lp ℝ 2 μ, StronglyMeasurable R ∧
      (∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x) ∧ (∀ x, ‖R x‖ ≤ B) := by
  let g := hK.mk (fun p : Ω × Ω => K p.1 p.2)
  let K₀ : Ω → Ω → ℝ := fun x y => max (-B) (min B (g (x, y)))
  have hK₀ : StronglyMeasurable (fun p : Ω × Ω => K₀ p.1 p.2) :=
    stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hK.stronglyMeasurable_mk)
  have hb₀ (x y : Ω) : ‖K₀ x y‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩
  have heq : (fun p : Ω × Ω => K₀ p.1 p.2) =ᵐ[μ.prod μ]
      (fun p : Ω × Ω => K p.1 p.2) := by
    filter_upwards [hK.ae_eq_mk, hbound] with p hp hb
    have h := abs_le.mp (show |K p.1 p.2| ≤ B by simpa using hb)
    dsimp [K₀, g]
    rw [← hp, min_eq_right h.2, max_eq_right h.1]
  obtain ⟨R, hR, hrow, hn⟩ :=
    exists_stronglyMeasurable_rowMap_of_bound (μ := μ) K₀ B hB hK₀ hb₀
  refine ⟨R, hR, ?_, hn⟩
  filter_upwards [Measure.ae_ae_of_ae_prod heq] with x hx
  exact (hrow x).trans hx
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_rowMap_eq_iff (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ)
    (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x) :
    ∀ᵐ p ∂μ.prod μ, R p.1 = R p.2 ↔ K p.1 =ᵐ[μ] K p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hrow] with p hx hy
  constructor
  · intro h
    have heq : (R p.1 : Ω → ℝ) =ᵐ[μ] (R p.2 : Ω → ℝ) := by rw [h]
    exact hx.symm.trans (heq.trans hy)
  · intro h
    exact Lp.ext (hx.trans (h.trans hy.symm))
theorem exists_countable_positive_row_fibers
    (K : Ω → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hbound : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) :
    ∃ (R : Ω → Lp ℝ 2 μ) (A : Set (Lp ℝ 2 μ)),
      StronglyMeasurable R ∧
      (∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x) ∧ (∀ x, ‖R x‖ ≤ B) ∧
      A.Countable ∧
      (∀ v ∈ A, MeasurableSet {x | R x = v} ∧ 0 < μ {x | R x = v}) ∧
      A.Pairwise (fun v w => Disjoint {x | R x = v} {x | R x = w}) ∧
      (∀ᵐ p ∂μ.prod μ, (K p.1 =ᵐ[μ] K p.2) ↔
        ∃ v ∈ A, R p.1 = v ∧ R p.2 = v) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  obtain ⟨R, hR, hrow, hn⟩ := exists_stronglyMeasurable_rowMap K B hB hK hbound
  refine ⟨R, positiveFiberValues μ R, hR, hrow, hn,
    positiveFiberValues_countable R hR.measurable, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨hR.measurable (measurableSet_singleton v), hv⟩
  · intro v _ w _ hne
    exact Set.disjoint_left.mpr (fun x hx hy => hne (hx.symm.trans hy))
  · filter_upwards [ae_rowMap_eq_iff K R hrow,
      ae_equal_features_mem_positiveFiberValues R hR.measurable] with p hp ha
    constructor
    · intro h
      have heq := hp.mpr h
      exact ⟨R p.1, ha heq, rfl, heq.symm⟩
    · rintro ⟨v, _, hx, hy⟩
      exact hp.mp (hx.trans hy.symm)
end Erdos1017.KernelOperator
end
end
-- CanonicalFeatureRows
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type u} [Countable ι] {K : Ω → Ω → ℝ} {B ν σ : ℝ}
  {φ : Ω → ℝ} {V : Ω → lp (fun _ : ι => ℝ) 2}
theorem CanonicalIndexTwoFeature.exists_conull_row_feature_iff
    (h : CanonicalIndexTwoFeature μ K B ν σ φ V) (hσ : 0 < σ) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        (K x =ᵐ[μ] K y) ↔ φ x = φ y ∧ V x = V y := by
  classical
  let e : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, e.dense_span, Submodule.top_coe] at hsep
  let := TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  have hsupport : ∀ᵐ x ∂μ, V x ∈ (μ.map V).support :=
    ae_of_ae_map h.feature_measurable.aemeasurable Measure.support_mem_ae
  let P (x : Ω) : Prop :=
    (∫ z, K x z * φ z ∂μ) = σ * φ x ∧
    (∀ᵐ z ∂μ, K x z = ν + σ * φ x * φ z - ⟪V x, V z⟫) ∧
    V x ∈ (μ.map V).support
  have hP : ∀ᵐ x ∂μ, P x := by
    filter_upwards [h.eigen_equation, Measure.ae_ae_of_ae_prod h.representation,
      hsupport] with x he hr hs
    exact ⟨he, hr, hs⟩
  let S := (toMeasurable μ {x | ¬P x})ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSae : ∀ᵐ x ∂μ, x ∈ S := by
    change μ Sᶜ = 0
    simp only [S, compl_compl, measure_toMeasurable]
    exact hP
  have hSP (x : Ω) (hx : x ∈ S) : P x := by
    by_contra hn
    exact hx (subset_toMeasurable μ {x | ¬P x} hn)
  refine ⟨S, hS, hSae, ?_⟩
  intro x hx y hy
  have hpx := hSP x hx
  have hpy := hSP y hy
  constructor
  · intro hrows
    have hscalar : φ x = φ y := by
      have hi : (∫ z, K x z * φ z ∂μ) = ∫ z, K y z * φ z ∂μ := by
        apply integral_congr_ae
        filter_upwards [hrows] with z hz
        rw [hz]
      rw [hpx.1, hpy.1] at hi
      exact (mul_left_cancel₀ hσ.ne') hi
    have hzero : ∀ᵐ z ∂μ, ⟪V x - V y, V z⟫ = 0 := by
      filter_upwards [hrows, hpx.2.1, hpy.2.1] with z hz hxz hyz
      rw [hxz, hyz, hscalar] at hz
      rw [inner_sub_left]
      linarith
    have hc : IsClosed {v : lp (fun _ : ι => ℝ) 2 | ⟪V x - V y, v⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hmap : {v : lp (fun _ : ι => ℝ) 2 | ⟪V x - V y, v⟫ = 0} ∈ ae (μ.map V) :=
      (ae_map_iff h.feature_measurable.aemeasurable hc.measurableSet).mpr hzero
    have hzx : ⟪V x - V y, V x⟫ = 0 :=
      Measure.support_subset_of_isClosed hc hmap hpx.2.2
    have hzy : ⟪V x - V y, V y⟫ = 0 :=
      Measure.support_subset_of_isClosed hc hmap hpy.2.2
    refine ⟨hscalar, sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)⟩
    rw [inner_sub_right, hzx, hzy, sub_self]
  · rintro ⟨hscalar, hfeature⟩
    filter_upwards [hpx.2.1, hpy.2.1] with z hxz hyz
    rw [hxz, hyz, hscalar, hfeature]
theorem CanonicalIndexTwoFeature.exists_conull_rowMap_feature_iff
    (h : CanonicalIndexTwoFeature μ K B ν σ φ V) (hσ : 0 < σ)
    (R : Ω → Lp ℝ 2 μ) (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      (∀ x ∈ S, (R x : Ω → ℝ) =ᵐ[μ] K x) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        (K x =ᵐ[μ] K y) ↔ φ x = φ y ∧ V x = V y) ∧
      (∀ x ∈ S, ∀ y ∈ S, R x = R y ↔ φ x = φ y ∧ V x = V y) := by
  obtain ⟨S₀, hS₀, hS₀ae, hiff⟩ := h.exists_conull_row_feature_iff hσ
  let T := (toMeasurable μ {x | ¬((R x : Ω → ℝ) =ᵐ[μ] K x)})ᶜ
  have hT : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have hTae : ∀ᵐ x ∂μ, x ∈ T := by
    change μ Tᶜ = 0
    simp only [T, compl_compl, measure_toMeasurable]
    exact hrow
  have hTrow (x : Ω) (hx : x ∈ T) : (R x : Ω → ℝ) =ᵐ[μ] K x := by
    by_contra hn
    exact hx (subset_toMeasurable μ {x | ¬((R x : Ω → ℝ) =ᵐ[μ] K x)} hn)
  refine ⟨S₀ ∩ T, hS₀.inter hT, hS₀ae.and hTae,
    fun x hx => hTrow x hx.2, fun x hx y hy => hiff x hx.1 y hy.1, ?_⟩
  intro x hx y hy
  rw [← hiff x hx.1 y hy.1]
  constructor
  · intro heq
    have hr : (R x : Ω → ℝ) =ᵐ[μ] (R y : Ω → ℝ) := by rw [heq]
    exact (hTrow x hx.2).symm.trans (hr.trans (hTrow y hy.2))
  · intro heq
    exact Lp.ext ((hTrow x hx.2).trans (heq.trans (hTrow y hy.2).symm))
end Erdos1017.KernelOperator
end
end
-- FullCanonicalFeatureRows
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
universe u
variable {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_canonical_row_factorization
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ (σ : ℝ), 0 < σ ∧ ∃ (ι : Type u) (_ : Countable ι)
      (φ : Ω → ℝ) (V : Ω → lp (fun _ : ι => ℝ) 2)
      (R : Ω → Lp ℝ 2 μ) (S : Set Ω),
      KernelOperator.CanonicalIndexTwoFeature μ (shiftedKernel W m) 4
        (2 * (c - m * d)) σ φ V ∧
      StronglyMeasurable R ∧ (∀ x, ‖R x‖ ≤ 4) ∧
      MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      (∀ x ∈ S, (R x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        (shiftedKernel W m x =ᵐ[μ] shiftedKernel W m y) ↔ φ x = φ y ∧ V x = V y) ∧
      (∀ x ∈ S, ∀ y ∈ S, R x = R y ↔ φ x = φ y ∧ V x = V y) := by
  obtain ⟨σ, hσ, ι, hcount, φ, V, hcanonical⟩ :=
    hW.exists_canonical_index_two_feature hd hgap
  let := hcount
  have hbound : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 4 := by
    filter_upwards [hW.moment_mem] with p hp
    change ‖shiftedMoment W m p‖ ≤ 4
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  obtain ⟨R, hR, hrow, hnorm⟩ := KernelOperator.exists_stronglyMeasurable_rowMap
    (shiftedKernel W m) 4 (by norm_num) (shiftedKernel_measurable W m) hbound
  obtain ⟨S, hS, hSae, hrowS, hrows, hmap⟩ :=
    hcanonical.exists_conull_rowMap_feature_iff hσ R hrow
  exact ⟨σ, hσ, ι, hcount, φ, V, R, S, hcanonical, hR, hnorm, hS, hSae,
    hrowS, hrows, hmap⟩
end Erdos1017.CappedModel
end
end
-- CanonicalZeroGeometry
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
universe u
variable {Ω : Type u} {ι : Type u}
def canonicalPairing (ν σ : ℝ) (φ : Ω → ℝ)
    (V : Ω → lp (fun _ : ι => ℝ) 2) (x y : Ω) : ℝ :=
  ν + σ * φ x * φ y - ⟪V x, V y⟫
structure CanonicalZeroGeometry (ν σ : ℝ) (φ : Ω → ℝ)
    (V : Ω → lp (fun _ : ι => ℝ) 2) (S : Set Ω) : Prop where
  constant_nonneg : 0 ≤ ν
  eigenvalue_pos : 0 < σ
  diagonal : ∀ x ∈ S, ‖V x‖ ^ 2 ≤ ν + σ * (φ x) ^ 2
  nonnegative : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ canonicalPairing ν σ φ V x y
variable {ν σ : ℝ} {φ : Ω → ℝ} {V : Ω → lp (fun _ : ι => ℝ) 2} {S : Set Ω}
theorem CanonicalZeroGeometry.ordered_zero_endpoint
    (h : CanonicalZeroGeometry ν σ φ V S) {x y z : Ω}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxyOrder : φ x ≤ φ y) (hyzOrder : φ y ≤ φ z)
    (hxy : canonicalPairing ν σ φ V x y = 0)
    (hyz : canonicalPairing ν σ φ V y z = 0) :
    canonicalPairing ν σ φ V x z = 0 := by
  have hs : (Real.sqrt σ) ^ 2 = σ := Real.sq_sqrt h.eigenvalue_pos.le
  have hν : (Real.sqrt ν) ^ 2 = ν := Real.sq_sqrt h.constant_nonneg
  have hscale (a b : ℝ) : (Real.sqrt ν) ^ 2 +
      (Real.sqrt σ * a) * (Real.sqrt σ * b) = ν + σ * a * b := by
    calc
      _ = (Real.sqrt ν) ^ 2 + (Real.sqrt σ) ^ 2 * a * b := by ring
      _ = _ := by rw [hν, hs]
  have hxz := h.nonnegative x hx z hz
  have he := OrderedZeroTripleGeometry.scalar_ordered_zero_endpoint
    (Real.sqrt ν) (Real.sqrt σ * φ x) (Real.sqrt σ * φ y) (Real.sqrt σ * φ z)
    (V x) (V y) (V z)
    (mul_le_mul_of_nonneg_left hxyOrder (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hyzOrder (Real.sqrt_nonneg _))
    (by simpa only [mul_pow, hs, hν] using h.diagonal x hx)
    (by simpa only [mul_pow, hs, hν] using h.diagonal y hy)
    (by simpa only [mul_pow, hs, hν] using h.diagonal z hz)
    (by rw [hscale]; dsimp [canonicalPairing] at hxy; linarith)
    (by rw [hscale]; dsimp [canonicalPairing] at hyz; linarith)
    (by rw [hscale]; dsimp [canonicalPairing] at hxz; linarith)
  rw [hscale] at he
  dsimp [canonicalPairing]
  linarith
theorem CanonicalZeroGeometry.strict_zero_triple
    (h : CanonicalZeroGeometry ν σ φ V S) {x y z : Ω}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxyOrder : φ x < φ y) (hyzOrder : φ y < φ z)
    (hxy : canonicalPairing ν σ φ V x y = 0)
    (hyz : canonicalPairing ν σ φ V y z = 0) :
    canonicalPairing ν σ φ V x z = 0 ∧
      ‖V x‖ ^ 2 = ν + σ * (φ x) ^ 2 ∧
      ‖V y‖ ^ 2 = ν + σ * (φ y) ^ 2 ∧
      ‖V z‖ ^ 2 = ν + σ * (φ z) ^ 2 ∧
      V y = ((φ z - φ y) / (φ z - φ x)) • V x +
        ((φ y - φ x) / (φ z - φ x)) • V z := by
  have hs : (Real.sqrt σ) ^ 2 = σ := Real.sq_sqrt h.eigenvalue_pos.le
  have hsp : 0 < Real.sqrt σ := Real.sqrt_pos.mpr h.eigenvalue_pos
  have hν : (Real.sqrt ν) ^ 2 = ν := Real.sq_sqrt h.constant_nonneg
  have hscale (a b : ℝ) : (Real.sqrt ν) ^ 2 +
      (Real.sqrt σ * a) * (Real.sqrt σ * b) = ν + σ * a * b := by
    calc
      _ = (Real.sqrt ν) ^ 2 + (Real.sqrt σ) ^ 2 * a * b := by ring
      _ = _ := by rw [hν, hs]
  have hxz := h.nonnegative x hx z hz
  obtain ⟨he, hdx, hdy, hdz, hv⟩ := OrderedZeroTripleGeometry.scalar_strict_zero_triple
    (Real.sqrt ν) (Real.sqrt σ * φ x) (Real.sqrt σ * φ y) (Real.sqrt σ * φ z)
    (V x) (V y) (V z)
    (mul_lt_mul_of_pos_left hxyOrder hsp) (mul_lt_mul_of_pos_left hyzOrder hsp)
    (by simpa only [mul_pow, hs, hν] using h.diagonal x hx)
    (by simpa only [mul_pow, hs, hν] using h.diagonal y hy)
    (by simpa only [mul_pow, hs, hν] using h.diagonal z hz)
    (by rw [hscale]; dsimp [canonicalPairing] at hxy; linarith)
    (by rw [hscale]; dsimp [canonicalPairing] at hyz; linarith)
    (by rw [hscale]; dsimp [canonicalPairing] at hxz; linarith)
  refine ⟨h.ordered_zero_endpoint hx hy hz hxyOrder.le hyzOrder.le hxy hyz,
    by simpa only [mul_pow, hs, hν] using hdx,
    by simpa only [mul_pow, hs, hν] using hdy,
    by simpa only [mul_pow, hs, hν] using hdz, ?_⟩
  have hratio (a b c d : ℝ) :
      (Real.sqrt σ * a - Real.sqrt σ * b) / (Real.sqrt σ * c - Real.sqrt σ * d) =
        (a - b) / (c - d) := by
    rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hsp.ne']
  simpa only [hratio] using hv
theorem CanonicalZeroGeometry.equal_scalar_zero_pair
    (h : CanonicalZeroGeometry ν σ φ V S) {x y : Ω}
    (hx : x ∈ S) (hy : y ∈ S) (heq : φ x = φ y)
    (hxy : canonicalPairing ν σ φ V x y = 0) :
    V x = V y ∧ ‖V x‖ ^ 2 = ν + σ * (φ x) ^ 2 ∧
      ‖V y‖ ^ 2 = ν + σ * (φ y) ^ 2 := by
  let U : ℝ := Real.sqrt (ν + σ * (φ x) ^ 2)
  have hnonneg : 0 ≤ ν + σ * (φ x) ^ 2 := add_nonneg h.constant_nonneg (mul_nonneg h.eigenvalue_pos.le (sq_nonneg _))
  have hUx : ‖U‖ ^ 2 = ν + σ * (φ x) ^ 2 := by
    dsimp [U]
    rw [sq_abs, Real.sq_sqrt hnonneg]
  have hUy : ‖U‖ ^ 2 = ν + σ * (φ y) ^ 2 := by rw [hUx, heq]
  have hinner : ⟪U, U⟫ = ⟪V x, V y⟫ := by
    rw [real_inner_self_eq_norm_sq, hUx]
    dsimp [canonicalPairing] at hxy
    rw [← heq] at hxy
    nlinarith
  obtain ⟨hV, hdx, hdy⟩ := OrderedZeroTripleGeometry.equal_positive_zero_pair
    U U (V x) (V y) rfl (by rw [hUx]; exact h.diagonal x hx)
    (by rw [hUy]; exact h.diagonal y hy) hinner
  exact ⟨hV, hdx.trans hUx, hdy.trans hUy⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Countable ι] {K : Ω → Ω → ℝ} {B : ℝ}
theorem CanonicalIndexTwoFeature.exists_conull_zero_geometry
    (h : CanonicalIndexTwoFeature μ K B ν σ φ V) (hν : 0 ≤ ν) (hσ : 0 < σ)
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      CanonicalZeroGeometry ν σ φ V S ∧
      (∀ᵐ p ∂μ.prod μ, canonicalPairing ν σ φ V p.1 p.2 = K p.1 p.2) := by
  classical
  let e : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, e.dense_span, Submodule.top_coe] at hsep
  let := TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  let Ψ : Ω → ℝ × lp (fun _ : ι => ℝ) 2 := fun x => (φ x, V x)
  have hΨ : StronglyMeasurable Ψ := h.scalar_measurable.prodMk h.feature_measurable
  let law := μ.map Ψ
  let q (a b : ℝ × lp (fun _ : ι => ℝ) 2) : ℝ :=
    ν + σ * a.1 * b.1 - ⟪a.2, b.2⟫
  have hqc (a : ℝ × lp (fun _ : ι => ℝ) 2) : Continuous (q a) := by
    exact (continuous_const.add ((continuous_const.mul continuous_fst))).sub
      (continuous_const.inner continuous_snd)
  have hqc' (b : ℝ × lp (fun _ : ι => ℝ) 2) : Continuous (fun a => q a b) := by
    exact (continuous_const.add ((continuous_const.mul continuous_fst).mul continuous_const)).sub
      (continuous_snd.inner continuous_const)
  have hpair : ∀ᵐ p ∂μ.prod μ, 0 ≤ q (Ψ p.1) (Ψ p.2) := by
    filter_upwards [h.representation, hK0] with p hp hk
    change 0 ≤ ν + σ * φ p.1 * φ p.2 - ⟪V p.1, V p.2⟫
    rwa [← hp]
  have hrow : ∀ᵐ x ∂μ, ∀ b ∈ law.support, 0 ≤ q (Ψ x) b := by
    filter_upwards [Measure.ae_ae_of_ae_prod hpair] with x hx
    have hc : IsClosed {b | 0 ≤ q (Ψ x) b} := isClosed_le continuous_const (hqc _)
    have ha : {b | 0 ≤ q (Ψ x) b} ∈ ae law :=
      (ae_map_iff hΨ.aemeasurable hc.measurableSet).mpr hx
    exact fun _ hb => Measure.support_subset_of_isClosed hc ha hb
  have hsupport_pair (a b : ℝ × lp (fun _ : ι => ℝ) 2)
      (ha : a ∈ law.support) (hb : b ∈ law.support) : 0 ≤ q a b := by
    have hc : IsClosed {a | 0 ≤ q a b} := isClosed_le continuous_const (hqc' b)
    have hz : ∀ᵐ x ∂μ, 0 ≤ q (Ψ x) b := hrow.mono fun _ hx => hx b hb
    have hmap : {a | 0 ≤ q a b} ∈ ae law :=
      (ae_map_iff hΨ.aemeasurable hc.measurableSet).mpr hz
    exact Measure.support_subset_of_isClosed hc hmap ha
  have hsupport : ∀ᵐ x ∂μ, Ψ x ∈ law.support :=
    ae_of_ae_map hΨ.aemeasurable Measure.support_mem_ae
  let T := {x | Ψ x ∈ law.support ∧ ‖V x‖ ^ 2 ≤ ν + σ * (φ x) ^ 2}
  have hTae : ∀ᵐ x ∂μ, x ∈ T := hsupport.and h.diagonal
  let S := (toMeasurable μ Tᶜ)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSae : ∀ᵐ x ∂μ, x ∈ S := by
    change μ Sᶜ = 0
    simp only [S, compl_compl, measure_toMeasurable]
    exact hTae
  have hST : S ⊆ T := by
    intro x hx
    by_contra hn
    exact hx (subset_toMeasurable μ Tᶜ hn)
  refine ⟨S, hS, hSae, ⟨hν, hσ, fun x hx => (hST hx).2, ?_⟩, ?_⟩
  · intro x hx y hy
    exact hsupport_pair (Ψ x) (Ψ y) (hST hx).1 (hST hy).1
  · exact h.representation.mono (fun _ hp => hp.symm)
theorem CanonicalIndexTwoFeature.exists_conull_zero_geometry_and_rows
    (h : CanonicalIndexTwoFeature μ K B ν σ φ V) (hν : 0 ≤ ν) (hσ : 0 < σ)
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (R : Ω → Lp ℝ 2 μ) (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      CanonicalZeroGeometry ν σ φ V S ∧
      (∀ᵐ p ∂μ.prod μ, canonicalPairing ν σ φ V p.1 p.2 = K p.1 p.2) ∧
      (∀ x ∈ S, (R x : Ω → ℝ) =ᵐ[μ] K x) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        (K x =ᵐ[μ] K y) ↔ φ x = φ y ∧ V x = V y) ∧
      (∀ x ∈ S, ∀ y ∈ S, R x = R y ↔ φ x = φ y ∧ V x = V y) := by
  obtain ⟨S₀, hS₀, hS₀ae, hgeometry, hidentity⟩ := h.exists_conull_zero_geometry hν hσ hK0
  obtain ⟨T, hT, hTae, hrows, hiff, hmap⟩ := h.exists_conull_rowMap_feature_iff hσ R hrow
  refine ⟨S₀ ∩ T, hS₀.inter hT, hS₀ae.and hTae,
    ⟨hν, hσ, fun x hx => hgeometry.diagonal x hx.1,
      fun x hx y hy => hgeometry.nonnegative x hx.1 y hy.1⟩,
    hidentity, fun x hx => hrows x hx.2,
    fun x hx y hy => hiff x hx.2 y hy.2, fun x hx y hy => hmap x hx.2 y hy.2⟩
end Erdos1017.KernelOperator
end
end
-- AffineNeighborhoodExtraction
section
noncomputable section
open MeasureTheory
namespace Erdos1017.OrderedZeroTripleGeometry
variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Ω} [IsFiniteMeasure μ]
theorem exists_common_affinePlane_of_ae_interpolation
    (φ : Ω → ℝ) (V : Ω → H) (y : Ω)
    (L R : Set Ω) (hL : MeasurableSet L) (hR : MeasurableSet R)
    (hLpos : μ L ≠ 0) (hRpos : μ R ≠ 0)
    (hleft : ∀ᵐ x ∂μ.restrict L, φ x < φ y)
    (hright : ∀ᵐ z ∂μ.restrict R, φ y < φ z)
    (hinterpolation : ∀ᵐ p ∂(μ.restrict L).prod (μ.restrict R),
      V y = affineLine (φ p.1) (φ p.2) (V p.1) (V p.2) (φ y)) :
    ∃ x ∈ L, ∃ z ∈ R, φ x < φ y ∧ φ y < φ z ∧
      y ∈ affinePlane φ V x z ∧
      ∀ᵐ w ∂μ, w ∈ L ∪ R → w ∈ affinePlane φ V x z := by
  have hLR := Measure.ae_ae_of_ae_prod hinterpolation
  have hswap := (Measure.measurePreserving_swap
    (μ := μ.restrict R) (ν := μ.restrict L)).quasiMeasurePreserving.ae hinterpolation
  have hRL := Measure.ae_ae_of_ae_prod hswap
  obtain ⟨z, hzR, hyz, hzL⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hRpos (hright.and hRL)
  obtain ⟨x, hxL, hxy, hxR, hxyz⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hLpos (hleft.and (hLR.and hzL))
  have hxz : φ x ≠ φ z := ne_of_lt (hxy.trans hyz)
  have hyplane : y ∈ affinePlane φ V x z := hxyz
  have hxplane : x ∈ affinePlane φ V x z := left_mem_affinePlane φ V x z hxz
  have hzplane : z ∈ affinePlane φ V x z := right_mem_affinePlane φ V x z hxz
  have hleftplane : ∀ᵐ w ∂μ.restrict L, w ∈ affinePlane φ V x z := by
    have hreanchor : affinePlane φ V y z = affinePlane φ V x z :=
      affinePlane_reanchor hyplane hzplane (ne_of_lt hyz)
    filter_upwards [hleft, hzL] with w hwy hw
    rw [← hreanchor]
    exact affineLine_left_of_middle (ne_of_lt (hwy.trans hyz)) (ne_of_lt hyz) hw
  have hrightplane : ∀ᵐ w ∂μ.restrict R, w ∈ affinePlane φ V x z := by
    have hreanchor : affinePlane φ V x y = affinePlane φ V x z :=
      affinePlane_reanchor hxplane hyplane (ne_of_lt hxy)
    filter_upwards [hright, hxR] with w hyw hw
    rw [← hreanchor]
    exact affineLine_right_of_middle (ne_of_lt (hxy.trans hyw)) (ne_of_lt hxy) hw
  refine ⟨x, hxL, z, hzR, hxy, hyz, hyplane, ?_⟩
  filter_upwards [(ae_restrict_iff' hL).mp hleftplane,
    (ae_restrict_iff' hR).mp hrightplane] with w hwL hwR hw
  rcases hw with hw | hw
  · exact hwL hw
  · exact hwR hw
end Erdos1017.OrderedZeroTripleGeometry
end
end
-- CountableZeroMiddleExclusion
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.OrderedZeroTripleGeometry
variable {Ω H Row : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Ω}
theorem measurableSet_affinePlane (φ : Ω → ℝ) (V : Ω → H)
    (hφ : StronglyMeasurable φ) (hV : StronglyMeasurable V) (x z : Ω) :
    MeasurableSet (affinePlane φ V x z) := by
  have hline : StronglyMeasurable
      (fun w => affineLine (φ x) (φ z) (V x) (V z) (φ w)) := by
    have hleft : StronglyMeasurable (fun w => (φ z - φ w) / (φ z - φ x)) :=
      (stronglyMeasurable_const.sub hφ).div stronglyMeasurable_const
    have hright : StronglyMeasurable (fun w => (φ w - φ x) / (φ z - φ x)) :=
      (hφ.sub stronglyMeasurable_const).div stronglyMeasurable_const
    exact (hleft.smul_const _).add (hright.smul_const _)
  have hn := (hV.sub hline).norm.measurable (measurableSet_singleton (0 : ℝ))
  change MeasurableSet {w | ‖V w - affineLine (φ x) (φ z) (V x) (V z) (φ w)‖ = 0} at hn
  change MeasurableSet {w | V w = affineLine (φ x) (φ z) (V x) (V z) (φ w)}
  simpa only [norm_eq_zero, sub_eq_zero] using hn
theorem two_row_block_has_no_third_row (ρ : Ω → Row) (E : Set Ω)
    (hcover : ∃ q₁ q₂ : Row, ∀ᵐ x ∂μ, x ∈ E → ρ x = q₁ ∨ ρ x = q₂)
    (a b : Row) (hab : a ≠ b)
    (ha : 0 < μ {x | ρ x = a}) (hb : 0 < μ {x | ρ x = b})
    (hEa : ∀ᵐ x ∂μ, ρ x = a → x ∈ E)
    (hEb : ∀ᵐ x ∂μ, ρ x = b → x ∈ E) :
    ∀ᵐ x ∂μ, x ∈ E → ρ x = a ∨ ρ x = b := by
  obtain ⟨q₁, q₂, hq⟩ := hcover
  obtain ⟨x, hxa, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt ha)
    (ae_restrict_of_ae (hEa.and hq))
  obtain ⟨z, hzb, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt hb)
    (ae_restrict_of_ae (hEb.and hq))
  change ρ x = a at hxa
  change ρ z = b at hzb
  have haq : a = q₁ ∨ a = q₂ := by simpa only [hxa] using hx.2 (hx.1 hxa)
  have hbq : b = q₁ ∨ b = q₂ := by simpa only [hzb] using hz.2 (hz.1 hzb)
  have hvalues (v : Row) (hv : v = q₁ ∨ v = q₂) : v = a ∨ v = b := by
    rcases haq with ha | ha
    · rcases hbq with hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · exact hv.imp (fun h => h.trans ha.symm) (fun h => h.trans hb.symm)
    · rcases hbq with hb | hb
      · exact hv.elim (fun h => Or.inr (h.trans hb.symm)) (fun h => Or.inl (h.trans ha.symm))
      · exact (hab (ha.trans hb.symm)).elim
  filter_upwards [hq] with w hw hwe
  exact hvalues _ (hw hwe)
private theorem exists_positive_endpoint_fibers
    (ρ : Ω → Row) (φ : Ω → ℝ) (S E L R : Set Ω) (y : Ω)
    (hy : y ∈ S)
    (hcoords : ∀ x ∈ S, ∀ z ∈ S, ρ x = ρ z → φ x = φ z)
    (hL : ∀ x ∈ L, x ∈ S ∧ φ x < φ y)
    (hR : ∀ z ∈ R, z ∈ S ∧ φ y < φ z)
    (hLpos : μ L ≠ 0) (hRpos : μ R ≠ 0)
    (hLE : ∀ᵐ x ∂μ, x ∈ L → x ∈ E)
    (hRE : ∀ᵐ x ∂μ, x ∈ R → x ∈ E)
    (hcover : ∃ q₁ q₂ : Row, ∀ᵐ x ∂μ, x ∈ E → ρ x = q₁ ∨ ρ x = q₂) :
    ∃ x ∈ L, ∃ z ∈ R, x ∈ E ∧ z ∈ E ∧
      0 < μ {w | ρ w = ρ x} ∧ 0 < μ {w | ρ w = ρ z} ∧
      ρ y ≠ ρ x ∧ ρ y ≠ ρ z := by
  obtain ⟨q₁, q₂, hq⟩ := hcover
  obtain ⟨x, hxL, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hLpos
    (ae_restrict_of_ae (hLE.and hq))
  obtain ⟨z, hzR, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hRpos
    (ae_restrict_of_ae (hRE.and hq))
  have hxE := hx.1 hxL
  have hxq := hx.2 hxE
  have hzE := hz.1 hzR
  have hzq := hz.2 hzE
  have hxs := (hL x hxL).1
  have hzs := (hR z hzR).1
  have hxy := (hL x hxL).2
  have hyz := (hR z hzR).2
  have hxz : ρ x ≠ ρ z := by
    intro heq
    have hφ := hcoords x hxs z hzs heq
    linarith
  have hleft : ∀ᵐ w ∂μ, w ∈ L → ρ w = ρ x := by
    filter_upwards [hLE, hq] with w hwE hwq hwL
    have hws := (hL w hwL).1
    have hwy := (hL w hwL).2
    have hwz : ρ w ≠ ρ z := by
      intro heq
      have hφ := hcoords w hws z hzs heq
      linarith
    rcases hxq with hxq | hxq
    · rcases hzq with hzq | hzq
      · exact (hxz (hxq.trans hzq.symm)).elim
      · rcases hwq (hwE hwL) with hw | hw
        · exact hw.trans hxq.symm
        · exact (hwz (hw.trans hzq.symm)).elim
    · rcases hzq with hzq | hzq
      · rcases hwq (hwE hwL) with hw | hw
        · exact (hwz (hw.trans hzq.symm)).elim
        · exact hw.trans hxq.symm
      · exact (hxz (hxq.trans hzq.symm)).elim
  have hright : ∀ᵐ w ∂μ, w ∈ R → ρ w = ρ z := by
    filter_upwards [hRE, hq] with w hwE hwq hwR
    have hws := (hR w hwR).1
    have hyw := (hR w hwR).2
    have hwx : ρ w ≠ ρ x := by
      intro heq
      have hφ := hcoords w hws x hxs heq
      linarith
    rcases hxq with hxq | hxq
    · rcases hzq with hzq | hzq
      · exact (hxz (hxq.trans hzq.symm)).elim
      · rcases hwq (hwE hwR) with hw | hw
        · exact (hwx (hw.trans hxq.symm)).elim
        · exact hw.trans hzq.symm
    · rcases hzq with hzq | hzq
      · rcases hwq (hwE hwR) with hw | hw
        · exact hw.trans hzq.symm
        · exact (hwx (hw.trans hxq.symm)).elim
      · exact (hxz (hxq.trans hzq.symm)).elim
  have hapos : 0 < μ {w | ρ w = ρ x} :=
    (pos_iff_ne_zero.mpr hLpos).trans_le (measure_mono_ae hleft)
  have hbpos : 0 < μ {w | ρ w = ρ z} :=
    (pos_iff_ne_zero.mpr hRpos).trans_le (measure_mono_ae hright)
  refine ⟨x, hxL, z, hzR, hxE, hzE, hapos, hbpos, ?_, ?_⟩
  · intro heq
    have hφ := hcoords y hy x hxs heq
    linarith
  · intro heq
    have hφ := hcoords y hy z hzs heq
    linarith
variable [MeasurableSpace Row] [MeasurableSingletonClass Row] [SFinite μ]
theorem ae_not_two_positive_neighborhoods
    (ρ : Ω → Row) (hρ : Measurable ρ) (φ : Ω → ℝ) (V : Ω → H)
    (ν σ : ℝ) (S : Set Ω) (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hcoords : ∀ x ∈ S, ∀ z ∈ S, ρ x = ρ z → φ x = φ z ∧ V x = V z)
    (L R : Ω → Set Ω)
    (hL : ∀ y x, x ∈ L y → x ∈ S ∧ φ x < φ y)
    (hR : ∀ y z, z ∈ R y → z ∈ S ∧ φ y < φ z)
    (htwo : ∀ x z, IsotropicPair ν σ φ V x z → μ (affinePlane φ V x z) ≠ 0 →
      ∃ q₁ q₂ : Row, ∀ᵐ w ∂μ, w ∈ affinePlane φ V x z → ρ w = q₁ ∨ ρ w = q₂)
    (hextract : ∀ᵐ y ∂μ, μ (L y) ≠ 0 → μ (R y) ≠ 0 →
      ∃ x z, IsotropicPair ν σ φ V x z ∧ y ∈ affinePlane φ V x z ∧
        ∀ᵐ w ∂μ, w ∈ L y ∪ R y → w ∈ affinePlane φ V x z) :
    ∀ᵐ y ∂μ, μ (L y) = 0 ∨ μ (R y) = 0 := by
  classical
  let A := KernelOperator.positiveFiberValues μ ρ
  have hA : A.Countable := KernelOperator.positiveFiberValues_countable ρ hρ
  have : Countable A := hA.to_subtype
  have hrep : ∀ a : A, ∃ x, x ∈ S ∧ ρ x = a.1 := by
    intro a
    have ha : 0 < μ {x | ρ x = a.1} := a.property
    obtain ⟨x, hxa, hxS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt ha)
      (ae_restrict_of_ae hS)
    exact ⟨x, hxS, hxa⟩
  choose rep hrepS hrepρ using hrep
  have hthird (a b : A) : ∀ᵐ y ∂μ,
      IsotropicPair ν σ φ V (rep a) (rep b) →
      y ∈ affinePlane φ V (rep a) (rep b) → ρ y = a.1 ∨ ρ y = b.1 := by
    by_cases hpair : IsotropicPair ν σ φ V (rep a) (rep b)
    · have hEa : ∀ᵐ w ∂μ, ρ w = a.1 → w ∈ affinePlane φ V (rep a) (rep b) := by
        filter_upwards [hS] with w hwS hwa
        have hc := hcoords w hwS (rep a) (hrepS a) (hwa.trans (hrepρ a).symm)
        exact (mem_affinePlane_iff_of_coordinates hc.1 hc.2).mpr
          (left_mem_affinePlane φ V _ _ hpair.scalar_ne)
      have hEb : ∀ᵐ w ∂μ, ρ w = b.1 → w ∈ affinePlane φ V (rep a) (rep b) := by
        filter_upwards [hS] with w hwS hwb
        have hc := hcoords w hwS (rep b) (hrepS b) (hwb.trans (hrepρ b).symm)
        exact (mem_affinePlane_iff_of_coordinates hc.1 hc.2).mpr
          (right_mem_affinePlane φ V _ _ hpair.scalar_ne)
      have hapos : 0 < μ {w | ρ w = a.1} := a.property
      have hbpos : 0 < μ {w | ρ w = b.1} := b.property
      have hEpos : 0 < μ (affinePlane φ V (rep a) (rep b)) :=
        hapos.trans_le (measure_mono_ae hEa)
      have hab : a.1 ≠ b.1 := by
        intro heq
        have hc := hcoords (rep a) (hrepS a) (rep b) (hrepS b)
          ((hrepρ a).trans (heq.trans (hrepρ b).symm))
        exact hpair.scalar_ne hc.1
      have hnothird := two_row_block_has_no_third_row ρ (affinePlane φ V (rep a) (rep b))
        (htwo _ _ hpair (ne_of_gt hEpos)) a.1 b.1 hab hapos hbpos hEa hEb
      filter_upwards [hnothird] with y hy _
      exact hy
    · exact .of_forall (fun _ h => (hpair h).elim)
  have hall : ∀ᵐ y ∂μ, ∀ a b : A,
      IsotropicPair ν σ φ V (rep a) (rep b) →
      y ∈ affinePlane φ V (rep a) (rep b) → ρ y = a.1 ∨ ρ y = b.1 :=
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => hthird a b))
  filter_upwards [hextract, hS, hall] with y hyextract hyS hyall
  by_cases hLzero : μ (L y) = 0
  · exact Or.inl hLzero
  · right
    by_contra hRzero
    obtain ⟨x, z, hpair, hyplane, hneighborhood⟩ := hyextract hLzero hRzero
    have hLE : ∀ᵐ w ∂μ, w ∈ L y → w ∈ affinePlane φ V x z := by
      filter_upwards [hneighborhood] with w hw hwL
      exact hw (Or.inl hwL)
    have hRE : ∀ᵐ w ∂μ, w ∈ R y → w ∈ affinePlane φ V x z := by
      filter_upwards [hneighborhood] with w hw hwR
      exact hw (Or.inr hwR)
    have hEpos : 0 < μ (affinePlane φ V x z) :=
      (pos_iff_ne_zero.mpr hLzero).trans_le (measure_mono_ae hLE)
    obtain ⟨u, huL, v, hvR, huE, hvE, hapos, hbpos, hya, hyb⟩ :=
      exists_positive_endpoint_fibers ρ φ S (affinePlane φ V x z) (L y) (R y) y hyS
        (fun a ha b hb h => (hcoords a ha b hb h).1) (hL y) (hR y) hLzero hRzero
        hLE hRE (htwo x z hpair (ne_of_gt hEpos))
    let a : A := ⟨ρ u, hapos⟩
    let b : A := ⟨ρ v, hbpos⟩
    have huS := (hL y u huL).1
    have hvS := (hR y v hvR).1
    have huv : φ u ≠ φ v := ne_of_lt ((hL y u huL).2.trans (hR y v hvR).2)
    have hpairuv := hpair.reanchor huE hvE huv
    have hcua := hcoords u huS (rep a) (hrepS a) (hrepρ a).symm
    have hcvb := hcoords v hvS (rep b) (hrepS b) (hrepρ b).symm
    have hpairab : IsotropicPair ν σ φ V (rep a) (rep b) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [← hcua.1, ← hcvb.1] using hpairuv.scalar_ne
      · simpa only [← hcua.1, ← hcua.2] using hpairuv.left_norm
      · simpa only [← hcvb.1, ← hcvb.2] using hpairuv.right_norm
      · simpa only [← hcua.1, ← hcua.2, ← hcvb.1, ← hcvb.2] using hpairuv.inner_eq
    have hplanes : affinePlane φ V (rep a) (rep b) = affinePlane φ V x z := by
      rw [← affinePlane_eq_of_endpoint_coordinates hcua.1 hcua.2 hcvb.1 hcvb.2]
      exact affinePlane_reanchor huE hvE huv
    have hyaorb := hyall a b hpairab (hplanes.symm ▸ hyplane)
    exact hyaorb.elim hya hyb
end Erdos1017.OrderedZeroTripleGeometry
end
end
-- SelectedMiddleExclusion
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
open OrderedZeroTripleGeometry
universe u
variable {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_canonical_middle_exclusion
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m) :
    ∃ (σ : ℝ), 0 < σ ∧ ∃ (ι : Type u) (_ : Countable ι)
      (φ : Ω → ℝ) (V : Ω → lp (fun _ : ι => ℝ) 2)
      (ρ : Ω → Lp ℝ 2 μ) (S : Set Ω),
      KernelOperator.CanonicalIndexTwoFeature μ (shiftedKernel W m) 4
        (2 * (c - m * d)) σ φ V ∧
      StronglyMeasurable ρ ∧ MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      KernelOperator.CanonicalZeroGeometry (2 * (c - m * d)) σ φ V S ∧
      (∀ x ∈ S, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x) ∧
      (∀ x ∈ S, ∀ z ∈ S, ρ x = ρ z ↔ φ x = φ z ∧ V x = V z) ∧
      ∀ᵐ y ∂μ,
        μ {x | x ∈ S ∧ φ x < φ y ∧
          KernelOperator.canonicalPairing (2 * (c - m * d)) σ φ V x y = 0} = 0 ∨
        μ {z | z ∈ S ∧ φ y < φ z ∧
          KernelOperator.canonicalPairing (2 * (c - m * d)) σ φ V y z = 0} = 0 := by
  classical
  obtain ⟨σ, hσ, ι, hcount, φ, V, ρ, S₀, hfeature, hρ, _, _, hS₀ae, hrow₀, _, _⟩ :=
    hW.exists_canonical_row_factorization hd hgap
  have : Countable ι := hcount
  have hrow : ∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x :=
    hS₀ae.mono fun x hx => hrow₀ x hx
  have hstructure := hW.strict_gap_structure hd hgap
  obtain ⟨S, hS, hSae, hgeometry, _, hrowS, _, hcoords⟩ :=
    hfeature.exists_conull_zero_geometry_and_rows hstructure.stationary_pos.le hσ
      (hW.moment_mem.mono (fun _ h => h.1)) ρ hrow
  let L : Ω → Set Ω := fun y => {x | x ∈ S ∧ φ x < φ y ∧
    KernelOperator.canonicalPairing (2 * (c - m * d)) σ φ V x y = 0}
  let R : Ω → Set Ω := fun y => {z | z ∈ S ∧ φ y < φ z ∧
    KernelOperator.canonicalPairing (2 * (c - m * d)) σ φ V y z = 0}
  have hleft (y : Ω) : MeasurableSet (L y) := by
    have hK : StronglyMeasurable (fun x =>
        KernelOperator.canonicalPairing (2 * (c - m * d)) σ φ V x y) := by
      unfold KernelOperator.canonicalPairing
      exact (stronglyMeasurable_const.add
        ((hfeature.scalar_measurable.const_mul σ).mul_const (φ y))).sub
          (hfeature.feature_measurable.inner stronglyMeasurable_const)
    exact hS.inter ((measurableSet_lt hfeature.scalar_measurable.measurable
      measurable_const).inter (measurableSet_eq_fun hK.measurable measurable_const))
  have hright (y : Ω) : MeasurableSet (R y) := by
    have hK : StronglyMeasurable (fun z =>
        KernelOperator.canonicalPairing (2 * (c - m * d)) σ φ V y z) := by
      unfold KernelOperator.canonicalPairing
      exact (stronglyMeasurable_const.add
        (hfeature.scalar_measurable.const_mul (σ * φ y))).sub
          (stronglyMeasurable_const.inner hfeature.feature_measurable)
    exact hS.inter ((measurableSet_lt measurable_const
      hfeature.scalar_measurable.measurable).inter
        (measurableSet_eq_fun hK.measurable measurable_const))
  have htwo (x z : Ω)
      (hpair : IsotropicPair (2 * (c - m * d)) σ φ V x z)
      (_ : μ (affinePlane φ V x z) ≠ 0) :
      ∃ q₁ q₂ : Lp ℝ 2 μ, ∀ᵐ w ∂μ,
        w ∈ affinePlane φ V x z → ρ w = q₁ ∨ ρ w = q₂ :=
    hW.isotropic_plane_two_rowMap_values_of_strict_gap hd hgap hmax ρ hrow
      φ V _ σ hfeature.representation x z hpair
      (measurableSet_affinePlane φ V hfeature.scalar_measurable hfeature.feature_measurable x z)
  have hextract : ∀ᵐ y ∂μ, μ (L y) ≠ 0 → μ (R y) ≠ 0 →
      ∃ x z, IsotropicPair (2 * (c - m * d)) σ φ V x z ∧
        y ∈ affinePlane φ V x z ∧
          ∀ᵐ w ∂μ, w ∈ L y ∪ R y → w ∈ affinePlane φ V x z := by
    filter_upwards [hSae] with y hy hLpos hRpos
    have hinterpolation : ∀ᵐ p ∂(μ.restrict (L y)).prod (μ.restrict (R y)),
        V y = affineLine (φ p.1) (φ p.2) (V p.1) (V p.2) (φ y) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (hleft y)),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (hright y))] with p hx hz
      exact (hgeometry.strict_zero_triple hx.1 hy hz.1
        hx.2.1 hz.2.1 hx.2.2 hz.2.2).2.2.2.2
    obtain ⟨x, hx, z, hz, hxy, hyz, hyplane, hneighborhood⟩ :=
      exists_common_affinePlane_of_ae_interpolation φ V y (L y) (R y)
        (hleft y) (hright y) hLpos hRpos
        (by filter_upwards [ae_restrict_mem (hleft y)] with x hx; exact hx.2.1)
        (by filter_upwards [ae_restrict_mem (hright y)] with z hz; exact hz.2.1)
        hinterpolation
    have htriple := hgeometry.strict_zero_triple hx.1 hy hz.1 hxy hyz hx.2.2 hz.2.2
    refine ⟨x, z, ⟨ne_of_lt (hxy.trans hyz), htriple.2.1, htriple.2.2.2.1, ?_⟩,
      hyplane, hneighborhood⟩
    have hzero := htriple.1
    unfold KernelOperator.canonicalPairing at hzero
    linarith
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hnone := ae_not_two_positive_neighborhoods ρ hρ.measurable φ V
    (2 * (c - m * d)) σ S hSae (fun x hx z hz h => (hcoords x hx z hz).mp h)
    L R (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => ⟨h.1, h.2.1⟩) htwo hextract
  exact ⟨σ, hσ, ι, hcount, φ, V, ρ, S, hfeature, hρ, hS, hSae, hgeometry,
    hrowS, hcoords, hnone⟩
end Erdos1017.CappedModel
end
end
-- SelectedZeroBipartition
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
universe u
variable {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_zero_relation_bipartition
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m) :
    ∃ (ρ : Ω → Lp ℝ 2 μ) (B : Set Ω), StronglyMeasurable ρ ∧
      (∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x) ∧ MeasurableSet B ∧
      ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → ρ p.1 ≠ ρ p.2 →
        (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B) := by
  classical
  obtain ⟨σ, _, ι, hcount, φ, V, ρ, S, hfeature, hρ, hS, hSae,
    hgeometry, hrowS, hcoords, hnone⟩ := hW.exists_canonical_middle_exclusion hd hgap hmax
  have : Countable ι := hcount
  let ν := 2 * (c - m * d)
  let Z : Set (Ω × Ω) := (S ×ˢ S) ∩
    {p | KernelOperator.canonicalPairing ν σ φ V p.1 p.2 = 0}
  have hφ := hfeature.scalar_measurable
  have hV := hfeature.feature_measurable
  have hhat : StronglyMeasurable (fun p : Ω × Ω =>
      KernelOperator.canonicalPairing ν σ φ V p.1 p.2) := by
    unfold KernelOperator.canonicalPairing
    fun_prop
  have hZ : MeasurableSet Z := (hS.prod hS).inter
    (measurableSet_eq_fun hhat.measurable measurable_const)
  have hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z := by
    filter_upwards with p
    have heq : KernelOperator.canonicalPairing ν σ φ V p.2 p.1 =
        KernelOperator.canonicalPairing ν σ φ V p.1 p.2 := by
      unfold KernelOperator.canonicalPairing
      rw [real_inner_comm (V p.1) (V p.2)]
      ring
    change ((p.1 ∈ S ∧ p.2 ∈ S) ∧
      KernelOperator.canonicalPairing ν σ φ V p.1 p.2 = 0) ↔
      ((p.2 ∈ S ∧ p.1 ∈ S) ∧
        KernelOperator.canonicalPairing ν σ φ V p.2 p.1 = 0)
    rw [heq]
    tauto
  have hnoMiddle : ∀ᵐ y ∂μ,
      OrderedZeroRelation.leftNeighborMass μ Z φ y = 0 ∨
        OrderedZeroRelation.rightNeighborMass μ Z φ y = 0 := by
    filter_upwards [hSae, hnone] with y hy hn
    have hleft : {x | (x, y) ∈ Z ∧ φ x < φ y} =
        {x | x ∈ S ∧ φ x < φ y ∧
          KernelOperator.canonicalPairing ν σ φ V x y = 0} := by
      ext x
      simp only [Z, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, hy, and_true]
      tauto
    have hright : {z | (y, z) ∈ Z ∧ φ y < φ z} =
        {z | z ∈ S ∧ φ y < φ z ∧
          KernelOperator.canonicalPairing ν σ φ V y z = 0} := by
      ext z
      simp only [Z, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, hy, true_and]
      tauto
    simpa only [OrderedZeroRelation.leftNeighborMass, OrderedZeroRelation.rightNeighborMass,
      hleft, hright] using hn
  have hequal : ∀ᵐ p ∂μ.prod μ, p ∈ Z → φ p.1 = φ p.2 → ρ p.1 = ρ p.2 := by
    filter_upwards with p hp hφeq
    exact (hcoords p.1 hp.1.1 p.2 hp.1.2).mpr
      ⟨hφeq, (hgeometry.equal_scalar_zero_pair hp.1.1 hp.1.2 hφeq hp.2).1⟩
  obtain ⟨B, hB, hcross⟩ := OrderedZeroRelation.exists_measurable_cut_of_ae_no_middle
    Z hZ φ hφ.measurable hsym hnoMiddle ρ hequal
  refine ⟨ρ, B, hρ, hSae.mono (fun x hx => hrowS x hx), hB, ?_⟩
  filter_upwards [hcross, hfeature.representation,
    Measure.quasiMeasurePreserving_fst.ae hSae,
    Measure.quasiMeasurePreserving_snd.ae hSae] with p hp hrep hx hy hzero hne
  apply hp ?_ hne
  refine ⟨⟨hx, hy⟩, ?_⟩
  exact hrep.symm.trans hzero
end Erdos1017.CappedModel
end
end
-- WholeRowAtoms
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω]
private theorem ae_eq_of_ae_ae_eq {ρ τ : Measure Ω} [SFinite ρ] [SFinite τ]
    {f g : Ω × Ω → ℝ} (hf : AEStronglyMeasurable f (ρ.prod τ))
    (hg : AEStronglyMeasurable g (ρ.prod τ))
    (h : ∀ᵐ x ∂ρ, ∀ᵐ y ∂τ, f (x, y) = g (x, y)) : f =ᵐ[ρ.prod τ] g := by
  have hm : hf.mk f =ᵐ[ρ.prod τ] hg.mk g := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable
        hg.stronglyMeasurable_mk.measurable)).mpr
    filter_upwards [h, Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with x hx hfx hgx
    filter_upwards [hx, hfx, hgx] with y hy hfy hgy
    exact hfy.symm.trans (hy.trans hgy)
  exact hf.ae_eq_mk.trans (hm.trans hg.ae_eq_mk.symm)
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem row_fiber_homogeneous [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R)
    (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x) (r : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ.restrict {x | R x = r}, K x =ᵐ[μ] (r : Ω → ℝ) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  filter_upwards [ae_restrict_of_ae hrow,
    ae_restrict_mem (hR.measurable (measurableSet_singleton r))] with x hx hr
  have heq : (R x : Ω → ℝ) = (r : Ω → ℝ) := congrArg (fun f : Lp ℝ 2 μ => (f : Ω → ℝ)) hr
  exact hx.symm.trans (Filter.Eventually.of_forall (fun y => congrFun heq y))
theorem exists_internal_constant_of_homogeneous_rows
    (K : Ω → Ω → ℝ) (f : Ω → ℝ) (hf : StronglyMeasurable f)
    (s : Set Ω) (hspos : 0 < μ s)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hrow : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] f)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (B : ℝ) (hbound : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ∈ Icc 0 B) :
    ∃ q ∈ Icc (0 : ℝ) B, (f =ᵐ[μ.restrict s] fun _ => q) ∧
      ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s), K p.1 p.2 = q := by
  have hle : (μ.restrict s).prod (μ.restrict s) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hrows : (fun p : Ω × Ω => K p.1 p.2) =ᵐ[(μ.restrict s).prod (μ.restrict s)]
      (fun p => f p.2) := by
    apply ae_eq_of_ae_ae_eq (hK.mono_measure hle)
      (hf.comp_measurable measurable_snd).aestronglyMeasurable
    filter_upwards [hrow] with x hx
    exact ae_restrict_of_ae hx
  have hswap := (Measure.measurePreserving_swap (μ := μ.restrict s)
    (ν := μ.restrict s)).quasiMeasurePreserving.ae hrows
  have hfeq : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s), f p.1 = f p.2 := by
    filter_upwards [hrows, hswap, ae_mono hle hsym] with p hp hq hsymp
    exact hq.symm.trans (hsymp.symm.trans hp)
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne'
    (Measure.ae_ae_of_ae_prod hfeq)
  have hfq : f =ᵐ[μ.restrict s] fun _ => f x := by
    filter_upwards [hx] with y hy
    exact hy.symm
  have hkq : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s), K p.1 p.2 = f x := by
    filter_upwards [hrows, Measure.quasiMeasurePreserving_snd.ae hfq] with p hp hq
    exact hp.trans hq
  have hb : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s), f x ∈ Icc (0 : ℝ) B := by
    filter_upwards [hkq, ae_mono hle hbound] with p hp hb
    rwa [← hp]
  obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne'
    (Measure.ae_ae_of_ae_prod hb)
  obtain ⟨z, _, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne' hy
  exact ⟨f x, hz, hfq, hkq⟩
theorem adjacency_charge_homogeneous_of_rows
    (K G Y : Ω → Ω → ℝ) (f : Ω → ℝ) (m : ℝ) (s : Set Ω)
    (hrow : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] f)
    (hG : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = if 0 < K p.1 p.2 then 1 else 0)
    (hY : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = K p.1 p.2 + m * G p.1 p.2) :
    ∀ᵐ x ∂μ.restrict s,
      (G x =ᵐ[μ] fun y => if 0 < f y then 1 else 0) ∧
      (Y x =ᵐ[μ] fun y => f y + m * (if 0 < f y then 1 else 0)) := by
  filter_upwards [hrow, ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hG),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hY)] with x hx hgx hyx
  constructor
  · filter_upwards [hx, hgx] with y hy hgy
    rwa [hy] at hgy
  · filter_upwards [hx, hgx, hyx] with y hy hgy hyy
    rw [hyy, hgy, hy]
theorem exists_internal_adjacency_charge_constant
    (K G Y : Ω → Ω → ℝ) (f : Ω → ℝ) (hf : StronglyMeasurable f)
    (m : ℝ) (s : Set Ω) (hspos : 0 < μ s)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hrow : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] f)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (B : ℝ) (hbound : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ∈ Icc 0 B)
    (hG : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = if 0 < K p.1 p.2 then 1 else 0)
    (hY : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = K p.1 p.2 + m * G p.1 p.2) :
    ∃ q ∈ Icc (0 : ℝ) B, (f =ᵐ[μ.restrict s] fun _ => q) ∧
      (∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s),
        K p.1 p.2 = q ∧ G p.1 p.2 = (if 0 < q then 1 else 0) ∧
          Y p.1 p.2 = q + m * (if 0 < q then 1 else 0)) := by
  obtain ⟨q, hq, hfq, hkq⟩ :=
    exists_internal_constant_of_homogeneous_rows K f hf s hspos hK hrow hsym B hbound
  refine ⟨q, hq, hfq, ?_⟩
  have hle : (μ.restrict s).prod (μ.restrict s) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [hkq, ae_mono hle hG, ae_mono hle hY] with p hp hg hy
  exact ⟨hp, by simpa only [hp] using hg, by rw [hy, hg, hp]⟩
theorem ae_internal_constant_iff (G : Ω → Ω → ℝ) (s : Set Ω)
    (hspos : 0 < μ s) (a b : ℝ)
    (ha : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s), G p.1 p.2 = a) :
    (∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s), G p.1 p.2 = b) ↔ a = b := by
  constructor
  · intro hb
    have heq : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s), a = b := by
      filter_upwards [ha, hb] with p hp hq
      exact hp.symm.trans hq
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne'
      (Measure.ae_ae_of_ae_prod heq)
    obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne' hx
    exact hy
  · rintro rfl
    exact ha
structure WholeRowFiberData (μ : Measure Ω) (K G Y : Ω → Ω → ℝ)
    (B m : ℝ) (R : Ω → Lp ℝ 2 μ) (r : Lp ℝ 2 μ) : Prop where
  rows : ∀ᵐ x ∂μ.restrict {x | R x = r},
    (K x =ᵐ[μ] (r : Ω → ℝ)) ∧
    (G x =ᵐ[μ] fun y => if 0 < r y then 1 else 0) ∧
    (Y x =ᵐ[μ] fun y => r y + m * (if 0 < r y then 1 else 0))
  internal : ∃ q ∈ Icc (0 : ℝ) B,
      ((r : Ω → ℝ) =ᵐ[μ.restrict {x | R x = r}] fun _ => q) ∧
      (∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = r}),
        K p.1 p.2 = q ∧ G p.1 p.2 = (if 0 < q then 1 else 0) ∧
          Y p.1 p.2 = q + m * (if 0 < q then 1 else 0)) ∧
      ((∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = r}),
        G p.1 p.2 = 0) ↔ q = 0) ∧
      ((∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = r}),
        G p.1 p.2 = 1) ↔ 0 < q)
theorem positive_row_fiber_structure [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K G Y : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R)
    (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x) (r : Lp ℝ 2 μ)
    (hr : 0 < μ {x | R x = r})
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (B m : ℝ) (hbound : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ∈ Icc 0 B)
    (hG : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = if 0 < K p.1 p.2 then 1 else 0)
    (hY : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = K p.1 p.2 + m * G p.1 p.2) :
    WholeRowFiberData μ K G Y B m R r := by
  have hk := row_fiber_homogeneous K R hR hrow r
  have hgy := adjacency_charge_homogeneous_of_rows K G Y (r : Ω → ℝ) m _ hk hG hY
  refine ⟨?_, ?_⟩
  · filter_upwards [hk, hgy] with x hx hy
    exact ⟨hx, hy⟩
  obtain ⟨q, hq, hrq, hconstant⟩ := exists_internal_adjacency_charge_constant
    K G Y (r : Ω → ℝ) (Lp.stronglyMeasurable r) m _ hr hK hk hsym B hbound hG hY
  have hgq : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = r}),
      G p.1 p.2 = (if 0 < q then 1 else 0) := hconstant.mono (fun _ hp => hp.2.1)
  refine ⟨q, hq, hrq, hconstant, ?_, ?_⟩
  · rw [ae_internal_constant_iff G _ hr _ 0 hgq]
    by_cases h : 0 < q
    · simp [h, h.ne']
    · simp [le_antisymm (le_of_not_gt h) hq.1]
  · rw [ae_internal_constant_iff G _ hr _ 1 hgq]
    by_cases h : 0 < q <;> simp [h]
theorem exists_countable_whole_row_atoms [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K G Y : Ω → Ω → ℝ) (B m : ℝ)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hbound : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ∈ Icc 0 B)
    (hG : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = if 0 < K p.1 p.2 then 1 else 0)
    (hY : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = K p.1 p.2 + m * G p.1 p.2) :
    ∃ (R : Ω → Lp ℝ 2 μ) (A : Set (Lp ℝ 2 μ)),
      StronglyMeasurable R ∧
      (∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x) ∧ A.Countable ∧
      (∀ r ∈ A, MeasurableSet {x | R x = r} ∧ 0 < μ {x | R x = r}) ∧
      A.Pairwise (fun r t => Disjoint {x | R x = r} {x | R x = t}) ∧
      (∀ r ∈ A, WholeRowFiberData μ K G Y B m R r) ∧
      (∀ᵐ p ∂μ.prod μ, (K p.1 =ᵐ[μ] K p.2) ↔
        ∃ r ∈ A, R p.1 = r ∧ R p.2 = r) := by
  have hB : 0 ≤ B := by
    obtain ⟨p, hp⟩ := hbound.exists
    exact hp.1.trans hp.2
  have hb : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B := by
    filter_upwards [hbound] with p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2
  obtain ⟨R, A, hR, hrow, _, hA, hpos, hdisj, heq⟩ :=
    exists_countable_positive_row_fibers K B hB hK hb
  refine ⟨R, A, hR, hrow, hA, hpos, hdisj, ?_, heq⟩
  intro r hr
  exact positive_row_fiber_structure K G Y R hR hrow r (hpos r hr).2
    hK hsym B m hbound hG hY
end Erdos1017.KernelOperator
end
end
-- IndependentRowRemainder
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def independentRowValues (μ : Measure Ω) (G : Ω → Ω → ℝ)
    (R : Ω → Lp ℝ 2 μ) (A : Set (Lp ℝ 2 μ)) : Set (Lp ℝ 2 μ) :=
  {r | r ∈ A ∧ ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = r}),
    G p.1 p.2 = 0}
def independentRowRemainder (μ : Measure Ω) (G : Ω → Ω → ℝ)
    (R : Ω → Lp ℝ 2 μ) (A : Set (Lp ℝ 2 μ)) : Set Ω :=
  (⋃ r ∈ independentRowValues μ G R A, {x | R x = r})ᶜ
theorem independentRowValues_subset (G : Ω → Ω → ℝ)
    (R : Ω → Lp ℝ 2 μ) (A : Set (Lp ℝ 2 μ)) :
    independentRowValues μ G R A ⊆ A := fun _ hr => hr.1
theorem independentRowValues_countable (G : Ω → Ω → ℝ)
    (R : Ω → Lp ℝ 2 μ) (A : Set (Lp ℝ 2 μ)) (hA : A.Countable) :
    (independentRowValues μ G R A).Countable :=
  hA.mono (independentRowValues_subset G R A)
theorem measurableSet_independentRowRemainder (G : Ω → Ω → ℝ)
    (R : Ω → Lp ℝ 2 μ) (A : Set (Lp ℝ 2 μ)) (hA : A.Countable)
    (hmeas : ∀ r ∈ A, MeasurableSet {x | R x = r}) :
    MeasurableSet (independentRowRemainder μ G R A) :=
  (MeasurableSet.biUnion (independentRowValues_countable G R A hA)
    (fun r hr => hmeas r hr.1)).compl
variable [IsProbabilityMeasure μ]
theorem ae_zero_equal_row_mem_independentRowValues
    (K G Y : Ω → Ω → ℝ) (B m : ℝ) (R : Ω → Lp ℝ 2 μ)
    (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x)
    (A : Set (Lp ℝ 2 μ)) (hA : A.Countable)
    (hmeas : ∀ r ∈ A, MeasurableSet {x | R x = r})
    (hexhaust : ∀ᵐ p ∂μ.prod μ, (K p.1 =ᵐ[μ] K p.2) ↔
      ∃ r ∈ A, R p.1 = r ∧ R p.2 = r)
    (hdata : ∀ r ∈ A, WholeRowFiberData μ K G Y B m R r) :
    ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → R p.1 = R p.2 →
      ∃ r ∈ independentRowValues μ G R A, R p.1 = r ∧ R p.2 = r := by
  have hcommon : ∀ᵐ p ∂μ.prod μ, ∀ r ∈ A,
      R p.1 = r → R p.2 = r → K p.1 p.2 = 0 → r ∈ independentRowValues μ G R A := by
    apply (ae_ball_iff hA).mpr
    intro r hr
    obtain ⟨q, _, _, hconstant, hindependent, _⟩ := (hdata r hr).internal
    have hq : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = r}),
        K p.1 p.2 = q := hconstant.mono (fun _ hp => hp.1)
    rw [Measure.prod_restrict] at hq
    have hglobal := (ae_restrict_iff' ((hmeas r hr).prod (hmeas r hr))).mp hq
    filter_upwards [hglobal] with p hp hx hy hz
    have hqzero : q = 0 := (hp ⟨hx, hy⟩).symm.trans hz
    exact ⟨hr, hindependent.mpr hqzero⟩
  filter_upwards [hcommon, hexhaust, ae_rowMap_eq_iff K R hrow] with p hp he hm hzero hrows
  obtain ⟨r, hr, hx, hy⟩ := he.mp (hm.mp hrows)
  exact ⟨r, hp r hr hx hy hzero, hx, hy⟩
theorem ae_zero_row_ne_on_independentRowRemainder
    (K G Y : Ω → Ω → ℝ) (B m : ℝ) (R : Ω → Lp ℝ 2 μ)
    (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x)
    (A : Set (Lp ℝ 2 μ)) (hA : A.Countable)
    (hmeas : ∀ r ∈ A, MeasurableSet {x | R x = r})
    (hexhaust : ∀ᵐ p ∂μ.prod μ, (K p.1 =ᵐ[μ] K p.2) ↔
      ∃ r ∈ A, R p.1 = r ∧ R p.2 = r)
    (hdata : ∀ r ∈ A, WholeRowFiberData μ K G Y B m R r) :
    ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 →
      p.1 ∈ independentRowRemainder μ G R A → p.2 ∈ independentRowRemainder μ G R A →
        R p.1 ≠ R p.2 := by
  filter_upwards [ae_zero_equal_row_mem_independentRowValues K G Y B m R hrow A hA
    hmeas hexhaust hdata] with p hp hzero hx _hy heq
  obtain ⟨r, hr, hxr, _⟩ := hp hzero heq
  exact hx (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr, hxr⟩⟩)
theorem exists_independent_row_remainder
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K G Y : Ω → Ω → ℝ) (B m : ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R)
    (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] K x)
    (A : Set (Lp ℝ 2 μ)) (hA : A.Countable)
    (hpos : ∀ r ∈ A, 0 < μ {x | R x = r})
    (hexhaust : ∀ᵐ p ∂μ.prod μ, (K p.1 =ᵐ[μ] K p.2) ↔
      ∃ r ∈ A, R p.1 = r ∧ R p.2 = r)
    (hdata : ∀ r ∈ A, WholeRowFiberData μ K G Y B m R r) :
    ∃ (I : Set (Lp ℝ 2 μ)) (D : Set Ω), I ⊆ A ∧ I.Countable ∧
      (∀ r ∈ I, MeasurableSet {x | R x = r} ∧ 0 < μ {x | R x = r} ∧
        (∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = r}),
          G p.1 p.2 = 0) ∧ WholeRowFiberData μ K G Y B m R r) ∧
      I.Pairwise (fun r t => Disjoint {x | R x = r} {x | R x = t}) ∧
      D = (⋃ r ∈ I, {x | R x = r})ᶜ ∧ MeasurableSet D ∧
      (∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → p.1 ∈ D → p.2 ∈ D → R p.1 ≠ R p.2) ∧
      (∀ᵐ p ∂(μ.restrict D).prod (μ.restrict D), K p.1 p.2 = 0 → R p.1 ≠ R p.2) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hmeas (r : Lp ℝ 2 μ) (_hr : r ∈ A) : MeasurableSet {x | R x = r} :=
    hR.measurable (measurableSet_singleton r)
  have hD := measurableSet_independentRowRemainder G R A hA hmeas
  have hne := ae_zero_row_ne_on_independentRowRemainder K G Y B m R hrow A hA
    hmeas hexhaust hdata
  refine ⟨independentRowValues μ G R A, independentRowRemainder μ G R A,
    independentRowValues_subset G R A, independentRowValues_countable G R A hA,
    ?_, ?_, rfl, hD, hne, ?_⟩
  · intro r hr
    exact ⟨hmeas r hr.1, hpos r hr.1, hr.2, hdata r hr.1⟩
  · intro r _ t _ hrt
    exact Set.disjoint_left.mpr (fun x hx hy => hrt (hx.symm.trans hy))
  · rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hD.prod hD)).mpr
    filter_upwards [hne] with p hp hmem hz
    exact hp hz hmem.1 hmem.2
end Erdos1017.KernelOperator
end
end
