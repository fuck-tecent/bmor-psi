import Conjectures.Erdos.P1017.Part023
import Mathlib.Analysis.Convex.Integral

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- L1KernelTangent
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def kernelEnergy (K : Ω → Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∫ p : Ω × Ω, K p.1 p.2 * f p.2 * f p.1 ∂μ.prod μ
theorem integrable_kernel_bilinear
    {K : Ω → Ω → ℝ} {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p : Ω × Ω => K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) := by
  apply ((hg.norm.mul_prod hf.norm).const_mul B).mono'
    ((hK.mul hf.aestronglyMeasurable.comp_snd).mul hg.aestronglyMeasurable.comp_fst)
  filter_upwards [hB] with p hp
  simp only [Pi.mul_apply, norm_mul]
  calc
    ‖K p.1 p.2‖ * ‖f p.2‖ * ‖g p.1‖ ≤ B * ‖f p.2‖ * ‖g p.1‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)
    _ = B * (‖g p.1‖ * ‖f p.2‖) := by ring
theorem integrable_tangent_nonpositive
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (g : Ω → ℝ) (hg : AEStronglyMeasurable g μ)
    {Cg : ℝ} (hgBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ Cg)
    (u : Ω → ℝ) (hu : Integrable u μ) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (huBound : ∀ᵐ x ∂μ, ‖u x‖ ≤ Cu) (humean : (∫ x, u x ∂μ) = 0)
    (htrans : (∫ x, g x * u x ∂μ) ≠ 0)
    (hnonpos : ∀ v : Ω → ℝ, Integrable v μ →
      (∃ C ≥ (0 : ℝ), ∀ᵐ x ∂μ, ‖v x‖ ≤ C) →
      (∫ x, v x ∂μ) = 0 → (∫ x, g x * v x ∂μ) = 0 → kernelEnergy (μ := μ) K v ≤ 0)
    (f : Ω → ℝ) (hf : Integrable f μ)
    (hmean : (∫ x, f x ∂μ) = 0) (hdegree : (∫ x, g x * f x ∂μ) = 0) :
    kernelEnergy (μ := μ) K f ≤ 0 := by
  let F (n : ℕ) (x : Ω) := realClip n (f x)
  let a (n : ℕ) := ∫ x, F n x ∂μ
  let e := ∫ x, g x * u x ∂μ
  let b (n : ℕ) := ((∫ x, g x * F n x ∂μ) - a n * ∫ x, g x ∂μ) / e
  let v (n : ℕ) (x : Ω) := F n x - a n - b n * u x
  have hgInt : Integrable g μ := (integrable_const Cg).mono' hg hgBound
  have hgu := integrable_bounded_mul hg hgBound hu
  have hF (n : ℕ) : Integrable (F n) μ := realClip_integrable n hf
  have hgF (n : ℕ) : Integrable (fun x => g x * F n x) μ :=
    integrable_bounded_mul hg hgBound (hF n)
  have hv (n : ℕ) : Integrable (v n) μ :=
    ((hF n).sub (integrable_const (a n))).sub (hu.const_mul (b n))
  have hvBound (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ᵐ x ∂μ, ‖v n x‖ ≤ C := by
    refine ⟨(n : ℝ) + ‖a n‖ + ‖b n‖ * Cu, by positivity, ?_⟩
    filter_upwards [huBound] with x hx
    calc
      ‖v n x‖ ≤ ‖F n x‖ + ‖a n‖ + ‖b n * u x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (n : ℝ) + ‖a n‖ + ‖b n‖ * Cu := by
        rw [norm_mul]
        exact add_le_add (add_le_add (realClip_norm_le n (f x)) le_rfl)
          (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hvm (n : ℕ) : (∫ x, v n x ∂μ) = 0 := by
    have hc : Integrable (fun x => F n x - a n) μ := (hF n).sub (integrable_const (a n))
    rw [show v n = (fun x => F n x - a n - b n * u x) from rfl,
      integral_sub hc (hu.const_mul (b n)),
      integral_sub (hF n) (integrable_const (a n)), integral_const_mul, humean]
    simp only [integral_const, probReal_univ, one_smul, mul_zero, sub_zero]
    exact sub_self _
  have hvd (n : ℕ) : (∫ x, g x * v n x ∂μ) = 0 := by
    have heq : (fun x => g x * v n x) =
        (fun x => (g x * F n x - a n * g x) - b n * (g x * u x)) := by
      funext x
      dsimp only [v]
      ring
    have hc : Integrable (fun x => g x * F n x - a n * g x) μ :=
      (hgF n).sub (hgInt.const_mul (a n))
    rw [heq, integral_sub hc (hgu.const_mul (b n)),
      integral_sub (hgF n) (hgInt.const_mul (a n)), integral_const_mul, integral_const_mul]
    change (∫ x, g x * F n x ∂μ) - a n * (∫ x, g x ∂μ) - b n * e = 0
    rw [show b n * e = (∫ x, g x * F n x ∂μ) - a n * ∫ x, g x ∂μ from
      div_mul_cancel₀ _ htrans, sub_self]
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [hmean] using integral_realClip_tendsto hf
  have hb : Tendsto b atTop (𝓝 0) := by
    have hw := integral_mul_realClip_tendsto hg hgBound hf
    have h := (hw.sub (ha.mul_const (∫ x, g x ∂μ))).div_const e
    simpa only [hdegree, zero_mul, sub_self, zero_div] using h
  have hvlim (x : Ω) : Tendsto (fun n => v n x) atTop (𝓝 (f x)) := by
    have h := ((realClip_tendsto (f x)).sub ha).sub (hb.mul_const (u x))
    simpa only [sub_zero, zero_mul] using h
  let H (x : Ω) := ‖f x‖ + 1 + Cu
  have hH : Integrable H μ := (hf.norm.add (integrable_const 1)).add (integrable_const Cu)
  have hHpos (x : Ω) : 0 ≤ H x := by dsimp only [H]; positivity
  have hdom : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖v n x‖ ≤ H x := by
    have hasmall := ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < 1 by norm_num))
    have hbsmall := hb.norm.eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < 1 by norm_num))
    filter_upwards [hasmall, hbsmall] with n han hbn
    filter_upwards [huBound] with x hx
    have hbux : ‖b n * u x‖ ≤ Cu := by
      rw [norm_mul]
      calc
        ‖b n‖ * ‖u x‖ ≤ 1 * Cu := mul_le_mul hbn.le hx (norm_nonneg _) (by norm_num)
        _ = Cu := one_mul _
    calc
      ‖v n x‖ ≤ ‖F n x‖ + ‖a n‖ + ‖b n * u x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ H x := add_le_add (add_le_add (realClip_norm_le_self n (f x)) han.le) hbux
  have hq (n : ℕ) : kernelEnergy (μ := μ) K (v n) ≤ 0 :=
    hnonpos (v n) (hv n) (hvBound n) (hvm n) (hvd n)
  have hlimit : Tendsto (fun n => kernelEnergy (μ := μ) K (v n)) atTop
      (𝓝 (kernelEnergy (μ := μ) K f)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p : Ω × Ω => B * (H p.1 * H p.2))
    · exact Eventually.of_forall (fun n =>
        (hK.mul (hv n).aestronglyMeasurable.comp_snd).mul (hv n).aestronglyMeasurable.comp_fst)
    · filter_upwards [hdom] with n hn
      filter_upwards [hB, Measure.quasiMeasurePreserving_fst.ae hn,
        Measure.quasiMeasurePreserving_snd.ae hn] with p hp hpx hpy
      simp only [norm_mul]
      calc
        ‖K p.1 p.2‖ * ‖v n p.2‖ * ‖v n p.1‖ ≤ B * H p.2 * H p.1 :=
          mul_le_mul (mul_le_mul hp hpy (norm_nonneg _) hB0) hpx (norm_nonneg _)
            (mul_nonneg hB0 (hHpos _))
        _ = B * (H p.1 * H p.2) := by ring
    · exact (hH.mul_prod hH).const_mul B
    · exact Eventually.of_forall (fun p => (tendsto_const_nhds.mul (hvlim p.2)).mul (hvlim p.1))
  exact le_of_tendsto hlimit (Eventually.of_forall hq)
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem FullStationaryClass.integrable_tangent_nonpositive
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (f : Ω → ℝ) (hf : Integrable f μ) (hmean : (∫ x, f x ∂μ) = 0)
    (hdegree : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * f x ∂μ) = 0) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) f ≤ 0 := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hgBound : g ∈ KernelOperator.boundedL2Submodule μ :=
    KernelOperator.operator_range_bounded _ _ _ _ _
  obtain ⟨Cg, _, hgBound⟩ := hgBound
  have hex : ∃ v : Variation.WeightDirections μ,
      Variation.weightFirstVariation (adjacencyOperator W) v ≠ 0 := by
    by_contra h
    push Not at h
    exact hregular (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hex
  let u := Variation.directionToL2 v
  have huBound : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v.val‖ := Variation.bounded_ae_norm_le v.val
  have hinner (q : Lp ℝ 2 μ) : ⟪g, q⟫ = ∫ x, g x * q x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring)
  have htrans : (∫ x, g x * u x ∂μ) ≠ 0 := by
    intro hz
    apply hv
    change 2 * ⟪g, u⟫ = 0
    rw [hinner, hz, mul_zero]
  apply KernelOperator.integrable_tangent_nonpositive (shiftedKernel W m) (by positivity)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    (g : Ω → ℝ) (Lp.memLp g).aestronglyMeasurable hgBound
    (u : Ω → ℝ) ((Lp.memLp u).integrable (by norm_num)) (norm_nonneg v.val)
    huBound (Variation.direction_integral_zero v) htrans ?_ f hf hmean hdegree
  intro z hz hzb hzm hzd
  obtain ⟨C, hC, hzBound⟩ := hzb
  have hzLp : MemLp z 2 μ := MemLp.of_bound hz.aestronglyMeasurable C hzBound
  let q := hzLp.toLp z
  have hqBound : q ∈ KernelOperator.boundedL2Submodule μ := by
    refine ⟨C, hC, ?_⟩
    filter_upwards [hzLp.coeFn_toLp, hzBound] with x hx hb
    rwa [hx]
  have hqm : (∫ x, q x ∂μ) = 0 := (integral_congr_ae hzLp.coeFn_toLp).trans hzm
  have hqd : ⟪g, q⟫ = 0 := by
    rw [hinner]
    calc
      _ = ∫ x, g x * z x ∂μ := integral_congr_ae
        (hzLp.coeFn_toLp.mono (fun x hx => by rw [hx]))
      _ = 0 := hzd
  have hq := hW.bounded_tangent_nonpositive hregular q hqBound hqm hqd
  have heq : ⟪shiftedOperator W m q, q⟫ =
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) z := by
    rw [shiftedOperator, KernelOperator.operator_inner]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hzLp.coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae hzLp.coeFn_toLp] with p hp hq
    rw [hp, hq]
  rwa [heq] at hq
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.integrable_tangent_nonpositive_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (f : Ω → ℝ) (hf : Integrable f μ) (hmean : (∫ x, f x ∂μ) = 0)
    (hdegree : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * f x ∂μ) = 0) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) f ≤ 0 :=
  hW.integrable_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular f hf hmean hdegree
end Erdos1017.CappedModel
end
end
-- IntegrableDegreeCone
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def kernelPairing (K : Ω → Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  ∫ p : Ω × Ω, K p.1 p.2 * f p.2 * g p.1 ∂μ.prod μ
theorem kernelPairing_symm (K : Ω → Ω → ℝ)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1) (f g : Ω → ℝ) :
    kernelPairing (μ := μ) K f g = kernelPairing (μ := μ) K g f := by
  rw [kernelPairing, kernelPairing,
    ← integral_prod_swap (fun p : Ω × Ω => K p.1 p.2 * g p.2 * f p.1)]
  apply integral_congr_ae
  filter_upwards [hsym] with p hp
  change K p.1 p.2 * f p.2 * g p.1 = K p.2 p.1 * g p.1 * f p.2
  rw [hp]
  ring
theorem kernelEnergy_sub_mul
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (t : ℝ) :
    kernelEnergy (μ := μ) K (fun x => f x - t * g x) =
      kernelEnergy (μ := μ) K f - 2 * t * kernelPairing (μ := μ) K f g +
        t ^ 2 * kernelEnergy (μ := μ) K g := by
  have hff := integrable_kernel_bilinear hK hB hf hf
  have hgf := integrable_kernel_bilinear hK hB hg hf
  have hfg := integrable_kernel_bilinear hK hB hf hg
  have hgg := integrable_kernel_bilinear hK hB hg hg
  have heq : (fun p : Ω × Ω => K p.1 p.2 * (f p.2 - t * g p.2) * (f p.1 - t * g p.1)) =
      (fun p => (K p.1 p.2 * f p.2 * f p.1 - t * (K p.1 p.2 * g p.2 * f p.1)) -
        t * (K p.1 p.2 * f p.2 * g p.1) + t ^ 2 * (K p.1 p.2 * g p.2 * g p.1)) := by
    funext p
    ring
  have hi : Integrable (fun p : Ω × Ω =>
      K p.1 p.2 * f p.2 * f p.1 - t * (K p.1 p.2 * g p.2 * f p.1)) (μ.prod μ) :=
    hff.sub (hgf.const_mul t)
  have hj : Integrable (fun p : Ω × Ω =>
      (K p.1 p.2 * f p.2 * f p.1 - t * (K p.1 p.2 * g p.2 * f p.1)) -
        t * (K p.1 p.2 * f p.2 * g p.1)) (μ.prod μ) := hi.sub (hfg.const_mul t)
  rw [kernelEnergy, heq, integral_add hj (hgg.const_mul (t ^ 2)),
    integral_sub hi (hfg.const_mul t), integral_sub hff (hgf.const_mul t)]
  simp only [integral_const_mul]
  change kernelEnergy (μ := μ) K f - t * kernelPairing (μ := μ) K g f -
      t * kernelPairing (μ := μ) K f g + t ^ 2 * kernelEnergy (μ := μ) K g = _
  rw [kernelPairing_symm K hsym g f]
  ring
theorem integrable_degree_cone_reverse_cauchy
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (g : Ω → ℝ) (hg : AEStronglyMeasurable g μ)
    {Cg : ℝ} (hgBound : ∀ᵐ a ∂μ, ‖g a‖ ≤ Cg)
    (hnonpos : ∀ f : Ω → ℝ, Integrable f μ → (∫ a, f a ∂μ) = 0 →
      (∫ a, g a * f a ∂μ) = 0 → kernelEnergy (μ := μ) K f ≤ 0)
    (x y : Ω → ℝ) (hx : Integrable x μ) (hy : Integrable y μ)
    (hxm : (∫ a, x a ∂μ) = 0) (hym : (∫ a, y a ∂μ) = 0)
    (hqx : 0 ≤ kernelEnergy (μ := μ) K x) (hqy : 0 ≤ kernelEnergy (μ := μ) K y)
    (hdegree : 0 < (∫ a, g a * x a ∂μ) * (∫ a, g a * y a ∂μ)) :
    0 ≤ kernelPairing (μ := μ) K x y ∧
      kernelEnergy (μ := μ) K x * kernelEnergy (μ := μ) K y ≤
        kernelPairing (μ := μ) K x y ^ 2 := by
  let t := (∫ a, g a * x a ∂μ) / (∫ a, g a * y a ∂μ)
  have ht : 0 < t := div_pos_iff.mpr (mul_pos_iff.mp hdegree)
  have hyne : (∫ a, g a * y a ∂μ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdegree
    exact (lt_irrefl 0) hdegree
  have htd : t * (∫ a, g a * y a ∂μ) = ∫ a, g a * x a ∂μ := div_mul_cancel₀ _ hyne
  have hf : Integrable (fun a => x a - t * y a) μ := hx.sub (hy.const_mul t)
  have hmean : (∫ a, x a - t * y a ∂μ) = 0 := by
    rw [integral_sub hx (hy.const_mul t), integral_const_mul, hxm, hym, mul_zero, sub_self]
  have hdeg : (∫ a, g a * (x a - t * y a) ∂μ) = 0 := by
    have heq : (fun a => g a * (x a - t * y a)) =
        (fun a => g a * x a - t * (g a * y a)) := by funext a; ring
    rw [heq, integral_sub (integrable_bounded_mul hg hgBound hx)
      ((integrable_bounded_mul hg hgBound hy).const_mul t), integral_const_mul, htd, sub_self]
  have henergy := hnonpos (fun a => x a - t * y a) hf hmean hdeg
  rw [kernelEnergy_sub_mul K hK hB hsym x y hx hy t] at henergy
  let qx := kernelEnergy (μ := μ) K x
  let qy := kernelEnergy (μ := μ) K y
  let b := kernelPairing (μ := μ) K x y
  have hbound : qx + t ^ 2 * qy ≤ 2 * t * b := by
    change qx - 2 * t * b + t ^ 2 * qy ≤ 0 at henergy
    linarith
  have hty : 0 ≤ t ^ 2 * qy := mul_nonneg (sq_nonneg t) hqy
  have hcross : 0 ≤ b := by nlinarith
  refine ⟨hcross, ?_⟩
  have hsq : (qx + t ^ 2 * qy) ^ 2 ≤ (2 * t * b) ^ 2 :=
    (sq_le_sq₀ (add_nonneg hqx hty) (by positivity)).mpr hbound
  have hscaled : t ^ 2 * (qx * qy) ≤ t ^ 2 * b ^ 2 := by
    nlinarith [sq_nonneg (qx - t ^ 2 * qy)]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp hscaled
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.integrable_degree_cone_reverse_cauchy
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (x y : Ω → ℝ) (hx : Integrable x μ) (hy : Integrable y μ)
    (hxm : (∫ a, x a ∂μ) = 0) (hym : (∫ a, y a ∂μ) = 0)
    (hqx : 0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) x)
    (hqy : 0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) y)
    (hdegree : 0 < (∫ a, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) a * x a ∂μ) *
      (∫ a, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) a * y a ∂μ)) :
    0 ≤ KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) x y ∧
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) x *
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) y ≤
          KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) x y ^ 2 := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hgBound : g ∈ KernelOperator.boundedL2Submodule μ :=
    KernelOperator.operator_range_bounded _ _ _ _ _
  obtain ⟨Cg, _, hgBound⟩ := hgBound
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  exact KernelOperator.integrable_degree_cone_reverse_cauchy (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
    (g : Ω → ℝ) (Lp.memLp g).aestronglyMeasurable hgBound
    (hW.integrable_tangent_nonpositive_of_strict_gap hd hgap)
    x y hx hy hxm hym hqx hqy hdegree
end Erdos1017.CappedModel
end
end
-- FeatureBilinearMoments
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.KernelOperator
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [CompleteSpace E] in
theorem integrable_bilinear_feature_product (B : E →L[ℝ] E →L[ℝ] ℝ)
    (U V : Ω → E) (hU : Integrable U μ) (hV : Integrable V μ) :
    Integrable (fun p : Ω × Ω => B (U p.1) (V p.2)) (μ.prod μ) := by
  apply ((hU.norm.mul_prod hV.norm).const_mul ‖B‖).mono'
    (B.aestronglyMeasurable_comp₂ hU.aestronglyMeasurable.comp_fst
      hV.aestronglyMeasurable.comp_snd)
  exact Eventually.of_forall (fun p => (B.le_opNorm₂ (U p.1) (V p.2)).trans_eq (by ring))
theorem bilinear_feature_product_integral (B : E →L[ℝ] E →L[ℝ] ℝ)
    (U V : Ω → E) (hU : Integrable U μ) (hV : Integrable V μ) :
    (∫ p : Ω × Ω, B (U p.1) (V p.2) ∂μ.prod μ) =
      B (∫ x, U x ∂μ) (∫ x, V x ∂μ) := by
  rw [integral_prod _ (integrable_bilinear_feature_product B U V hU hV)]
  simp_rw [(B _).integral_comp_comm hV]
  exact (B.flip (∫ x, V x ∂μ)).integral_comp_comm hU
theorem kernelPairing_eq_bilinear_barycenters
    (K : Ω → Ω → ℝ) (F : Ω → E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (f g : Ω → ℝ)
    (hf : Integrable (fun x => f x • F x) μ)
    (hg : Integrable (fun x => g x • F x) μ) :
    kernelPairing (μ := μ) K f g =
      B (∫ x, g x • F x ∂μ) (∫ x, f x • F x ∂μ) := by
  calc
    _ = ∫ p : Ω × Ω, B (g p.1 • F p.1) (f p.2 • F p.2) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hrep] with p hp
      rw [hp]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    _ = _ := bilinear_feature_product_integral B _ _ hg hf
theorem kernelEnergy_eq_bilinear_barycenter
    (K : Ω → Ω → ℝ) (F : Ω → E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (f : Ω → ℝ) (hf : Integrable (fun x => f x • F x) μ) :
    kernelEnergy (μ := μ) K f = B (∫ x, f x • F x ∂μ) (∫ x, f x • F x ∂μ) :=
  kernelPairing_eq_bilinear_barycenters K F B hrep f f hf hf
omit [IsProbabilityMeasure μ] in
theorem integral_feature_degree (F : Ω → E) (ℓ : E →L[ℝ] ℝ)
    (f : Ω → ℝ) (hf : Integrable (fun x => f x • F x) μ) :
    (∫ x, ℓ (F x) * f x ∂μ) = ℓ (∫ x, f x • F x ∂μ) := by
  rw [← ℓ.integral_comp_comm hf]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by simp only [map_smul, smul_eq_mul]; ring)
end Erdos1017.KernelOperator
end
end
-- MissingFlowFeatureMoments
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.MissingFlow
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
def featureDifference (F : Ω → E) (p : Ω × Ω) : E := F p.1 - F p.2
omit [CompleteSpace E] in
theorem integrable_weighted_featureDifference
    (F : Ω → E) (hF : AEStronglyMeasurable F μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) :
    Integrable (fun p => q p • featureDifference F p) (μ.prod μ) := by
  have h₁ : Integrable (fun p : Ω × Ω => q p • F p.1) (μ.prod μ) :=
    hq.smul_bdd C hF.comp_fst (Measure.quasiMeasurePreserving_fst.ae hC)
  have h₂ : Integrable (fun p : Ω × Ω => q p • F p.2) (μ.prod μ) :=
    hq.smul_bdd C hF.comp_snd (Measure.quasiMeasurePreserving_snd.ae hC)
  convert h₁.sub h₂ using 1
  funext p
  simp only [featureDifference, smul_sub, Pi.sub_apply]
theorem integral_direction_smul_feature
    (F : Ω → E) (hF : AEStronglyMeasurable F μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) :
    (∫ x, direction μ q x • F x ∂μ) =
      ∫ p, q p • featureDifference F p ∂μ.prod μ := by
  have h₁ : Integrable (fun p : Ω × Ω => q p • F p.1) (μ.prod μ) :=
    hq.smul_bdd C hF.comp_fst (Measure.quasiMeasurePreserving_fst.ae hC)
  have h₂ : Integrable (fun p : Ω × Ω => q p • F p.2) (μ.prod μ) :=
    hq.smul_bdd C hF.comp_snd (Measure.quasiMeasurePreserving_snd.ae hC)
  have hreceipt : (∫ x, receipt μ q x • F x ∂μ) = ∫ p, q p • F p.1 ∂μ.prod μ := by
    rw [integral_prod _ h₁]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => (integral_smul_const (fun y => q (x, y)) (F x)).symm)
  have hsupply : (∫ x, supply μ q x • F x ∂μ) = ∫ p, q p • F p.2 ∂μ.prod μ := by
    rw [integral_prod_symm _ h₂]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => (integral_smul_const (fun y => q (y, x)) (F x)).symm)
  have hrF : Integrable (fun x => receipt μ q x • F x) μ :=
    (integrable_marginals hq).1.smul_bdd C hF hC
  have hsF : Integrable (fun x => supply μ q x • F x) μ :=
    (integrable_marginals hq).2.smul_bdd C hF hC
  simp only [direction, featureDifference, sub_smul, smul_sub]
  rw [integral_sub hrF hsF, integral_sub h₁ h₂, hreceipt, hsupply]
theorem kernelPairing_directions_eq_feature_integral
    (K : Ω → Ω → ℝ) (F : Ω → E) (hF : AEStronglyMeasurable F μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ)) :
    KernelOperator.kernelPairing (μ := μ) K (direction μ q) (direction μ r) =
      ∫ p : (Ω × Ω) × (Ω × Ω),
        B (r p.1 • featureDifference F p.1) (q p.2 • featureDifference F p.2)
          ∂(μ.prod μ).prod (μ.prod μ) := by
  rw [KernelOperator.kernelPairing_eq_bilinear_barycenters K F B hrep _ _
    ((integrable_direction hq).smul_bdd C hF hC) ((integrable_direction hr).smul_bdd C hF hC),
    integral_direction_smul_feature F hF hC r hr, integral_direction_smul_feature F hF hC q hq]
  exact (KernelOperator.bilinear_feature_product_integral B _ _
    (integrable_weighted_featureDifference F hF hC r hr)
    (integrable_weighted_featureDifference F hF hC q hq)).symm
theorem kernelEnergy_direction_add_eq
    (K : Ω → Ω → ℝ) (F : Ω → E) (hF : AEStronglyMeasurable F μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ)) :
    KernelOperator.kernelEnergy (μ := μ) K (direction μ (q + r)) =
      KernelOperator.kernelEnergy (μ := μ) K (direction μ q) +
        2 * KernelOperator.kernelPairing (μ := μ) K (direction μ q) (direction μ r) +
          KernelOperator.kernelEnergy (μ := μ) K (direction μ r) := by
  have hqF : Integrable (fun x => direction μ q x • F x) μ :=
    (integrable_direction hq).smul_bdd C hF hC
  have hrF : Integrable (fun x => direction μ r x • F x) μ :=
    (integrable_direction hr).smul_bdd C hF hC
  have hsumF : Integrable (fun x => direction μ (q + r) x • F x) μ :=
    (integrable_direction (hq.add hr)).smul_bdd C hF hC
  have hadd : (∫ x, direction μ (q + r) x • F x ∂μ) =
      (∫ x, direction μ q x • F x ∂μ) + ∫ x, direction μ r x • F x ∂μ := by
    calc
      _ = ∫ x, direction μ q x • F x + direction μ r x • F x ∂μ := by
        apply integral_congr_ae
        filter_upwards [direction_add hq hr] with x hx
        rw [hx, Pi.add_apply, add_smul]
      _ = _ := integral_add hqF hrF
  rw [KernelOperator.kernelEnergy_eq_bilinear_barycenter K F B hrep _ hsumF, hadd,
    KernelOperator.kernelEnergy_eq_bilinear_barycenter K F B hrep _ hqF,
    KernelOperator.kernelEnergy_eq_bilinear_barycenter K F B hrep _ hrF,
    KernelOperator.kernelPairing_eq_bilinear_barycenters K F B hrep _ _ hqF hrF]
  simp only [map_add, add_apply]
  rw [hsym (∫ x, direction μ q x • F x ∂μ) (∫ x, direction μ r x • F x ∂μ)]
  ring
end Erdos1017.MissingFlow
end
end
-- SupportFeatureBarycenters
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace Erdos1017.KernelOperator
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ]
def featureBallDensity (F : Ω → E) (a : E) (ε : ℝ) : Ω → ℝ :=
  (F ⁻¹' ball a ε).indicator (fun _ => (μ.real (F ⁻¹' ball a ε))⁻¹)
omit [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ] in
theorem feature_ball_preimage_pos (F : Ω → E) (hF : StronglyMeasurable F)
    (a : E) (ha : a ∈ (μ.map F).support) (ε : ℝ) (hε : 0 < ε) :
    0 < μ (F ⁻¹' ball a ε) := by
  have hp := (Measure.mem_support_iff_forall a).mp ha (ball a ε) (ball_mem_nhds a hε)
  rwa [Measure.map_apply hF.measurable isOpen_ball.measurableSet] at hp
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem featureBallDensity_integrable (F : Ω → E) (hF : StronglyMeasurable F)
    (a : E) (ε : ℝ) : Integrable (featureBallDensity (μ := μ) F a ε) μ :=
  (integrable_const _).indicator (hF.measurable isOpen_ball.measurableSet)
omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [IsFiniteMeasure μ] in
theorem featureBallDensity_bounds (F : Ω → E) (a : E) (ε : ℝ) (x : Ω) :
    0 ≤ featureBallDensity (μ := μ) F a ε x ∧
      ‖featureBallDensity (μ := μ) F a ε x‖ ≤ (μ.real (F ⁻¹' ball a ε))⁻¹ := by
  have hp : 0 ≤ (μ.real (F ⁻¹' ball a ε))⁻¹ := inv_nonneg.mpr measureReal_nonneg
  by_cases hx : x ∈ F ⁻¹' ball a ε
  · simp only [featureBallDensity, indicator_of_mem hx, Real.norm_of_nonneg hp, le_refl, and_true]
    exact hp
  · simp only [featureBallDensity, indicator_of_notMem hx, le_refl, norm_zero, true_and]
    exact hp
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem featureBallDensity_integral (F : Ω → E) (hF : StronglyMeasurable F)
    (a : E) (ha : a ∈ (μ.map F).support) (ε : ℝ) (hε : 0 < ε) :
    (∫ x, featureBallDensity (μ := μ) F a ε x ∂μ) = 1 := by
  have hp := feature_ball_preimage_pos F hF a ha ε hε
  have hm : μ.real (F ⁻¹' ball a ε) ≠ 0 :=
    (ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)).ne'
  rw [featureBallDensity, integral_indicator (hF.measurable isOpen_ball.measurableSet), setIntegral_const]
  simp only [smul_eq_mul, mul_inv_cancel₀ hm]
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem feature_integrableOn_ball (F : Ω → E) (hF : StronglyMeasurable F)
    (a : E) (ε : ℝ) : IntegrableOn F (F ⁻¹' ball a ε) μ := by
  apply Integrable.of_bound hF.aestronglyMeasurable (‖a‖ + ε)
  filter_upwards [ae_restrict_mem (hF.measurable isOpen_ball.measurableSet)] with x hx
  have hd : ‖F x - a‖ < ε := by simpa only [mem_preimage, mem_ball, dist_eq_norm] using hx
  have hn := norm_add_le (F x - a) a
  rw [sub_add_cancel] at hn
  linarith
omit [CompleteSpace E] in
theorem featureBallDensity_smul_integrable (F : Ω → E) (hF : StronglyMeasurable F)
    (a : E) (ε : ℝ) :
    Integrable (fun x => featureBallDensity (μ := μ) F a ε x • F x) μ := by
  have heq : (fun x => featureBallDensity (μ := μ) F a ε x • F x) =
      (F ⁻¹' ball a ε).indicator (fun x => (μ.real (F ⁻¹' ball a ε))⁻¹ • F x) := by
    funext x
    by_cases hx : x ∈ F ⁻¹' ball a ε <;> simp [featureBallDensity, hx]
  rw [heq, integrable_indicator_iff (hF.measurable isOpen_ball.measurableSet)]
  exact (feature_integrableOn_ball F hF a ε).smul _
omit [CompleteSpace E] [IsFiniteMeasure μ] in
theorem featureBallDensity_barycenter (F : Ω → E) (hF : StronglyMeasurable F)
    (a : E) (ε : ℝ) :
    (∫ x, featureBallDensity (μ := μ) F a ε x • F x ∂μ) =
      ⨍ x in F ⁻¹' ball a ε, F x ∂μ := by
  rw [setAverage_eq]
  have heq : (fun x => featureBallDensity (μ := μ) F a ε x • F x) =
      (F ⁻¹' ball a ε).indicator (fun x => (μ.real (F ⁻¹' ball a ε))⁻¹ • F x) := by
    funext x
    by_cases hx : x ∈ F ⁻¹' ball a ε <;> simp [featureBallDensity, hx]
  rw [heq, integral_indicator (hF.measurable isOpen_ball.measurableSet), integral_smul]
theorem featureBallDensity_barycenter_dist_le (F : Ω → E) (hF : StronglyMeasurable F)
    (a : E) (ha : a ∈ (μ.map F).support) (ε : ℝ) (hε : 0 < ε) :
    dist (∫ x, featureBallDensity (μ := μ) F a ε x • F x ∂μ) a ≤ ε := by
  rw [featureBallDensity_barycenter F hF a ε]
  apply (convex_closedBall a ε).set_average_mem isClosed_closedBall
    (feature_ball_preimage_pos F hF a ha ε hε).ne' (measure_ne_top μ _)
      _ (feature_integrableOn_ball F hF a ε)
  filter_upwards [ae_restrict_mem (hF.measurable isOpen_ball.measurableSet)] with x hx
  exact ball_subset_closedBall hx
theorem featureBallDensity_barycenter_tendsto
    (F : Ω → E) (hF : StronglyMeasurable F) (a : E) (ha : a ∈ (μ.map F).support)
    {ι : Type*} {l : Filter ι} (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => ∫ x, featureBallDensity (μ := μ) F a (ε i) x • F x ∂μ) l (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun i => featureBallDensity_barycenter_dist_le F hF a ha (ε i) (hε i)) hlim
end Erdos1017.KernelOperator
end
end
-- FeatureTangentTransfer
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Erdos1017.KernelOperator
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
def degreeTangentVector (ℓ : E →L[ℝ] ℝ) (a b c d : E) : E :=
  ℓ (c - d) • (a - b) - ℓ (a - b) • (c - d)
def degreeTangentForm (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ)
    (a b c d : E) : ℝ :=
  B (degreeTangentVector ℓ a b c d) (degreeTangentVector ℓ a b c d)
omit [CompleteSpace E] in
theorem continuous_degreeTangentForm (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) :
    Continuous (fun a : Fin 4 → E => degreeTangentForm B ℓ (a 0) (a 1) (a 2) (a 3)) := by
  unfold degreeTangentForm degreeTangentVector
  fun_prop
theorem degreeTangentForm_barycenters_nonpositive
    (K : Ω → Ω → ℝ) (F : Ω → E) (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (hnonpos : ∀ f : Ω → ℝ, Integrable f μ → (∫ x, f x ∂μ) = 0 →
      (∫ x, ℓ (F x) * f x ∂μ) = 0 → kernelEnergy (μ := μ) K f ≤ 0)
    (ρ : Fin 4 → Ω → ℝ) (hρ : ∀ i, Integrable (ρ i) μ)
    (hρF : ∀ i, Integrable (fun x => ρ i x • F x) μ)
    (hmean : ∀ i, (∫ x, ρ i x ∂μ) = 1) :
    degreeTangentForm B ℓ (∫ x, ρ 0 x • F x ∂μ) (∫ x, ρ 1 x • F x ∂μ)
      (∫ x, ρ 2 x • F x ∂μ) (∫ x, ρ 3 x • F x ∂μ) ≤ 0 := by
  let u := fun x => ρ 0 x - ρ 1 x
  let v := fun x => ρ 2 x - ρ 3 x
  let U := ∫ x, u x • F x ∂μ
  let V := ∫ x, v x • F x ∂μ
  let f := fun x => ℓ V * u x - ℓ U * v x
  have hu : Integrable u μ := (hρ 0).sub (hρ 1)
  have hv : Integrable v μ := (hρ 2).sub (hρ 3)
  have hum : (∫ x, u x ∂μ) = 0 := by
    rw [show u = (fun x => ρ 0 x - ρ 1 x) from rfl, integral_sub (hρ 0) (hρ 1),
      hmean 0, hmean 1, sub_self]
  have hvm : (∫ x, v x ∂μ) = 0 := by
    rw [show v = (fun x => ρ 2 x - ρ 3 x) from rfl, integral_sub (hρ 2) (hρ 3),
      hmean 2, hmean 3, sub_self]
  have huF : Integrable (fun x => u x • F x) μ := by
    convert (hρF 0).sub (hρF 1) using 1
    funext x
    simp only [u, sub_smul, Pi.sub_apply]
  have hvF : Integrable (fun x => v x • F x) μ := by
    convert (hρF 2).sub (hρF 3) using 1
    funext x
    simp only [v, sub_smul, Pi.sub_apply]
  have hf : Integrable f μ := (hu.const_mul (ℓ V)).sub (hv.const_mul (ℓ U))
  have hfF : Integrable (fun x => f x • F x) μ := by
    convert (huF.smul (ℓ V)).sub (hvF.smul (ℓ U)) using 1
    funext x
    simp only [f, sub_smul, mul_smul, Pi.sub_apply, Pi.smul_apply]
  have hfm : (∫ x, f x ∂μ) = 0 := by
    rw [show f = (fun x => ℓ V * u x - ℓ U * v x) from rfl,
      integral_sub (hu.const_mul (ℓ V)) (hv.const_mul (ℓ U)),
      integral_const_mul, integral_const_mul, hum, hvm, mul_zero, mul_zero, sub_self]
  have hfb : (∫ x, f x • F x ∂μ) = ℓ V • U - ℓ U • V := by
    change (∫ x, (ℓ V * u x - ℓ U * v x) • F x ∂μ) = _
    simp_rw [sub_smul, mul_smul]
    have heU : Integrable (fun x => ℓ V • (u x • F x)) μ := huF.smul (ℓ V)
    have heV : Integrable (fun x => ℓ U • (v x • F x)) μ := hvF.smul (ℓ U)
    rw [integral_sub heU heV, integral_smul, integral_smul]
  have hfd : (∫ x, ℓ (F x) * f x ∂μ) = 0 := by
    rw [integral_feature_degree F ℓ f hfF, hfb, map_sub, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have hq := hnonpos f hf hfm hfd
  rw [kernelEnergy_eq_bilinear_barycenter K F B hrep f hfF, hfb] at hq
  have hU : U = (∫ x, ρ 0 x • F x ∂μ) - ∫ x, ρ 1 x • F x ∂μ := by
    change (∫ x, (ρ 0 x - ρ 1 x) • F x ∂μ) = _
    simp_rw [sub_smul]
    exact integral_sub (hρF 0) (hρF 1)
  have hV : V = (∫ x, ρ 2 x • F x ∂μ) - ∫ x, ρ 3 x • F x ∂μ := by
    change (∫ x, (ρ 2 x - ρ 3 x) • F x ∂μ) = _
    simp_rw [sub_smul]
    exact integral_sub (hρF 2) (hρF 3)
  rw [hU, hV] at hq
  exact hq
omit [CompleteSpace E] in
theorem bilinear_cross_nonnegative_of_tangent
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (ℓ : E →L[ℝ] ℝ) (u v : E) (hu : 0 ≤ B u u) (hv : 0 ≤ B v v)
    (hdu : 0 < ℓ u) (hdv : 0 < ℓ v)
    (htan : B (ℓ v • u - ℓ u • v) (ℓ v • u - ℓ u • v) ≤ 0) :
    0 ≤ B u v := by
  have heq : B (ℓ v • u - ℓ u • v) (ℓ v • u - ℓ u • v) =
      (ℓ v) ^ 2 * B u u + (ℓ u) ^ 2 * B v v - 2 * ℓ u * ℓ v * B u v := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hsym v u]
    ring
  rw [heq] at htan
  have hself := add_nonneg (mul_nonneg (sq_nonneg (ℓ v)) hu)
    (mul_nonneg (sq_nonneg (ℓ u)) hv)
  have hscale : 0 < 2 * ℓ u * ℓ v := by positivity
  exact (mul_nonneg_iff_of_pos_left hscale).mp (by linarith : 0 ≤ (2 * ℓ u * ℓ v) * B u v)
variable [MeasurableSpace E] [BorelSpace E]
theorem degreeTangentForm_nonpositive_on_support
    (K : Ω → Ω → ℝ) (F : Ω → E) (hF : StronglyMeasurable F)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (hnonpos : ∀ f : Ω → ℝ, Integrable f μ → (∫ x, f x ∂μ) = 0 →
      (∫ x, ℓ (F x) * f x ∂μ) = 0 → kernelEnergy (μ := μ) K f ≤ 0)
    (a : Fin 4 → E) (ha : ∀ i, a i ∈ (μ.map F).support) :
    degreeTangentForm B ℓ (a 0) (a 1) (a 2) (a 3) ≤ 0 := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ρ := fun n i => featureBallDensity (μ := μ) F (a i) (ε n)
  let A := fun n i => ∫ x, ρ n i x • F x ∂μ
  have hA : ∀ i, Tendsto (fun n => A n i) atTop (𝓝 (a i)) := fun i =>
    featureBallDensity_barycenter_tendsto F hF (a i) (ha i) ε hε hεlim
  have hlim : Tendsto A atTop (𝓝 a) := tendsto_pi_nhds.mpr hA
  have hq := (continuous_degreeTangentForm B ℓ).continuousAt.tendsto.comp hlim
  apply le_of_tendsto' hq
  intro n
  exact degreeTangentForm_barycenters_nonpositive K F B ℓ hrep hnonpos (ρ n)
    (fun i => featureBallDensity_integrable F hF (a i) (ε n))
    (fun i => featureBallDensity_smul_integrable F hF (a i) (ε n))
    (fun i => featureBallDensity_integral F hF (a i) (ha i) (ε n) (hε n))
theorem bilinear_missing_pair_cross_nonnegative_on_support
    (K : Ω → Ω → ℝ) (F : Ω → E) (hF : StronglyMeasurable F)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (ℓ : E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (hnonpos : ∀ f : Ω → ℝ, Integrable f μ → (∫ x, f x ∂μ) = 0 →
      (∫ x, ℓ (F x) * f x ∂μ) = 0 → kernelEnergy (μ := μ) K f ≤ 0)
    (a : Fin 4 → E) (ha : ∀ i, a i ∈ (μ.map F).support)
    (hdiag : ∀ i, 0 ≤ B (a i) (a i))
    (hzero₀ : B (a 0) (a 1) = 0) (hzero₁ : B (a 2) (a 3) = 0)
    (hdegree₀ : 0 < ℓ (a 0 - a 1)) (hdegree₁ : 0 < ℓ (a 2 - a 3)) :
    0 ≤ B (a 0 - a 1) (a 2 - a 3) := by
  have hself₀ : 0 ≤ B (a 0 - a 1) (a 0 - a 1) := by
    simp only [map_sub, sub_apply]
    rw [hsym (a 1) (a 0), hzero₀]
    linarith [hdiag 0, hdiag 1]
  have hself₁ : 0 ≤ B (a 2 - a 3) (a 2 - a 3) := by
    simp only [map_sub, sub_apply]
    rw [hsym (a 3) (a 2), hzero₁]
    linarith [hdiag 2, hdiag 3]
  exact bilinear_cross_nonnegative_of_tangent B hsym ℓ _ _ hself₀ hself₁ hdegree₀ hdegree₁
    (degreeTangentForm_nonpositive_on_support K F hF B ℓ hrep hnonpos a ha)
end Erdos1017.KernelOperator
end
end
-- MissingFlowFeatureEnergy
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.MissingFlow
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem kernelPairing_directions_nonnegative
    (K : Ω → Ω → ℝ) (F : Ω → E) (hF : StronglyMeasurable F) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (ℓ : E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (hdiag : ∀ᵐ x ∂μ, 0 ≤ B (F x) (F x))
    (hnonpos : ∀ f : Ω → ℝ, Integrable f μ → (∫ x, f x ∂μ) = 0 →
      (∫ x, ℓ (F x) * f x ∂μ) = 0 → KernelOperator.kernelEnergy (μ := μ) K f ≤ 0)
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hr0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ r p)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → K p.1 p.2 = 0 ∧ 0 < ℓ (F p.1 - F p.2))
    (hrs : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → K p.1 p.2 = 0 ∧ 0 < ℓ (F p.1 - F p.2)) :
    0 ≤ KernelOperator.kernelPairing (μ := μ) K (direction μ q) (direction μ r) := by
  have hsupport : ∀ᵐ x ∂μ, F x ∈ (μ.map F).support :=
    ae_of_ae_map hF.aemeasurable Measure.support_mem_ae
  have hgood : ∀ᵐ p ∂μ.prod μ,
      (F p.1 ∈ (μ.map F).support ∧ F p.2 ∈ (μ.map F).support) ∧
      (0 ≤ B (F p.1) (F p.1) ∧ 0 ≤ B (F p.2) (F p.2)) ∧
      K p.1 p.2 = B (F p.1) (F p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsupport,
      Measure.quasiMeasurePreserving_snd.ae hsupport,
      Measure.quasiMeasurePreserving_fst.ae hdiag,
      Measure.quasiMeasurePreserving_snd.ae hdiag, hrep] with p h₁ h₂ h₃ h₄ h₅
    exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
  rw [kernelPairing_directions_eq_feature_integral K F hF.aestronglyMeasurable hC B hrep q r hq hr]
  apply integral_nonneg_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hgood.and (hr0.and hrs)),
    Measure.quasiMeasurePreserving_snd.ae (hgood.and (hq0.and hqs))] with p hp hp'
  by_cases hrzero : r p.1 = 0
  · simp only [hrzero, zero_smul, map_zero, zero_apply, Pi.zero_apply, le_refl]
  by_cases hqzero : q p.2 = 0
  · simp only [hqzero, zero_smul, map_zero, Pi.zero_apply, le_refl]
  have hrpair := hp.2.2 hrzero
  have hqpair := hp'.2.2 hqzero
  let a : Fin 4 → E := ![F p.1.1, F p.1.2, F p.2.1, F p.2.2]
  have ha : ∀ i, a i ∈ (μ.map F).support := by
    intro i
    fin_cases i
    · exact hp.1.1.1
    · exact hp.1.1.2
    · exact hp'.1.1.1
    · exact hp'.1.1.2
  have hd : ∀ i, 0 ≤ B (a i) (a i) := by
    intro i
    fin_cases i
    · exact hp.1.2.1.1
    · exact hp.1.2.1.2
    · exact hp'.1.2.1.1
    · exact hp'.1.2.1.2
  have hcross : 0 ≤ B (featureDifference F p.1) (featureDifference F p.2) :=
    KernelOperator.bilinear_missing_pair_cross_nonnegative_on_support K F hF B hsym ℓ hrep hnonpos
      a ha hd (hp.1.2.2.symm.trans hrpair.1) (hp'.1.2.2.symm.trans hqpair.1) hrpair.2 hqpair.2
  simp only [map_smul, smul_apply, smul_eq_mul]
  exact mul_nonneg hp'.2.1 (mul_nonneg hp.2.1 hcross)
theorem kernelEnergy_direction_nonnegative
    (K : Ω → Ω → ℝ) (F : Ω → E) (hF : StronglyMeasurable F) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (ℓ : E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (hdiag : ∀ᵐ x ∂μ, 0 ≤ B (F x) (F x))
    (hnonpos : ∀ f : Ω → ℝ, Integrable f μ → (∫ x, f x ∂μ) = 0 →
      (∫ x, ℓ (F x) * f x ∂μ) = 0 → KernelOperator.kernelEnergy (μ := μ) K f ≤ 0)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → K p.1 p.2 = 0 ∧ 0 < ℓ (F p.1 - F p.2)) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) K (direction μ q) :=
  kernelPairing_directions_nonnegative K F hF hC B hsym ℓ hrep hdiag hnonpos q q hq hq hq0 hq0 hqs hqs
theorem kernelEnergy_direction_le_add
    (K : Ω → Ω → ℝ) (F : Ω → E) (hF : StronglyMeasurable F) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (ℓ : E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (hdiag : ∀ᵐ x ∂μ, 0 ≤ B (F x) (F x))
    (hnonpos : ∀ f : Ω → ℝ, Integrable f μ → (∫ x, f x ∂μ) = 0 →
      (∫ x, ℓ (F x) * f x ∂μ) = 0 → KernelOperator.kernelEnergy (μ := μ) K f ≤ 0)
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hr0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ r p)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → K p.1 p.2 = 0 ∧ 0 < ℓ (F p.1 - F p.2))
    (hrs : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → K p.1 p.2 = 0 ∧ 0 < ℓ (F p.1 - F p.2)) :
    KernelOperator.kernelEnergy (μ := μ) K (direction μ q) ≤
      KernelOperator.kernelEnergy (μ := μ) K (direction μ (q + r)) := by
  have hcross := kernelPairing_directions_nonnegative K F hF hC B hsym ℓ hrep hdiag hnonpos
    q r hq hr hq0 hr0 hqs hrs
  have hself := kernelEnergy_direction_nonnegative K F hF hC B hsym ℓ hrep hdiag hnonpos r hr hr0 hrs
  rw [kernelEnergy_direction_add_eq K F hF.aestronglyMeasurable hC B hsym hrep q r hq hr]
  linarith
theorem kernelEnergy_direction_mono
    (K : Ω → Ω → ℝ) (F : Ω → E) (hF : StronglyMeasurable F) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (ℓ : E →L[ℝ] ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = B (F p.1) (F p.2))
    (hdiag : ∀ᵐ x ∂μ, 0 ≤ B (F x) (F x))
    (hnonpos : ∀ f : Ω → ℝ, Integrable f μ → (∫ x, f x ∂μ) = 0 →
      (∫ x, ℓ (F x) * f x ∂μ) = 0 → KernelOperator.kernelEnergy (μ := μ) K f ≤ 0)
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hqr : ∀ᵐ p ∂μ.prod μ, q p ≤ r p)
    (hrs : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → K p.1 p.2 = 0 ∧ 0 < ℓ (F p.1 - F p.2)) :
    KernelOperator.kernelEnergy (μ := μ) K (direction μ q) ≤
      KernelOperator.kernelEnergy (μ := μ) K (direction μ r) := by
  have hres : ∀ᵐ p ∂μ.prod μ, 0 ≤ (r - q) p := by
    filter_upwards [hqr] with p hp
    exact sub_nonneg.mpr hp
  have hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → K p.1 p.2 = 0 ∧ 0 < ℓ (F p.1 - F p.2) := by
    filter_upwards [hq0, hqr, hrs] with p hp hle hs hne
    apply hs
    have hpos : 0 < q p := lt_of_le_of_ne hp (Ne.symm hne)
    exact (hpos.trans_le hle).ne'
  have hress : ∀ᵐ p ∂μ.prod μ, (r - q) p ≠ 0 →
      K p.1 p.2 = 0 ∧ 0 < ℓ (F p.1 - F p.2) := by
    filter_upwards [hq0, hqr, hrs] with p hp hle hs hne
    apply hs
    intro hz
    apply hne
    change r p - q p = 0
    rw [hz]
    have : q p = 0 := le_antisymm (by simpa only [hz] using hle) hp
    rw [this, sub_self]
  have h := kernelEnergy_direction_le_add K F hF hC B hsym ℓ hrep hdiag hnonpos
    q (r - q) hq (hr.sub hq) hq0 hres hqs hress
  have heq : q + (r - q) = r := by funext p; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rwa [heq] at h
end Erdos1017.MissingFlow
end
end
-- FullMissingFlowEnergy
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
universe u
variable {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.missing_flow_pairing_nonnegative
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hr0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ r p)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2)
    (hrs : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    0 ≤ KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ q) (MissingFlow.direction μ r) := by
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := hs.positive_eigenvector
  have hB : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 4 := by
    filter_upwards [hW.moment_mem] with p hp
    change ‖shiftedMoment W m p‖ ≤ 4
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hfour := shiftedOperator_eq_of_bound W m (by norm_num : (0 : ℝ) ≤ 4) hB
  have hfinite : FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (KernelOperator.operator (shiftedKernel W m)
        (by norm_num) (shiftedKernel_measurable W m) hB)) := by
    rw [← hfour]
    exact hW.finite_positive
  have hindex : Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (KernelOperator.operator (shiftedKernel W m)
        (by norm_num) (shiftedKernel_measurable W m) hB)) ≤ 2 := by
    rw [← hfour]
    exact hW.index_le_two
  have heigenFour : KernelOperator.operator (shiftedKernel W m)
      (by norm_num) (shiftedKernel_measurable W m) hB w = σ • w := by
    rw [← hfour]
    exact heigen
  have hsym : ∀ᵐ p ∂μ.prod μ,
      shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  obtain ⟨ι, hcount, F₀, J, hF₀, hFbound, hJsym, hrep₀⟩ :=
    KernelOperator.exists_uniform_feature_of_stationary_positive_index_two
      (shiftedKernel W m) (shiftedKernel_measurable W m) hB
      (hW.moment_mem.mono (fun _ hp => hp.1)) hsym
      (2 * (c - m * d)) hs.stationary_pos hW.stationary hfinite hindex
      w hw hmean σ σ hσ le_rfl heigenFour
  let := hcount
  let e : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, e.dense_span, Submodule.top_coe] at hsep
  let := TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  let F := hF₀.mk F₀
  have hFm : StronglyMeasurable F := hF₀.stronglyMeasurable_mk
  have hFe : F₀ =ᵐ[μ] F := hF₀.ae_eq_mk
  have hpairEq : ∀ᵐ p ∂μ.prod μ,
      shiftedKernel W m p.1 p.2 = ⟪J (F p.1), F p.2⟫ := by
    filter_upwards [hrep₀,
      Measure.quasiMeasurePreserving_fst.ae hFe,
      Measure.quasiMeasurePreserving_snd.ae hFe] with p hp hfst hsnd
    rwa [← hfst, ← hsnd]
  have hpairBound : ∀ᵐ p ∂μ.prod μ,
      0 ≤ ⟪J (F p.1), F p.2⟫ ∧ ⟪J (F p.1), F p.2⟫ ≤ 4 := by
    filter_upwards [hpairEq, hW.moment_mem] with p hp hb
    rw [← hp]
    exact hb
  have hdiag : ∀ᵐ x ∂μ, 0 ≤ ⟪J (F x), F x⟫ :=
    (KernelOperator.feature_diagonal_bounds F hFm.aestronglyMeasurable J 0 4
      hpairBound).mono (fun _ hx => hx.1)
  have hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ Real.sqrt (8 + 32 / σ) := by
    filter_upwards [hFbound, hFe] with x hx he
    rwa [← he]
  let H := lp (fun _ : ι => ℝ) 2
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hgBound : g ∈ KernelOperator.boundedL2Submodule μ :=
    KernelOperator.operator_range_bounded _ _ _ _ _
  obtain ⟨Cg, _, hgBound⟩ := hgBound
  let Ψ : Ω → H × ℝ := fun x => (F x, g x)
  let P : H × ℝ →L[ℝ] H := ContinuousLinearMap.fst ℝ H ℝ
  let B : (H × ℝ) →L[ℝ] (H × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (J.toContinuousLinearMap.comp P) P
  let ℓ : H × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ H ℝ
  have hΨ : StronglyMeasurable Ψ := hFm.prodMk (Lp.stronglyMeasurable g)
  have hΨbound : ∀ᵐ x ∂μ, ‖Ψ x‖ ≤ max (Real.sqrt (8 + 32 / σ)) Cg := by
    filter_upwards [hbound, hgBound] with x hx hg
    exact max_le (hx.trans (le_max_left _ _)) (hg.trans (le_max_right _ _))
  have hBsym : ∀ x y, B x y = B y x := by
    intro x y
    exact (hJsym x.1 y.1).trans (real_inner_comm x.1 (J y.1)).symm
  exact MissingFlow.kernelPairing_directions_nonnegative (shiftedKernel W m) Ψ hΨ hΨbound
    B hBsym ℓ hpairEq hdiag (hW.integrable_tangent_nonpositive_of_strict_gap hd hgap)
    q r hq hr hq0 hr0 hqs hrs
theorem FullStationaryClass.missing_flow_energy_nonnegative
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) :=
  hW.missing_flow_pairing_nonnegative hd hgap q q hq hq hq0 hq0 hqs hqs
theorem FullStationaryClass.missing_flow_energy_mono
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hqr : ∀ᵐ p ∂μ.prod μ, q p ≤ r p)
    (hrs : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ r) := by
  have hres : ∀ᵐ p ∂μ.prod μ, 0 ≤ (r - q) p := by
    filter_upwards [hqr] with p hp
    exact sub_nonneg.mpr hp
  have hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
    filter_upwards [hq0, hqr, hrs] with p hp hle hs hne
    apply hs
    exact ((lt_of_le_of_ne hp (Ne.symm hne)).trans_le hle).ne'
  have hress : ∀ᵐ p ∂μ.prod μ, (r - q) p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
    filter_upwards [hq0, hqr, hrs] with p hp hle hs hne
    apply hs
    intro hz
    apply hne
    change r p - q p = 0
    have : q p = 0 := le_antisymm (by simpa only [hz] using hle) hp
    rw [hz, this, sub_self]
  have hcross := hW.missing_flow_pairing_nonnegative hd hgap q (r - q)
    hq (hr.sub hq) hq0 hres hqs hress
  have hself := hW.missing_flow_energy_nonnegative hd hgap (r - q) (hr.sub hq) hres hress
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hexpand := KernelOperator.kernelEnergy_sub_mul (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
    (MissingFlow.direction μ q) (MissingFlow.direction μ (r - q))
    (MissingFlow.integrable_direction hq) (MissingFlow.integrable_direction (hr.sub hq)) (-1)
  have hadd : MissingFlow.direction μ r =ᵐ[μ]
      fun x => MissingFlow.direction μ q x - -1 * MissingFlow.direction μ (r - q) x := by
    have heq : q + (r - q) = r := by funext p; simp only [Pi.add_apply, Pi.sub_apply]; ring
    filter_upwards [MissingFlow.direction_add hq (hr.sub hq)] with x hx
    rw [heq] at hx
    simpa only [Pi.add_apply, neg_mul, one_mul, sub_neg_eq_add] using hx
  have henergy : KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ r) = KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (fun x => MissingFlow.direction μ q x - -1 * MissingFlow.direction μ (r - q) x) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hadd,
      Measure.quasiMeasurePreserving_snd.ae hadd] with p hp hq
    rw [hp, hq]
  rw [henergy, hexpand]
  nlinarith
end Erdos1017.CappedModel
end
end
-- MissingFlowReversal
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def swapDensity (q : Ω × Ω → ℝ) : Ω × Ω → ℝ := q ∘ Prod.swap
omit [IsFiniteMeasure μ] in
theorem receipt_swapDensity (q : Ω × Ω → ℝ) : receipt μ (swapDensity q) = supply μ q := rfl
omit [IsFiniteMeasure μ] in
theorem supply_swapDensity (q : Ω × Ω → ℝ) : supply μ (swapDensity q) = receipt μ q := rfl
omit [IsFiniteMeasure μ] in
theorem direction_swapDensity (q : Ω × Ω → ℝ) :
    direction μ (swapDensity q) = fun x => -direction μ q x := by
  funext x
  simp only [direction, receipt_swapDensity, supply_swapDensity]
  ring
theorem integrable_swapDensity {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ)) :
    Integrable (swapDensity q) (μ.prod μ) := hq.swap
theorem nonnegative_swapDensity {q : Ω × Ω → ℝ} (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ swapDensity q p :=
  Measure.measurePreserving_swap.quasiMeasurePreserving.ae hq
theorem integral_swapDensity (q : Ω × Ω → ℝ) :
    (∫ p, swapDensity q p ∂μ.prod μ) = ∫ p, q p ∂μ.prod μ :=
  integral_prod_swap q
omit [IsFiniteMeasure μ] in
theorem kernelEnergy_direction_swapDensity (K : Ω → Ω → ℝ) (q : Ω × Ω → ℝ) :
    KernelOperator.kernelEnergy (μ := μ) K (direction μ (swapDensity q)) =
      KernelOperator.kernelEnergy (μ := μ) K (direction μ q) := by
  rw [direction_swapDensity]
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by ring)
theorem degree_pairing_neg {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ))
    (hqNonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hqMass : 0 < ∫ p, q p ∂μ.prod μ)
    (g : Ω → ℝ) (hg : AEStronglyMeasurable g μ)
    {B : ℝ} (hgBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ B)
    (horder : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → g p.1 < g p.2) :
    (∫ x, g x * direction μ q x ∂μ) < 0 := by
  have hmass : 0 < ∫ p, swapDensity q p ∂μ.prod μ := by
    rwa [integral_swapDensity]
  have hreverse : ∀ᵐ p ∂μ.prod μ, swapDensity q p ≠ 0 → g p.2 < g p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae horder
  have hpos := degree_pairing_pos (integrable_swapDensity hq)
    (nonnegative_swapDensity hqNonneg) hmass g hg hgBound hreverse
  rw [direction_swapDensity] at hpos
  simp only [mul_neg, integral_neg] at hpos
  linarith
end Erdos1017.MissingFlow
end
end
-- IntegrableReweight
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def integrableReweight (W : Model Ω μ) (w : Ω → ℝ) (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hw1 : (∫ x, w x ∂μ) = 1) :
    Model Ω (weightedMeasure (μ := μ) w) := by
  have := weightedMeasure_probability hw hw0 hw1
  exact W.changeMeasure (withDensity_absolutelyContinuous _ _)
theorem fullFeasible_integrableReweight (W : Model Ω μ) (hW : FullFeasible W)
    (w : Ω → ℝ) (hw : Integrable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hw1 : (∫ x, w x ∂μ) = 1) : FullFeasible (integrableReweight W w hw hw0 hw1) := by
  have := weightedMeasure_probability hw hw0 hw1
  intro r
  exact feasible_changeMeasure W (withDensity_absolutelyContinuous _ _) (hW r)
theorem moment_integrableReweight (W : Model Ω μ) (w : Ω → ℝ) (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hw1 : (∫ x, w x ∂μ) = 1)
    (f : CappedColor → ℝ) (p : Ω × Ω) :
    (integrableReweight W w hw hw0 hw1).moment f p = W.moment f p := rfl
theorem density_integrableReweight (W : Model Ω μ) (w : Ω → ℝ) (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hw1 : (∫ x, w x ∂μ) = 1) :
    density (integrableReweight W w hw hw0 hw1) =
      KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) w / 2 := by
  unfold density KernelOperator.kernelEnergy
  simpa only [integrableReweight, DecoratedKernel.changeMeasure, DecoratedKernel.moment,
    adjacencyKernel] using congrArg (fun a : ℝ => a / 2)
      (integral_weightedMeasure_prod w hw.aestronglyMeasurable.aemeasurable hw0 (adjacencyKernel W))
theorem objective_integrableReweight (W : Model Ω μ) (w : Ω → ℝ) (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hw1 : (∫ x, w x ∂μ) = 1) :
    objective (integrableReweight W w hw hw0 hw1) =
      KernelOperator.kernelEnergy (μ := μ) (chargeKernel W) w / 2 := by
  unfold objective KernelOperator.kernelEnergy
  simpa only [integrableReweight, DecoratedKernel.changeMeasure, DecoratedKernel.moment,
    chargeKernel] using congrArg (fun a : ℝ => a / 2)
      (integral_weightedMeasure_prod w hw.aestronglyMeasurable.aemeasurable hw0 (chargeKernel W))
theorem objective_integrableReweight_le_densityLimit (W : Model Ω μ) (hW : FullFeasible W)
    (w : Ω → ℝ) (hw : Integrable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hw1 : (∫ x, w x ∂μ) = 1) :
    objective (integrableReweight W w hw hw0 hw1) ≤
      FractionalGraph.densityLimit (density (integrableReweight W w hw hw0 hw1)) := by
  have := weightedMeasure_probability hw hw0 hw1
  exact fullFeasible_objective_le_densityLimit _ (fullFeasible_integrableReweight W hW w hw hw0 hw1)
end Erdos1017.CappedModel
end
end
-- IntegrableKernelPolynomials
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem kernelEnergy_one (K : Ω → Ω → ℝ) :
    kernelEnergy (μ := μ) K (fun _ => 1) = ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ := by
  simp only [kernelEnergy, mul_one]
theorem kernelPairing_one_eq_row
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    kernelPairing (μ := μ) K (fun _ => 1) f = ∫ x, (∫ y, K x y ∂μ) * f x ∂μ := by
  rw [kernelPairing, integral_prod _ (integrable_kernel_bilinear hK hB (integrable_const 1) hf)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by simp only [mul_one, integral_mul_const])
theorem kernelEnergy_one_add_mul
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (f : Ω → ℝ) (hf : Integrable f μ) (t : ℝ) :
    kernelEnergy (μ := μ) K (fun x => 1 + t * f x) =
      kernelEnergy (μ := μ) K (fun _ => 1) +
        2 * t * kernelPairing (μ := μ) K (fun _ => 1) f +
          t ^ 2 * kernelEnergy (μ := μ) K f := by
  have h := kernelEnergy_sub_mul K hK hB hsym (fun _ => 1) f (integrable_const 1) hf (-t)
  simpa only [neg_mul, sub_neg_eq_add, neg_sq, mul_neg] using h
theorem kernelEnergy_sub_kernel
    (K L : Ω → Ω → ℝ) {B C : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun p : Ω × Ω => L p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hC : ∀ᵐ p ∂μ.prod μ, ‖L p.1 p.2‖ ≤ C)
    (f : Ω → ℝ) (hf : Integrable f μ) (m : ℝ) :
    kernelEnergy (μ := μ) (fun x y => K x y - m * L x y) f =
      kernelEnergy (μ := μ) K f - m * kernelEnergy (μ := μ) L f := by
  have heq : (fun p : Ω × Ω => (K p.1 p.2 - m * L p.1 p.2) * f p.2 * f p.1) =
      (fun p => K p.1 p.2 * f p.2 * f p.1 - m * (L p.1 p.2 * f p.2 * f p.1)) := by
    funext p
    ring
  rw [kernelEnergy, heq, integral_sub (integrable_kernel_bilinear hK hB hf hf)
    ((integrable_kernel_bilinear hL hC hf hf).const_mul m), integral_const_mul]
  rfl
end Erdos1017.KernelOperator
end
end
-- IntegrableDensityReturn
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def integrableTiltWeight (v : Ω → ℝ) (t : ℝ) (x : Ω) : ℝ := 1 + t * v x
theorem integrableTiltWeight_integrable (v : Ω → ℝ) (hv : Integrable v μ) (t : ℝ) :
    Integrable (integrableTiltWeight v t) μ := (integrable_const 1).add (hv.const_mul t)
omit [IsProbabilityMeasure μ] in
theorem integrableTiltWeight_nonnegative (v : Ω → ℝ) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂μ, 0 ≤ integrableTiltWeight v t x := by
  filter_upwards [hbelow] with x hx
  change 0 ≤ 1 + t * v x
  nlinarith [ht.2, mul_nonneg ht.1 (show 0 ≤ v x + 1 by linarith)]
theorem integrableTiltWeight_integral (v : Ω → ℝ) (hv : Integrable v μ)
    (hmean : (∫ x, v x ∂μ) = 0) (t : ℝ) :
    (∫ x, integrableTiltWeight v t x ∂μ) = 1 := by
  change (∫ x, 1 + t * v x ∂μ) = 1
  rw [integral_add (integrable_const 1) (hv.const_mul t),
    integral_const_mul, hmean]
  simp
def integrableTilt (W : Model Ω μ) (v : Ω → ℝ) (hv : Integrable v μ)
    (hmean : (∫ x, v x ∂μ) = 0) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Model Ω (weightedMeasure (μ := μ) (integrableTiltWeight v t)) :=
  integrableReweight W _ (integrableTiltWeight_integrable v hv t)
    (integrableTiltWeight_nonnegative v hbelow t ht) (integrableTiltWeight_integral v hv hmean t)
theorem integrableTilt_probability (v : Ω → ℝ) (hv : Integrable v μ)
    (hmean : (∫ x, v x ∂μ) = 0) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (weightedMeasure (μ := μ) (integrableTiltWeight v t)) :=
  weightedMeasure_probability (integrableTiltWeight_integrable v hv t)
    (integrableTiltWeight_nonnegative v hbelow t ht) (integrableTiltWeight_integral v hv hmean t)
theorem fullFeasible_integrableTilt (W : Model Ω μ) (hW : FullFeasible W)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    FullFeasible (integrableTilt W v hv hmean hbelow t ht) :=
  fullFeasible_integrableReweight W hW _ (integrableTiltWeight_integrable v hv t)
    (integrableTiltWeight_nonnegative v hbelow t ht) (integrableTiltWeight_integral v hv hmean t)
theorem adjacency_kernelPairing_one_eq_degree (W : Model Ω μ)
    (v : Ω → ℝ) (hv : Integrable v μ) :
    KernelOperator.kernelPairing (μ := μ) (adjacencyKernel W) (fun _ => 1) v =
      ∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ := by
  rw [KernelOperator.kernelPairing_one_eq_row _ (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) v hv]
  apply integral_congr_ae
  filter_upwards [KernelOperator.onL2_coe (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ))] with x hx
  have hrow : KernelOperator.applyKernel (μ := μ) (adjacencyKernel W)
      (Lp.const 2 μ (1 : ℝ)) x = ∫ y, adjacencyKernel W x y ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
    simp only [hy, Function.const_apply, mul_one]
  change _ = KernelOperator.onL2 (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ)) x * v x
  rw [hx, hrow]
theorem density_integrableTilt (W : Model Ω μ) (v : Ω → ℝ) (hv : Integrable v μ)
    (hmean : (∫ x, v x ∂μ) = 0) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    density (integrableTilt W v hv hmean hbelow t ht) = density W +
      t * (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ) +
        t ^ 2 * KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) v / 2 := by
  rw [integrableTilt, density_integrableReweight]
  change KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) (fun x => 1 + t * v x) / 2 = _
  rw [KernelOperator.kernelEnergy_one_add_mul _ (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (adjacencyKernel_symm W) v hv,
    KernelOperator.kernelEnergy_one, adjacency_kernelPairing_one_eq_degree W v hv]
  unfold density adjacencyKernel
  ring
theorem shifted_kernelEnergy (W : Model Ω μ) (m : ℝ) (v : Ω → ℝ) (hv : Integrable v μ) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v =
      KernelOperator.kernelEnergy (μ := μ) (chargeKernel W) v -
        m * KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) v := by
  have heq : shiftedKernel W m = fun x y => chargeKernel W x y - m * adjacencyKernel W x y := by
    funext x y
    exact shiftedMoment_eq W m (x, y)
  rw [heq]
  exact KernelOperator.kernelEnergy_sub_kernel _ _ (chargeKernel_measurable W)
    (adjacencyKernel_measurable W) (chargeKernel_bound W) (adjacencyKernel_bound W) v hv m
theorem FullStationaryClass.shifted_kernelPairing_one_eq_zero
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0) :
    KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) (fun _ => 1) v = 0 := by
  rw [KernelOperator.kernelPairing_one_eq_row _ (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) v hv]
  calc
    _ = ∫ x, (2 * (c - m * d)) * v x ∂μ := integral_congr_ae
      (hW.stationary.mono (fun x hx => by rw [hx]))
    _ = 0 := by rw [integral_const_mul, hmean, mul_zero]
theorem FullStationaryClass.objective_integrableTilt
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    objective (integrableTilt W v hv hmean hbelow t ht) = c +
      m * (density (integrableTilt W v hv hmean hbelow t ht) - d) +
        t ^ 2 * KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v / 2 := by
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hexp := KernelOperator.kernelEnergy_one_add_mul _ (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) hsym v hv t
  rw [hW.shifted_kernelPairing_one_eq_zero v hv hmean, mul_zero, add_zero] at hexp
  have hbase : KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (fun _ => 1) =
      2 * (c - m * d) := by
    rw [shifted_kernelEnergy W m _ (integrable_const 1), KernelOperator.kernelEnergy_one,
      KernelOperator.kernelEnergy_one]
    have hd := hW.density_eq
    have hc := hW.objective_eq
    unfold density at hd
    unfold objective at hc
    have hd' : (∫ p, W.moment CappedColor.adjacency p ∂μ.prod μ) = 2 * d := by linarith
    have hc' : (∫ p, W.moment CappedColor.charge p ∂μ.prod μ) = 2 * c := by linarith
    change (∫ p, W.moment CappedColor.charge p ∂μ.prod μ) -
      m * (∫ p, W.moment CappedColor.adjacency p ∂μ.prod μ) = _
    rw [hd', hc']
    ring
  rw [hbase] at hexp
  rw [integrableTilt, objective_integrableReweight, density_integrableReweight]
  change KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (integrableTiltWeight v t) = _ at hexp
  rw [shifted_kernelEnergy W m _ (integrableTiltWeight_integrable v hv t)] at hexp
  change KernelOperator.kernelEnergy (μ := μ) (chargeKernel W) (integrableTiltWeight v t) -
      m * KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) (integrableTiltWeight v t) = _ at hexp
  linarith
theorem FullStationaryClass.no_density_return_of_positive_energy
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (henergy : 0 < KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (htpos : 0 < t) :
    density (integrableTilt W v hv hmean hbelow t ht) ≠ d := by
  intro hreturn
  have := integrableTilt_probability v hv hmean hbelow t ht
  have hbound := fullFeasible_objective_le_densityLimit _
    (fullFeasible_integrableTilt W hW.full v hv hmean hbelow t ht)
  rw [hreturn, ← hW.optimal] at hbound
  have hcost := hW.objective_integrableTilt v hv hmean hbelow t ht
  rw [hreturn, sub_self, mul_zero, add_zero] at hcost
  have hgain : 0 < t ^ 2 * KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v :=
    mul_pos (sq_pos_of_pos htpos) henergy
  linarith
theorem exists_quadratic_density_return (L A : ℝ) (hopp : L * (L + A) < 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, t * L + t ^ 2 * A = 0 := by
  have hAne : A ≠ 0 := by
    intro hz
    rw [hz, add_zero] at hopp
    exact (not_lt_of_ge (mul_self_nonneg L)) hopp
  have ht : -L / A ∈ Ioo (0 : ℝ) 1 := by
    rcases mul_neg_iff.mp hopp with h | h
    · have hA : A < 0 := by linarith [h.1, h.2]
      exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos h.1) hA,
        (div_lt_one_of_neg hA).mpr (by linarith [h.2])⟩
    · have hA : 0 < A := by linarith [h.1, h.2]
      exact ⟨div_pos (neg_pos.mpr h.1) hA, (div_lt_one hA).mpr (by linarith [h.2])⟩
  refine ⟨-L / A, ht, ?_⟩
  have hmul : (-L / A) * A = -L := div_mul_cancel₀ _ hAne
  calc
    _ = (-L / A) * (L + (-L / A) * A) := by ring
    _ = 0 := by rw [hmul]; ring
theorem FullStationaryClass.endpoint_density_sign_of_positive_energy
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (henergy : 0 < KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v) :
    0 ≤ (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ) *
      (density (integrableTilt W v hv hmean hbelow 1 ⟨by norm_num, le_rfl⟩) - d) := by
  let L := ∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ
  let A := KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) v / 2
  have hpoly (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      density (integrableTilt W v hv hmean hbelow t ht) = d + t * L + t ^ 2 * A := by
    rw [density_integrableTilt, hW.density_eq]
    dsimp only [L, A]
    ring
  by_contra hnot
  have hopp : L * (L + A) < 0 := by
    have h := lt_of_not_ge hnot
    rw [hpoly 1 ⟨by norm_num, le_rfl⟩] at h
    change L * (d + 1 * L + 1 ^ 2 * A - d) < 0 at h
    nlinarith
  obtain ⟨t, ht, hzero⟩ := exists_quadratic_density_return L A hopp
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have htc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have heq := hpoly t htc
  apply hW.no_density_return_of_positive_energy v hv hmean hbelow henergy t htc ht0
  linarith
end Erdos1017.CappedModel
end
end
-- IntegrableRelativeWeight
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def relativeTiltDirection (v : Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  v x / integrableTiltWeight v t x
omit [IsProbabilityMeasure μ] in
theorem integrableTiltWeight_lower (v : Ω → ℝ) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ, 1 - t ≤ integrableTiltWeight v t x := by
  filter_upwards [hbelow] with x hx
  change 1 - t ≤ 1 + t * v x
  nlinarith [mul_nonneg ht (show 0 ≤ v x + 1 by linarith)]
theorem integrableTilt_measure_equivalent (v : Ω → ℝ) (hv : Integrable v μ)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    μ ≪ weightedMeasure (μ := μ) (integrableTiltWeight v t) ∧
      weightedMeasure (μ := μ) (integrableTiltWeight v t) ≪ μ := by
  refine ⟨?_, withDensity_absolutelyContinuous _ _⟩
  apply withDensity_absolutelyContinuous'
    (integrableTiltWeight_integrable v hv t).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  filter_upwards [integrableTiltWeight_lower v hbelow t ht.1.le] with x hx
  exact (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (sub_pos.mpr ht.2) hx)).ne'
omit [IsProbabilityMeasure μ] in
theorem relativeTiltDirection_bound (v : Ω → ℝ) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, ‖relativeTiltDirection v t x‖ ≤ (1 - t)⁻¹ + t⁻¹ := by
  filter_upwards [hbelow, integrableTiltWeight_lower v hbelow t ht.1.le] with x hx hρ
  have hρpos : 0 < integrableTiltWeight v t x := (sub_pos.mpr ht.2).trans_le hρ
  have hlo : -1 / (1 - t) ≤ relativeTiltDirection v t x := by
    apply (div_le_div_iff₀ (sub_pos.mpr ht.2) hρpos).mpr
    change -1 * (1 + t * v x) ≤ v x * (1 - t)
    nlinarith
  have hhi : relativeTiltDirection v t x ≤ 1 / t := by
    apply (div_le_div_iff₀ hρpos ht.1).mpr
    change v x * t ≤ 1 * (1 + t * v x)
    nlinarith
  rw [Real.norm_eq_abs, abs_le]
  have hleft : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (sub_pos.mpr ht.2).le
  have hright : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1.le
  simp only [neg_div, one_div] at hlo hhi
  constructor <;> linarith
omit [IsProbabilityMeasure μ] in
theorem relativeTiltDirection_mul_weight (v : Ω → ℝ) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, integrableTiltWeight v t x * relativeTiltDirection v t x = v x := by
  filter_upwards [integrableTiltWeight_lower v hbelow t ht.1.le] with x hx
  have hp : 0 < integrableTiltWeight v t x := (sub_pos.mpr ht.2).trans_le hx
  exact mul_div_cancel₀ _ hp.ne'
omit [IsProbabilityMeasure μ] in
theorem integral_weightedMeasure_real (w : Ω → ℝ) (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (f : Ω → ℝ) :
    (∫ x, f x ∂weightedMeasure (μ := μ) w) = ∫ x, w x * f x ∂μ := by
  rw [weightedMeasure, integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal]
  · apply integral_congr_ae
    filter_upwards [hw0] with x hx
    simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]
  · exact Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
theorem relativeTiltDirection_integral (v : Ω → ℝ) (hv : Integrable v μ)
    (hmean : (∫ x, v x ∂μ) = 0) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ x, relativeTiltDirection v t x
      ∂weightedMeasure (μ := μ) (integrableTiltWeight v t)) = 0 := by
  rw [integral_weightedMeasure_real _
    (integrableTiltWeight_integrable v hv t).aestronglyMeasurable.aemeasurable
    (integrableTiltWeight_nonnegative v hbelow t ⟨ht.1.le, ht.2.le⟩)]
  exact (integral_congr_ae (relativeTiltDirection_mul_weight v hbelow t ht)).trans hmean
theorem relativeTiltDirection_integrable_bound (v : Ω → ℝ) (hv : Integrable v μ)
    (hmean : (∫ x, v x ∂μ) = 0) (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Integrable (relativeTiltDirection v t) (weightedMeasure (μ := μ) (integrableTiltWeight v t)) ∧
      ∀ᵐ x ∂weightedMeasure (μ := μ) (integrableTiltWeight v t),
        ‖relativeTiltDirection v t x‖ ≤ (1 - t)⁻¹ + t⁻¹ := by
  have := integrableTilt_probability v hv hmean hbelow t ⟨ht.1.le, ht.2.le⟩
  have hac := (integrableTilt_measure_equivalent v hv hbelow t ht).2
  have hm : AEStronglyMeasurable (relativeTiltDirection v t) μ :=
    (hv.aestronglyMeasurable.aemeasurable.div
      (integrableTiltWeight_integrable v hv t).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hb := hac.ae_le (relativeTiltDirection_bound v hbelow t ht)
  exact ⟨Integrable.of_bound (hm.mono_ac hac) _ hb, hb⟩
theorem kernelPairing_weightedMeasure (w : Ω → ℝ) (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (K : Ω → Ω → ℝ) (f g : Ω → ℝ) :
    KernelOperator.kernelPairing (μ := weightedMeasure (μ := μ) w) K f g =
      KernelOperator.kernelPairing (μ := μ) K (fun x => w x * f x) (fun x => w x * g x) := by
  rw [KernelOperator.kernelPairing, integral_weightedMeasure_prod w hw hw0
    (fun x y => K x y * f y * g x)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by ring)
theorem kernelPairing_relativeTilt (v : Ω → ℝ) (hv : Integrable v μ)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (K : Ω → Ω → ℝ) :
    KernelOperator.kernelPairing
      (μ := weightedMeasure (μ := μ) (integrableTiltWeight v t)) K
        (fun _ => 1) (relativeTiltDirection v t) =
      KernelOperator.kernelPairing (μ := μ) K (integrableTiltWeight v t) v := by
  rw [kernelPairing_weightedMeasure _
    (integrableTiltWeight_integrable v hv t).aestronglyMeasurable.aemeasurable
    (integrableTiltWeight_nonnegative v hbelow t ⟨ht.1.le, ht.2.le⟩)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (relativeTiltDirection_mul_weight v hbelow t ht)] with p hp
  simp only [mul_one, hp]
theorem kernelPairing_relativeTilt_eq (v : Ω → ℝ) (hv : Integrable v μ)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) :
    KernelOperator.kernelPairing
      (μ := weightedMeasure (μ := μ) (integrableTiltWeight v t)) K
        (fun _ => 1) (relativeTiltDirection v t) =
      KernelOperator.kernelPairing (μ := μ) K (fun _ => 1) v +
        t * KernelOperator.kernelEnergy (μ := μ) K v := by
  rw [kernelPairing_relativeTilt v hv hbelow t ht]
  have heq : (fun p : Ω × Ω => K p.1 p.2 * integrableTiltWeight v t p.2 * v p.1) =
      (fun p => K p.1 p.2 * 1 * v p.1 + t * (K p.1 p.2 * v p.2 * v p.1)) := by
    funext p
    dsimp only [integrableTiltWeight]
    ring
  rw [KernelOperator.kernelPairing, heq,
    integral_add (KernelOperator.integrable_kernel_bilinear hK hB (integrable_const 1) hv)
      ((KernelOperator.integrable_kernel_bilinear hK hB hv hv).const_mul t), integral_const_mul]
  rfl
theorem shifted_kernelPairing (W : Model Ω μ) (m : ℝ) (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) f g =
      KernelOperator.kernelPairing (μ := μ) (chargeKernel W) f g -
        m * KernelOperator.kernelPairing (μ := μ) (adjacencyKernel W) f g := by
  have heq : (fun p : Ω × Ω => shiftedKernel W m p.1 p.2 * f p.2 * g p.1) =
      (fun p => chargeKernel W p.1 p.2 * f p.2 * g p.1 -
        m * (adjacencyKernel W p.1 p.2 * f p.2 * g p.1)) := by
    funext p
    rw [shiftedKernel, shiftedMoment_eq]
    change (chargeKernel W p.1 p.2 - m * adjacencyKernel W p.1 p.2) * _ * _ = _
    ring
  rw [KernelOperator.kernelPairing, heq,
    integral_sub (KernelOperator.integrable_kernel_bilinear
      (chargeKernel_measurable W) (chargeKernel_bound W) hf hg)
      ((KernelOperator.integrable_kernel_bilinear
        (adjacencyKernel_measurable W) (adjacencyKernel_bound W) hf hg).const_mul m),
    integral_const_mul]
  rfl
end Erdos1017.CappedModel
end
end
-- IntegrableReturnNull
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem kernelPairing_one_eq_zero_of_constant_row (K : Ω → Ω → ℝ) {B a : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hrow : ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = a)
    (f : Ω → ℝ) (hf : Integrable f μ) (hmean : (∫ x, f x ∂μ) = 0) :
    KernelOperator.kernelPairing (μ := μ) K (fun _ => 1) f = 0 := by
  rw [KernelOperator.kernelPairing_one_eq_row K hK hB f hf]
  calc
    _ = ∫ x, a * f x ∂μ := integral_congr_ae (hrow.mono (fun x hx => by rw [hx]))
    _ = 0 := by rw [integral_const_mul, hmean, mul_zero]
variable [MeasurableSpace.CountablyGenerated Ω]
theorem FullStationaryClass.integrable_return_stationary
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (hL : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ) ≠ 0)
    (hE : KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v = 0)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hreturn : density (integrableTilt W v hv hmean hbelow t ⟨ht.1.le, ht.2.le⟩) = d) :
    ∀ᵐ x ∂weightedMeasure (μ := μ) (integrableTiltWeight v t),
      (∫ y, shiftedKernel W m x y
        ∂weightedMeasure (μ := μ) (integrableTiltWeight v t)) = 2 * (c - m * d) := by
  let ν := weightedMeasure (μ := μ) (integrableTiltWeight v t)
  have : IsProbabilityMeasure ν := integrableTilt_probability v hv hmean hbelow t
    ⟨ht.1.le, ht.2.le⟩
  have : Fact ((2 : ENNReal) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 ν) := inferInstance
  let V : Model Ω ν := integrableTilt W v hv hmean hbelow t ⟨ht.1.le, ht.2.le⟩
  let w := relativeTiltDirection v t
  have hw : Integrable w ν := (relativeTiltDirection_integrable_bound v hv hmean hbelow t ht).1
  have hwmean : (∫ x, w x ∂ν) = 0 := relativeTiltDirection_integral v hv hmean hbelow t ht
  let L := ∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ
  have hlinear : L + t * KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) v = -L := by
    have hp := density_integrableTilt W v hv hmean hbelow t ⟨ht.1.le, ht.2.le⟩
    rw [hreturn, hW.density_eq] at hp
    have ht0 : 0 < t := ht.1
    change d = d + t * L + t ^ 2 * _ / 2 at hp
    have hz : t * (2 * L + t * KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) v) = 0 := by
      nlinarith [hp]
    have := (mul_eq_zero.mp hz).resolve_left ht0.ne'
    linarith
  have hG : KernelOperator.kernelPairing (μ := ν) (adjacencyKernel V) (fun _ => 1) w = -L := by
    change KernelOperator.kernelPairing (μ := ν) (adjacencyKernel W) (fun _ => 1) w = -L
    rw [kernelPairing_relativeTilt_eq v hv hbelow t ht _
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W),
      adjacency_kernelPairing_one_eq_degree W v hv]
    exact hlinear
  have hM : KernelOperator.kernelPairing (μ := ν) (shiftedKernel V m) (fun _ => 1) w = 0 := by
    change KernelOperator.kernelPairing (μ := ν) (shiftedKernel W m) (fun _ => 1) w = 0
    rw [kernelPairing_relativeTilt_eq v hv hbelow t ht _
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m),
      hW.shifted_kernelPairing_one_eq_zero v hv hmean, hE, mul_zero, add_zero]
  have hregular : Variation.weightFirstVariation (adjacencyOperator V) ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := (Variation.kernel_weightFirstVariation_eq_zero_iff
      (adjacencyKernel V) (by norm_num) (adjacencyKernel_measurable V)
      (adjacencyKernel_bound V)).mp hz
    have hzero := kernelPairing_one_eq_zero_of_constant_row _
      (adjacencyKernel_measurable V) (adjacencyKernel_bound V) ha w hw hwmean
    rw [hG] at hzero
    exact hL (neg_eq_zero.mp hzero)
  have hfull : FullFeasible V := fullFeasible_integrableTilt W hW.full v hv hmean hbelow t
    ⟨ht.1.le, ht.2.le⟩
  have hopt : objective V = FractionalGraph.densityLimit (density V) := by
    have hp := hW.objective_integrableTilt v hv hmean hbelow t ⟨ht.1.le, ht.2.le⟩
    change objective V = _ at hp
    change density V = d at hreturn
    rw [hreturn, hE] at hp
    simpa only [sub_self, mul_zero, zero_div, add_zero, hreturn, hW.optimal] using hp
  obtain ⟨n, a, _, heigen, _, _⟩ := exists_full_regular_multiplier V hfull hopt hregular
  have hrow : ∀ᵐ x ∂ν, (∫ y, shiftedKernel V n x y ∂ν) = a := by
    apply KernelOperator.stationary_of_constant_one_eigenvector _ (by positivity)
      (shiftedKernel_measurable V n) (shiftedKernel_bound V n) a
    change shiftedOperator V n (Lp.const 2 ν (1 : ℝ)) = _
    rwa [shiftedOperator_eq]
  have hnzero := kernelPairing_one_eq_zero_of_constant_row _
    (shiftedKernel_measurable V n) (shiftedKernel_bound V n) hrow w hw hwmean
  rw [shifted_kernelPairing V n _ w (integrable_const 1) hw, hG] at hnzero
  rw [shifted_kernelPairing V m _ w (integrable_const 1) hw, hG] at hM
  have hnm : n = m := by
    apply (mul_eq_mul_right_iff.mp (show n * L = m * L by linarith)).resolve_right hL
  rw [hnm] at hrow
  have ha := shifted_stationary_value V m a hrow
  have hc := hW.objective_integrableTilt v hv hmean hbelow t ⟨ht.1.le, ht.2.le⟩
  rw [hreturn, hE] at hc
  have hc' : objective V = c := by simpa using hc
  rw [hc', hreturn] at ha
  rw [ha] at hrow
  exact hrow
theorem FullStationaryClass.integrable_return_null
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (hL : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ) ≠ 0)
    (hE : KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v = 0)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hreturn : density (integrableTilt W v hv hmean hbelow t ⟨ht.1.le, ht.2.le⟩) = d) :
    ∀ᵐ x ∂μ, KernelOperator.applyKernel (μ := μ) (shiftedKernel W m) v x = 0 := by
  have hrow := (integrableTilt_measure_equivalent v hv hbelow t ht).1.ae_le
    (hW.integrable_return_stationary v hv hmean hbelow hL hE t ht hreturn)
  have h1 := KernelOperator.integrable_joint (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) (integrable_const (1 : ℝ))
  have hvjoint := KernelOperator.integrable_joint (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) hv
  filter_upwards [hrow, hW.stationary, h1.prod_right_ae, hvjoint.prod_right_ae]
    with x hnew hold hi1 hiv
  rw [integral_weightedMeasure_eq_applyKernel _
    (integrableTiltWeight_integrable v hv t).aestronglyMeasurable.aemeasurable
    (integrableTiltWeight_nonnegative v hbelow t ⟨ht.1.le, ht.2.le⟩)] at hnew
  have hexp : KernelOperator.applyKernel (μ := μ) (shiftedKernel W m)
      (integrableTiltWeight v t) x = (∫ y, shiftedKernel W m x y ∂μ) +
        t * KernelOperator.applyKernel (μ := μ) (shiftedKernel W m) v x := by
    have hi : Integrable (fun y => shiftedKernel W m x y) μ := by simpa using hi1
    have heq : (fun y => shiftedKernel W m x y * integrableTiltWeight v t y) =
        (fun y => shiftedKernel W m x y + t * (shiftedKernel W m x y * v y)) := by
      funext y
      dsimp only [integrableTiltWeight]
      ring
    rw [KernelOperator.applyKernel, heq, integral_add hi (hiv.const_mul t), integral_const_mul]
    rfl
  rw [hexp, hold] at hnew
  have hz : t * KernelOperator.applyKernel (μ := μ) (shiftedKernel W m) v x = 0 := by
    linarith
  exact (mul_eq_zero.mp hz).resolve_left ht.1.ne'
end Erdos1017.CappedModel
end
end
-- IntegrableDensityReturnStrict
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem kernelPairing_eq_zero_of_applyKernel_eq_zero
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hnull : ∀ᵐ x ∂μ, applyKernel (μ := μ) K f x = 0) :
    kernelPairing (μ := μ) K f g = 0 := by
  rw [kernelPairing, integral_prod _ (integrable_kernel_bilinear hK hB hf hg)]
  calc
    _ = ∫ x, applyKernel (μ := μ) K f x * g x ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change (∫ y, (K x y * f y) * g x ∂μ) = (∫ y, K x y * f y ∂μ) * g x
      exact integral_mul_const _ _
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hnull] with x hx
      simp only [hx, zero_mul, Pi.zero_apply]
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.integrable_null_degree_eq_zero
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hnull : ∀ᵐ x ∂μ, KernelOperator.applyKernel (μ := μ) (shiftedKernel W m) v x = 0) :
    (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ) = 0 := by
  by_contra hL
  obtain ⟨u, _, hpos⟩ := hW.exists_transverse_positive_direction hd hgap
  let f := Variation.directionToL2 u
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hf : Integrable (f : Ω → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
  have hfm : (∫ x, f x ∂μ) = 0 := Variation.direction_integral_zero u
  obtain ⟨C, _, hgBound⟩ :=
    (show g ∈ KernelOperator.boundedL2Submodule μ from KernelOperator.operator_range_bounded _ _ _ _ _)
  let a := (∫ x, g x * f x ∂μ) / (∫ x, g x * v x ∂μ)
  have had : a * (∫ x, g x * v x ∂μ) = ∫ x, g x * f x ∂μ := div_mul_cancel₀ _ hL
  have hz : Integrable (fun x => f x - a * v x) μ := hf.sub (hv.const_mul a)
  have hzm : (∫ x, f x - a * v x ∂μ) = 0 := by
    rw [integral_sub hf (hv.const_mul a), integral_const_mul, hfm, hmean, mul_zero, sub_self]
  have hzd : (∫ x, g x * (f x - a * v x) ∂μ) = 0 := by
    have heq : (fun x => g x * (f x - a * v x)) =
        (fun x => g x * f x - a * (g x * v x)) := by funext x; ring
    rw [heq, integral_sub
      (KernelOperator.integrable_bounded_mul (Lp.memLp g).aestronglyMeasurable hgBound hf)
      ((KernelOperator.integrable_bounded_mul (Lp.memLp g).aestronglyMeasurable hgBound hv).const_mul a),
      integral_const_mul, had, sub_self]
  have hnonpos := hW.integrable_tangent_nonpositive_of_strict_gap hd hgap
    (fun x => f x - a * v x) hz hzm hzd
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hvv := KernelOperator.kernelPairing_eq_zero_of_applyKernel_eq_zero _
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) v v hv hv hnull
  have hvf := KernelOperator.kernelPairing_eq_zero_of_applyKernel_eq_zero _
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) v f hv hf hnull
  have hfv : KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) f v = 0 :=
    (KernelOperator.kernelPairing_symm _ hsym f v).trans hvf
  change KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v = 0 at hvv
  rw [KernelOperator.kernelEnergy_sub_mul _ (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) hsym f v hf hv a, hfv, hvv] at hnonpos
  have henergy : Variation.weightSecondVariation (shiftedOperator W m) u u =
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) f := by
    change ⟪shiftedOperator W m f, f⟫ = _
    exact KernelOperator.operator_inner _ _ _ _ f f
  rw [henergy] at hpos
  linarith
theorem FullStationaryClass.no_interior_density_return
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (hL : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ) ≠ 0)
    (hE : 0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    density (integrableTilt W v hv hmean hbelow t ⟨ht.1.le, ht.2.le⟩) ≠ d := by
  intro hreturn
  rcases hE.eq_or_lt with hz | hpos
  · exact hL (hW.integrable_null_degree_eq_zero hd hgap v hv hmean
      (hW.integrable_return_null v hv hmean hbelow hL hz.symm t ht hreturn))
  · exact hW.no_density_return_of_positive_energy v hv hmean hbelow hpos t
      ⟨ht.1.le, ht.2.le⟩ ht.1 hreturn
theorem FullStationaryClass.endpoint_density_sign
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (v : Ω → ℝ) (hv : Integrable v μ) (hmean : (∫ x, v x ∂μ) = 0)
    (hbelow : ∀ᵐ x ∂μ, -1 ≤ v x)
    (hL : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ) ≠ 0)
    (hE : 0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v) :
    0 ≤ (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ) *
      (density (integrableTilt W v hv hmean hbelow 1 ⟨by norm_num, le_rfl⟩) - d) := by
  let L := ∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * v x ∂μ
  let A := KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W) v / 2
  have hpoly (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      density (integrableTilt W v hv hmean hbelow t ht) = d + t * L + t ^ 2 * A := by
    rw [density_integrableTilt, hW.density_eq]
    dsimp only [L, A]
    ring
  by_contra hnot
  have hopp : L * (L + A) < 0 := by
    have h := lt_of_not_ge hnot
    rw [hpoly 1 ⟨by norm_num, le_rfl⟩] at h
    change L * (d + 1 * L + 1 ^ 2 * A - d) < 0 at h
    nlinarith
  obtain ⟨t, ht, hzero⟩ := exists_quadratic_density_return L A hopp
  have heq := hpoly t ⟨ht.1.le, ht.2.le⟩
  apply hW.no_interior_density_return hd hgap v hv hmean hbelow hL hE t ht
  linarith
end Erdos1017.CappedModel
end
end
-- FullMissingFlowEndpoints
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def missingFlowEndpointLaw (μ : Measure Ω) (q : Ω × Ω → ℝ) : Measure Ω :=
  weightedMeasure (μ := μ) (integrableTiltWeight (MissingFlow.direction μ q) 1)
def missingFlowEndpoint (W : Model Ω μ) (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1) :
    Model Ω (missingFlowEndpointLaw μ q) :=
  integrableTilt W (MissingFlow.direction μ q) (MissingFlow.integrable_direction hq)
    (MissingFlow.integral_direction hq) (MissingFlow.direction_ge_neg_one hq0 hsupply)
    1 ⟨by norm_num, le_rfl⟩
theorem missingFlowEndpoint_probability (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1) :
    IsProbabilityMeasure (missingFlowEndpointLaw μ q) :=
  integrableTilt_probability (MissingFlow.direction μ q) (MissingFlow.integrable_direction hq)
    (MissingFlow.integral_direction hq) (MissingFlow.direction_ge_neg_one hq0 hsupply)
    1 ⟨by norm_num, le_rfl⟩
theorem missingFlowEndpoint_kernel (W : Model Ω μ) (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1) :
    (missingFlowEndpoint W q hq hq0 hsupply).kernel = W.kernel := rfl
theorem fullFeasible_missingFlowEndpoint (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1) :
    FullFeasible (missingFlowEndpoint W q hq hq0 hsupply) :=
  fullFeasible_integrableTilt W hW (MissingFlow.direction μ q)
    (MissingFlow.integrable_direction hq) (MissingFlow.integral_direction hq)
    (MissingFlow.direction_ge_neg_one hq0 hsupply) 1 ⟨by norm_num, le_rfl⟩
theorem FullStationaryClass.missing_flow_endpoint_budget
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1) :
    (2 * (c - m * d) + m) +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) =
      2 * objective (missingFlowEndpoint W q hq hq0 hsupply) +
        m * (1 - 2 * density (missingFlowEndpoint W q hq hq0 hsupply)) := by
  have h := hW.objective_integrableTilt (MissingFlow.direction μ q)
    (MissingFlow.integrable_direction hq) (MissingFlow.integral_direction hq)
    (MissingFlow.direction_ge_neg_one hq0 hsupply) 1 ⟨by norm_num, le_rfl⟩
  change objective (missingFlowEndpoint W q hq hq0 hsupply) = c +
    m * (density (missingFlowEndpoint W q hq hq0 hsupply) - d) +
      1 ^ 2 * KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ q) / 2 at h
  linarith
theorem FullStationaryClass.missing_flow_endpoint_budget_le
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1)
    (U : ℝ) (hU : objective (missingFlowEndpoint W q hq hq0 hsupply) ≤ U) :
    (2 * (c - m * d) + m) +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) ≤
      2 * U + m * (1 - 2 * density (missingFlowEndpoint W q hq hq0 hsupply)) := by
  rw [hW.missing_flow_endpoint_budget q hq hq0 hsupply]
  linarith
theorem FullStationaryClass.missing_flow_endpoint_density_ne_of_partition_support
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1)
    (hE : 0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ q))
    {ι : Type*} (π : Ω → ι)
    (hpart : ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔ π p.1 ≠ π p.2) :
    density (missingFlowEndpoint W q hq hq0 hsupply) ≠ d := by
  intro heq
  let := missingFlowEndpoint_probability q hq hq0 hsupply
  have hupper := objective_le_benchmark_of_partition_support (missingFlowEndpoint W q hq hq0 hsupply)
    (fullFeasible_missingFlowEndpoint W hW.full q hq hq0 hsupply) π hpart
  have hbudget := hW.missing_flow_endpoint_budget q hq hq0 hsupply
  rw [heq] at hupper hbudget
  nlinarith
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.reverse_missing_flow_energy_nonnegative
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) := by
  have hreverse : ∀ᵐ p ∂μ.prod μ, MissingFlow.swapDensity q p ≠ 0 →
      shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hqs,
      shiftedMoment_symm W m] with p hp hs hne
    have h := hp hne
    exact ⟨hs.symm.trans h.1, sub_pos.mpr h.2⟩
  have h := hW.missing_flow_energy_nonnegative hd hgap (MissingFlow.swapDensity q)
    (MissingFlow.integrable_swapDensity hq) (MissingFlow.nonnegative_swapDensity hq0) hreverse
  rwa [MissingFlow.kernelEnergy_direction_swapDensity] at h
theorem FullStationaryClass.forward_missing_flow_endpoint_density_ge
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hmass : 0 < ∫ p, q p ∂μ.prod μ)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    d ≤ density (missingFlowEndpoint W q hq hq0 hsupply) := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hgBound : g ∈ KernelOperator.boundedL2Submodule μ :=
    KernelOperator.operator_range_bounded _ _ _ _ _
  obtain ⟨Cg, _, hgBound⟩ := hgBound
  have hL := MissingFlow.degree_pairing_pos hq hq0 hmass (g : Ω → ℝ)
    (Lp.memLp g).aestronglyMeasurable hgBound
    (hqs.mono (fun _ hp hne => sub_pos.mp (hp hne).2))
  have hsign := hW.endpoint_density_sign hd hgap (MissingFlow.direction μ q)
    (MissingFlow.integrable_direction hq) (MissingFlow.integral_direction hq)
    (MissingFlow.direction_ge_neg_one hq0 hsupply) hL.ne'
    (hW.missing_flow_energy_nonnegative hd hgap q hq hq0 hqs)
  change 0 ≤ (∫ x, g x * MissingFlow.direction μ q x ∂μ) *
    (density (missingFlowEndpoint W q hq hq0 hsupply) - d) at hsign
  nlinarith
theorem FullStationaryClass.reverse_missing_flow_endpoint_density_le
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hmass : 0 < ∫ p, q p ∂μ.prod μ)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    density (missingFlowEndpoint W q hq hq0 hsupply) ≤ d := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hgBound : g ∈ KernelOperator.boundedL2Submodule μ :=
    KernelOperator.operator_range_bounded _ _ _ _ _
  obtain ⟨Cg, _, hgBound⟩ := hgBound
  have hL := MissingFlow.degree_pairing_neg hq hq0 hmass (g : Ω → ℝ)
    (Lp.memLp g).aestronglyMeasurable hgBound (hqs.mono (fun _ hp hne => (hp hne).2))
  have hsign := hW.endpoint_density_sign hd hgap (MissingFlow.direction μ q)
    (MissingFlow.integrable_direction hq) (MissingFlow.integral_direction hq)
    (MissingFlow.direction_ge_neg_one hq0 hsupply) hL.ne
    (hW.reverse_missing_flow_energy_nonnegative hd hgap q hq hq0 hqs)
  change 0 ≤ (∫ x, g x * MissingFlow.direction μ q x ∂μ) *
    (density (missingFlowEndpoint W q hq hq0 hsupply) - d) at hsign
  nlinarith
theorem FullStationaryClass.reverse_missing_flow_endpoint_credit
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hmass : 0 < ∫ p, q p ∂μ.prod μ)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2)
    (U : ℝ) (hU : objective (missingFlowEndpoint W q hq hq0 hsupply) ≤ U) :
    c ≤ U - KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ q) / 2 + m * (d - density (missingFlowEndpoint W q hq hq0 hsupply)) ∧
      U - KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ q) / 2 + m * (d - density (missingFlowEndpoint W q hq hq0 hsupply)) ≤
          U := by
  have hbudget := hW.missing_flow_endpoint_budget_le q hq hq0 hsupply U hU
  have hE := hW.reverse_missing_flow_energy_nonnegative hd hgap q hq hq0 hqs
  have hden := hW.reverse_missing_flow_endpoint_density_le hd hgap q hq hq0 hmass hsupply hqs
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hcredit := mul_nonpos_of_nonpos_of_nonneg hm.le (sub_nonneg.mpr hden)
  constructor <;> nlinarith
theorem FullStationaryClass.forward_missing_flow_endpoint_density_gt_of_partition_support
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hmass : 0 < ∫ p, q p ∂μ.prod μ)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2)
    {ι : Type*} (π : Ω → ι)
    (hpart : ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔ π p.1 ≠ π p.2) :
    d < density (missingFlowEndpoint W q hq hq0 hsupply) :=
  lt_of_le_of_ne (hW.forward_missing_flow_endpoint_density_ge hd hgap q hq hq0 hmass hsupply hqs)
    (hW.missing_flow_endpoint_density_ne_of_partition_support hgap q hq hq0 hsupply
      (hW.missing_flow_energy_nonnegative hd hgap q hq hq0 hqs) π hpart).symm
theorem FullStationaryClass.reverse_missing_flow_endpoint_density_lt_of_partition_support
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hmass : 0 < ∫ p, q p ∂μ.prod μ)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2)
    {ι : Type*} (π : Ω → ι)
    (hpart : ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔ π p.1 ≠ π p.2) :
    density (missingFlowEndpoint W q hq hq0 hsupply) < d :=
  lt_of_le_of_ne (hW.reverse_missing_flow_endpoint_density_le hd hgap q hq hq0 hmass hsupply hqs)
    (hW.missing_flow_endpoint_density_ne_of_partition_support hgap q hq hq0 hsupply
      (hW.reverse_missing_flow_energy_nonnegative hd hgap q hq hq0 hqs) π hpart)
end Erdos1017.CappedModel
end
end
-- SelectedMissingFlowConstruction
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
namespace SelectedHighLowStructure
variable {W : Model Ω μ} {m : ℝ}
def forwardFlow (S : SelectedHighLowStructure W m) : Ω × Ω → ℝ :=
  MissingFlow.normalizedDensity μ (MissingFlow.forwardRelation
    (actualZeroRelation W m S.ρ) (adjacencyOperator W (Lp.const 2 μ (1 : ℝ))))
def reverseFlow (S : SelectedHighLowStructure W m) : Ω × Ω → ℝ :=
  MissingFlow.normalizedDensity μ (MissingFlow.reverseRelation
    (actualZeroRelation W m S.ρ) (adjacencyOperator W (Lp.const 2 μ (1 : ℝ))))
theorem measurable_oriented_relations (S : SelectedHighLowStructure W m) :
    MeasurableSet (MissingFlow.forwardRelation (actualZeroRelation W m S.ρ)
      (adjacencyOperator W (Lp.const 2 μ (1 : ℝ)))) ∧
    MeasurableSet (MissingFlow.reverseRelation (actualZeroRelation W m S.ρ)
      (adjacencyOperator W (Lp.const 2 μ (1 : ℝ)))) :=
  MissingFlow.measurableSet_oriented_relations _
    (measurableSet_actualZeroRelation W m S.ρ S.hρ) _ (Lp.stronglyMeasurable _).measurable
theorem integrable_flows (S : SelectedHighLowStructure W m) :
    Integrable S.forwardFlow (μ.prod μ) ∧ Integrable S.reverseFlow (μ.prod μ) :=
  ⟨MissingFlow.integrable_normalizedDensity _ S.measurable_oriented_relations.1,
    MissingFlow.integrable_normalizedDensity _ S.measurable_oriented_relations.2⟩
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem flows_nonnegative (S : SelectedHighLowStructure W m) (p : Ω × Ω) :
    0 ≤ S.forwardFlow p ∧ 0 ≤ S.reverseFlow p :=
  ⟨MissingFlow.normalizedDensity_nonneg _ p, MissingFlow.normalizedDensity_nonneg _ p⟩
theorem forward_supply (S : SelectedHighLowStructure W m) :
    MissingFlow.supply μ S.forwardFlow =ᵐ[μ] S.L.indicator (fun _ => 1) := by
  classical
  rw [forwardFlow, MissingFlow.supply_normalizedDensity _ S.measurable_oriented_relations.1,
    S.hL]
  filter_upwards [MissingFlow.ae_positiveSources_forward_eq_low
    (actualZeroRelation W m S.ρ) (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x)
    S.hnoBoth] with x hx
  change (if x ∈ MissingFlow.positiveSources μ _ then (1 : ℝ) else 0) =
    (if x ∈ OrderedZeroRelation.lowClass μ _ _ then 1 else 0)
  rw [hx]
theorem reverse_supply (S : SelectedHighLowStructure W m) :
    MissingFlow.supply μ S.reverseFlow = S.H.indicator (fun _ => 1) := by
  rw [reverseFlow, MissingFlow.supply_normalizedDensity _ S.measurable_oriented_relations.2,
    MissingFlow.positiveSources_reverseRelation, ← S.hH]
theorem supply_le_one (S : SelectedHighLowStructure W m) (x : Ω) :
    MissingFlow.supply μ S.forwardFlow x ≤ 1 ∧ MissingFlow.supply μ S.reverseFlow x ≤ 1 :=
  ⟨MissingFlow.supply_normalizedDensity_le_one _ S.measurable_oriented_relations.1 x,
    MissingFlow.supply_normalizedDensity_le_one _ S.measurable_oriented_relations.2 x⟩
theorem integral_flows (S : SelectedHighLowStructure W m) :
    (∫ p, S.forwardFlow p ∂μ.prod μ) = μ.real S.L ∧
      (∫ p, S.reverseFlow p ∂μ.prod μ) = μ.real S.H := by
  constructor
  · rw [← (MissingFlow.integral_marginals S.integrable_flows.1).2,
      integral_congr_ae S.forward_supply,
      integral_indicator S.hpartition.2.1, setIntegral_const]
    simp
  · rw [← (MissingFlow.integral_marginals S.integrable_flows.2).2,
      S.reverse_supply, integral_indicator S.hpartition.1, setIntegral_const]
    simp
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem forward_support (S : SelectedHighLowStructure W m) :
    ∀ᵐ p ∂μ.prod μ, S.forwardFlow p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
  filter_upwards [shiftedMoment_symm W m] with p hp hne
  have hmem : p ∈ MissingFlow.forwardRelation (actualZeroRelation W m S.ρ)
      (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) := by
    by_contra hn
    exact hne (MissingFlow.normalizedDensity_eq_zero_of_notMem _ _ hn)
  have hzero : shiftedMoment W m p.swap = 0 := hmem.1.1
  exact ⟨hp.symm.trans hzero, sub_pos.mpr hmem.2⟩
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverse_support (S : SelectedHighLowStructure W m) :
    ∀ᵐ p ∂μ.prod μ, S.reverseFlow p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
  apply Eventually.of_forall
  intro p hne
  have hmem : p ∈ MissingFlow.reverseRelation (actualZeroRelation W m S.ρ)
      (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) := by
    by_contra hn
    exact hne (MissingFlow.normalizedDensity_eq_zero_of_notMem _ _ hn)
  exact ⟨hmem.1.1, hmem.2⟩
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem forward_class_support (S : SelectedHighLowStructure W m) :
    ∀ᵐ p ∂μ.prod μ, S.forwardFlow p ≠ 0 →
      p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L := by
  filter_upwards [S.forward_support, S.hrelation] with p hs hr hne
  have hmem : p ∈ MissingFlow.forwardRelation (actualZeroRelation W m S.ρ)
      (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) := by
    by_contra hn
    exact hne (MissingFlow.normalizedDensity_eq_zero_of_notMem _ _ hn)
  have hZ : p ∈ actualZeroRelation W m S.ρ := ⟨(hs hne).1, hmem.1.2.symm⟩
  refine ⟨hZ, ?_⟩
  rcases hr hZ with h | h
  · exact ⟨h.1, h.2.1⟩
  · exact False.elim ((not_lt_of_ge hmem.2.le) h.2.2)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem reverse_class_support (S : SelectedHighLowStructure W m) :
    ∀ᵐ p ∂μ.prod μ, S.reverseFlow p ≠ 0 →
      p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.L ∧ p.2 ∈ S.H := by
  filter_upwards [S.hrelation] with p hr hne
  have hmem : p ∈ MissingFlow.reverseRelation (actualZeroRelation W m S.ρ)
      (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) := by
    by_contra hn
    exact hne (MissingFlow.normalizedDensity_eq_zero_of_notMem _ _ hn)
  refine ⟨hmem.1, ?_⟩
  rcases hr hmem.1 with h | h
  · exact False.elim ((not_lt_of_ge hmem.2.le) h.2.2)
  · exact ⟨h.2.1, h.1⟩
theorem direction_properties (S : SelectedHighLowStructure W m) :
    (Integrable (MissingFlow.direction μ S.forwardFlow) μ ∧
      (∫ x, MissingFlow.direction μ S.forwardFlow x ∂μ) = 0 ∧
      ∀ᵐ x ∂μ, -1 ≤ MissingFlow.direction μ S.forwardFlow x) ∧
    (Integrable (MissingFlow.direction μ S.reverseFlow) μ ∧
      (∫ x, MissingFlow.direction μ S.reverseFlow x ∂μ) = 0 ∧
      ∀ᵐ x ∂μ, -1 ≤ MissingFlow.direction μ S.reverseFlow x) :=
  ⟨MissingFlow.normalized_direction_properties _ S.measurable_oriented_relations.1,
    MissingFlow.normalized_direction_properties _ S.measurable_oriented_relations.2⟩
theorem endpoints_remove_sources (S : SelectedHighLowStructure W m) :
    (∀ᵐ x ∂μ, x ∈ S.L → 1 + MissingFlow.direction μ S.forwardFlow x = 0) ∧
    (∀ᵐ x ∂μ, x ∈ S.H → 1 + MissingFlow.direction μ S.reverseFlow x = 0) := by
  rw [S.hL, S.hH]
  exact MissingFlow.ae_oriented_endpoints_remove_sources _
    (measurableSet_actualZeroRelation W m S.ρ S.hρ) _ (Lp.stronglyMeasurable _).measurable
    (actualZeroRelation_symm W m S.ρ) S.hdegreeNe S.hnoBoth
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem energies_nonnegative (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ S.forwardFlow) ∧
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ S.reverseFlow) :=
  ⟨hW.missing_flow_energy_nonnegative hd hgap S.forwardFlow S.integrable_flows.1
      (Eventually.of_forall (fun p => (S.flows_nonnegative p).1)) S.forward_support,
    hW.reverse_missing_flow_energy_nonnegative hd hgap S.reverseFlow S.integrable_flows.2
      (Eventually.of_forall (fun p => (S.flows_nonnegative p).2)) S.reverse_support⟩
end SelectedHighLowStructure
end Erdos1017.CappedModel
end
end
