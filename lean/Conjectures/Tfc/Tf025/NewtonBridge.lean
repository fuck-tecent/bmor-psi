import Conjectures.Tfc.Tf024
import Mathlib

/- Newton formulas adapted from Conjectures.Tfc.Tf007 in Goldbach Proofs
   (epiclolia, 2c9ef9c4c, Apache-2.0), based on the original TFC 4.32.1
   source at 243c7a8980cd5688cb28803d8a461ec88d290945. Tf024 already supplies
   the radial, polar and angular results via Tf039. In the convolution step
   the omitted single radius has measure zero, so the off-shell law suffices.
   Only the scalar derivatives and tail estimates needed below are retained. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace TfcTf000.NewtonHarmonic

private def realInnerMap (N : ℕ) : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  innerSL ℝ

def normPowerGradient (N : ℕ) (p : ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x

def normPowerHessian (N : ℕ) (p : ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  (p * ‖x‖ ^ (p - 2)) • (realInnerMap N) +
    ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x).smulRight (innerSL ℝ x)

theorem normPower_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖ ^ p) (normPowerGradient N p x) x := by
  unfold normPowerGradient
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p / 2) (Or.inl (by simp [hx])) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

theorem normPower_fderiv {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    fderiv ℝ (fun y : Space N => ‖y‖ ^ p) x = normPowerGradient N p x :=
  (normPower_hasFDerivAt hx).fderiv

theorem normPowerGradient_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x := by
  have hc : HasFDerivAt (fun y : Space N => p * ‖y‖ ^ (p - 2))
      ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x) x := by
    apply ((normPower_hasFDerivAt (p := p - 2) hx).const_mul p).congr_fderiv
    ext v
    simp only [normPowerGradient, smul_apply, smul_eq_mul]
    ring_nf
  have h := hc.smul
    (realInnerMap N).hasFDerivAt
  change HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x at h
  exact h

theorem normPower_fderiv_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => ‖y‖ ^ p)) (normPowerHessian N p x) x := by
  apply (normPowerGradient_hasFDerivAt hx).congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := by
    exact isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  exact normPower_fderiv hy

theorem normPower_iteratedFDeriv_two {N : ℕ} {p : ℝ} {x : Space N}
    (hx : x ≠ 0) (v w : Space N) :
    iteratedFDeriv ℝ 2 (fun y : Space N => ‖y‖ ^ p) x ![v, w] =
      p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
        p * (p - 2) * ‖x‖ ^ (p - 4) * (⟪x, v⟫ * ⟪x, w⟫) := by
  rw [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt hx).fderiv]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    normPowerHessian, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  change p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
      (p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, v⟫) * ⟪x, w⟫ = _
  ring

theorem laplacian_normPower {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    Δ (fun y : Space N => ‖y‖ ^ p) x = p * (p + (N : ℝ) - 2) * ‖x‖ ^ (p - 2) := by
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hdiag : ∀ i : Fin N, ⟪b i, b i⟫ = (1 : ℝ) := by
    intro i
    simpa only [ite_true] using (orthonormal_iff_ite.mp b.orthonormal i i)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [normPower_iteratedFDeriv_two hx, hdiag, mul_one, ← sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, b.sum_sq_inner_left]
  have hp : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring
  calc
    (N : ℝ) * (p * ‖x‖ ^ (p - 2)) +
        p * (p - 2) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 =
      (N : ℝ) * p * ‖x‖ ^ (p - 2) +
        p * (p - 2) * (‖x‖ ^ (p - 4) * ‖x‖ ^ 2) := by ring
    _ = (N : ℝ) * p * ‖x‖ ^ (p - 2) + p * (p - 2) * ‖x‖ ^ (p - 2) := by rw [hp]
    _ = _ := by ring

theorem normPower_contDiffAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Space N => ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

theorem newtonPower_harmonicAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (fun y : Space N => ‖y‖ ^ (2 - (N : ℝ))) x := by
  refine ⟨normPower_contDiffAt hx, ?_⟩
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  simp only [laplacian_normPower hy, sub_add_cancel, sub_self, mul_zero, zero_mul,
    Pi.zero_apply]

theorem rieszKernel_harmonicAt {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (rieszKernel N 2) x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have h := (newtonPower_harmonicAt hx).const_smul (c := rieszConstant N 2)
  change HarmonicAt (fun y : Space N => rieszConstant N 2 * ‖y‖ ^ (2 - (N : ℝ))) x at h
  rw [rieszKernel_eq_norm_rpow hNr]
  exact h

end TfcTf000.NewtonHarmonic
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian Metric
open scoped Topology Convolution

namespace TfcTf000.NewtonShellHarmonic

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

private def angularAverage {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : ℝ) (g : Space N → F) (x : Space N) : F :=
  ∫ θ : UnitSphere N, g (x - s • θ.1) ∂angularMeasure N

private theorem angular_row_integrable {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Space N → F}
    (hg : Continuous g) (s : ℝ) (x : Space N) :
    Integrable (fun θ : UnitSphere N => g (x - s • θ.1)) (angularMeasure N) := by
  have hz : Continuous (fun θ : UnitSphere N => x - s • θ.1) :=
    continuous_const.sub (continuous_subtype_val.const_smul s)
  exact (hg.comp hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem angularAverage_hasFDerivAt {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Space N → F} (hcg : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (s : ℝ) (x : Space N) :
    HasFDerivAt (angularAverage s g)
      (∫ θ : UnitSphere N, fderiv ℝ g (x - s • θ.1) ∂angularMeasure N) x := by
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hcg.fderiv ℝ).exists_bound_of_continuous hD
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := univ) (bound := fun _ : UnitSphere N => C)
    (F := fun x θ => g (x - s • θ.1))
    (F' := fun x θ => fderiv ℝ g (x - s • θ.1)) (by simp)
  · exact Eventually.of_forall (fun y => (angular_row_integrable hg.continuous s y).aestronglyMeasurable)
  · exact angular_row_integrable hg.continuous s x
  · exact (angular_row_integrable hD s x).aestronglyMeasurable
  · exact Eventually.of_forall (fun θ y _ => hC (y - s • θ.1))
  · exact integrable_const C
  · apply Eventually.of_forall
    intro θ y _
    have h := ((hg.differentiable one_ne_zero) (y - s • θ.1)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (s • θ.1))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h

private theorem angularAverage_contDiff {N : ℕ} {g : Space N → ℝ}
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ 2 g) (s : ℝ) :
    ContDiff ℝ 2 (angularAverage s g) := by
  let shift : UnitSphere N → Space N := fun θ => s • θ.1
  have hshift : Measurable shift := (continuous_subtype_val.const_smul s).measurable
  let μ : Measure (Space N) := (angularMeasure N).map shift
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map (angularMeasure N) shift
  have hf : LocallyIntegrable (fun _ : Space N => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).locallyIntegrable
  have hc := hcg.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hg
  have heq : ((fun _ : Space N => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) =
      angularAverage s g := by
    funext x
    unfold convolution angularAverage
    simp only [ContinuousLinearMap.lsmul_apply, one_smul]
    exact integral_map_of_stronglyMeasurable hshift
      ((hg.continuous.comp (continuous_const.sub continuous_id)).stronglyMeasurable)
  rw [heq] at hc
  exact hc

private theorem angularAverage_laplacian {N : ℕ} {g : Space N → ℝ}
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ 2 g) (s : ℝ) (x : Space N) :
    Δ (angularAverage s g) x =
      ∫ θ : UnitSphere N, Δ g (x - s • θ.1) ∂angularMeasure N := by
  classical
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hDg.continuous_fderiv one_ne_zero
  have hint : Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1)) (angularMeasure N) :=
    angular_row_integrable hD2 s x
  have hfirst : ∀ y : Space N, fderiv ℝ (angularAverage s g) y =
      ∫ θ : UnitSphere N, fderiv ℝ g (y - s • θ.1) ∂angularMeasure N :=
    fun y => (angularAverage_hasFDerivAt hcg hg1 s y).fderiv
  have hsecond : HasFDerivAt (fderiv ℝ (angularAverage s g))
      (∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) ∂angularMeasure N) x := by
    apply (angularAverage_hasFDerivAt (hcg.fderiv ℝ) hDg s x).congr_of_eventuallyEq
    exact Eventually.of_forall hfirst
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hint1 : ∀ i : Fin N, Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i))
      (angularMeasure N) := fun i =>
    (ContinuousLinearMap.apply ℝ (Space N →L[ℝ] ℝ) (b i)).integrable_comp hint
  have hint2 : ∀ i : Fin N, Integrable
      (fun θ : UnitSphere N => fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i) (b i))
      (angularMeasure N) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hint1 i)
  have happly : ∀ i : Fin N,
      (∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) ∂angularMeasure N) (b i) (b i) =
        ∫ θ : UnitSphere N, fderiv ℝ (fderiv ℝ g) (x - s • θ.1) (b i) (b i)
          ∂angularMeasure N := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint (b i),
      ContinuousLinearMap.integral_apply (hint1 i) (b i)]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (angularAverage s g) b]
  simp only [iteratedFDeriv_two_apply, hsecond.fderiv, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, happly]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint2 i)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem exists_compact_kernel_extension {N : ℕ} (hN : 3 ≤ N)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ g : Space N → ℝ, HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      ∀ z : Space N, a < ‖z‖ → ‖z‖ < b → g z = rieszKernel N 2 z := by
  have hb : 0 < b := ha.trans hab
  let inner : ContDiffBump (0 : Space N) :=
    ⟨a / 2, a, by positivity, by linarith⟩
  let outer : ContDiffBump (0 : Space N) :=
    ⟨b, b + 1, hb, by linarith⟩
  let g : Space N → ℝ := fun z => outer z * ((1 - inner z) * rieszKernel N 2 z)
  refine ⟨g, outer.hasCompactSupport.mul_right, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Space N => (0 : ℝ)) 0).congr_of_eventuallyEq
      filter_upwards [inner.eventuallyEq_one] with y hy
      change inner y = 1 at hy
      simp only [g, hy, sub_self, zero_mul, mul_zero]
    · exact outer.contDiffAt.mul
        ((contDiffAt_const.sub inner.contDiffAt).mul (rieszKernel_harmonicAt hN hz).1)
  · intro z hza hzb
    have ho : outer z = 1 := outer.one_of_mem_closedBall (by
      change z ∈ closedBall (0 : Space N) b
      simpa only [mem_closedBall, dist_zero_right] using hzb.le)
    have hi : inner z = 0 := inner.zero_of_le_dist (by
      change a ≤ dist z (0 : Space N)
      simpa only [dist_zero_right] using hza.le)
    simp only [g, ho, hi, sub_zero, one_mul]

private theorem exists_local_kernel_extension {N : ℕ} (hN : 3 ≤ N)
    {x₀ : Space N} {s : ℝ} (hs : 0 < s) (hxs : ‖x₀‖ ≠ s) :
    ∃ δ > 0, ∃ g : Space N → ℝ, HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      ∀ x ∈ ball x₀ δ, ∀ θ : UnitSphere N,
        x - s • θ.1 ≠ 0 ∧ g =ᶠ[𝓝 (x - s • θ.1)] rieszKernel N 2 := by
  let d : ℝ := |‖x₀‖ - s|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxs)
  let δ : ℝ := d / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdδ : d = 4 * δ := by dsimp [δ]; ring
  let R : ℝ := ‖x₀‖ + s + δ + 1
  have hδR : δ < R := by dsimp [R]; linarith [norm_nonneg x₀]
  obtain ⟨g, hcg, hg, hga⟩ := exists_compact_kernel_extension hN hδ hδR
  refine ⟨δ, hδ, g, hcg, hg, ?_⟩
  intro x hx θ
  have hxδ : ‖x - x₀‖ < δ := mem_ball_iff_norm.mp hx
  have hnθ : ‖s • θ.1‖ = s := norm_positive_smul_sphere θ hs
  have hgap : d ≤ ‖x₀ - s • θ.1‖ := by
    simpa only [d, hnθ] using (abs_norm_sub_norm_le x₀ (s • θ.1))
  have htriangle : ‖x₀ - s • θ.1‖ ≤ ‖x - x₀‖ + ‖x - s • θ.1‖ := by
    calc
      ‖x₀ - s • θ.1‖ = ‖(x₀ - x) + (x - s • θ.1)‖ := by congr 1; abel
      _ ≤ ‖x₀ - x‖ + ‖x - s • θ.1‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + ‖x - s • θ.1‖ := by rw [norm_sub_rev x₀ x]
  have hlo : δ < ‖x - s • θ.1‖ := by linarith
  have hxnorm : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
    calc
      ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
  have hupper : ‖x - s • θ.1‖ ≤ ‖x‖ + s := by
    simpa only [hnθ] using (norm_sub_le x (s • θ.1))
  have hhi : ‖x - s • θ.1‖ < R := by dsimp [R]; linarith
  refine ⟨norm_pos_iff.mp (hδ.trans hlo), ?_⟩
  have hlon : ∀ᶠ z : Space N in 𝓝 (x - s • θ.1), δ < ‖z‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hlo
  have hhin : ∀ᶠ z : Space N in 𝓝 (x - s • θ.1), ‖z‖ < R :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hhi
  filter_upwards [hlon, hhin] with z hzl hzh
  exact hga z hzl hzh

theorem kernelShell_harmonicAt {N : ℕ} (hN : 3 ≤ N) {x : Space N} {s : ℝ}
    (hs : 0 < s) (hxs : ‖x‖ ≠ s) : HarmonicAt (fun y : Space N => kernelShell N y s) x := by
  obtain ⟨δ, hδ, g, hcg, hg, hlocal⟩ := exists_local_kernel_extension hN hs hxs
  have heq : (fun y : Space N => kernelShell N y s) =ᶠ[𝓝 x] angularAverage s g := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    unfold kernelShell angularAverage
    apply integral_congr_ae
    exact Eventually.of_forall (fun θ => (hlocal y hy θ).2.eq_of_nhds.symm)
  have hzero : Δ (angularAverage s g) =ᶠ[𝓝 x] 0 := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    rw [angularAverage_laplacian hcg hg s y]
    change (∫ θ : UnitSphere N, Δ g (y - s • θ.1) ∂angularMeasure N) = 0
    calc
      _ = ∫ _ : UnitSphere N, (0 : ℝ) ∂angularMeasure N := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro θ
        obtain ⟨hne, hsame⟩ := hlocal y hy θ
        have hh : HarmonicAt g (y - s • θ.1) :=
          (harmonicAt_congr_nhds hsame).mpr (rieszKernel_harmonicAt hN hne)
        exact hh.2.eq_of_nhds
      _ = 0 := by simp only [integral_zero]
  exact (harmonicAt_congr_nhds heq).mpr ⟨(angularAverage_contDiff hcg hg s).contDiffAt, hzero⟩

end TfcTf000.NewtonShellHarmonic
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonRadialHarmonic

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular TfcTf000.NewtonShellHarmonic

private def radialGradient (N : ℕ) (w : ℝ → ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  deriv w ‖x‖ • normPowerGradient N 1 x

private def radialHessian (N : ℕ) (w : ℝ → ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  deriv w ‖x‖ • normPowerHessian N 1 x +
    (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x).smulRight (normPowerGradient N 1 x)

private theorem norm_hasFDerivAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖) (normPowerGradient N 1 x) x := by
  simpa only [Real.rpow_one] using (normPower_hasFDerivAt (p := 1) hx)

private theorem radial_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : DifferentiableAt ℝ w ‖x‖) :
    HasFDerivAt (fun y : Space N => w ‖y‖) (radialGradient N w x) x := by
  simpa only [Function.comp_def, radialGradient] using
    (hw.hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx))

private theorem radial_fderiv_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => w ‖y‖)) (radialHessian N w x) x := by
  have hwd : ContDiffAt ℝ 1 (deriv w) ‖x‖ := hw.derivWithin (by norm_num)
  have ha : HasFDerivAt (fun y : Space N => deriv w ‖y‖)
      (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x) x := by
    simpa only [Function.comp_def] using
      (hwd.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx)
  have h := ha.smul (normPowerGradient_hasFDerivAt (p := 1) hx)
  change HasFDerivAt (radialGradient N w) (radialHessian N w x) x at h
  apply h.congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  have hnormcont : ContinuousAt (fun y : Space N => ‖y‖) x := continuous_norm.continuousAt
  have hwnear : ∀ᶠ y : Space N in 𝓝 x, ContDiffAt ℝ 2 w ‖y‖ :=
    hnormcont.eventually (hw.eventually (by simp))
  filter_upwards [hne, hwnear] with y hy hwy
  exact (radial_hasFDerivAt hy (hwy.differentiableAt two_ne_zero)).fderiv

private theorem radial_laplacian {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    Δ (fun y : Space N => w ‖y‖) x =
      deriv (deriv w) ‖x‖ + ((N : ℝ) - 1) / ‖x‖ * deriv w ‖x‖ := by
  classical
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hG : ∀ v : Space N, normPowerGradient N 1 x v = ‖x‖⁻¹ * ⟪x, v⟫ := by
    intro v
    change (1 * ‖x‖ ^ ((1 : ℝ) - 2)) * ⟪x, v⟫ = _
    simp only [one_mul, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  have htraceG : (∑ i : Fin N, (normPowerGradient N 1 x (b i)) ^ 2) = (1 : ℝ) := by
    simp only [hG, mul_pow]
    rw [← Finset.mul_sum, b.sum_sq_inner_left, ← mul_pow, inv_mul_cancel₀ hnorm]
    norm_num
  have htraceH : (∑ i : Fin N, normPowerHessian N 1 x (b i) (b i)) =
      ((N : ℝ) - 1) * ‖x‖⁻¹ := by
    have h := laplacian_normPower (p := 1) hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b] at h
    simp only [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt (p := 1) hx).fderiv,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    simpa only [one_mul, show (1 : ℝ) + (N : ℝ) - 2 = (N : ℝ) - 1 by ring,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using h
  have hdiag : ∀ i : Fin N, radialHessian N w x (b i) (b i) =
      deriv w ‖x‖ * normPowerHessian N 1 x (b i) (b i) +
        deriv (deriv w) ‖x‖ * (normPowerGradient N 1 x (b i)) ^ 2 := by
    intro i
    simp only [radialHessian, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, (radial_fderiv_hasFDerivAt hx hw).fderiv,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htraceH, htraceG]
  simp only [div_eq_mul_inv, mul_one]
  ring

def shellProfile {N : ℕ} (s : ℝ) (θ : UnitSphere N) (r : ℝ) : ℝ :=
  kernelShell N (r • θ.1) s

theorem kernelShell_eq_shellProfile {N : ℕ} (hN : 3 ≤ N) (s : ℝ)
    (θ : UnitSphere N) (x : Space N) :
    kernelShell N x s = shellProfile s θ ‖x‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  change kernelShell N x s = kernelShell N (‖x‖ • θ.1) s
  apply kernelShell_eq_of_norm_eq hN (s := s)
  simp only [norm_smul, Real.norm_eq_abs, abs_norm, hθ, mul_one]

theorem shellProfile_contDiffAt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≠ s) (θ : UnitSphere N) :
    ContDiffAt ℝ 2 (shellProfile s θ) r := by
  have hx : ‖r • θ.1‖ ≠ s := by
    rw [norm_positive_smul_sphere θ hr]
    exact hrs
  have hspace : ContDiffAt ℝ 2 (fun x : Space N => kernelShell N x s) (r • θ.1) :=
    (kernelShell_harmonicAt hN hs hx).1
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • θ.1) r := by
    exact (contDiffAt_id : ContDiffAt ℝ 2 (fun t : ℝ => t) r).smul_const θ.1
  have hcomp := hspace.comp r hline
  change ContDiffAt ℝ 2 (shellProfile s θ) r at hcomp
  exact hcomp

theorem shellProfile_ode {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≠ s) (θ : UnitSphere N) :
    deriv (deriv (shellProfile s θ)) r + ((N : ℝ) - 1) / r * deriv (shellProfile s θ) r = 0 := by
  have hn : ‖r • θ.1‖ = r := norm_positive_smul_sphere θ hr
  have hx : r • θ.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have hxsh : ‖r • θ.1‖ ≠ s := by rw [hn]; exact hrs
  have hw : ContDiffAt ℝ 2 (shellProfile s θ) ‖r • θ.1‖ := by
    rw [hn]
    exact shellProfile_contDiffAt hN hs hr hrs θ
  have heq : (fun x : Space N => kernelShell N x s) = fun x => shellProfile s θ ‖x‖ :=
    funext (kernelShell_eq_shellProfile hN s θ)
  have h := (kernelShell_harmonicAt hN hs hxsh).2.eq_of_nhds
  rw [heq, radial_laplacian hx hw, hn] at h
  exact h

end TfcTf000.NewtonRadialHarmonic
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology

namespace TfcTf000.NewtonShellInterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonShellHarmonic TfcTf000.NewtonRadialHarmonic

private theorem flux_hasDerivAt_zero {n : ℕ} (hn : 0 < n) {w : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hw : ContDiffAt ℝ 2 w r)
    (hode : deriv (deriv w) r + (n : ℝ) / r * deriv w r = 0) :
    HasDerivAt (fun t : ℝ => t ^ n * deriv w t) 0 r := by
  have hwd : ContDiffAt ℝ 1 (deriv w) r := hw.derivWithin (by norm_num)
  have hp : r ^ n = r ^ (n - 1) * r := by
    calc
      r ^ n = r ^ ((n - 1) + 1) := by congr 1; omega
      _ = r ^ (n - 1) * r := pow_succ r (n - 1)
  have hode' : r * deriv (deriv w) r + (n : ℝ) * deriv w r = 0 := by
    calc
      _ = r * (deriv (deriv w) r + (n : ℝ) / r * deriv w r) := by
        field_simp [hr.ne'] <;> ring
      _ = 0 := by rw [hode, mul_zero]
  apply ((hasDerivAt_pow n r).mul (hwd.differentiableAt one_ne_zero).hasDerivAt).congr_deriv
  calc
    _ = r ^ (n - 1) * (r * deriv (deriv w) r + (n : ℝ) * deriv w r) := by
      rw [hp]
      ring
    _ = 0 := by rw [hode', mul_zero]

private theorem constant_of_radialODE {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {w : ℝ → ℝ} (hw0 : ContDiffAt ℝ 2 w 0)
    (hw : ∀ r ∈ Ioo (0 : ℝ) s, ContDiffAt ℝ 2 w r)
    (hode : ∀ r ∈ Ioo (0 : ℝ) s,
      deriv (deriv w) r + (n : ℝ) / r * deriv w r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) s, w r = w 0 := by
  let flux : ℝ → ℝ := fun r => r ^ n * deriv w r
  have hflux : ∀ r ∈ Ioo (0 : ℝ) s, HasDerivAt flux 0 r :=
    fun r hr => flux_hasDerivAt_zero hn hr.1 (hw r hr) (hode r hr)
  have hfDiff : DifferentiableOn ℝ flux (Ioo (0 : ℝ) s) :=
    fun r hr => (hflux r hr).differentiableAt.differentiableWithinAt
  have hfZero : (Ioo (0 : ℝ) s).EqOn (deriv flux) 0 :=
    fun r hr => (hflux r hr).deriv
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) s).isPreconnected hfDiff hfZero
  have hp0 : Tendsto (fun r : ℝ => r ^ n) (𝓝[>] 0) (𝓝 0) := by
    have hp : Continuous (fun r : ℝ => r ^ n) := by fun_prop
    simpa only [zero_pow hn.ne'] using
      (hp.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hwd0 : ContDiffAt ℝ 1 (deriv w) 0 := hw0.derivWithin (by norm_num)
  have hd0 : Tendsto (deriv w) (𝓝[>] 0) (𝓝 (deriv w 0)) :=
    hwd0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hflux0 : Tendsto flux (𝓝[>] 0) (𝓝 0) := by
    simpa only [flux, zero_mul] using hp0.mul hd0
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < s :=
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds hs)
  have hfluxA : flux =ᶠ[𝓝[>] 0] (fun _ => A) := by
    filter_upwards [hpos, hlt] with r hr hrs
    exact hA r ⟨hr, hrs⟩
  have hA0 : A = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) (𝓝[>] 0) (𝓝 A)).congr' hfluxA.symm) hflux0
  have hwZero : (Ioo (0 : ℝ) s).EqOn (deriv w) 0 := by
    intro r hr
    have h : r ^ n * deriv w r = 0 := (hA r hr).trans hA0
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n hr.1.ne')
  have hwDiff : DifferentiableOn ℝ w (Ioo (0 : ℝ) s) :=
    fun r hr => ((hw r hr).differentiableAt two_ne_zero).differentiableWithinAt
  obtain ⟨B, hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) s).isPreconnected hwDiff hwZero
  have hwB : w =ᶠ[𝓝[>] 0] (fun _ => B) := by
    filter_upwards [hpos, hlt] with r hr hrs
    exact hB r ⟨hr, hrs⟩
  have hB0 : B = w 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => B) (𝓝[>] 0) (𝓝 B)).congr' hwB.symm)
    (hw0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  intro r hr
  exact (hB r hr).trans hB0

theorem shellProfile_contDiffAt_zero {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) : ContDiffAt ℝ 2 (shellProfile s θ) 0 := by
  have hnot : ‖(0 : ℝ) • θ.1‖ ≠ s := by
    simpa only [zero_smul, norm_zero] using hs.ne
  have hspace : ContDiffAt ℝ 2 (fun x : Space N => kernelShell N x s) ((0 : ℝ) • θ.1) :=
    (kernelShell_harmonicAt hN hs hnot).1
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • θ.1) 0 := by
    exact (contDiffAt_id : ContDiffAt ℝ 2 (fun t : ℝ => t) 0).smul_const θ.1
  have hcomp := hspace.comp (0 : ℝ) hline
  change ContDiffAt ℝ 2 (shellProfile s θ) 0 at hcomp
  exact hcomp

theorem shellProfile_eq_origin_of_lt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s) (θ : UnitSphere N) :
    shellProfile s θ r = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hn : 0 < N - 1 := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hconst := constant_of_radialODE hn hs (shellProfile_contDiffAt_zero hN hs θ)
    (fun t ht => shellProfile_contDiffAt hN hs ht.1 (ne_of_lt ht.2) θ)
    (fun t ht => by rw [hcast]; exact shellProfile_ode hN hs ht.1 (ne_of_lt ht.2) θ)
    r ⟨hr, hrs⟩
  calc
    shellProfile s θ r = shellProfile s θ 0 := hconst
    _ = kernelShell N 0 s := by simp only [shellProfile, zero_smul]
    _ = _ := kernelShell_origin hN hs

theorem kernelShell_eq_origin_of_norm_lt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hxs : ‖x‖ < s) :
    kernelShell N x s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  by_cases hx : x = 0
  · subst x
    exact kernelShell_origin hN hs
  · let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    rw [kernelShell_eq_shellProfile hN s θ x]
    exact shellProfile_eq_origin_of_lt hN hs (norm_pos_iff.mpr hx) hxs θ

end TfcTf000.NewtonShellInterior
end

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonShellExterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadialHarmonic TfcTf000.NewtonShellInterior

private theorem displacement_norm_swap {N : ℕ} (r s : ℝ) (θ η : UnitSphere N) :
    ‖r • θ.1 - s • η.1‖ = ‖s • θ.1 - r • η.1‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hη : ‖η.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using η.2
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hθ, hη, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
  ring

theorem shellProfile_swap {N : ℕ} (hN : 3 ≤ N) (s r : ℝ) (θ : UnitSphere N) :
    shellProfile s θ r = shellProfile r θ s := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  unfold shellProfile kernelShell
  apply integral_congr_ae
  exact Eventually.of_forall (fun η => by
    change rieszKernel N 2 (r • θ.1 - s • η.1) = rieszKernel N 2 (s • θ.1 - r • η.1)
    simp only [rieszKernel_eq_norm_rpow hNr, displacement_norm_swap r s θ η])

theorem shellProfile_eq_origin_of_gt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hsr : s < r) (θ : UnitSphere N) :
    shellProfile s θ r = r ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rw [shellProfile_swap hN]
  exact shellProfile_eq_origin_of_lt hN (lt_trans hs hsr) hs hsr θ

theorem kernelShell_eq_origin_of_norm_gt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hsx : s < ‖x‖) :
    kernelShell N x s = ‖x‖ ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_trans hs hsx)
  let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  rw [kernelShell_eq_shellProfile hN s θ x]
  exact shellProfile_eq_origin_of_gt hN hs hsx θ

end TfcTf000.NewtonShellExterior
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonConvolution

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonShellInterior TfcTf000.NewtonShellExterior TfcTf000.SmallSetInteraction

theorem radialDensity_mass_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N)) :
    IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)) := by
  have hp := polar_average_integrable (by omega : 1 ≤ N) hrho
  have hs : IntegrableOn (fun s => (angularFactor N)⁻¹ * (s ^ (N - 1) *
      ∫ η : UnitSphere N, rho ‖s • η.1‖ ∂angularMeasure N)) (Ioi (0 : ℝ)) :=
    hp.const_mul (angularFactor N)⁻¹
  apply IntegrableOn.congr_fun hs _ measurableSet_Ioi
  intro s hsmem
  have hs0 : 0 < s := mem_Ioi.mp hsmem
  have hn : ∀ η : UnitSphere N, ‖s • η.1‖ = s :=
    fun η => norm_positive_smul_sphere η hs0
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  simp only [hn, integral_const, smul_eq_mul, angularMeasure_mass hN]
  rw [← Real.rpow_natCast, hcast]
  field_simp [(angularFactor_pos hN).ne'] <;> ring

theorem densityPotential_eq_radialPotential {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    {x : Space N} (hx : x ≠ 0)
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) x = radialPotential N rho ‖x‖ := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let g : ℝ → ℝ := fun s => s ^ (N - 1) * (kernelShell N x s * rho s)
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  have hgp := polar_average_integrable (by omega : 1 ≤ N) hrow
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply hgp.congr_fun _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ∀ η : UnitSphere N, ‖s • η.1‖ = s :=
      fun η => norm_positive_smul_sphere η hs0
    simp only [hn, integral_mul_const, g, kernelShell]
  have hunion : Ioc (0 : ℝ) r ∪ Ioi r = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · exact lt_trans hr hs
    · intro hs
      by_cases hsr : s ≤ r
      · exact Or.inl ⟨hs, hsr⟩
      · exact Or.inr (lt_of_not_ge hsr)
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro s hs ht
    exact (not_lt_of_ge hs.2) ht
  have hfarSub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set hfarSub)
  rw [hunion] at hsplit
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hnear : (∫ s in Ioc (0 : ℝ) r, g s) =
      (r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le, ← integral_const_mul, ← integral_div]
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only [g]
    rw [kernelShell_eq_origin_of_norm_gt hN hs.1 (x := x) hs.2, ← Real.rpow_natCast, hcast]
    ring
  have hfar : (∫ s in Ioi r, g s) = radialTail rho r / ((N : ℝ) - 2) := by
    rw [radialTail, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := lt_trans hr hs
    dsimp only [g]
    rw [kernelShell_eq_origin_of_norm_lt hN hs0 (x := x) hs]
    have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by rw [hcast]; ring
    have hpow : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      _ = (s ^ (N - 1) * s ^ (2 - (N : ℝ))) *
          (rho s / ((N : ℝ) - 2)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [densityPotential_eq_polar hN hrho hlocal]
  change (∫ s in Ioi (0 : ℝ), g s) = radialPotential N rho r
  rw [hsplit, hnear, hfar, radialPotential]
  ring

end TfcTf000.NewtonConvolution
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonDifferentiation

open TfcTf000.NewtonRadial TfcTf000.NewtonConvolution
open TfcTf000.NewtonRepresentation

private def newtonKernel (N : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 - (N : ℝ)) / ((N : ℝ) - 2)

private def newtonIntegral (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), newtonKernel N (max r s) * (s ^ ((N : ℝ) - 1) * rho s)

private theorem newtonKernel_hasDerivAt {N : ℕ} (hN : 3 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (newtonKernel N) (-r ^ (1 - (N : ℝ))) r := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have he : (2 - (N : ℝ)) - 1 = 1 - (N : ℝ) := by ring
  have hd := (Real.hasDerivAt_rpow_const (x := r) (p := 2 - (N : ℝ))
    (Or.inl hr.ne')).div_const ((N : ℝ) - 2)
  apply hd.congr_deriv
  rw [he]
  field_simp [(sub_pos.mpr hNr).ne']; ring

private theorem newtonKernel_nonneg {N : ℕ} (hN : 3 ≤ N)
    {r : ℝ} (hr : 0 < r) : 0 ≤ newtonKernel N r := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  exact div_nonneg (Real.rpow_nonneg hr.le _) (sub_pos.mpr hNr).le

private theorem newtonKernel_antitone {N : ℕ} (hN : 3 ≤ N)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    newtonKernel N t ≤ newtonKernel N r := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hp := Real.rpow_le_rpow_of_nonpos hr hrt (sub_nonpos.mpr hNr.le)
  exact div_le_div_of_nonneg_right hp (sub_pos.mpr hNr).le

private theorem newtonKernel_max_measurable (N : ℕ) (r : ℝ) :
    Measurable (fun s : ℝ => newtonKernel N (max r s)) := by
  unfold newtonKernel
  have hm : Measurable (fun s : ℝ => max r s) := measurable_const.max measurable_id
  exact (hm.pow (measurable_const (a := 2 - (N : ℝ)))).div (measurable_const (a := (N : ℝ) - 2))

private theorem newtonKernel_dist_le {N : ℕ} (hN : 3 ≤ N)
    {a t u : ℝ} (ha : 0 < a) (ht : a ≤ t) (hu : a ≤ u) :
    dist (newtonKernel N t) (newtonKernel N u) ≤
      a ^ (1 - (N : ℝ)) * dist t u := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hd : ∀ x ∈ Ici a,
      HasDerivWithinAt (newtonKernel N) (-x ^ (1 - (N : ℝ))) (Ici a) x := by
    intro x hx
    exact (newtonKernel_hasDerivAt hN (lt_of_lt_of_le ha hx)).hasDerivWithinAt
  have hb : ∀ x ∈ Ici a, ‖-x ^ (1 - (N : ℝ))‖ ≤ a ^ (1 - (N : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact Real.rpow_le_rpow_of_nonpos ha hx (sub_nonpos.mpr hNr)
  simpa only [dist_eq_norm] using
    (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hu ht

private theorem newtonIntegral_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s => newtonKernel N (max r s) *
      (s ^ ((N : ℝ) - 1) * rho s)) (Ioi (0 : ℝ)) := by
  have hmeas := (newtonKernel_max_measurable N r).aestronglyMeasurable.mul
    hmass.aestronglyMeasurable
  refine (hmass.norm.const_mul (newtonKernel N r)).mono' hmeas ?_
  exact Eventually.of_forall (fun s => by
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (newtonKernel_nonneg hN (lt_of_lt_of_le hr (le_max_left r s)))]
    exact mul_le_mul_of_nonneg_right
      (newtonKernel_antitone hN hr (le_max_left r s)) (norm_nonneg _))

private theorem newtonIntegral_eq_radialPotential {N : ℕ} (hN : 3 ≤ N)
    {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    newtonIntegral N rho r = radialPotential N rho r := by
  let g : ℝ → ℝ := fun s => newtonKernel N (max r s) * (s ^ ((N : ℝ) - 1) * rho s)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := newtonIntegral_integrable hN hmass hr
  have hunion : Ioc (0 : ℝ) r ∪ Ioi r = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · exact lt_trans hr hs
    · intro hs
      by_cases hsr : s ≤ r
      · exact Or.inl ⟨hs, hsr⟩
      · exact Or.inr (lt_of_not_ge hsr)
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro s hs ht
    exact (not_lt_of_ge hs.2) ht
  have hfarSub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set hfarSub)
  rw [hunion] at hsplit
  have hnear : (∫ s in Ioc (0 : ℝ) r, g s) =
      (r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le, ← integral_const_mul, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [g, newtonKernel]
    rw [max_eq_left hs.2]
    ring
  have hfar : (∫ s in Ioi r, g s) = radialTail rho r / ((N : ℝ) - 2) := by
    rw [radialTail, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := lt_trans hr hs
    dsimp only [g, newtonKernel]
    rw [max_eq_right hs.le]
    have he : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    have hp : s ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) = s := by
      rw [← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      _ = (s ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1)) *
          (rho s / ((N : ℝ) - 2)) := by ring
      _ = _ := by rw [hp]; ring
  change (∫ s in Ioi (0 : ℝ), g s) = radialPotential N rho r
  rw [hsplit, hnear, hfar, radialPotential]
  ring

private theorem newtonIntegral_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (newtonIntegral N rho) (radialSlope N rho r) r := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let w : ℝ → ℝ := fun s => s ^ ((N : ℝ) - 1) * rho s
  let a : ℝ := r / 2
  let M : ℝ := a ^ (1 - (N : ℝ))
  let F : ℝ → ℝ → ℝ := fun t s => newtonKernel N (max t s) * w s
  let F' : ℝ → ℝ := (Iio r).indicator (fun s => -r ^ (1 - (N : ℝ)) * w s)
  let B : ℝ → ℝ := fun s => M * ‖w s‖
  have hm : Integrable w μ := hmass
  have ha : 0 < a := half_pos hr
  have hM : 0 ≤ M := Real.rpow_nonneg ha.le _
  have hs : Ioi a ∈ 𝓝 r := Ioi_mem_nhds (by dsimp only [a]; linarith)
  have hFm : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall (fun t =>
      (newtonKernel_max_measurable N t).aestronglyMeasurable.mul hm.aestronglyMeasurable)
  have hFI : Integrable (F r) μ := newtonIntegral_integrable hN hmass hr
  have hF'm : AEStronglyMeasurable F' μ :=
    (hm.const_mul (-r ^ (1 - (N : ℝ)))).aestronglyMeasurable.indicator measurableSet_Iio
  have hBI : Integrable B μ := hm.norm.const_mul M
  have hLip : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs (B s)) (fun t => F t s) (Ioi a) := by
    apply Eventually.of_forall
    intro s
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht u hu
    have hq := newtonKernel_dist_le hN ha
      (le_trans ht.le (le_max_left t s)) (le_trans hu.le (le_max_left u s))
    have hmax : dist (max t s) (max u s) ≤ dist t u := by
      simpa only [id_eq, NNReal.coe_one, one_mul] using
        (LipschitzWith.id.max_const s).dist_le_mul t u
    have hB : 0 ≤ B s := mul_nonneg hM (norm_nonneg _)
    calc
      dist (F t s) (F u s) =
          dist (newtonKernel N (max t s)) (newtonKernel N (max u s)) * ‖w s‖ := by
        simp only [F, dist_eq_norm, ← sub_mul, norm_mul]
      _ ≤ (M * dist (max t s) (max u s)) * ‖w s‖ :=
        mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ ≤ (M * dist t u) * ‖w s‖ := by gcongr
      _ = (Real.nnabs (B s) : ℝ) * dist t u := by
        rw [Real.coe_nnabs, abs_of_nonneg hB]
        dsimp only [B]
        ring
  have hne : ∀ᵐ s ∂μ, s ≠ r := ae_restrict_of_ae ((volume : Measure ℝ).ae_ne r)
  have hD : ∀ᵐ s ∂μ, HasDerivAt (fun t => F t s) (F' s) r := by
    filter_upwards [hne] with s hsr
    rcases lt_or_gt_of_ne hsr with hsr | hrs
    · rw [show F' s = -r ^ (1 - (N : ℝ)) * w s by
        simp only [F', indicator_of_mem (mem_Iio.mpr hsr)]]
      apply ((newtonKernel_hasDerivAt hN hr).mul_const (w s)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hsr] with t ht
      dsimp only [F]
      rw [max_eq_left (mem_Ioi.mp ht).le]
    · have hn : s ∉ Iio r := not_lt_of_ge hrs.le
      rw [show F' s = 0 by simp only [F', Set.indicator_of_notMem hn]]
      apply (hasDerivAt_const r (newtonKernel N s * w s)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hrs] with t ht
      dsimp only [F]
      rw [max_eq_right (mem_Iio.mp ht).le]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := μ) (F := F) (F' := F') (bound := B) hs hFm hFI hF'm hLip hBI hD).2
  have hvalue : (∫ s, F' s ∂μ) = radialSlope N rho r := by
    change (∫ s in Ioi (0 : ℝ),
      (Iio r).indicator (fun s => -r ^ (1 - (N : ℝ)) * w s) s) = _
    rw [setIntegral_indicator measurableSet_Iio]
    have hint : Ioi (0 : ℝ) ∩ Iio r = Ioo (0 : ℝ) r := rfl
    rw [hint, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le]
    change -r ^ (1 - (N : ℝ)) * radialMass N rho r =
      -radialMass N rho r * r ^ (1 - (N : ℝ))
    ring
  change HasDerivAt (newtonIntegral N rho) (∫ s, F' s ∂μ) r at hd
  exact hd.congr_deriv hvalue

theorem radialPotential_hasDerivAt_of_mass {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialPotential N rho) (radialSlope N rho r) r := by
  apply (newtonIntegral_hasDerivAt hN hmass hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (newtonIntegral_eq_radialPotential hN hmass (mem_Ioi.mp ht)).symm

end TfcTf000.NewtonDifferentiation
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation
open TfcTf000.NewtonDifferentiation

theorem radialMass_tendsto_total {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (radialMass N rho) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  exact intervalIntegral_tendsto_integral_Ioi 0 hmass tendsto_id

private theorem scaled_tail_bounds {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) {r : ℝ} (hr : 0 < r) :
    0 ≤ r ^ ((N : ℝ) - 2) * radialTail rho r ∧
      r ^ ((N : ℝ) - 2) * radialTail rho r ≤
        ∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hnn : 0 ≤ radialTail rho r := setIntegral_nonneg measurableSet_Ioi
    (fun s hs => mul_nonneg (lt_trans hr hs).le (hpos s (lt_trans hr hs)))
  refine ⟨mul_nonneg (Real.rpow_nonneg hr.le _) hnn, ?_⟩
  rw [radialTail, ← integral_const_mul]
  apply setIntegral_mono_on ((htail.mono_set hsub).const_mul _) (hmass.mono_set hsub)
    measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := lt_trans hr hs
  have hp : r ^ ((N : ℝ) - 2) ≤ s ^ ((N : ℝ) - 2) :=
    Real.rpow_le_rpow hr.le hs.le (sub_nonneg.mpr hNr)
  have he : ((N : ℝ) - 2) + 1 = (N : ℝ) - 1 := by ring
  have hpow : s ^ ((N : ℝ) - 2) * s = s ^ ((N : ℝ) - 1) := by
    calc
      _ = s ^ ((N : ℝ) - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs0, he]
  calc
    _ ≤ s ^ ((N : ℝ) - 2) * (s * rho s) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg hs0.le (hpos s hs0))
    _ = _ := by rw [← mul_assoc, hpow]

theorem radialTail_scaled_tendsto_zero {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialTail rho r) atTop (𝓝 0) := by
  have hb : ∀ᶠ r : ℝ in atTop,
      0 ≤ r ^ ((N : ℝ) - 2) * radialTail rho r ∧
        r ^ ((N : ℝ) - 2) * radialTail rho r ≤
          ∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact scaled_tail_bounds hN hmass htail hpos hr
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
    (tendsto_integral_Ioi_zero (f := fun s => s ^ ((N : ℝ) - 1) * rho s) tendsto_id)

private theorem scaled_radialPotential_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    r ^ ((N : ℝ) - 2) * radialPotential N rho r =
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by
  have he : ((N : ℝ) - 2) + (2 - (N : ℝ)) = 0 := by ring
  have hp : r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, he, Real.rpow_zero]
  rw [radialPotential]
  calc
    _ = ((r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ))) * radialMass N rho r +
        r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by ring
    _ = _ := by rw [hp, one_mul]

theorem radialPotential_scaled_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialPotential N rho r) atTop
      (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
  have hlim : Tendsto (fun r =>
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2))
      atTop (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
    simpa only [add_zero] using
      ((radialMass_tendsto_total hmass).add
        (radialTail_scaled_tendsto_zero hN hmass htail hpos)).div_const ((N : ℝ) - 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaled_radialPotential_eq hr).symm

private theorem scaled_radialSlope_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    -r ^ ((N : ℝ) - 1) * radialSlope N rho r = radialMass N rho r := by
  have he : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
  have hp : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, he, Real.rpow_zero]
  rw [radialSlope]
  calc
    _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * radialMass N rho r := by ring
    _ = _ := by rw [hp, one_mul]

theorem radialPotential_flux_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => -r ^ ((N : ℝ) - 1) * deriv (radialPotential N rho) r) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  apply (radialMass_tendsto_total hmass).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(radialPotential_hasDerivAt_of_mass hN hmass hr).deriv, scaled_radialSlope_eq hr]

end TfcTf000.NewtonTail
end

noncomputable section

namespace TfcTf000.NewtonPohozaev

def radialJ (N : ℝ) (V w H K : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ N * (w r ^ 2 / 2 + H (V r)) - N * r ^ (N - 1) * w r * K (V r)

theorem radialJ_hasDerivAt {N x F Kp : ℝ} {V w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hx : 0 < x)
    (hV : HasDerivAt V (-w x) x)
    (hw : HasDerivAt w (F - (N - 1) * w x / x) x)
    (hH : HasDerivAt H F (V x)) (hK : HasDerivAt K Kp (V x))
    (hHK : H (V x) = F * K (V x)) :
    HasDerivAt (radialJ N V w H K)
      (N * x ^ (N - 1) * (w x) ^ 2 * (Kp - (N - 2) / (2 * N))) x := by
  have hn := Real.hasDerivAt_rpow_const (x := x) (p := N) (Or.inl hx.ne')
  have hn1 := Real.hasDerivAt_rpow_const (x := x) (p := N - 1) (Or.inl hx.ne')
  have h := (hn.mul (((hw.pow 2).div_const 2).add (hH.comp x hV))).sub
    (((hn1.const_mul N).mul hw).mul (hK.comp x hV))
  apply h.congr_deriv
  have hp : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hp1 : x ^ ((N - 1) - 1) = x ^ (N - 1) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq]
  norm_num only [Pi.pow_apply, Function.comp_apply]
  rw [hp, hp1, hHK]
  field_simp [hx.ne', hN]
  <;> ring

end TfcTf000.NewtonPohozaev
end
