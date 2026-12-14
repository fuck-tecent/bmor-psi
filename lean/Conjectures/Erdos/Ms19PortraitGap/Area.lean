import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Tactic

/-!
The area inequality for a quadratic push-forward. Work on one measurable
half-plane and use the change of variables twice, once for each sheet.
-/
noncomputable section

namespace Portrait.Area

open MeasureTheory Set Filter Topology Metric

def half : Set ℂ := {z | 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)}

lemma meas_half : MeasurableSet half :=
  (measurableSet_lt (measurable_const (a := (0 : ℝ))) Complex.measurable_re).union
    ((measurableSet_eq_fun Complex.measurable_re (measurable_const (a := (0 : ℝ)))).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) Complex.measurable_im))

lemma half_alt {z : ℂ} (h : z ≠ 0) : z ∈ half ∨ -z ∈ half := by
  simp only [half,mem_ofPred_eq,Complex.neg_re,Complex.neg_im]
  have : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! e
    exact h (Complex.ext e.1 e.2)
  grind

lemma half_neg {z : ℂ} (h : z ∈ half) : -z ∉ half := by
  simp only [half,mem_ofPred_eq,Complex.neg_re,Complex.neg_im] at *
  grind

def quad (c z : ℂ) : ℂ := z^2+c

lemma half_inj (c : ℂ) : InjOn (quad c) half := by
  intro x hx y hy h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel h) with r | r
  · exact r
  · exact (half_neg hy (r ▸ hx)).elim

lemma det_mul (a : ℂ) : |(a • (1 : ℂ →L[ℝ] ℂ)).det| = ‖a‖^2 := by
  change |LinearMap.det (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap| = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq,← abs_of_nonneg (Complex.normSq_nonneg a)]
  congr 1
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,
    Complex.normSq_apply]

lemma real_deriv {f : ℂ → ℂ} {a x : ℂ} (h : HasDerivAt f a x) :
    HasFDerivAt f (a • (1 : ℂ →L[ℝ] ℂ)) x := by
  simpa only [Complex.restrictScalars_toSpanSingleton] using
    h.hasFDerivAt.restrictScalars ℝ

lemma quad_deriv (c x : ℂ) :
    HasFDerivAt (quad c) ((2*x) • (1 : ℂ →L[ℝ] ℂ)) x := by
  apply real_deriv
  unfold quad
  simpa using (((hasDerivAt_id' x).pow 2).add_const c)

lemma neg_deriv (x : ℂ) : HasFDerivAt (fun z : ℂ => -z) ((-1 : ℂ) • (1 : ℂ →L[ℝ] ℂ)) x :=
  real_deriv (hasDerivAt_id' x).neg

lemma half_surj (c : ℂ) {s : Set ℂ} :
    quad c '' (half ∩ quad c ⁻¹' s) =ᵐ[volume] s := by
  have ha : ∀ᵐ w : ℂ, w ≠ c := by
    rw [ae_iff]
    simp
  filter_upwards [ha] with w hw
  refine ⟨fun ⟨z,hz,h⟩ => h ▸ hz.2, fun h => ?_⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (w-c) (n := 2) (by decide)
  have hz0 : z ≠ 0 := by
    intro e
    apply hw
    apply sub_eq_zero.mp
    simp [← hz,e]
  have e : quad c z = w := by simp [quad,hz]
  have f : quad c (-z) = w := by simp [quad,hz]
  rcases half_alt hz0 with a|a
  · exact ⟨z, ⟨a,show quad c z ∈ s from e.symm ▸ h⟩,e⟩
  · exact ⟨-z,⟨a,show quad c (-z) ∈ s from f.symm ▸ h⟩,f⟩

lemma integral_le {c : ℂ} {s t : Set ℂ} (hs : MeasurableSet s)
    (sub : quad c ⁻¹' s ⊆ t) (Q : ℂ → ℝ)
    (hQ : ∀ x, 0 ≤ Q x) (hi : IntegrableOn Q s) (hj : IntegrableOn Q t)
    (ineq : ∀ z, z ∈ half → quad c z ∈ s →
      ‖2*z‖^2 * Q (quad c z) ≤ Q z + Q (-z)) :
    (∫ z in s, Q z) ≤ ∫ z in t, Q z := by
  let A := half ∩ quad c ⁻¹' s
  let N := fun x : ℂ => -x
  have ma : MeasurableSet A :=
    meas_half.inter (hs.preimage (show Continuous (quad c) by unfold quad; fun_prop).measurable)
  have nj : InjOn N A := neg_injective.injOn
  have nb : N '' A = N ⁻¹' A := by ext x; simp [N]
  have mb : MeasurableSet (N '' A) := nb.symm ▸ ma.preimage measurable_neg
  have dis : Disjoint A (N '' A) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨z,hz,rfl⟩
    exact half_neg hz.1 hx.1
  have st : A ∪ (N '' A) ⊆ t := by
    rintro x (h|⟨z,h,rfl⟩)
    · exact sub h.2
    · apply sub
      show quad c (-z) ∈ s
      rw [show quad c (-z) = quad c z by simp [quad]]
      exact h.2
  have iA := hj.mono_set (subset_union_left.trans st)
  have iB := hj.mono_set (subset_union_right.trans st)
  have nder : ∀ x ∈ A, HasFDerivWithinAt N ((-1 : ℂ) • (1 : ℂ →L[ℝ] ℂ)) A x :=
    fun x _ => (neg_deriv x).hasFDerivWithinAt
  have qr : ∀ x ∈ A, HasFDerivWithinAt (quad c) ((2*x) • (1 : ℂ →L[ℝ] ℂ)) A x :=
    fun x _ => (quad_deriv c x).hasFDerivWithinAt
  have qi : InjOn (quad c) A := (half_inj c).mono inter_subset_left
  have hq : IntegrableOn Q (quad c '' A) := by
    unfold IntegrableOn
    rw [Measure.restrict_congr_set (half_surj c)]
    exact hi
  have il := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ma qr qi Q).mp hq
  have ir := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ma nder nj Q).mp iB
  apply le_trans _ (setIntegral_mono_set hj (Eventually.of_forall hQ)
      (Eventually.of_forall fun x h => st h))
  rw [setIntegral_union dis mb iA iB,
    integral_image_eq_integral_abs_det_fderiv_smul volume ma nder nj Q,← integral_add iA ir,
    ← setIntegral_congr_set (f := Q) (half_surj c (s := s)),
    integral_image_eq_integral_abs_det_fderiv_smul volume ma qr qi Q]
  refine setIntegral_mono_on il (iA.add ir) ma ?_
  intro x hx
  simp only [det_mul, norm_neg, norm_one, one_pow, smul_eq_mul, one_mul]
  exact ineq x hx.1 hx.2

end Portrait.Area

end
