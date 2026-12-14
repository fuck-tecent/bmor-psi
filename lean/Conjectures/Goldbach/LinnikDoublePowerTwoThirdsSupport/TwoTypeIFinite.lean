import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTypeIShift
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMinorKernel

/- TwoTypeIFinite -/
section

/-! Type I duality. Weight Cauchy-Schwarz by the absolute values of
the finite geometric sums. The two required integrals are then a
minor-arc kernel estimate and a detector estimate, respectively. -/
namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate
noncomputable section

private lemma typeI_integrable {A : Set ℝ} (ha : A ⊆ line) {f : ℝ → ℝ}
    (hf : Continuous f) : IntegrableOn f A :=
  hf.integrableOn_Icc.mono_set (ha.trans Set.Ioc_subset_Icc_self)

private lemma typeI_variance {A : Set ℝ} (ha : A ⊆ line) {v w : ℝ → ℝ}
    (hv : Continuous v) (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) :
    (∫ x in A, v x * w x)^2 ≤ (∫ x in A, v x^2 * w x) * (∫ x in A, w x) := by
  have h (t : ℝ) : 0 ≤ (∫ x in A, v x^2 * w x) * (t*t) +
      (2 * (∫ x in A, v x * w x)) * t + (∫ x in A, w x) := by
    have h1 := (typeI_integrable ha ((hv.pow 2).mul hw)).mul_const (t*t)
    have h2 := ((typeI_integrable ha (hv.mul hw)).const_mul 2).mul_const t
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add h1 h2]
    have h3 := h1.add h2
    simp only [Pi.add_def] at h3
    rw [← integral_add h3 (typeI_integrable ha hw)]
    refine integral_nonneg fun x => ?_
    exact (mul_nonneg (sq_nonneg (v x*t+1)) (hn x)).trans_eq (by ring)
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

private lemma typeI_pair {A : Set ℝ} (ha : A ⊆ line) (ham : MeasurableSet A)
    {f G : ℝ → ℂ} (hf : Continuous f) (hg : Continuous G)
    {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) {R : ℝ}
    (hle : ∀ x ∈ A, ‖G x‖ ≤ R * w x) :
    ‖∫ x in A, conj (f x) * G x‖^2 ≤
      R^2 * ((∫ x in A, ‖f x‖^2 * w x) * (∫ x in A, w x)) := by
  have hi := typeI_integrable ha (((Complex.continuous_conj.comp hf).mul hg).norm)
  have hm := (typeI_integrable ha (hf.norm.mul hw)).const_mul R
  have hu : ‖∫ x in A, conj (f x) * G x‖ ≤ R * (∫ x in A, ‖f x‖ * w x) := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi hm ham ?_)
    intro x hx
    simp only [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (hle x hx) (norm_nonneg _)).trans_eq (by ring)
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (typeI_variance ha hf.norm hw hn) (sq_nonneg _)

private lemma typeI_harmonic {D N : ℕ} (hd : 0 < D) (hle : D ≤ N) :
    (∑ d ∈ Icc 1 D, ((N/d:ℕ):ℝ)) ≤ (N:ℝ) * (2 * logScale N) := by
  have hm : (∑ d ∈ Icc 1 D, (d:ℝ)⁻¹) = (harmonic D:ℝ) := by
    simp [harmonic_eq_sum_Icc]
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (N:ℝ) * (d:ℝ)⁻¹ :=
      sum_le_sum fun _ _ => by rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    _ = (N:ℝ) * (harmonic D:ℝ) := by rw [← mul_sum, hm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log D).trans ?_) (by positivity)
      linarith only [log_le_logScale hd hle, one_le_logScale (hd.trans_le hle)]

private lemma typeI_cont (N d : ℕ) (u : ℝ) :
    Continuous (fun x : ℝ => ‖B (N/d) ((d:ℝ)*(x+u))‖) :=
  ((continuous_B (N/d)).comp (continuous_const.mul
    (continuous_id'.add continuous_const))).norm

private lemma typeI_kernel_sum {N D : ℕ} {A : Set ℝ} (ha : A ⊆ line)
    {f : ℝ → ℂ} (hf : Continuous f) {u C : ℝ} (hc : 0 ≤ C)
    (hD : D ≤ N) (hd : 0 < D) (hd' : (N:ℝ)^(0.51:ℝ) ≤ D)
    (hb : ∀ r Z : ℕ, 0 < r → 0 < Z → r*Z ≤ N →
      (∫ x in A, ‖f x‖^2 * ‖B Z ((r:ℝ)*(x+u))‖) ≤
        C * ((N:ℝ) * logScale N ^ 6 + (Z:ℝ)*(N:ℝ)^(0.51:ℝ))) :
    (∫ x in A, ‖f x‖^2 * (∑ d ∈ Icc 1 D, ‖B (N/d) ((d:ℝ)*(x+u))‖)) ≤
      C * (3 * N * (D:ℝ) * logScale N^6) := by
  have hL := one_le_logScale (hd.trans_le hD)
  have hl : logScale N ≤ logScale N ^ 6 := le_self_pow₀ hL (by decide)
  have hi (d : ℕ) (_ : d ∈ Icc 1 D) : IntegrableOn
      (fun x : ℝ => ‖f x‖^2 * ‖B (N/d) ((d:ℝ)*(x+u))‖) A :=
    typeI_integrable ha ((hf.norm.pow 2).mul (typeI_cont N d u))
  simp_rw [mul_sum]
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum (fun d hd0 => hb d (N/d) (mem_Icc.mp hd0).1
    (Nat.div_pos ((mem_Icc.mp hd0).2.trans hD) (mem_Icc.mp hd0).1)
    (Nat.mul_div_le N d))).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, ← sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h1 := (typeI_harmonic hd hD).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity))
  refine (add_le_add le_rfl (mul_le_mul h1 hd' (by positivity) (by positivity))).trans_eq ?_
  ring

theorem typeI_finite {N D Z : ℕ} {A : Set ℝ} (ha : A ⊆ line) (ham : MeasurableSet A)
    (P : Detector N A) {f G : ℝ → ℂ} (hf : Continuous f) (hg : Continuous G)
    {u R C : ℝ} (hc : 0 ≤ C)
    (hD : D ≤ N) (hd : (N:ℝ)^(0.51:ℝ) ≤ D) (hZ : Z^2 ≤ D) (hz : 0 < Z)
    (hb : ∀ r k : ℕ, 0 < r → 0 < k → r*k ≤ N →
      (∫ x in A, ‖f x‖^2 * ‖B k ((r:ℝ)*(x+u))‖) ≤
        C * ((N:ℝ) * logScale N ^ 6 + (k:ℝ)*(N:ℝ)^(0.51:ℝ)))
    (hle : ∀ x ∈ A, ‖G x‖ ≤ R * ∑ d ∈ Icc 1 D, ‖B (N/d) ((d:ℝ)*(x+u))‖) :
    ‖∫ x in A, conj (f x) * G x‖^2 ≤
      384 * C * R^2 * (N:ℝ) * (D:ℝ)^2 * logScale N^7 * P.cost Z / (Z:ℝ)^2 := by
  let w := fun x : ℝ => ∑ d ∈ Icc 1 D, ‖B (N/d) ((d:ℝ)*(x+u))‖
  have hw : Continuous w := continuous_finsetSum _ fun d _ => typeI_cont N d u
  have hn : ∀ x, 0 ≤ w x := fun _ => sum_nonneg fun _ _ => norm_nonneg _
  have hd0 : 0 < D := (pow_pos hz 2).trans_le hZ
  have hL := one_le_logScale (hd0.trans_le hD)
  have hp : 0 ≤ P.cost Z := by unfold Detector.cost; positivity
  have hw' : (∫ x in A, w x) ≤ 64*(2 * logScale N)*(D:ℝ)/(Z:ℝ)^2 * P.cost Z := by
    unfold w
    rw [integral_finsetSum _ (fun d _ => typeI_integrable ha (typeI_cont N d u))]
    refine (P.sum_B_shift D Z ha ham hD hZ hz u).trans ?_
    gcongr
    exact count_dyadic_le (hd0.trans_le hD)
  refine (typeI_pair ha ham hf hg hw hn hle).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (typeI_kernel_sum ha hf hc hD hd0 hd hb)
    hw' (integral_nonneg hn) (by positivity)) (sq_nonneg R)).trans_eq ?_
  ring

end
end Lin2

end
