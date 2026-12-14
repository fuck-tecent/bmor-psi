import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWtInt

/- The two weights have different scales. After changing variables in the
shifted term, their convolution is bounded by a constant times the broader
weight. The factor R gained by integrating that weight costs at most R². -/

namespace CU.MA
open MeasureTheory Filter

private theorem w_mass {R : ℝ} (hR : 1 ≤ R) :
    (∫ x, w R x) = R * ∫ x, w 1 x := by
  have hr := zero_lt_one.trans_le hR
  have h : w R = fun x => w 1 (R⁻¹ * x) := by
    funext x
    unfold w
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
    congr 2
    ring
  rw [h, Measure.integral_comp_mul_left (w 1), inv_inv, abs_of_pos hr, smul_eq_mul]

private theorem w_sq {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    w R t = ((1 + |t| / (2 * Real.pi * R)) ^ 2)⁻¹ := by
  have := zero_lt_one.trans_le hR
  rw [w, Real.rpow_neg (by positivity), Real.rpow_two]

private theorem w_pair {R : ℝ} (hR : 1 ≤ R) (s u : ℝ) :
    w 1 u * w R (s+u) ≤ 2*w R s * (w 1 u + 1/R^2 * w R (s+u)) := by
  let c := 2 * Real.pi
  let a := 1 + |s| / (c*R)
  let b := 1 + |s+u| / (c*R)
  let d := 1 + |u| / c
  have hr := zero_lt_one.trans_le hR
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; positivity
  have hab : a ≤ b + d/R := by
    have h : |s| ≤ |s+u| + |u| := by simpa using abs_sub (s+u) u
    have ht := div_le_div_of_nonneg_right h (mul_pos hc hr).le
    unfold a b d
    rw [add_div, one_div, div_div]
    rw [add_div] at ht
    linarith only [ht, (inv_pos.mpr hr).le]
  have hsq : a^2 ≤ 2 * (b^2 + (d/R)^2) := by
    exact ((sq_le_sq₀ ha.le (by positivity)).mpr hab).trans (by
      nlinarith only [sq_nonneg (b - d/R)])
  rw [w_sq hR s, w_sq hR (s+u), w_sq le_rfl u, mul_one]
  change (d ^ 2)⁻¹ * (b ^ 2)⁻¹ ≤
    2 * (a ^ 2)⁻¹ * ((d ^ 2)⁻¹ + 1/R^2 * (b ^ 2)⁻¹)
  field_simp at hsq ⊢
  linarith only [hsq]

private theorem w_convolution {R : ℝ} (hR : 1 ≤ R) (s : ℝ) :
    (∫ u, w 1 u * w R (s+u)) ≤ 4 * (∫ u, w 1 u) * w R s := by
  have hr := zero_lt_one.trans_le hR
  have hm : 0 ≤ ∫ u, w 1 u := integral_nonneg (w_nonneg le_rfl)
  have h₁ := w_integrable (R:=1) le_rfl
  have h₂ := ((w_integrable hR).comp_add_left s).const_mul (1/R^2)
  calc
    _ ≤ ∫ u, 2*w R s * (w 1 u + 1/R^2 * w R (s+u)) := by
      refine integral_mono_of_nonneg ?_ ((h₁.add h₂).const_mul _) (Eventually.of_forall (w_pair hR s))
      exact Eventually.of_forall fun u => mul_nonneg (w_nonneg le_rfl _) (w_nonneg hR _)
    _ = 2*w R s * ((∫ u, w 1 u) + 1/R^2 * (R * ∫ u, w 1 u)) := by
      rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, integral_add_left_eq_self,
        w_mass hR]
    _ ≤ 2*w R s * ((∫ u, w 1 u) + ∫ u, w 1 u) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (w_nonneg hR _))
      apply add_le_add le_rfl
      rw [← mul_assoc]
      apply mul_le_of_le_one_left hm
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_one (by positivity)).mpr (by nlinarith only [hR])
    _ = _ := by ring

private theorem shifted_integral {R : ℝ} (hR : 1 ≤ R) {F : ℝ → ℝ}
    (hf : Continuous F) (hn : ∀ t, 0 ≤ F t) {B : ℝ} (hb : ∀ t, ‖F t‖ ≤ B)
    (hi : Integrable (fun s => w R s * F s)) :
    (∫ u, ∫ t, w 1 u * w R t * F (t-u)) ≤
      (4 * ∫ u, w 1 u) * ∫ s, w R s * F s := by
  have hw := (w_integrable (R:=1) le_rfl).mul_prod (w_integrable hR)
  have hop : Integrable (fun z : ℝ × ℝ => w 1 z.1 * w R (z.2 + z.1))
      (volume.prod volume) :=
    (measurePreserving_prod_add_right volume volume).integrable_comp_of_integrable hw
  have hsh : Integrable (Function.uncurry (fun u s => w 1 u * w R (s+u) * F s))
      (volume.prod volume) :=
    hop.mul_bdd (hf.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.2)
  calc
    _ = ∫ u, ∫ s, w 1 u * w R (s+u) * F s := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (μ:=volume) (fun t => w 1 u * w R t * F (t-u)) u).symm
    _ = ∫ s, ∫ u, w 1 u * w R (s+u) * F s := integral_integral_swap hsh
    _ ≤ ∫ s, (4 * ∫ u, w 1 u) * (w R s * F s) := by
      apply integral_mono hsh.integral_prod_right (hi.const_mul _)
      intro s
      change (∫ u, w 1 u * w R (s+u) * F s) ≤ (4 * ∫ u, w 1 u) * (w R s * F s)
      rw [integral_mul_const, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (w_convolution hR s) (hn s)
    _ = _ := integral_const_mul _ _

theorem kernel : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ F : ℝ → ℝ,
    Continuous F → (∀ t, 0 ≤ F t) → (∃ B : ℝ, ∀ t, F t ≤ B) →
      (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ C * ∫ t : ℝ, w R t * F t := by
  have hm : 0 ≤ ∫ u, w 1 u := integral_nonneg (w_nonneg le_rfl)
  refine ⟨1 + 5 * ∫ u, w 1 u, by positivity, ?_⟩
  rintro R hR F hf hn ⟨B,hb⟩
  have hnorm (t : ℝ) : ‖F t‖ ≤ B := by
    rw [Real.norm_of_nonneg (hn t)]
    exact hb t
  have hi := (w_integrable hR).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hnorm)
  have hw := (w_integrable (R:=1) le_rfl).mul_prod (w_integrable hR)
  have hi₁ : Integrable (fun z : ℝ × ℝ => w 1 z.1 * w R z.2 * F z.2)
      (volume.prod volume) :=
    hw.mul_bdd (hf.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hnorm z.2)
  have hi₂ : Integrable (fun z : ℝ × ℝ => w 1 z.1 * w R z.2 * F (z.2-z.1))
      (volume.prod volume) :=
    hw.mul_bdd (hf.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun z => hnorm (z.2-z.1))
  have hsum := integral_integral_add hi₁ hi₂
  dsimp only at hsum
  have hmain : (∫ u, ∫ t, w 1 u * w R t * F t) = (∫ u, w 1 u) * ∫ t, w R t * F t := by
    simp_rw [mul_assoc, integral_const_mul]
    exact integral_mul_const _ _
  have hn' : 0 ≤ ∫ t, w R t * F t :=
    integral_nonneg fun t => mul_nonneg (w_nonneg hR _) (hn t)
  calc
    _ = (∫ u, ∫ t, w 1 u * w R t * F t) + (∫ u, ∫ t, w 1 u * w R t * F (t-u)) := by
      have he (u t : ℝ) : w R t * w 1 u * (F t + F (t-u)) =
          w 1 u * w R t * F t + w 1 u * w R t * F (t-u) := by
        rw [mul_comm (w R t) (w 1 u), mul_add]
      simp_rw [he]
      exact hsum
    _ ≤ (∫ u, w 1 u) * (∫ t, w R t * F t) + (4 * ∫ u, w 1 u) * ∫ t, w R t * F t :=
      (add_le_add hmain.le (shifted_integral hR hf hn hnorm hi))
    _ ≤ _ := by linarith only [hn']

end CU.MA
