import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuPwr
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWtInt

/-!
Both translated power sums are dominated by the same constant. The
integrable product of the two weights then controls the iterated integral.
-/

open MeasureTheory Filter
noncomputable section
namespace CU.MA

private theorem weighted_pair_integrable {F : ℝ → ℝ} (hc : Continuous F)
    (hn : ∀ t, 0 ≤ F t) (hb : ∃ b : ℝ, ∀ t, F t ≤ b) {R : ℝ} (hR : 1 ≤ R) :
    (∀ u : ℝ, Integrable (fun t : ℝ => w R t * w 1 u * (F t + F (t-u))) volume) ∧
    Integrable (fun u : ℝ => ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) volume := by
  obtain ⟨b,hb⟩ := hb
  let f := fun u t : ℝ => w R t * w 1 u * (F t + F (t-u))
  have hdom (u t : ℝ) : ‖f u t‖ ≤ w R t * w 1 u * (b+b) := by
    have h := mul_nonneg (w_nonneg hR t) (w_nonneg le_rfl u)
    unfold f
    rw [Real.norm_of_nonneg (mul_nonneg h (add_nonneg (hn t) (hn (t-u))))]
    exact mul_le_mul_of_nonneg_left (add_le_add (hb _) (hb _)) h
  have hw := w_continuous hR
  have hw' := w_continuous (R := 1) le_rfl
  constructor
  · intro u
    refine (((w_integrable hR).mul_const (w 1 u)).mul_const (b+b)).mono'
      (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall (hdom u))
    fun_prop
  · have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
      refine (((w_integrable (R := 1) le_rfl).mul_prod (w_integrable hR)).mul_const
        (b+b)).mono' (Continuous.aestronglyMeasurable ?_) ?_
      · change Continuous (fun p : ℝ × ℝ => f p.1 p.2)
        unfold f
        fun_prop
      · filter_upwards with p
        rw [mul_comm (w 1 p.1)]
        exact hdom p.1 p.2
    exact hi.integral_prod_left

theorem residue_integrable {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h Q M N Z : ℕ) (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω : ℝ) (β : ℕ → ℂ) {R : ℝ} (hR : 1 ≤ R) :
    (∀ u : ℝ, Integrable (fun t : ℝ => w R t * w 1 u *
      (Pwr P h Q M N Z j q j_arc ω t β + Pwr P h Q M N Z j q j_arc ω (t-u) β)) volume) ∧
    Integrable (fun u : ℝ => ∫ t : ℝ, w R t * w 1 u *
      (Pwr P h Q M N Z j q j_arc ω t β + Pwr P h Q M N Z j q j_arc ω (t-u) β)) volume :=
  weighted_pair_integrable (pwr_continuous P h Q M N Z j q j_arc ω β)
    (pwr_nonneg P h Q M N Z j q j_arc ω β) (pwr_bounded P h Q M N Z j q j_arc ω β) hR

end CU.MA
end
