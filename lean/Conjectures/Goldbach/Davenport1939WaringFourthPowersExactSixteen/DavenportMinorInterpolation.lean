import Mathlib
open MeasureTheory
noncomputable section
namespace DavenportMinorInterpolation
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]

/-- Hölder at exponents 3 and 3/2, leaving the deep 20th moment as an explicit input. -/
theorem moment16_le {f : A → ℂ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    (∫ x, ‖f x‖^(16:ℕ) ∂μ) ≤
      (∫ x, ‖f x‖^(8:ℕ) ∂μ)^(1/3:ℝ) * (∫ x, ‖f x‖^(20:ℕ) ∂μ)^(2/3:ℝ) := by
  let g : A → ℝ := fun x => ‖f x‖^(8/3:ℝ)
  let h : A → ℝ := fun x => ‖f x‖^(40/3:ℝ)
  have g0 : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x => by dsimp [g]; positivity
  have h0 : 0 ≤ᵐ[μ] h := Filter.Eventually.of_forall fun x => by dsimp [h]; positivity
  have gb : MemLp g (ENNReal.ofReal 3) μ := by
    apply MemLp.of_bound (Continuous.comp_aestronglyMeasurable (Real.continuous_rpow_const (q := 8/3)) hf.norm) (K^(8/3:ℝ))
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ g x by dsimp [g]; positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx (by norm_num)
  have hh : MemLp h (ENNReal.ofReal (3/2)) μ := by
    apply MemLp.of_bound (Continuous.comp_aestronglyMeasurable (Real.continuous_rpow_const (q := 40/3)) hf.norm) (K^(40/3:ℝ))
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ h x by dsimp [h]; positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx (by norm_num)
  have hc : (3:ℝ).HolderConjugate (3/2) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hc g0 h0 gb hh
  have E (x : A) : g x * h x = ‖f x‖^(16:ℕ) := by
    dsimp [g,h]
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num),
      show (8/3:ℝ)+40/3 = ((16:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have Eg (x : A) : g x ^ (3:ℝ) = ‖f x‖^(8:ℕ) := by
    dsimp [g]
    rw [← Real.rpow_mul (norm_nonneg _), show (8/3:ℝ)*3 = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have Eh (x : A) : h x ^ (3/2:ℝ) = ‖f x‖^(20:ℕ) := by
    dsimp [h]
    rw [← Real.rpow_mul (norm_nonneg _), show (40/3:ℝ)*(3/2) = ((20:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [E,Eg,Eh,show (1/(3/2):ℝ) = 2/3 by norm_num] at H
  exact H

theorem combine_moments {f w : A → ℂ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) (hw : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    {P C8 C20 ε : ℝ} (hP : 0 < P) (h8 : 0 ≤ C8) (h20 : 0 ≤ C20)
    (E8 : (∫ x, ‖f x‖^(8:ℕ) ∂μ) ≤ C8*P^(5+ε))
    (E20 : (∫ x, ‖f x‖^(20:ℕ) ∂μ) ≤ C20*P^(61/4+ε)) :
    ‖∫ x, (f x)^16*w x ∂μ‖ ≤ C8^(1/3:ℝ)*C20^(2/3:ℝ)*P^(71/6+ε) := by
  have hnorm : ‖∫ x, (f x)^16*w x ∂μ‖ ≤ ∫ x, ‖f x‖^(16:ℕ) ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    simp [norm_pow, hx]
  refine hnorm.trans ((moment16_le hf hb).trans ?_)
  have H8 := Real.rpow_le_rpow (integral_nonneg (fun x => pow_nonneg (norm_nonneg (f x)) 8))
    E8 (by norm_num : (0:ℝ) ≤ 1/3)
  have H20 := Real.rpow_le_rpow (integral_nonneg (fun x => pow_nonneg (norm_nonneg (f x)) 20))
    E20 (by norm_num : (0:ℝ) ≤ 2/3)
  calc
    _ ≤ (C8*P^(5+ε))^(1/3:ℝ)*(C20*P^(61/4+ε))^(2/3:ℝ) := by
      exact mul_le_mul H8 H20 (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow h8 (by positivity), Real.mul_rpow h20 (by positivity),
        ← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le]
      calc
        _ = C8^(1/3:ℝ)*C20^(2/3:ℝ)*(P^((5+ε)*(1/3))*P^((61/4+ε)*(2/3))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hP]
          congr 1
          ring_nf

end DavenportMinorInterpolation

