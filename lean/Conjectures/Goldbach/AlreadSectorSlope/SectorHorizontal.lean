import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftCenter
import Conjectures.Goldbach.AlreadSectorSlope.SectorStrictBand
import Conjectures.Goldbach.AlreadSectorSlope.SectorNewtonBand

/-!
# 斜率一附近统一的横导数控制

先在角宽一的带区放大常数。选好常数后可以进一步缩小带宽并提高纵坐标下限，
使平移后的偏差落在给定锥形中。这两个选择不会对常数产生循环依赖。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial

/-- 固定高度盒内的所有横向偏导都满足同一估计，角宽可以事后缩小。 -/
theorem band_horizontal (P : Poly) (d : ℕ) (a b η : ℝ) (ha : 0 < a) (he : 0 < η) :
    ∃ (H : Poly) (A : ℝ), H ≠ 0 ∧ 0 < A ∧ ∀ δ : ℝ, 0 < δ →
      ∃ ρ V : ℝ, 0 < ρ ∧ 1 ≤ V ∧ ∀ (N Y : ℝ), 1 ≤ N → 1 ≤ Y →
        ∀ z ∈ band 1 a ρ V, value H z ≠ 0 → |(value P z:ℝ)| ≤ N →
        Y ≤ (z.2:ℝ) → (z.2:ℝ) < 2*Y →
        |(z.1:ℝ)-a*z.2-b| ≤ δ*(z.2:ℝ) ∧
          HorizontalBound P d (z.1:ℝ) (z.2:ℝ) A (N*Y^η) := by
  obtain ⟨H,C,hH,hC,h⟩ := jacobian_derivatives P d η he
  let B := (a+1)*2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨H,C*(B+2)^η,hH,by positivity,?_⟩
  intro δ hd
  let ρ := min 1 (δ/2)
  let V := max 1 (|b|/(δ/2))
  have hr : 0 < ρ := lt_min one_pos (half_pos hd)
  have hv : 1 ≤ V := le_max_left _ _
  refine ⟨ρ,V,hr,hv,?_⟩
  intro N Y _hn hy z hz hH' hn' hY hY'
  have hp := zero_lt_one.trans_le hy
  have hz' := hp.trans_le hY
  have hz₁ := band_mono (show ρ ≤ 1 from min_le_left _ _) hv hz
  have hwide : (z.1:ℝ) ≤ B*Y^(1:ℝ) := by
    simpa only [Real.rpow_one,B] using
      band_width (by norm_num : (0:ℝ) ≤ 1) ha one_pos le_rfl hz₁ hy hY'
  have hmax := box_radius z B 1 Y hb le_rfl hy hz.1 hwide hY hY'
  rw [abs_of_pos hz'] at hmax
  constructor
  · -- 原点锥形偏差和常数平移各占容许宽度的一半。
    have hc := hz.2.2
    rw [Real.rpow_one] at hc
    have heq : (z.1:ℝ)-a*z.2 = ((z.1:ℝ)/z.2-a)*z.2 := by
      rw [sub_mul,div_mul_cancel₀ _ hz'.ne']
    have h₁ : |(z.1:ℝ)-a*z.2| ≤ δ/2*(z.2:ℝ) := by
      rw [heq,abs_mul,abs_of_pos hz']
      exact mul_le_mul_of_nonneg_right (hc.le.trans (min_le_right _ _)) hz'.le
    have h₂ : |b| ≤ (z.2:ℝ)*(δ/2) := (div_le_iff₀ (half_pos hd)).mp
      ((le_max_right _ _).trans hz.2.1)
    exact (abs_sub _ _).trans (by linarith)
  · -- 一次应用统一偏导估计，使用盒内半径上界。
    intro k hk
    have est := h z hH' k 0 hk
    rw [Function.iterate_zero_apply,pow_zero,mul_one,abs_of_pos hz'] at est
    rw [real_value]
    refine est.trans ?_
    calc
      _ ≤ C*((B+2)*Y)^η*(z.2:ℝ)^k*N := by
        change _ * _ * _ * |(value P z:ℝ)| ≤ _
        gcongr
      _ = _ := by rw [Real.mul_rpow (by positivity) hp.le]; ring

end Conjectures.Goldbach.SectorPacking.Newton
