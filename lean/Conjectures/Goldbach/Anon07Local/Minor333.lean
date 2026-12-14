import Conjectures.Goldbach.Anon07Local.Minor333B
import Conjectures.Goldbach.Anon07Local.Minor333C

noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
namespace Sq333

namespace MinorCorr

theorem scale :
    ∀ᶠ X : ℕ in atTop, 1 ≤ (U X)^20 ∧ 12*((U X)^20)^2 ≤ (width X:ℝ) ∧
      2*(width X:ℝ)^2 ≤ X ∧ 0 < width X := by
  filter_upwards [bigU.eventually_ge_atTop 12,eventually_ge_atTop 1,
    log_cap (show (0:ℝ)<123 by norm_num) (show (0:ℝ)<1 by norm_num)] with X hu hx hx'
  obtain ⟨hw,h60,h61⟩ := width_bounds (X:=X) (by linarith)
  have hu1 : 1 ≤ U X := by linarith
  have hpos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hx)
  have h123 : (U X)^123 ≤ (X:ℝ) := by
    rw [show (123:ℝ) = (123:ℕ) by norm_num,Real.rpow_natCast,div_one,Real.rpow_one] at hx'
    exact hx'.trans ((Real.log_le_sub_one_of_pos hpos).trans (by linarith))
  refine ⟨one_le_pow₀ hu1,?_,?_,hw⟩
  · rw [← pow_mul]
    calc
      _ ≤ U X * (U X)^(20*2:ℕ) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ _ := by
        rw [← pow_succ']
        exact (pow_le_pow_right₀ hu1 (by decide : 20*2+1 ≤ 60)).trans h60
  · calc
      _ ≤ U X * ((U X)^61)^2 := mul_le_mul (by linarith)
        (pow_le_pow_left₀ (by positivity) h61 2) (by positivity) (by linarith)
      _ ≤ _ := by rw [← pow_mul,← pow_succ']; exact h123

end MinorCorr

theorem minor :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 1 / R X ≤ |a| → |a| ≤ 1/2 →
      ‖F (P a) X b‖ ≤ (X : ℝ) / U X ^ (20 : ℕ) := by
  filter_upwards [MinorCorr.corr,MinorCorr.scale] with X hc hs a b ha ha'
  obtain ⟨hy,hw,hx,hH⟩ := hs
  refine MinorGram.finish hy hw (MinorGram.unit a b) ?_ hx hH
  intro h h1 h2
  exact (MinorGram.twist a b X h).le.trans (hc a ha ha' h h1 h2)

end Sq333
end
