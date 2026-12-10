import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.Explicit

open Filter Real KcWPM
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (unitMean)

namespace KcSqrtLogScale

noncomputable def width (C m : ℝ) := C * Real.sqrt m * Real.log (3*m)

theorem eventually_width {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) :
    ∀ᶠ m : ℝ in atTop, Real.sqrt m ≤ width C m ∧ B*width C m ≤ m := by
  have h := eventually_log_pow_le_rpow (3*B*C) 1 (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1:ℝ)]
    with m hm hl hm1
  rw [pow_one, ← sqrt_eq_rpow] at hm
  have hm0 : 0 < m := by linarith
  have he := Real.log_mul (show (3:ℝ) ≠ 0 by norm_num) hm0.ne'
  have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have hlog0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  have hbc : 0 ≤ B*C := by positivity
  have hx : B*C*log (3*m) ≤ Real.sqrt m := by
    refine le_trans (mul_le_mul_of_nonneg_left (show log (3*m) ≤ 3*(log m+1) by linarith) hbc) ?_
    linarith
  constructor
  · dsimp only [width]
    calc Real.sqrt m = 1 * Real.sqrt m * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hC (sqrt_nonneg _)) (by linarith) zero_le_one (by positivity)
  · dsimp only [width]
    calc B * (C * sqrt m * log (3*m)) = (B*C*log (3*m))*sqrt m := by ring
      _ ≤ sqrt m * sqrt m := mul_le_mul_of_nonneg_right hx (sqrt_nonneg _)
      _ = m := Real.mul_self_sqrt hm0.le

theorem fixed_arc_approx (Q : ℕ) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ M : ℕ in atTop, Even M →
      ∀ q a : ℕ, 1 ≤ q → q ≤ Q → a < q → ∀ η : ℝ,
      |η| ≤ K/width C M → ‖WΦ M (width C M) ((a:ℝ)/q+η) - unitMean q a * VΦ M (width C M) η‖
        ≤ ε*width C M := by
  obtain ⟨A, hA, hrat⟩ := smoothed_rational_approx
  let C := max 1 (6*A*sqrt Q/ε)
  have hC : 1 ≤ C := le_max_left _ _
  have hbudget : 6*A*sqrt Q ≤ ε*C := by
    have := (div_le_iff₀ hε).mp (le_max_right 1 (6*A*sqrt Q/ε))
    linarith
  let B := max 10 (max 1 K)
  have hB : 10 ≤ B := le_max_left _ _
  have hKB : K ≤ B := (le_max_right 1 K).trans (le_max_right _ _)
  refine ⟨C,hC, ?_⟩
  have hw := tendsto_natCast_atTop_atTop.eventually (eventually_width hC (by linarith : 1 ≤ B))
  have hl := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)
  filter_upwards [hw, hl, eventually_ge_atTop (max 32 (2*Q)),
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*K)]
    with M hw hl hM hroot hEven q a hq hqQ ha η hη
  change sqrt M ≤ width C M ∧ B*width C M ≤ M at hw
  change 1 ≤ log (M:ℝ) at hl
  change 2*K ≤ sqrt M at hroot
  have hm32 : (32:ℝ) ≤ M := by exact_mod_cast ((le_max_left _ _).trans hM)
  have hm : (0:ℝ) < M := by linarith
  have hqM : (q:ℝ) ≤ (M:ℝ)/2 := by
    have h : (2:ℝ)*q ≤ M := by exact_mod_cast (show 2*q ≤ M by omega)
    linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set W := width C M
  have hW : 0 < W := (sqrt_pos.mpr hm).trans_le hw.1
  have hW10 : W ≤ (M:ℝ)/10 := by nlinarith [mul_le_mul_of_nonneg_right hB hW.le, hw.2]
  have hηW := (le_div_iff₀ hW).mp hη
  have ht : |η| ≤ 1/2 := hη.trans ((div_le_iff₀ hW).mpr (by linarith [hw.1]))
  have hh : |η| *W^2/(M:ℝ) ≤ 1 := by
    apply (div_le_iff₀ hm).mpr
    nlinarith [mul_le_mul_of_nonneg_right hηW hW.le, mul_le_mul_of_nonneg_right hKB hW.le, hw.2]
  have hlog : log ((q:ℝ)*M)+1 ≤ 3*log (3*(M:ℝ)) := by
    rw [log_mul hq0.ne' hm.ne', log_mul (by norm_num) hm.ne']
    linarith [log_le_log hq0 (show (q:ℝ) ≤ M by linarith),
      log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  have hlpos : 0 ≤ log (3*(M:ℝ)) := log_nonneg (by linarith)
  have hrootq : sqrt ((q:ℝ)*M) ≤ sqrt Q * sqrt M := by
    rw [sqrt_mul hq0.le]
    gcongr
  have hlogpos : 0 ≤ log ((q:ℝ)*M)+1 := by
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith [log_nonneg (show 1 ≤ (q:ℝ)*M by nlinarith)]
  apply (hrat M q a W η hEven hm32 ((sqrt_le_sqrt (by linarith)).trans hw.1) hW10 hq hqM ha ht).trans
  calc _ ≤ A * (sqrt Q * sqrt M) * 2 * (3*log (3*(M:ℝ))) := by
        gcongr <;> linarith
    _ = (6*A*sqrt Q)*(sqrt M*log (3*(M:ℝ))) := by ring
    _ ≤ (ε*C)*(sqrt M*log (3*(M:ℝ))) := mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = ε*W := by dsimp only [W,width]; ring

end KcSqrtLogScale
