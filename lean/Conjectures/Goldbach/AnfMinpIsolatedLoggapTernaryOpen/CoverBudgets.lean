import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverInput
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverThresholds

namespace Goldbach.IsolatedLoggap

open Filter Finset ErdosStraus.PrimeEstimates.Mertens
open scoped Topology


theorem eventually_small_sieve_log_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, sieveDensity (primesUpTo ⌊z⌋₊) ≤ D/Real.log z := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  refine ⟨Real.exp (C-mertensSecondConstant),Real.exp_pos _,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with z hz hlog
  let B := ⌊z⌋₊
  have hlog' : 0 < Real.log z := by linarith
  have hsum := (abs_le.mp (hM z hz)).1
  have hC' : C/Real.log z ≤ C := div_le_self hC.le hlog
  change primeProduct B ≤ Real.exp (C-mertensSecondConstant)/Real.log z
  apply (Real.log_le_log_iff (primeProduct_pos B) (by positivity)).1
  rw [log_primeProduct,Real.log_div (Real.exp_pos _).ne' hlog'.ne',Real.log_exp]
  calc
    _ ≤ ∑ p ∈ primesUpTo B, -(1/(p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      linarith only [Real.log_le_sub_one_of_pos (primeFactor_pos (mem_primesUpTo.mp hp).1)]
    _ = -primeReciprocalSum B := by simp only [primeReciprocalSum,sum_neg_distrib]
    _ ≤ _ := by linarith only [hsum,hC']

theorem tendsto_paper_cover_cutoff {δ ξ : ℝ} (hδ : 0 < δ) (hδ₂ : δ < 1/2)
    (hξ : 1 < ξ) : Tendsto (coverScaleZ δ) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_coverPaper_crude_ranges hδ hδ₂ (show (0:ℝ)<1 by norm_num) hξ,
    (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).bound
      (show (0:ℝ)<1 by norm_num),eventually_gt_atTop (1:ℝ)] with x hR h hx
  have hl := Real.log_pos hx
  have hle : Real.log x ^ (2:ℕ) ≤ x := by
    simpa only [Real.rpow_one,Real.rpow_two,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x),
      abs_of_nonneg (sq_nonneg (Real.log x)),one_mul] using h
  exact ((le_div_iff₀ hl).2 (by simpa only [pow_two] using hle)).trans hR.2.2.2.1

theorem eventually_paper_small_sieve_mass {δ ξ : ℝ} (hδ : 0 < δ) (hδ₂ : δ < 1/2)
    (hξ : 1 < ξ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop,
      sieveDensity (primesUpTo ⌊coverScaleZ δ x⌋₊)*coverScaleY δ x ≤
        D*(x*(Real.log x)^δ)/Real.log x := by
  obtain ⟨D,hD,hsmall⟩ := eventually_small_sieve_log_bound
  refine ⟨4*D,by positivity,?_⟩
  filter_upwards [eventually_coverPaper_crude_ranges hδ hδ₂ (show (0:ℝ)<1 by norm_num) hξ,
    eventually_coverScaleY_between hδ, eventually_cover_log_ratio (show (0:ℝ)<1/2 by norm_num),
    (tendsto_paper_cover_cutoff hδ hδ₂ hξ).eventually hsmall,
    eventually_gt_atTop (1:ℝ)] with x hR hY hlog hσ hx
  let y := coverScaleY δ x
  let z := coverScaleZ δ x
  have hy : 0 ≤ y := by linarith [hR.1]
  have hl := Real.log_pos hx
  have hlogz : Real.log x/2 ≤ Real.log z := by
    have hh := (abs_le.mp (hlog z hR.2.2.2.1 hR.2.2.2.2.1)).1
    have hhalf : 1/2 ≤ Real.log z/Real.log x := by linarith only [hh]
    linarith only [(le_div_iff₀ hl).1 hhalf]
  calc
    _ ≤ (D/Real.log z)*y := mul_le_mul_of_nonneg_right hσ hy
    _ ≤ (D/(Real.log x/2))*y := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hD.le (half_pos hl) hlogz) hy
    _ ≤ (D/(Real.log x/2))*(2*(x*(Real.log x)^δ)) :=
      mul_le_mul_of_nonneg_left hY.2 (by positivity)
    _ = _ := by ring


theorem eventually_coverCutoff_le_half {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ < 1/2) :
    ∀ᶠ x : ℝ in atTop, coverScaleZ δ x ≤ x/2 := by
  have hε : 0 < 1/2-δ := by linarith
  have hpow := (isLittleO_log_rpow_rpow_atTop 1 hε).bound (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [eventually_coverScaleY_between hδ, Real.tendsto_log_atTop.eventually hpow,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with x hy hp hl hx
  let L := Real.log x
  have hL : 0 < L := by linarith
  have hll : 0 ≤ Real.log L := Real.log_nonneg hl
  have hs : Real.log L ≤ (1/4)*L^(1/2-δ) := by
    simpa only [L,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg hll,
      abs_of_nonneg (Real.rpow_nonneg hL.le _)] using hp
  unfold coverScaleZ
  change coverScaleY δ x*Real.log L/Real.sqrt L ≤ x/2
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hL)).2
  calc
    _ ≤ (2*(x*L^δ))*((1/4)*L^(1/2-δ)) :=
      mul_le_mul hy.2 hs hll (by positivity)
    _ = (x/2)*Real.sqrt L := by
      rw [show (2*(x*L^δ))*((1/4)*L^(1/2-δ)) = (x/2)*(L^δ*L^(1/2-δ)) by ring,
        ← Real.rpow_add hL, Real.sqrt_eq_rpow, show δ+(1/2-δ)=1/2 by ring]


theorem eventually_paper_cover_budget {δ ξ C₃ : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hC₃ : 0 < C₃) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ x : ℝ in atTop,
      let y := coverScaleY δ x
      let σ := sieveDensity (primesUpTo ⌊coverScaleZ δ x⌋₊)
      let η := k/(Real.log x)^δ
      let target := x/(10*Real.log x)
      0 ≤ target ∧ 0 ≤ η ∧ η < (10:ℝ)^(2*δ) ∧ C₃*η*(9*σ*y) ≤ target := by
  obtain ⟨D,hD,hsize⟩ := eventually_paper_small_sieve_mass hδ hδ₂ hξ
  let k := 1/(90*D*C₃)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k,hk,?_⟩
  filter_upwards [hsize, ((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).eventually_gt_atTop k,
    eventually_gt_atTop (1:ℝ)] with x hmass hpow hx
  dsimp only
  let L := Real.log x
  have hL : 0 < L := Real.log_pos hx
  have hb : 0 < L^δ := Real.rpow_pos_of_pos hL _
  have heta : k/L^δ < 1 := (div_lt_one hb).2 hpow
  refine ⟨by positivity,by positivity,
    heta.trans_le (Real.one_le_rpow (by norm_num) (by positivity)),?_⟩
  change C₃*(k/L^δ)*(9*sieveDensity (primesUpTo ⌊coverScaleZ δ x⌋₊)*coverScaleY δ x) ≤ x/(10*L)
  calc
    _ = (9*C₃*(k/L^δ))*(sieveDensity (primesUpTo ⌊coverScaleZ δ x⌋₊)*coverScaleY δ x) := by ring
    _ ≤ (9*C₃*(k/L^δ))*(D*(x*L^δ)/L) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by dsimp only [k]; field_simp; ring

end Goldbach.IsolatedLoggap
