import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.GRHBridge
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryMainScale
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryCountPartition
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryErrorBudget
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryTaskReduction

namespace Goldbach.IsolatedLoggap

open Filter IsolatedGoldbach.TernaryMajor
open scoped Topology

private theorem eventually_cutoff_singularIntegral :
    ∀ᶠ N : ℕ in atTop, 1/2304 ≤ (singularIntegral ((ternaryArcCutoff N : ℝ)/2)).re := by
  have hcut : Tendsto ternaryArcCutoff atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/40 : ℝ))).comp tendsto_natCast_atTop_atTop)
  have hcast : Tendsto (fun P : ℕ => (P : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ((hcast.comp hcut).atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually
    eventually_singularIntegral_re_lower

theorem uniform_ternary_task_count : UniformTernaryTaskCountLower (1/1000) (1/18432) := by
  obtain ⟨C,hC,hAP⟩ := IsolatedGoldbachFourier.apBound_from_main
  obtain ⟨T,_,hpartition⟩ := exists_ternary_count_major_approx_threshold
  have hε : 0 < (1/36864 : ℝ) := by norm_num
  filter_upwards [eventually_ternary_arc_geometry T, eventually_cutoff_singularIntegral,
    eventually_ternary_major_error_le (show 0 ≤ C by linarith) hε,
    eventually_ternary_minor_error_le hε] with N hgeo hsing hmajorError hminorError
  intro _ W hW hWe hWκ b₁ b₂ b₃ h₁ h₂ h₃ hcompat
  let P := ternaryArcCutoff N
  let B : ℝ := (P : ℝ)/2
  obtain ⟨hN,hP,_,hcut,hlog,hdis⟩ := hgeo
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hBP : B ≤ P := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) P]
  let _ : NeZero W := ⟨hW.ne'⟩
  obtain ⟨u₁,rfl⟩ := h₁
  obtain ⟨u₂,rfl⟩ := h₂
  obtain ⟨u₃,rfl⟩ := h₃
  have hthin : (2 : ℝ)*W*(P : ℝ)^3 < (2*N : ℕ) := by
    exact_mod_cast (show 2*W*P^3 < 2*N from (hdis W hW hWκ).trans_le (by omega))
  have hn : 0 < N := by omega
  have hq : 0 < P := hP
  have hdiff := hpartition N W P hn hq hcut hlog hthin u₁ u₂ u₃
  have hminor := (Complex.abs_re_le_norm _).trans
    (hdiff.trans (hminorError W hW : ternaryVaughanError N W P ≤ _))
  simp only [Complex.sub_re, Complex.ofReal_re] at hminor
  have hmajor := majorArcIntegral_re_lower C hC hAP hn hP hWe hB₀
    (show (0 : ℝ) ≤ 1/2304 by norm_num) hsing u₁ u₂ u₃ hcompat
  have herr := hmajorError W hW hWκ B hB₀ hBP
  have hscale := mul_le_mul_of_nonneg_right (coveringWeight_main_scale hn hW hWκ)
    (show (0 : ℝ) ≤ (1/2304)/4 by norm_num)
  change _ ≤ ternarySqrtMangoldtCount N W u₁ u₂ u₃
  have hside := le_abs_self ((majorArcIntegral N P W B u₁ u₂ u₃).re -
    ternarySqrtMangoldtCount N W u₁ u₂ u₃)
  rw [abs_sub_comm] at hside
  linarith only [hminor,hmajor,herr,hscale,hside]

end Goldbach.IsolatedLoggap
