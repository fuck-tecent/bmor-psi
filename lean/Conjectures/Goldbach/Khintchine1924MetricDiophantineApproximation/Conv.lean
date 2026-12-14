import Mathlib

open MeasureTheory Filter Topology

namespace K1924

private noncomputable def denominatorCover (q : ℕ) (r : ℝ) : Set ℝ :=
  ⋃ a ∈ Finset.Icc (0 : ℤ) (q : ℤ), Metric.closedBall ((a : ℝ) / q) (r / q)

private theorem mem_denominatorCover {q : ℕ} (hq : 1 ≤ q) {α r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {a : ℤ} (ha : |α - (a : ℝ) / q| ≤ r / q) :
    α ∈ denominatorCover q r := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  simp only [denominatorCover, Set.mem_iUnion, Finset.mem_Icc, Metric.mem_closedBall,
    Real.dist_eq]
  by_cases hneg : a < 0
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    have hc : (a : ℝ) / q ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg.le) hq'.le
    simp only [Int.cast_zero, zero_div, sub_zero, abs_of_nonneg hα0]
    linarith [le_abs_self (α - (a : ℝ) / q)]
  by_cases hlarge : (q : ℤ) < a
  · refine ⟨q, ⟨by positivity, le_rfl⟩, ?_⟩
    have hc : 1 ≤ (a : ℝ) / q := by
      rw [le_div_iff₀ hq', one_mul]
      exact_mod_cast hlarge.le
    rw [Int.cast_natCast, div_self hq'.ne', abs_of_nonpos (sub_nonpos.mpr hα1)]
    linarith [neg_le_abs (α - (a : ℝ) / q)]
  exact ⟨a, ⟨le_of_not_gt hneg, le_of_not_gt hlarge⟩, ha⟩

private theorem volume_denominatorCover_le {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 0 ≤ r) :
    volume (denominatorCover q r) ≤ ENNReal.ofReal (4 * r) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    volume (denominatorCover q r) ≤
        ∑ a ∈ Finset.Icc (0 : ℤ) (q : ℤ),
          volume (Metric.closedBall ((a : ℝ) / q) (r / q)) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (((q : ℝ) + 1) * (2 * (r / q))) := by
      simp only [Real.volume_closedBall, Finset.sum_const]
      rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      simp [Int.card_Icc]
    _ ≤ ENNReal.ofReal (4 * r) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℝ) < q)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') hr]

theorem conv_half (ψ : ℕ → ℝ) (hψ0 : ∀ q : ℕ, 0 ≤ ψ q)
    (hs : Summable (fun q : ℕ => ψ (q + 1))) :
    MeasureTheory.volume {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
      ∀ Q : ℕ, ∃ q : ℕ, q ≥ Q ∧ q ≥ 1 ∧ ∃ a : ℤ, |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)} = 0 := by
  let E (n : ℕ) := denominatorCover (n + 1) (ψ (n + 1))
  have hvol (n : ℕ) : volume (E n) ≤ ENNReal.ofReal (4 * ψ (n + 1)) :=
    volume_denominatorCover_le (by omega) (hψ0 _)
  have hfinite : ∑' n, volume (E n) ≠ ⊤ :=
    ne_top_of_le_ne_top (hs.mul_left 4).tsum_ofReal_ne_top (tsum_le_tsum hvol)
  apply measure_mono_null _ (measure_limsup_atTop_eq_zero hfinite)
  rintro α ⟨hα0, hα1, hα⟩
  rw [mem_limsup_iff_frequently_mem, frequently_atTop]
  intro N
  obtain ⟨q, hN, hq, a, ha⟩ := hα (N + 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  exact ⟨n, by omega, mem_denominatorCover hq hα0 hα1 ha⟩

end K1924
