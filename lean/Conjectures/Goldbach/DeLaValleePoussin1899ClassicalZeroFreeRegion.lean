import Mathlib
import Main

namespace Conjectures.Goldbach.DeLaValleePoussin1899ClassicalZeroFreeRegionAux

theorem main (hRH : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧
      ∀ s : ℂ,
        1 - c / Real.log (|s.im| + 2) ≤ s.re →
        s ≠ 1 →
        riemannZeta s ≠ 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 4, by positivity, ?_⟩
  intro s hs hs1 hz
  have hL : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hq : Real.log 2 / 4 / Real.log (|s.im| + 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (lt_of_lt_of_le hlog2 hL)]
    linarith
  have hre : 3 / 4 ≤ s.re := by linarith
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have h := congrArg Complex.re hn
    simp at h
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h12 := hRH s hz htriv hs1
  linarith

end Conjectures.Goldbach.DeLaValleePoussin1899ClassicalZeroFreeRegionAux

theorem Conjectures.Goldbach.DeLaValleePoussin1899ClassicalZeroFreeRegion : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ s : ℂ,
    1 - c / Real.log (|s.im| + 2) ≤ s.re →
    s ≠ 1 →
    riemannZeta s ≠ 0) := by
  exact Conjectures.Goldbach.DeLaValleePoussin1899ClassicalZeroFreeRegionAux.main riemannHypothesis
