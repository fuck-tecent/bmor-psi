import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

theorem Conjectures.TriangleLogSaving.R04a : (∀ A v p t M : ℝ, 0 < A → 0 < v → 0 < p → 0 ≤ t → 0 ≤ M → v * Real.log (A/p) < M →
 (∀ s : ℝ, 0 ≤ s → s < t → s ≤ M → p ≤ A * Real.exp (-s/v)) →
 t ≤ max 0 (v * Real.log (A/p))) := by
  intro A v p t M hA hv hp ht hM hslack htail
  let L := v * Real.log (A/p)
  have hscalar (s : ℝ) (hs : 0 ≤ s) (hst : s < t) (hsM : s ≤ M) : s ≤ L := by
    have hlog := Real.log_le_log hp (htail s hs hst hsM)
    rw [Real.log_mul hA.ne' (Real.exp_ne_zero _),Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_right hlog hv.le
    rw [add_mul,div_mul_cancel₀ _ hv.ne'] at hmul
    dsimp only [L]
    rw [Real.log_div hA.ne' hp.ne']
    nlinarith
  change t ≤ max 0 L
  by_contra hbad
  have hlt : max 0 L < t := lt_of_not_ge hbad
  have htpos : 0 < t := lt_of_le_of_lt (le_max_left 0 L) hlt
  have hLpos : 0 ≤ L := hscalar 0 le_rfl htpos hM
  have hLt : L < t := lt_of_le_of_lt (le_max_right 0 L) hlt
  have hLm : L < min t M := lt_min hLt hslack
  let s := (L+min t M)/2
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hst : s < t := by dsimp only [s]; linarith [min_le_left t M]
  have hsM : s ≤ M := by dsimp only [s]; linarith [min_le_right t M]
  have h := hscalar s hs hst hsM
  dsimp only [s] at h
  linarith
