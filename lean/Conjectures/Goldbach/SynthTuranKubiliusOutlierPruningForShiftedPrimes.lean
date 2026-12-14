import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthTuranKubiliusOutlierPruningForShiftedPrimes :
    (letI := Classical.propDecidable;
    ∀ (A B : Finset ℕ) (g : ℕ → ℝ) (C lam D₀ D_max : ℝ), B ⊆ A → 0 < C →
      0 < lam → 0 < D₀ → D₀ ≤ D_max → (B.card : ℝ) ≤ (C / lam ^ 2) * (A.card : ℝ) →
      (∀ n ∈ A \ B, g n ≤ D₀) → (∀ n ∈ B, g n ≤ D_max) →
      Finset.sum A g ≤ (D₀ + (C / lam ^ 2) * D_max) * (A.card : ℝ) ∧
        (lam = Real.sqrt (C * D_max / D₀) → Finset.sum A g ≤ 2 * D₀ * (A.card : ℝ))) := by
  letI : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  intro A B g C lam D₀ D_max hBA hC _ hD₀ hD hcard hcore hout
  have hDmax : 0 < D_max := hD₀.trans_le hD
  have hsub : ((A \ B).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := A) (t := B))
  have hcoreSum : Finset.sum (A \ B) g ≤ D₀ * (A.card : ℝ) := calc
    _ ≤ Finset.sum (A \ B) (fun _ => D₀) := Finset.sum_le_sum hcore
    _ = D₀ * ((A \ B).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsub hD₀.le
  have houtSum : Finset.sum B g ≤ D_max * ((C / lam ^ 2) * (A.card : ℝ)) := calc
    _ ≤ Finset.sum B (fun _ => D_max) := Finset.sum_le_sum hout
    _ = D_max * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard hDmax.le
  have hbound : Finset.sum A g ≤ (D₀ + (C / lam ^ 2) * D_max) * (A.card : ℝ) := calc
    _ = Finset.sum (A \ B) g + Finset.sum B g := (Finset.sum_sdiff hBA).symm
    _ ≤ D₀ * (A.card : ℝ) + D_max * ((C / lam ^ 2) * (A.card : ℝ)) :=
      by linarith only [hcoreSum, houtSum]
    _ = _ := by ring
  refine ⟨hbound, ?_⟩
  intro hopt
  rw [hopt, Real.sq_sqrt (by positivity)] at hbound
  have hscale : C / (C * D_max / D₀) * D_max = D₀ := by
    field_simp [ne_of_gt hC, ne_of_gt hDmax, ne_of_gt hD₀]
  rw [hscale, ← two_mul] at hbound
  exact hbound
