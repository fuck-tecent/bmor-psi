import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.DeviationEvent
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.ModelApproximation
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Threshold.EventCount

/- Original goldbach-frontier authors and contributors; Apache-2.0.
The fixed signed event and the quantitative convolution comparison. -/
namespace Goldbach.GlobalDeviation

noncomputable section

set_option maxHeartbeats 4000000 in
theorem signedGap (hGRH : DirichletLZerosOnLine) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (τ : ℝ) (hτ : 0 < τ) (hτlt : τ < 1 / 24) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ n ∈ deviationSet σ X,
        (X : ℝ) ^ (1 - τ) / 2 ≤
          σ * (Goldbach.addCount (Goldbach.f X) (Goldbach.f X) (Goldbach.Y X) n).re := by
  obtain ⟨X₁, hX₁, herror⟩ := coefficient_error_eventually hGRH τ hτlt
  obtain ⟨X₂, hX₂, hcut⟩ := endpoint_cutoff_eventually τ hτ
  refine ⟨max X₁ X₂, by omega, ?_⟩
  intro X hX n hn
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans hX
  obtain ⟨⟨hnlo, hnhi⟩, he, hdev⟩ := mem_deviationSet.mp hn
  have herr := herror X hX1 n hnlo hnhi he
  have hc := hcut X hX2 n hnlo hnhi
  have hx0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (X : ℝ) ^ (1 - τ) = (X : ℝ) * (X : ℝ) ^ (-τ) := by
    nth_rw 2 [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hx0]
    congr 1
  have hnreal : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnlo
  have hbase : (X : ℝ) ^ (1 - τ) ≤ (n : ℝ) * endpoint n := by
    rw [hpow]
    exact mul_le_mul hnreal hc (Real.rpow_nonneg hx0.le _) (Nat.cast_nonneg n)
  have hstrict : (X : ℝ) ^ (1 - τ) < σ * (Rprime n - (n : ℝ) * S n) :=
    hbase.trans_lt hdev
  have hsigned : -(X : ℝ) ^ (1 - τ) / 2 ≤
      σ * ((addCount (f X) (f X) (Y X) n).re - (Rprime n - (n : ℝ) * S n)) := by
    rcases hσ with rfl | rfl
    · rw [one_mul]
      linarith only [(abs_le.mp herr).1]
    · rw [neg_one_mul]
      linarith only [(abs_le.mp herr).2]
  nlinarith only [hsigned, hstrict]

end
end Goldbach.GlobalDeviation
