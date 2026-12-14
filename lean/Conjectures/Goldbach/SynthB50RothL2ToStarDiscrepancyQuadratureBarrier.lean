import Mathlib

theorem Conjectures.Goldbach.SynthB50RothL2ToStarDiscrepancyQuadratureBarrier : (letI := Classical.propDecidable;
∀ (N c_R L2_disc D_star V_g : ℝ),
  3 ≤ N → 0 < c_R → 0 ≤ L2_disc → 0 ≤ D_star → 0 < V_g →
  (c_R * Real.sqrt (Real.log N) ≤ L2_disc) →
  (L2_disc ≤ N * D_star) →
  (c_R * Real.sqrt (Real.log N) / N ≤ D_star) ∧
  (c_R * V_g * Real.sqrt (Real.log N) / N ≤ V_g * D_star)) := by
  intro N c_R L2_disc D_star V_g hN hc hL2 hD hV h1 h2
  have hNpos : (0:ℝ) < N := by linarith
  have key : c_R * Real.sqrt (Real.log N) ≤ N * D_star := le_trans h1 h2
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hNpos]
    linarith [key, mul_comm N D_star]
  · rw [div_le_iff₀ hNpos]
    have h := mul_le_mul_of_nonneg_left key hV.le
    ring_nf at h ⊢
    linarith [h]
