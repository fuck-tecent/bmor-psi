import Mathlib

namespace Conjectures.Goldbach.SynthB50BrauerSiegelClassNumberL1SandwichAux

theorem l1 (D h w eps : ℝ) (hD : 4 ≤ D) (hh : 0 < h) (hw2 : 2 ≤ w) (hw6 : w ≤ 6)
    (hl : ((1 : ℝ) / 2 - eps) * Real.log D ≤ Real.log h)
    (hu : Real.log h ≤ ((1 : ℝ) / 2 + eps) * Real.log D) :
    (D ^ ((1 : ℝ) / 2 - eps) ≤ h ∧ h ≤ D ^ ((1 : ℝ) / 2 + eps)) ∧
    ((Real.pi / 3) * D ^ (-eps) ≤ 2 * Real.pi * h / (w * Real.sqrt D) ∧
      2 * Real.pi * h / (w * Real.sqrt D) ≤ Real.pi * D ^ eps) := by
  have hD0 : 0 < D := by linarith
  have hw0 : 0 < w := by linarith
  have p1 : D ^ ((1 : ℝ) / 2 - eps) ≤ h := by
    calc D ^ ((1 : ℝ) / 2 - eps) = Real.exp (Real.log D * ((1 : ℝ) / 2 - eps)) :=
          Real.rpow_def_of_pos hD0 _
      _ ≤ Real.exp (Real.log h) :=
          Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log D) ((1 : ℝ) / 2 - eps)])
      _ = h := Real.exp_log hh
  have p2 : h ≤ D ^ ((1 : ℝ) / 2 + eps) := by
    calc h = Real.exp (Real.log h) := (Real.exp_log hh).symm
      _ ≤ Real.exp (Real.log D * ((1 : ℝ) / 2 + eps)) :=
          Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log D) ((1 : ℝ) / 2 + eps)])
      _ = D ^ ((1 : ℝ) / 2 + eps) := (Real.rpow_def_of_pos hD0 _).symm
  have hs : Real.sqrt D = D ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow D
  have hsq : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have e1 : D ^ ((1 : ℝ) / 2 - eps) = Real.sqrt D * D ^ (-eps) := by
    rw [hs, ← Real.rpow_add hD0]
    congr 1
  have e2 : D ^ ((1 : ℝ) / 2 + eps) = Real.sqrt D * D ^ eps := by
    rw [hs, ← Real.rpow_add hD0]
  have ha : 0 < D ^ (-eps) := Real.rpow_pos_of_pos hD0 _
  have hb : 0 < D ^ eps := Real.rpow_pos_of_pos hD0 _
  have hpi := Real.pi_pos
  have q1 := p1
  have q2 := p2
  rw [e1] at q1
  rw [e2] at q2
  refine ⟨⟨p1, p2⟩, ?_, ?_⟩
  · rw [le_div_iff₀ (mul_pos hw0 hsq)]
    nlinarith [mul_le_mul_of_nonneg_left hw6 (mul_pos hpi (mul_pos hsq ha)).le,
      mul_le_mul_of_nonneg_left q1 hpi.le]
  · rw [div_le_iff₀ (mul_pos hw0 hsq)]
    nlinarith [mul_le_mul_of_nonneg_left hw2 (mul_pos hpi (mul_pos hsq hb)).le,
      mul_le_mul_of_nonneg_left q2 hpi.le]

end Conjectures.Goldbach.SynthB50BrauerSiegelClassNumberL1SandwichAux

theorem Conjectures.Goldbach.SynthB50BrauerSiegelClassNumberL1Sandwich : (letI := Classical.propDecidable;
∀ (D h w eps : ℝ),
  4 ≤ D → 0 < h → 2 ≤ w → w ≤ 6 → 0 < eps → eps < (1 : ℝ) / 2 →
  (((1 : ℝ) / 2 - eps) * Real.log D ≤ Real.log h) →
  (Real.log h ≤ ((1 : ℝ) / 2 + eps) * Real.log D) →
  let L1 : ℝ := 2 * Real.pi * h / (w * Real.sqrt D);
  (D ^ ((1 : ℝ) / 2 - eps) ≤ h ∧ h ≤ D ^ ((1 : ℝ) / 2 + eps)) ∧
  ((Real.pi / 3) * D ^ (-eps) ≤ L1 ∧ L1 ≤ Real.pi * D ^ eps)) := by
  intro D h w eps hD hh hw2 hw6 he he2 hl hu L1
  exact Conjectures.Goldbach.SynthB50BrauerSiegelClassNumberL1SandwichAux.l1 D h w eps hD hh hw2 hw6 hl hu
