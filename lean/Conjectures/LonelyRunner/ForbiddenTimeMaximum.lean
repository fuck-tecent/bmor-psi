import Conjectures.LonelyRunner.ForbiddenTimeMaximum.Pulse

open Forbidden

theorem Conjectures.LonelyRunner.ForbiddenTimeMaximum : (by
  classical
  exact ∀ (N : ℕ), 2 ≤ N → ∀ (s L w : ℝ), 0 < L → 0 < w →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let β : ℝ := 2 / (N : ℝ)
    let U : ℝ → ℝ := fun y => β * (⌊y⌋ : ℤ) + min (Int.fract y) β
    let B : ℝ → ℝ := fun a =>
      MeasureTheory.volume.real {t : ℝ | t ∈ Set.Icc s (s + L) ∧ ρ (w * t + a) < 1 / (N : ℝ)}
    IsGreatest (Set.range B) (U (w * L) / w)) := by
  intro N hN s L w hL hw ρ β U B
  let d : ℝ := 1 / (N:ℝ)
  have hn : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hb : 2*d ≤ 1 := by
    unfold d
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hn',one_mul]
    exact hn
  have hβ : β = 2*d := by unfold β d; ring
  have hB (a : ℝ) : B a = duration s L w d a := rfl
  constructor
  · refine ⟨-(w*s)-d,?_⟩
    rw [hB,rescale hL hw,show w*s+(-(w*s)-d)+d=0 by ring,maximum_left hd hb]
    unfold U
    rw [hβ]
  · rintro _ ⟨a,rfl⟩
    rw [hB,rescale hL hw]
    apply div_le_div_of_nonneg_right _ hw.le
    unfold U
    rw [hβ]
    exact maximum_bound hd hb _ _
