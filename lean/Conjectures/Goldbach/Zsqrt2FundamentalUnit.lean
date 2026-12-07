import Mathlib

theorem Conjectures.Goldbach.Zsqrt2FundamentalUnit : (by
    classical
    exact IsUnit (⟨3, 2⟩ : Zsqrtd 2) ∧ (0 < (⟨3, 2⟩ : Zsqrtd 2).re ∧ 0 < (⟨3, 2⟩ : Zsqrtd 2).norm) ∧
      IsUnit (⟨1, 1⟩ : Zsqrtd 2) ∧ ¬ (0 < (⟨1, 1⟩ : Zsqrtd 2).re ∧ 0 < (⟨1, 1⟩ : Zsqrtd 2).norm)) := by
  refine ⟨?_, ⟨by norm_num, ?_⟩, ?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff, Zsqrtd.norm_def]
    norm_num
  · rw [Zsqrtd.norm_def]
    norm_num
  · rw [← Zsqrtd.norm_eq_one_iff, Zsqrtd.norm_def]
    norm_num
  · rintro ⟨-, h⟩
    rw [Zsqrtd.norm_def] at h
    norm_num at h

