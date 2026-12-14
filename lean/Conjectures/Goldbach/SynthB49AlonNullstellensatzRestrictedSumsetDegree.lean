import Mathlib

theorem Conjectures.Goldbach.SynthB49AlonNullstellensatzRestrictedSumsetDegree : (letI := Classical.propDecidable;
(∀ (s1 s2 d : ℕ), 1 ≤ s1 → 1 ≤ s2 → d + 2 ≤ s1 + s2 →
  ∃ t1 t2 : ℕ, t1 < s1 ∧ t2 < s2 ∧ t1 + t2 = d) ∧
(∀ (a_sz c_sz : ℕ), 2 ≤ a_sz →
  ((c_sz + 1) + 2 ≤ a_sz + a_sz ↔ c_sz ≤ 2 * a_sz - 3))) := by
  constructor
  · intro s1 s2 d hs1 hs2 hd
    by_cases h : d + 1 ≤ s1 - 1
    · refine ⟨d, 0, by omega, by omega, by omega⟩
    · push_neg at h
      refine ⟨s1 - 1, d - (s1 - 1), by omega, ?_, by omega⟩
      omega
  · intro a c ha
    constructor <;> intro h <;> omega
