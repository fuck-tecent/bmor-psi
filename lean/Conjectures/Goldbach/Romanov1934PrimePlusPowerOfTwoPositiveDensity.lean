import Mathlib
import Conjectures.Cuts.Task5921bbd0398b3a5d8a3ff7fb

theorem Conjectures.Goldbach.Romanov1934PrimePlusPowerOfTwoPositiveDensity : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
  ∀ N : ℕ, N0 ≤ N →
    c * (N : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
        ∃ p k : ℕ, Nat.Prime p ∧ p + 2 ^ k = n)).card : ℝ)) := by
  classical
  obtain ⟨c, hc, T, hT⟩ := Conjectures.Cuts.Task5921bbd0398b3a5d8a3ff7fb
  refine ⟨c / 3, by positivity, 2 * T + 4, by omega, ?_⟩
  intro N hN
  let X := N / 2
  have hX : T ≤ X := by dsimp [X]; omega
  have hpos : 1 ≤ X := by dsimp [X]; omega
  have hbig := hT X X hX (by nlinarith) le_rfl (by omega)
  have hsub : ((Finset.Ico (X + 3 * X / 4) (X + X)).filter (fun n : ℕ =>
      Odd n ∧ ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))).card = 1)) ⊆
      ((Finset.Icc 1 N).filter (fun n : ℕ => ∃ p k : ℕ, Nat.Prime p ∧ p + 2 ^ k = n)) := by
    intro n hn
    obtain ⟨hw, _, hu⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hw
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hu ▸ Nat.zero_lt_one)
    have hp := (Finset.mem_filter.mp he).2
    have hp2 := hp.two_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [X] at hr; omega⟩, n - 2 ^ e, e, hp, by omega⟩
  have hs : N ≤ 3 * X := by dsimp [X]; omega
  have hs' : (N : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hs
  calc
    c / 3 * (N : ℝ) ≤ c * X := by nlinarith only [mul_le_mul_of_nonneg_left hs' hc.le]
    _ ≤ _ := hbig.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

