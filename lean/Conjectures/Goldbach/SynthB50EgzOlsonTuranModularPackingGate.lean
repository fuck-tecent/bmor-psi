import Mathlib

namespace Conjectures.Goldbach.SynthB50EgzOlsonTuranModularPackingGateAux

theorem egz (n L : ℕ) (hn : 2 ≤ n) (hL : 2 * n - 1 ≤ L) :
    (L - (n - 1)) / n * n ≤ L ∧ L - (L - (n - 1)) / n * n ≤ 2 * n - 2 ∧
      (4 * n - 4 ≤ L → L ≤ 2 * ((L - (n - 1)) / n * n)) := by
  have h2 := Nat.div_add_mod (L - (n - 1)) n
  have h3 := Nat.mod_lt (L - (n - 1)) (by omega : n > 0)
  rw [Nat.mul_comm] at h2
  generalize (L - (n - 1)) / n * n = P at h2 ⊢
  generalize (L - (n - 1)) % n = R at h2 h3
  refine ⟨by omega, by omega, fun h => by omega⟩

theorem bern (a : ℕ) : ∀ k : ℕ, k * a + 1 ≤ (1 + a) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (1 + a) ih, Nat.zero_le (k * a * a)]

theorem bern2 (a : ℕ) (ha : 2 ≤ a) : ∀ k : ℕ, 2 ≤ k → k * a + 1 < (1 + a) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => nlinarith [Nat.zero_le (a * a)]
  | succ k hk ih =>
    rw [pow_succ]
    have ih' : k * a + 2 ≤ (1 + a) ^ k := ih
    nlinarith [Nat.mul_le_mul_right (1 + a) ih', Nat.zero_le (k * a * a)]

theorem olson (p r : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) :
    (r * (p - 1) + 1 ≤ p ^ r) ∧ ((3 ≤ p ∧ 2 ≤ r) → r * (p - 1) + 1 < p ^ r) := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 1 + a := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel_left]
  exact ⟨bern a r, fun h => bern2 a (by omega) r h.2⟩

theorem turan (V : Finset ℕ) (deg : ℕ → ℝ) (e : ℝ) (hV : V.Nonempty)
    (he : 2 * e = Finset.sum V (fun v => deg v)) :
    ∀ c : ℝ, (∀ v ∈ V, c < deg v) → (V.card : ℝ) * c < 2 * e := by
  intro c h
  rw [he]
  have h1 := Finset.sum_lt_sum_of_nonempty hV h
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  exact h1

end Conjectures.Goldbach.SynthB50EgzOlsonTuranModularPackingGateAux

theorem Conjectures.Goldbach.SynthB50EgzOlsonTuranModularPackingGate : (letI := Classical.propDecidable;
∀ (p r n L : ℕ) (V : Finset ℕ) (deg : ℕ → ℝ) (e : ℝ),
  3 ≤ p → 2 ≤ r → 2 ≤ n → 4 * n - 4 ≤ L → V.Nonempty →
  (2 * e = Finset.sum V (fun v => deg v)) →
  (∀ v ∈ V, (1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ) < deg v) →
  let m : ℕ := (L - (n - 1)) / n;
  (r * (p - 1) + 1 < p ^ r) ∧
  (L ≤ 2 * (m * n)) ∧
  ((1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ) ^ 2 / 2 < e)) := by
  intro p r n L V deg e hp hr hn hL hV he hdeg m
  refine ⟨(Conjectures.Goldbach.SynthB50EgzOlsonTuranModularPackingGateAux.olson p r (by omega) (by omega)).2 ⟨hp, hr⟩, (Conjectures.Goldbach.SynthB50EgzOlsonTuranModularPackingGateAux.egz n L hn (by omega)).2.2 hL, ?_⟩
  have h1 := Conjectures.Goldbach.SynthB50EgzOlsonTuranModularPackingGateAux.turan V deg e hV he _ hdeg
  have e1 : (1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ) ^ 2 / 2 =
      ((V.card : ℝ) * ((1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ))) / 2 := by ring
  rw [e1]
  linarith
