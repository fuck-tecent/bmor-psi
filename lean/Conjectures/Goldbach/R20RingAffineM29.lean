import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

theorem Conjectures.Goldbach.R20RingAffineM29 : (by
    classical
    exact ∀ (g : ℕ → ℤ),
      (∀ p ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p), ∀ q ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p), ∀ p' ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p), ∀ q' ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p),
        p + q = p' + q' → g p + g q = g p' + g q') →
      ∀ p ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p), g p = g 3 + ((p - 3) / 2 : ℕ) * (g 5 - g 3)) := by
  classical
  intro g hg p hp
  have hmem : ∀ {n : ℕ}, 3 ≤ n → n ≤ 29 → Nat.Prime n → Odd n →
      n ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) := fun h1 h2 hp' ho =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hp', ho⟩
  have h3 : 3 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨1, by omega⟩
  have h5 : 5 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨2, by omega⟩
  have h7 : 7 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨3, by omega⟩
  have h11 : 11 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨5, by omega⟩
  have h13 : 13 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨6, by omega⟩
  have h17 : 17 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨8, by omega⟩
  have h19 : 19 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨9, by omega⟩
  have h23 : 23 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨11, by omega⟩
  have h29 : 29 ∈ (Finset.Icc 3 29).filter (fun p => p.Prime ∧ Odd p) :=
    hmem (by omega) (by omega) (by norm_num) ⟨14, by omega⟩
  have hg7 : g 7 = g 3 + 2 * (g 5 - g 3) := by
    have h := hg 3 h3 7 h7 5 h5 5 h5 (by omega); omega
  have hg11 : g 11 = g 3 + 4 * (g 5 - g 3) := by
    have h := hg 3 h3 11 h11 7 h7 7 h7 (by omega); omega
  have hg13 : g 13 = g 3 + 5 * (g 5 - g 3) := by
    have h := hg 3 h3 13 h13 5 h5 11 h11 (by omega); omega
  have hg17 : g 17 = g 3 + 7 * (g 5 - g 3) := by
    have h := hg 3 h3 17 h17 7 h7 13 h13 (by omega); omega
  have hg19 : g 19 = g 3 + 8 * (g 5 - g 3) := by
    have h := hg 3 h3 19 h19 5 h5 17 h17 (by omega); omega
  have hg23 : g 23 = g 3 + 10 * (g 5 - g 3) := by
    have h := hg 3 h3 23 h23 7 h7 19 h19 (by omega); omega
  have hg29 : g 29 = g 3 + 13 * (g 5 - g 3) := by
    have h := hg 3 h3 29 h29 13 h13 19 h19 (by omega); omega
  rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_prime, hp_odd⟩
  rcases Finset.mem_Icc.mp hp_icc with ⟨hp3, hp29⟩
  rcases hp_odd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hk14 : k ≤ 14 := by omega
  interval_cases k
  · norm_num
  · norm_num
  · simpa using hg7
  · exfalso
    have : ¬ Nat.Prime (2 * 4 + 1) := by norm_num
    exact this hp_prime
  · simpa using hg11
  · simpa using hg13
  · exfalso
    have : ¬ Nat.Prime (2 * 7 + 1) := by norm_num
    exact this hp_prime
  · simpa using hg17
  · simpa using hg19
  · exfalso
    have : ¬ Nat.Prime (2 * 10 + 1) := by norm_num
    exact this hp_prime
  · simpa using hg23
  · exfalso
    have : ¬ Nat.Prime (2 * 12 + 1) := by norm_num
    exact this hp_prime
  · exfalso
    have : ¬ Nat.Prime (2 * 13 + 1) := by norm_num
    exact this hp_prime
  · simpa using hg29
