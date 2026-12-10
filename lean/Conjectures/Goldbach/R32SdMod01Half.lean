import Mathlib.Combinatorics.Schnirelmann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem residueCount (n : ℕ) :
    ((Finset.Ioc 0 n).filter (fun k : ℕ => k % 3 ≠ 2)).card = n - (n + 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have add_last : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have fresh : n + 1 ∉ (Finset.Ioc 0 n).filter (fun k : ℕ => k % 3 ≠ 2) := by
      simp
    rw [add_last, Finset.filter_insert]
    by_cases h : (n + 1) % 3 = 2
    · rw [ite_eq_right (fun hne => hne h), ih]
      omega
    · rw [ite_eq_left h, Finset.card_insert_of_notMem fresh, ih]
      omega

theorem Conjectures.Goldbach.R32SdMod01Half : (by
    classical
    exact schnirelmannDensity {n : ℕ | n % 3 ≠ 2} = 1 / 2) := by
  classical
  apply le_antisymm
  · apply schnirelmannDensity_le_of_le 2 (by decide)
    change (((Finset.Ioc 0 2).filter (fun k : ℕ => k % 3 ≠ 2)).card : ℝ) / 2 ≤ 1 / 2
    rw [residueCount]
    norm_num
  · apply le_schnirelmannDensity_iff.mpr
    intro n hn
    change (1 : ℝ) / 2 ≤ (((Finset.Ioc 0 n).filter (fun k : ℕ => k % 3 ≠ 2)).card : ℝ) / n
    rw [residueCount]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ hn').2
    have h : n ≤ 2 * (n - (n + 1) / 3) := by omega
    have hr : (n : ℝ) ≤ 2 * (↑(n - (n + 1) / 3) : ℝ) := by exact_mod_cast h
    linarith
