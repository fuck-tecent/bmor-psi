import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Ring.Nat

theorem Conjectures.Cuts.Refute141b779d957d94e593c8f418 : ¬ ((
letI := Classical.propDecidable;
let Primitive (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ ∀ i j : ℕ, i ≠ j → ¬ (a i ∣ a j);
∀ b : ℕ → ℕ, StrictMono b →
  (∀ i j k : ℕ, i ≠ j → k ≠ i → k ≠ j → ¬ (Nat.gcd (b i) (b j) = b k)) →
  ∃ a : ℕ → ℕ, Primitive a ∧ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, a n ≤ C * b n
)) := by
  intro h
  let b : ℕ → ℕ := fun n => if n = 0 then 0 else 2 ^ n
  have hb_mono : StrictMono b := by
    intro i j hij
    cases i with
    | zero =>
      have hj : j ≠ 0 := Nat.ne_of_gt hij
      simp only [b, ↓reduceIte, hj]
      exact Nat.two_pow_pos j
    | succ m =>
      have hj : j ≠ 0 := by omega
      simp only [b, Nat.succ_ne_zero, ↓reduceIte, hj]
      exact Nat.pow_lt_pow_right (by decide) hij
  have hb_gcd : ∀ i j k : ℕ, i ≠ j → k ≠ i → k ≠ j → ¬ (Nat.gcd (b i) (b j) = b k) := by
    intro i j k hij hki hkj hgcd
    have hcases : Nat.gcd (b i) (b j) = b i ∨ Nat.gcd (b i) (b j) = b j := by
      cases i with
      | zero =>
        right
        simp [b]
      | succ m =>
        cases j with
        | zero =>
          left
          simp [b]
        | succ r =>
          rcases le_total (m + 1) (r + 1) with hle | hle
          · left
            simp only [b, Nat.succ_ne_zero, ↓reduceIte]
            exact Nat.gcd_eq_left (Nat.pow_dvd_pow 2 hle)
          · right
            simp only [b, Nat.succ_ne_zero, ↓reduceIte]
            exact Nat.gcd_eq_right (Nat.pow_dvd_pow 2 hle)
    rcases hcases with heq | heq
    · exact hki (hb_mono.injective (hgcd.symm.trans heq))
    · exact hkj (hb_mono.injective (hgcd.symm.trans heq))
  rcases h b hb_mono hb_gcd with ⟨a, hprim, C, _, hbound⟩
  have ha0 : a 0 = 0 := by
    have h0 := hbound 0
    simp [b] at h0
    exact h0
  have hdvd : a 1 ∣ a 0 := by
    rw [ha0]
    exact dvd_zero (a 1)
  exact hprim.2 1 0 (by decide) hdvd
