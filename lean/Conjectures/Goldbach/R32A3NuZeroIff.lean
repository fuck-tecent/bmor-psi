import Mathlib

theorem Conjectures.Goldbach.R32A3NuZeroIff : (by
    classical
    have A3 : ℕ → Prop := fun n => ∃ (k : ℕ) (f : ℕ → ℕ),
      (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧ n = ∑ i ∈ Finset.range k, f i * 3 ^ i
    exact ∀ n : ℕ, A3 n → ((Nat.digits 3 n).count 1 = 0 ↔ n = 0)) := by
  dsimp only
  intro n hA3
  obtain ⟨k, f, hf1, _, hn⟩ := hA3
  constructor
  · intro hcnt
    have hdigits : ∀ (k : ℕ) (f : ℕ → ℕ), (∀ i, f i ≤ 1) →
        ∀ d ∈ Nat.digits 3 (∑ i ∈ Finset.range k, f i * 3 ^ i), d ≤ 1 := by
      intro k
      induction k with
      | zero =>
        intro f _ d hd
        simp at hd
      | succ k ih =>
        intro f hf d hd
        have hsum : ∑ i ∈ Finset.range (k + 1), f i * 3 ^ i =
            f 0 + 3 * ∑ i ∈ Finset.range k, f (i + 1) * 3 ^ i := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, mul_one, Finset.mul_sum]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ']
          ring
        rw [hsum] at hd
        set S := ∑ i ∈ Finset.range k, f (i + 1) * 3 ^ i
        rcases eq_or_ne (f 0 + 3 * S) 0 with h0 | hne
        · rw [h0] at hd; simp at hd
        · rw [Nat.digits_def' (by omega : 1 < 3) (Nat.pos_of_ne_zero hne), List.mem_cons] at hd
          have hf0 : f 0 ≤ 1 := hf 0
          have hmod : (f 0 + 3 * S) % 3 = f 0 := by omega
          have hdiv : (f 0 + 3 * S) / 3 = S := by omega
          rcases hd with rfl | hd'
          · omega
          · rw [hdiv] at hd'
            exact ih (fun i => f (i + 1)) (fun i => hf (i + 1)) d hd'
    have h0 : ∀ d ∈ Nat.digits 3 n, d = 0 := by
      intro d hd
      have hle : d ≤ 1 := hdigits k f hf1 d (hn ▸ hd)
      have hne1 : d ≠ 1 := by
        intro h1
        subst h1
        have hpos : 0 < (Nat.digits 3 n).count 1 := List.count_pos_iff.mpr hd
        omega
      omega
    have hof : Nat.ofDigits 3 (Nat.digits 3 n) = n := Nat.ofDigits_digits 3 n
    have hof0 : ∀ l : List ℕ, (∀ d ∈ l, d = 0) → Nat.ofDigits 3 l = 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hall
        simp [Nat.ofDigits, hall a List.mem_cons_self,
          ih (fun d hd => hall d (List.mem_cons_of_mem a hd))]
    rw [← hof, hof0 (Nat.digits 3 n) h0]
  · rintro rfl
    simp
