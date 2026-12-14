import Mathlib

private noncomputable def bitCount (k x : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ∑ j ∈ Finset.range k, if x.testBit j then 1 else 0

private theorem bitCount_step (k x : ℕ) :
    bitCount (k+1) x = bitCount k (x/2) + x % 2 := by
  unfold bitCount
  rw [Finset.sum_range_succ']
  simp only [Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hb : (x / 2).testBit j = true <;> simp [hb]
  · split <;> omega

/- In a complementary pair summing to a string of ones, each bit is counted once. -/
private theorem bitCount_ones (k x y : ℕ) (h : x+y+1 = 2^k) :
    bitCount k x + bitCount k y = k := by
  induction k generalizing x y with
  | zero => simp [bitCount]
  | succ k ih =>
    rw [pow_succ] at h
    have hs := ih (x/2) (y/2) (by omega)
    rw [bitCount_step, bitCount_step]
    omega

private theorem bitCount_carry (k x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : x+y = 2^k) :
    bitCount k x + bitCount k y + padicValNat 2 x = k+1 := by
  induction k generalizing x y with
  | zero =>
    simp at h
    omega
  | succ k ih =>
    rw [pow_succ] at h
    rw [bitCount_step, bitCount_step]
    by_cases he : x % 2 = 0
    · have hh := ih (x/2) (y/2) (by omega) (by omega) (by omega)
      have hv : padicValNat 2 x = 1 + padicValNat 2 (x/2) := by
        simp only [Nat.padicValNat_def]
        calc
          _ = multiplicity 2 (2*(x/2)) := congrArg (multiplicity 2) (by omega)
          _ = _ := by rw [Nat.multiplicity_mul (by decide) (by omega), Nat.Prime.multiplicity_self (p := 2)]
      omega
    · have hh := bitCount_ones k (x/2) (y/2) (by omega)
      have hv : padicValNat 2 x = 0 := by
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd (by omega)
      omega

theorem Conjectures.Goldbach.ExploreDyadic2kTwosComplementCarryConservation : (letI := Classical.propDecidable;
∀ (k n : ℕ), 1 ≤ k → 1 ≤ n → n < 2 ^ k →
  let s₂ : ℕ → ℕ := fun x =>
    ∑ j ∈ Finset.range k, if x.testBit j then 1 else 0;
  s₂ n + s₂ (2 ^ k - n) + padicValNat 2 n = k + 1) := by
  classical
  intro k n _ hn hlt
  exact bitCount_carry k n (2^k-n) hn (by omega) (by omega)
