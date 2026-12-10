import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.FirstTerminal

open Finset Real
namespace IwaniecShift

private theorem inert_card_drop {p z : ℕ} (hp : p ∈ inertPrimes z) :
    (inertPrimes p).card < (inertPrimes z).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hq).1).trans
      (mem_range.mp (mem_filter.mp hp).1)), (mem_filter.mp hq).2⟩
  · intro eq
    have h : p ∈ inertPrimes p := eq ▸ hp
    exact (Nat.lt_irrefl p) (mem_range.mp (mem_filter.mp h).1)

/-- No terminal path has more vertices than the number of available primes. -/
theorem terminal_stable {n : ℕ} (z : ℕ) (hn : (inertPrimes z).card ≤ n)
    (y : ℝ) (b : Bool) : terminalMass (n+1) b y z = terminalMass n b y z := by
  induction n generalizing z y b with
  | zero =>
    have h : inertPrimes z = ∅ := card_eq_zero.mp (by omega)
    cases b <;> simp [terminalMass,h]
  | succ n ih =>
    have H {p : ℕ} (hp : p ∈ inertPrimes z) (c : Bool) :=
      ih p (by have := inert_card_drop hp; omega) (y/p) c
    cases b with
    | false => exact sum_congr rfl fun p hp => by simp only [H hp true]
    | true => exact sum_congr rfl fun p hp => by simp only [H hp false]

theorem terminal_saturates {n t z : ℕ} (hn : (inertPrimes z).card ≤ n) (ht : n ≤ t)
    (y : ℝ) (b : Bool) : terminalMass t b y z = terminalMass n b y z := by
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (terminal_stable z (hn.trans ht) y b).trans ih

/-- For fixed depth, all terminal paths have zero mass once the residual exceeds
the product of the largest possible prime factors and the last cutoff. -/
theorem terminal_support (n : ℕ) (z : ℕ) (b : Bool) {y : ℝ}
    (hy : (z:ℝ)^(n+1) < y) : terminalMass n b y z = 0 := by
  induction n generalizing z y b with
  | zero => cases b <;> rfl
  | succ n ih =>
    have H {p : ℕ} (hp : p ∈ inertPrimes z) :
        (p:ℝ)^2 < y ∧ (p:ℝ)^(n+1) < y/p := by
      have hprime := (mem_filter.mp hp).2.1
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hprime.one_le
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hpz : (p:ℝ) ≤ z := by exact_mod_cast (mem_range.mp (mem_filter.mp hp).1).le
      have hpow := (pow_le_pow_left₀ hp0.le hpz (n+1+1)).trans_lt hy
      exact ⟨(pow_le_pow_right₀ hp1 (by omega : 2 ≤ n+1+1)).trans_lt hpow,
        (lt_div_iff₀ hp0).mpr (by simpa only [pow_succ _ (n+1)] using hpow)⟩
    cases b with
    | false =>
      apply sum_eq_zero
      intro p hp
      rw [ih p true (H hp).2,zero_div]
    | true =>
      apply sum_eq_zero
      intro p hp
      rw [ite_eq_left (H hp).1,ih p false (H hp).2,zero_div]

end IwaniecShift
