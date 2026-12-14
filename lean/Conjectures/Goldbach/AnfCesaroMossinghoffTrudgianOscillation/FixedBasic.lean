import Mathlib

/-!
## Binary fixed-point arithmetic

A natural number stores a signed real with bias `o` and denominator
`S k = 2 ^ k`.  An arbitrary bias allows an exact sum to use a larger
bias without increasing the denominator.  Computational definitions
use natural number arithmetic throughout.
-/

namespace CesOsc.Fixed

/-- The denominator at precision `k`. -/
def S (k : ℕ) : ℕ := 2 ^ k

theorem S_pos (k : ℕ) : 0 < S k := by
  unfold S
  positivity

theorem cast_S_pos (k : ℕ) : (0 : ℝ) < S k := by
  exact_mod_cast S_pos k

/-- The real value represented by a biased integer. -/
noncomputable def v (k o x : ℕ) : ℝ := ((x : ℝ) - o) / (S k : ℝ)

/-- Real and imaginary coordinates respectively. -/
abbrev Pair := ℕ × ℕ

/-- The complex value represented by a pair of biased integers. -/
noncomputable def cv (k o : ℕ) (x : Pair) : ℂ := ⟨v k o x.1, v k o x.2⟩

@[simp] theorem cv_re (k o : ℕ) (x : Pair) : (cv k o x).re = v k o x.1 := rfl

@[simp] theorem cv_im (k o : ℕ) (x : Pair) : (cv k o x).im = v k o x.2 := rfl

theorem div_bounds (x d : ℕ) (hd : 0 < d) :
    0 ≤ (x : ℝ) / d - ((x / d : ℕ) : ℝ) ∧
    (x : ℝ) / d - ((x / d : ℕ) : ℝ) < 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [sub_nonneg, le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self x d
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd', add_mul, one_mul, add_comm]
    exact_mod_cast Nat.lt_div_mul_add hd

theorem div_bound (x d : ℕ) (hd : 0 < d) :
    |(x : ℝ) / d - ((x / d : ℕ) : ℝ)| < 1 := by
  rw [abs_of_nonneg (div_bounds x d hd).1]
  exact (div_bounds x d hd).2

theorem shift_eq_div (k x : ℕ) : Nat.shiftRight x k = x / S k :=
  Nat.shiftRight_eq_div_pow x k

theorem floor_bounds (k x : ℕ) :
    0 ≤ (x : ℝ) / (S k : ℝ) - (Nat.shiftRight x k : ℝ) ∧
    (x : ℝ) / (S k : ℝ) - (Nat.shiftRight x k : ℝ) < 1 := by
  rw [shift_eq_div]
  exact div_bounds x (S k) (S_pos k)

theorem floor_bound (k x : ℕ) :
    |(x : ℝ) / (S k : ℝ) - (Nat.shiftRight x k : ℝ)| < 1 := by
  rw [shift_eq_div]
  exact div_bound x (S k) (S_pos k)

end CesOsc.Fixed
