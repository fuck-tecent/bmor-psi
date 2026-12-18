import Conjectures.Goldbach.GmxRoughFifthMass.DirectedReal

/-!
A directed exponential at denominator `Q`. Divide the argument by a power
of two, enclose the successive Taylor terms separately, and square the
interval back out. For a negative input invert the two endpoints in reverse
order. All the executable functions below operate on integers.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Directed
open Real Finset

namespace Exp

structure State where
  term : Bounds
  total : Bounds

/-- At step n the current term has degree n and the sum includes it. -/
def steps (a d : ℕ) : ℕ → State
  | 0 => ⟨.point Q, .point Q⟩
  | n+1 =>
    let z := steps a d n
    let t := z.term.scale a ((n+1)*d)
    ⟨t, z.total.add t⟩

theorem steps_spec (a : ℕ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    let x := (a : ℝ)/d
    (steps a d n).term.Encloses (x^n / n.factorial) ∧
    (steps a d n).total.Encloses (∑ j ∈ range (n+1), x^j / j.factorial) := by
  dsimp only
  induction n with
  | zero =>
    simp only [steps, Nat.factorial_zero, pow_zero, Nat.cast_one, div_one, Nat.zero_add, sum_range_one]
    exact ⟨Bounds.encloses_one, Bounds.encloses_one⟩
  | succ n ih =>
    have ht := ih.1.scale a (Nat.mul_pos (Nat.succ_pos n) hd)
    have he : ((a : ℝ)/d)^n / n.factorial * (a / (((n+1)*d : ℕ) : ℝ)) =
        ((a : ℝ)/d)^(n+1) / (n+1).factorial := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
      ring
    rw [he] at ht
    rw [steps, sum_range_succ _ (n+1)]
    exact ⟨ht, ih.2.add ht⟩

/-- The error after degree n fits into a second copy of the last term. -/
theorem taylor_error {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    exp x ≤ (∑ j ∈ range (n+1), x^j / j.factorial) + x^n / n.factorial := by
  refine (Real.exp_bound' hx hx1 hn).trans ?_
  rw [sum_range_succ, add_assoc]
  apply add_le_add_right
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hf : (0 : ℝ) < n.factorial := by positivity
  field_simp
  nlinarith only [mul_nonneg (pow_nonneg hx n) (sub_nonneg.mpr h1)]

def taylor (a d n : ℕ) : Bounds :=
  let z := steps a d n
  ⟨z.total.lo, z.total.hi + z.term.hi⟩

theorem taylor_enclosed {a d n : ℕ} (hd : 0 < d) (ha : a ≤ d) (hn : 0 < n) :
    (taylor a d n).Encloses (exp (a / (d : ℝ))) := by
  have hx : 0 ≤ (a : ℝ)/d := by positivity
  have hx1 : (a : ℝ)/d ≤ 1 := (div_le_one (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast ha)
  obtain ⟨ht,hs⟩ := steps_spec a hd n
  refine ⟨hs.1.trans (Real.sum_le_exp_of_nonneg hx _), ?_⟩
  simp only [taylor, val_add]
  exact (taylor_error hx hx1 hn).trans (add_le_add hs.2 ht.2)

theorem taylor_ge (a d n : ℕ) : Q ≤ (taylor a d n).lo := by
  change Q ≤ (steps a d n).total.lo
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (Nat.le_add_right _ _)

def squares (r : Bounds) : ℕ → Bounds
  | 0 => r
  | k+1 =>
    let t := squares r k
    t.mul t

theorem squares_spec {r : Bounds} {x : ℝ} (h : r.Encloses (exp x)) (k : ℕ) :
    (squares r k).Encloses (exp (2^k*x)) := by
  induction k with
  | zero => simpa only [squares, pow_zero, one_mul]
  | succ k ih =>
    rw [squares, show (2 : ℝ)^(k+1)*x = 2^k*x + 2^k*x by ring, exp_add]
    exact ih.mul ih

theorem squares_ge {r : Bounds} (h : Q ≤ r.lo) (k : ℕ) : Q ≤ (squares r k).lo := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [squares]
    exact (Nat.le_div_iff_mul_le Q_pos).mpr (Nat.mul_le_mul ih ih)

/-- Number of binary digits of the integral part, with zero digits at 0. -/
def depth (a : ℕ) : ℕ := if a < Q then 0 else (a/Q).log2 + 1

theorem depth_spec (a : ℕ) : a ≤ Q*2^(depth a) := by
  unfold depth
  split
  · next h => simpa only [pow_zero, mul_one] using h.le
  · next h =>
    have ha := Nat.div_pos (le_of_not_gt h) Q_pos
    have hb := ((Nat.log2_eq_iff ha.ne').mp rfl).2
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul Q_pos).mp hb).le

/-- The degree and the reduction depth can both be specified by a checker. -/
def reduced (a n k : ℕ) : Bounds := squares (taylor a (Q*2^k) n) k

theorem reduced_spec {a n k : ℕ} (ha : a ≤ Q*2^k) (hn : 0 < n) :
    (reduced a n k).Encloses (exp (val a)) := by
  have h := squares_spec (taylor_enclosed (Nat.mul_pos Q_pos (Nat.two_pow_pos k)) ha hn) k
  have he : (2 : ℝ)^k * (a / ((Q*2^k : ℕ) : ℝ)) = val a := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, val]
    have hq := Q_pos_real
    field_simp
  rw [he] at h
  exact h

end Exp

def expPos (a : ℕ) : Bounds := Exp.reduced a 30 (Exp.depth a)
def expNeg (a : ℕ) : Bounds := (expPos a).recip

def ex : ℤ → Bounds
  | .ofNat a => expPos a
  | .negSucc a => expNeg (a+1)

theorem expPos_enclosed (a : ℕ) : (expPos a).Encloses (exp (val a)) :=
  Exp.reduced_spec (Exp.depth_spec a) (by decide)

theorem expPos_lo (a : ℕ) : Q ≤ (expPos a).lo :=
  Exp.squares_ge (Exp.taylor_ge _ _ _) _

theorem expNeg_enclosed (a : ℕ) : (expNeg a).Encloses (exp (-val a)) := by
  rw [Real.exp_neg]
  exact (expPos_enclosed a).recip (Q_pos.trans_le (expPos_lo a))

theorem exp_enclosed (z : ℤ) : (ex z).Encloses (exp (ival z)) := by
  cases z with
  | ofNat a =>
    change (expPos a).Encloses (exp (ival (a : ℤ)))
    rw [ival_nat]
    exact expPos_enclosed a
  | negSucc a =>
    rw [ex, Int.negSucc_eq, ← Nat.cast_succ, ival_neg, ival_nat]
    exact expNeg_enclosed _

theorem exp_interval {x : ℝ} {a b : ℤ} (ha : ival a ≤ x) (hb : x ≤ ival b) :
    val (ex a).lo ≤ exp x ∧ exp x ≤ val (ex b).hi :=
  ⟨(exp_enclosed a).1.trans (exp_le_exp.mpr ha),
    (exp_le_exp.mpr hb).trans (exp_enclosed b).2⟩

end Conjectures.Goldbach.GmxRoughFifthMass.Directed
