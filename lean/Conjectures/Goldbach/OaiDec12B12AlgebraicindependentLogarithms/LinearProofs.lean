import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Arith.Scl.Pack
section

namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds
noncomputable section
section
namespace RealTerm

-- Fixed operators, for convenient expression construction
abbrev zero : ℝ := 0
abbrev one : ℝ := 1
abbrev neg (a : ℝ) := -a
abbrev add (a b : ℝ) := a + b
abbrev scale (n : Nat) (a : ℝ) := n * a
abbrev le (a b : ℝ) := a ≤ b
abbrev lt (a b : ℝ) := a < b
abbrev eq (a b : ℝ) := a = b

abbrev scaleRight (a : ℝ) (n : Nat) := a * n
abbrev nat (n : Nat) : ℝ := n

end RealTerm
end
end

namespace Pack
open RealTerm

def up (b d : Nat) : Nat := Nat.mul b.succ d

inductive Slots (b : Nat) : Nat → Type where
  | nil : Slots b 1
  | cons (d : Nat) (x : ℝ) (s : Slots b d) : Slots b (up b d)

variable {b c : Nat}

/-- There are integer coefficients of modulus ≤ m such that the linear
form evaluates to x in this environment, and evaluates to z at the
corresponding powers of the base b + 1. -/
private def Reps {c : Nat} (s : Slots b c) (m : Nat) (x : ℝ) (z : ℤ) : Prop :=
  match s with
  | .nil => x = 0 ∧ z = 0
  | .cons d y t => ∃ a : ℤ, |a| ≤ m ∧ Reps t m (x - a * y) (z - a * d)

private theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

private theorem reps_add (s : Slots b c) (m n : Nat) (x x' : ℝ) (z z' : ℤ)
    (h : Reps s m x z) (k : Reps s n x' z') :
    Reps s (m + n) (x + x') (z + z') := by
  induction s generalizing x x' z z' with
  | nil =>
    simp only [Reps] at *
    simp [h.1, h.2, k.1, k.2]
  | cons d y t ih =>
    rw [Reps] at h k ⊢
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', k⟩ := k
    refine ⟨a + a', ?_, ?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add ha ha')
    · rw [Int.cast_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm z]
      exact ih _ _ _ _ h k

private theorem digits (s : Slots b c) (m : Nat) (hm : m ≤ b) (x : ℝ) (z : ℤ)
    (h : Reps s m x z) :
    |z| < c ∧ (z = 0 → x = 0) := by
  induction s generalizing x z with
  | nil =>
    rw [Reps] at h
    simp [h.1, h.2]
  | cons d y t ih =>
    rw [Reps] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨hsmall, hzero⟩ := ih _ _ h
    constructor
    · calc |z|
        _ ≤ |z - a * d| + |a * d| := by simpa using abs_add_le (z - a * d) (a * d)
        _ < d + (b : ℤ) * d := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hm)) (by simp)
        _ = _ := by
          change _ = ((b.succ * d : Nat) : ℤ)
          simp [add_mul, add_comm]
    · intro hz
      rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hsmall
      have : a = 0 := by
        by_contra h
        exact hsmall.not_ge (le_mul_of_one_le_left (by simp) (by have := abs_pos.mpr h; omega))
      simpa [hz, this] using hzero

structure Env where
  b : Nat
  cap : Nat
  slots : Slots b cap

def Word (e : Env) (x : ℝ) (k : Nat) : Prop :=
  ∃ (m : Nat) (z : ℤ), Reps e.slots m x z ∧
    (e.cap : ℤ) ∣ k - z ∧ m * e.cap ≤ k

def check (b c k : Nat) : Bool :=
  Nat.ble k.succ (up b c) && Nat.beq (Nat.mod k c) 0

private theorem decode (e : Env) (x : ℝ) (k : Nat) (h : Word e x k)
    (hk : check e.b e.cap k = true) : x = 0 := by
  obtain ⟨m, z, r, d, hm⟩ := h
  unfold check at hk
  rw [Bool.and_eq_true] at hk
  have hk' : k < e.b.succ * e.cap := Nat.le_of_ble_eq_true hk.1
  have hdiv : e.cap ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk.2)
  obtain ⟨hz, h⟩ := digits e.slots m
    (Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right' (hm.trans_lt hk'))) x z r
  have dz : (e.cap : ℤ) ∣ z := by
    simpa using dvd_sub (show (e.cap : ℤ) ∣ (k : ℤ) by exact_mod_cast hdiv) d
  apply h
  by_contra h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr h)
    (by rcases abs_choice z with e|e <;> simpa [e]))

def Suffix (s : Slots b c) {d : Nat} (t : Slots b d) : Prop :=
  d ≤ c ∧ ∀ m x z, Reps t m x z → Reps s m x z

theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

private theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

def pos (c d : Nat) := Nat.add (Nat.add c c) d
def neg (c d : Nat) := Nat.sub (Nat.add c c) d

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

theorem atomM : Word ⟨b, c, s⟩ (RealTerm.neg x) (neg c d) := by
  have := (smaller b d).trans h.1
  refine ⟨1, -d, h.2 1 (-x) (-d) ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨-1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c - d : Nat) : ℤ) - -d
    rw [Nat.cast_sub (by omega), sub_neg_eq_add, sub_add_cancel, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c - d; omega

end

section
variable (e : Env)

theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

theorem addP (x y : ℝ) (k l : Nat) (h : Word e x k) (g : Word e y l) :
    Word e (add x y) (Nat.add k l) := by
  obtain ⟨m, z, r, d, b⟩ := h
  obtain ⟨n, z', r', d', b'⟩ := g
  refine ⟨m + n, z + z', reps_add _ _ _ _ _ _ _ r r', ?_, ?_⟩
  · change _ ∣ ((k + l : Nat) : ℤ) - _
    rw [Nat.cast_add, add_sub_add_comm]
    exact dvd_add d d'
  · rw [add_mul]
    exact Nat.add_le_add b b'

theorem addM (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) :
    Word e (RealTerm.neg (add x y)) (Nat.add k l) := by
  rw [RealTerm.neg, add, neg_add]
  exact addP e _ _ k l h g

theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

theorem rightP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scaleRight x n) (Nat.mul n k) := by
  rw [scaleRight, mul_comm]; exact scaleP e x k n h

theorem rightM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scaleRight x n)) (Nat.mul n k) := by
  rw [scaleRight, mul_comm]; exact scaleM e x k n h

theorem natP (k n : Nat) (h : Word e 1 k) :
    Word e (RealTerm.nat n) (Nat.mul n k) := by
  simpa using scaleP e 1 k n h

theorem natM (k n : Nat) (h : Word e (RealTerm.neg 1) k) :
    Word e (RealTerm.neg (RealTerm.nat n)) (Nat.mul n k) := by
  simpa using scaleM e 1 k n h

/-- A word of score k is nonnegative (positive if s). -/
def Pass (k : Nat) (s : Bool) : Prop :=
  ∃ x, Word e x k ∧ (bif s then 0 < x else 0 ≤ x)

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

theorem ofEq (p : x = y) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.le

theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

theorem empty : Pass e 0 false := ⟨0, zeroP e, le_refl _⟩

theorem sum (k l : Nat) (s t : Bool) (h : Pass e k s) (g : Pass e l t) :
    Pass e (Nat.add k l) (s || t) := by
  obtain ⟨x, r, p⟩ := h
  obtain ⟨y, r', p'⟩ := g
  refine ⟨x + y, addP e _ _ _ _ r r', ?_⟩
  cases s <;> cases t
  · exact add_nonneg p p'
  · exact add_pos_of_nonneg_of_pos p p'
  · exact add_pos_of_pos_of_nonneg p p'
  · exact add_pos p p'

theorem mul (k : Nat) (s : Bool) (n : Nat) (h : Pass e k s) :
    Pass e (Nat.mul n.succ k) s := by
  obtain ⟨x, r, p⟩ := h
  refine ⟨_, scaleP e x k n.succ r, ?_⟩
  have pos : (0:ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
  cases s
  · exact mul_nonneg pos.le p
  · exact mul_pos pos p

end

section
variable (b c : Nat) (slots : Slots b c)

theorem concludeZero (x : ℝ) (k : Nat) (h : Word ⟨b, c, slots⟩ x k)
    (d : check b c k = true) : x = 0 :=
  decode _ x k h d

theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

theorem concludeLT (h : Pass ⟨b, c, slots⟩ k true) : x < y := by
  by_contra! p
  exact finish b c slots _
    (sum _ _ _ true false h (mul _ _ false n (ofLE _ _ _ _ _ hy hx p))) d

end

end Pack
end OAI.NumberTheory.Transcendence.Arith.LiftBounds
end

-- OAI.NumberTheory.Transcendence.Arith.Scl.Rules
section
/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds.Rules

private def den (binary : Bool) : ℝ := bif binary then Real.log 2 else 1

def L (binary : Bool) (x : ℝ) : ℝ :=
  bif binary then Real.logb 2 x else Real.log x

private theorem L_eq (b : Bool) (x : ℝ) : L b x = Real.log x / den b := by
  cases b
  · simp [L, den]
  · rfl

variable {b : Bool} {x y : ℝ}

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

section
def sgn (neg : Bool) (x : ℝ) : ℝ := bif neg then -x else x
def swell (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then x else (↑(2 ^ n : Nat):ℝ) * x
def amount (b : Bool) (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then L b x else L b x + (n : ℝ) * L b 2
end

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

private theorem L_bound (hx : 0 ≤ x) : 65536 * L b x < x + 1048576 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 17 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

private theorem L_small (hx : 0 ≤ x) : 4 * L b x < x + 8 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 3 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem log_rules (b : Bool) (x : ℝ) :
    (x ≤ 0 → 0 ≤ x → L b x = 0) ∧
    (0 ≤ x → ↑(65536 : ℕ) * L b x < x + (↑(1048576 : ℕ) * 1)) ∧
    (x ≤ 0 → ↑(65536 : ℕ) * L b x < (- x) + (↑(1048576 : ℕ) * 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro h g; simp [le_antisymm h g, L_eq]
  · simpa [RealTerm.scale] using L_bound (b := b) h
  · simpa [RealTerm.scale, L_neg] using L_bound (b := b) (neg_nonneg.mpr h)

theorem weak_growth (b : Bool) (x : ℝ) :
    (0 ≤ x → ↑(4 : ℕ) * L b x < x + (↑(8 : ℕ) * 1)) ∧
    (x ≤ 0 → ↑(4 : ℕ) * L b x < (- x) + (↑(8 : ℕ) * 1)) := by
  constructor <;> intro h
  · simpa [RealTerm.scale] using L_small (b := b) h
  · simpa [RealTerm.scale, L_neg] using
      L_small (b := b) (neg_nonneg.mpr h)

theorem one_rule : (0 : ℝ) < 1 := by norm_num
theorem log_one_rule (b : Bool) : L b 1 = 0 := by simp [L_eq]

theorem add_rule (x y : ℝ) : x + y = x + y := rfl
theorem neg_rule (x : ℝ) : -x = - x := rfl
theorem sub_rule (x y : ℝ) : x - y = x + (- y) := sub_eq_add_neg x y

theorem mul_rules (b : Bool) (x y : ℝ) :
    (0 < x → 0 < y → 0 < x * y) ∧
    (0 < x → y < 0 → x * y < 0) ∧
    (x < 0 → 0 < y → x * y < 0) ∧
    (x < 0 → y < 0 → 0 < x * y) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
    (0 ≤ x → x ≤ 0 → x * y = 0) ∧
    (0 ≤ y → y ≤ 0 → x * y = 0) ∧
    (0 < x * y → L b (x * y) = L b x + L b y) ∧
    (x * y < 0 → L b (x * y) = L b x + L b y) := by
  have h (e : x * y ≠ 0) := L_mul (b := b) (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)

  exact ⟨mul_pos, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, mul_pos_of_neg_of_neg,
    mul_nonneg, mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
    mul_nonneg_of_nonpos_of_nonpos,
    fun p q => by simp [le_antisymm q p], fun p q => by simp [le_antisymm q p],
    fun p => h p.ne', fun p => h p.ne⟩

private theorem weak_mul {x y : ℝ} (hy : 1 ≤ y) :
    L b (x * y) ≤ L b x + L b y := by
  by_cases e : x = 0
  · have := L_le (b := b) zero_lt_one hy
    rw [e, zero_mul]
    rw [log_one_rule] at this
    exact le_add_of_nonneg_right this
  · exact (L_mul e (zero_lt_one.trans_le hy).ne').le

theorem weak_mul_rules (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x + L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x + L b y) :=
  ⟨weak_mul, fun h => by rw [add_comm, mul_comm]; exact weak_mul h⟩

theorem weak_le (b : Bool) (x y : ℝ) (h : x ≤ y) (hx : 0 ≤ x) (hy : 0 ≤ L b y) :
    L b x ≤ L b y := by
  rcases hx.eq_or_lt with e|p
  · simpa [← e, L_eq] using hy
  · exact L_le p h

theorem mulAbs (b : Bool) (x y : ℝ) :
    (0 < |x * y| → 0 < |x|) ∧
    (0 < |x * y| → 0 < |y|) ∧
    (0 < |x| → 0 < |y| → 0 < |x * y|) ∧
    (0 < |x * y| → L b (x * y) = L b x + L b y) := by
  simp only [abs_pos]
  exact ⟨left_ne_zero_of_mul, right_ne_zero_of_mul, mul_ne_zero,
    fun h => L_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)⟩

theorem invAbs (x : ℝ) :
    (0 < |x| → 0 < |x⁻¹|) ∧
    (0 < |x⁻¹| → 0 < |x|) := by simp

theorem negAbs (x : ℝ) : |-x| = |x| := abs_neg x

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = - L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

theorem div_rule (x y : ℝ) : x / y = x * y⁻¹ := div_eq_mul_inv x y

theorem abs_rules (b : Bool) (x : ℝ) :
    0 ≤ |x| ∧ x ≤ |x| ∧ (- x) ≤ |x| ∧
    (0 ≤ x → |x| = x) ∧ (x ≤ 0 → |x| = - x) ∧
    L b |x| = L b x :=
  ⟨abs_nonneg x, le_abs_self x, neg_le_abs x, abs_of_nonneg,
    abs_of_nonpos, by simp [L_eq]⟩

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

theorem min_rules (x y : ℝ) :
    min x y ≤ x ∧ min x y ≤ y ∧
    (x ≤ y → min x y = x) ∧ (y ≤ x → min x y = y) :=
  ⟨min_le_left .., min_le_right .., min_eq_left, min_eq_right⟩

theorem norm_rule (x : ℝ) : ‖x‖ = |x| := Real.norm_eq_abs _

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

def Scale (z x : ℝ) (s : Bool) (n d : Nat) : Prop := z = sgn s ((n : ℝ) / d * x)

namespace Scale

theorem zero : Scale 0 1 false 0 1 := by simp [Scale, sgn]
theorem one : Scale 1 1 false 1 1 := by simp [Scale, sgn]
theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]
theorem logOne (b : Bool) : Scale (L b 1) 1 false 0 1 := by rw [log_one_rule]; exact zero

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]
theorem int (n : Nat) : Scale ((n : ℤ):ℝ) 1 false n 1 := by simp [Scale, sgn]
theorem intNeg (n : Nat) : Scale ((-(n : ℤ):ℤ) : ℝ) 1 true n 1 := by simp [Scale, sgn]

theorem decimal (m e : Nat) : Scale (OfScientific.ofScientific m true e) 1 false m (10 ^ e) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl]
  simp [Scale, sgn, NNRat.cast_divNat]
theorem decimalPos (m e : Nat) : Scale (OfScientific.ofScientific m false e) 1 false (m * 10 ^ e) 1 := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true]
  simp [Scale, sgn]

theorem negate (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (-x) 1 (!s) n d := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem pow (x : ℝ) (k n d : Nat) (h : Scale x 1 false n d) :
    Scale (x ^ k) 1 false (n ^ k) (d ^ k) := by
  unfold Scale at *
  rw [h]
  simp [sgn, div_pow]

theorem mul (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x * y) 1 (s != t) (n * p) (d * q) := by
  unfold Scale at *
  rw [h, g]
  cases s <;> cases t <;> simp [sgn, div_mul_div_comm]

theorem div (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x / y) 1 (s != t) (n * q) (d * p) := by
  rw [div_eq_mul_inv]; exact mul _ _ _ _ _ _ _ _ h (inv _ _ _ _ g)

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

def coeff (n : Nat) (x : ℝ) := bif n.beq 1 then x else ↑(n : ℕ) * x

private theorem coeff_eq (n : Nat) (x : ℝ) : coeff n x = n * x := by
  by_cases h : n = 1
  · simp [h]; rfl
  · have : n.beq 1 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [coeff, this]; rfl

theorem linear (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n (d + 1)) :
    coeff (d + 1) z = sgn s (coeff n x) := by
  unfold Scale at h
  rw [coeff_eq, h, coeff_eq]
  cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, mul_neg, ← mul_assoc,
    mul_div_cancel₀ _ (show ((d + 1 : Nat):ℝ) ≠ 0 by positivity)]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

def K (b : Bool) (n d : Nat) := L b ((n : ℝ) / d)

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x + K b n d) ∧
    (x < 0 → L b z = L b x + K b n d) := by
  unfold Scale at h
  rw [h, Lsign, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem liftUnit (b : Bool) (z : ℝ) (s : Bool) (n d : Nat) (h : Scale z 1 s n d) :
    L b z = K b n d := by
  unfold Scale at h
  rw [h, Lsign, mul_one, K]

theorem liftZero (b : Bool) (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) :
    L b z = 0 := by simp [zeroLinear _ _ _ _ h, L_eq]

theorem liftSame (b : Bool) (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s (d + 1) (d + 1)) :
    L b z = L b x := by
  unfold Scale at h
  rw [h, Lsign, div_self (by positivity), one_mul]

theorem scaleAbs (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    ↑(d : ℕ) * |z| = ↑(n : ℕ) * |x| ∧
    (0 < |x| → L b z = L b x + K b n d) := by
  constructor
  · unfold Scale at h; rw [h]
    cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, abs_neg, abs_mul,
      abs_of_pos (div_pos (pos p).1 (pos p).2), ← mul_assoc, mul_div_cancel₀ _ (pos p).2.ne']
  · intro hx
    rcases (lt_or_gt_of_ne (abs_pos.mp hx)) with g|g
    · exact (lift b z x s n d h p).2 g
    · exact (lift b z x s n d h p).1 g

theorem K1 (b : Bool) : K b 1 1 = 0 := by simp [K, L_eq]
theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

theorem Kdiv (b : Bool) (n d : Nat) (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    K b n d = K b n 1 + (- (K b d 1)) := by
  simp [K, L_eq, Real.log_div (pos p).1.ne' (pos p).2.ne', sub_eq_add_neg, add_div, neg_div]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = - (K b d 1) := by simp [K, L_eq, neg_div]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = ↑(k : ℕ) * K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = ↑(k : ℕ) * K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = (↑(k : ℕ) * K b u 1) + K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    ↑(l : ℕ) * L b 2 ≤ ↑(d : ℕ) * K b n 1 ∧
    ↑(d : ℕ) * K b n 1 ≤ ↑(u : ℕ) * L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

def Priced (b : Bool) (m n : Nat) (l : ℝ) :=
  0 < (m : ℝ) ∧ 0 < (n : ℝ) ∧ K b m n = l

theorem charge (b : Bool) (m n : Nat) (p : ((1 : Nat).ble m && (1 : Nat).ble n) = true) :
    Priced b m n (K b m n) := ⟨(pos p).1, (pos p).2, rfl⟩

theorem chargeInv (b : Bool) (m n : Nat) (p : ((1 : Nat).ble m && (1 : Nat).ble n) = true) :
    Priced b n m (-K b m n) := by
  refine ⟨(pos p).2, (pos p).1, ?_⟩
  simp [K, L_eq, Real.log_div (pos p).1.ne' (pos p).2.ne', Real.log_div (pos p).2.ne' (pos p).1.ne',
    ← neg_div]

theorem ratioLe (b sx sy : Bool) (x y : ℝ) (m n : Nat) (l : ℝ) (p : Priced b m n l)
    (hx : 0 < sgn sx x) (h : m * sgn sx x ≤ n * sgn sy y) : L b x + l ≤ L b y := by
  rw [add_comm, ← p.2.2, K, ← Lsign sx x, ← L_mul (div_pos p.1 p.2.1).ne' hx.ne', ← Lsign sy y]
  apply L_le (mul_pos (div_pos p.1 p.2.1) hx)
  rwa [div_mul_eq_mul_div, div_le_iff₀ p.2.1, mul_comm _ (n : ℝ)]

theorem ratioLt (b sx sy : Bool) (x y : ℝ) (m n : Nat) (l : ℝ) (p : Priced b m n l)
    (hx : 0 < sgn sx x) (h : m * sgn sx x < n * sgn sy y) : L b x + l < L b y := by
  rw [add_comm, ← p.2.2, K, ← Lsign sx x, ← L_mul (div_pos p.1 p.2.1).ne' hx.ne', ← Lsign sy y]
  apply L_lt (mul_pos (div_pos p.1 p.2.1) hx)
  rwa [div_mul_eq_mul_div, div_lt_iff₀ p.2.1, mul_comm _ (n : ℝ)]

end Scale

theorem log_two_false :
    ↑(69 : ℕ) * 1 < ↑(100 : ℕ) * L false 2 ∧ ↑(100 : ℕ) * L false 2 < ↑(70 : ℕ) * 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem real_log_false (x : ℝ) : Real.log x = L false x := by simp [L_eq, den]
-- In binary mode define the constant via `Real.log 2`, including the log₂ relation 1·c=c.
theorem real_log_true (x : ℝ) : Real.log x = Real.log 2 * L true x := by
  rw [L_eq]
  exact (mul_div_cancel₀ _ (den_pos true).ne').symm

theorem real_log_two :
    ↑(69 : ℕ) * 1 < ↑(100 : ℕ) * Real.log 2 ∧ ↑(100 : ℕ) * Real.log 2 < ↑(70 : ℕ) * 1 := by
  rw [real_log_false]
  exact log_two_false

theorem logb_rule (b : Bool) (x y : ℝ) : Real.logb x y = L b y / L b x := by
  rw [L_eq, L_eq, div_div_div_cancel_right₀ (den_pos b).ne']
  rfl

theorem logb_two_rule (x : ℝ) : Real.logb 2 x = L true x := by rw [L_eq]; rfl

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]
theorem exp_true (x : ℝ) :
    0 < Real.exp x ∧ L true (Real.exp x) = x / Real.log 2 := by simp [L_eq, den, Real.exp_pos]

theorem rpow_rules (b : Bool) (x y : ℝ) :
    (0 ≤ x → 0 ≤ x ^ y) ∧ (0 < x → 0 < x ^ y) ∧
    (0 ≤ x → L b (x ^ y) = y * L b x) ∧
    (0 ≤ y → y ≤ 0 → x ^ y = 1) ∧
    (0 ≤ x → x ≤ 0 → y < 0 → x ^ y = 0) ∧
    (0 ≤ x → x ≤ 0 → 0 < y → x ^ y = 0) := by
  refine ⟨fun h => Real.rpow_nonneg h _, fun h => Real.rpow_pos_of_pos h _, ?_,
    fun h k => by simp [le_antisymm k h],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne']⟩
  intro h
  rcases h.eq_or_lt with h|h
  · by_cases e : y = 0
    · simp [e, L_eq]
    · simp [← h, Real.zero_rpow e, L_eq]
  · rw [L_eq, L_eq, Real.log_rpow h, mul_div_assoc]

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

theorem npowLit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (↑(n : ℕ) * L b x) ∧
    (0 ≤ x → x ≤ 0 → x ^ n = 0) :=
  ⟨fun p => pow_nonneg p n, fun p => pow_pos p n, npowLog b x n,
    fun p q => by rw [le_antisymm q p, zero_pow (show 0 < n from Nat.le_of_ble_eq_true hn).ne']⟩

/-- The two here may be a defeq cast form. -/
theorem npowTwo (x : ℝ) (n : ℕ) (e : x = 2) :
    0 < x ^ n ∧ L true (x ^ n) = n := by
  rw [e, npowLog]
  norm_num [L_eq, den]

theorem rpowTwo (x y : ℝ) (e : x = 2) :
    0 < x ^ y ∧ L true (x ^ y) = y := by
  rw [e]
  refine ⟨by positivity, ?_⟩
  change Real.logb 2 ((2 : ℝ) ^ y) = y
  exact Real.logb_rpow (by norm_num) (by norm_num)

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

theorem zpow_rules (b : Bool) (x : ℝ) (n : ℤ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    (0 ≤ (n : ℝ) → (n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) ∧
    (0 ≤ x → x ≤ 0 → (n : ℝ) < 0 → x ^ n = 0) := by
  refine ⟨fun h => zpow_nonneg h _, fun h => zpow_pos h _, ?_, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_zpow, mul_div_assoc]
  · intro h k; rw [Int.cast_eq_zero.mp (le_antisymm k h), zpow_zero]
  · intro h k l; rw [le_antisymm k h, zero_zpow n (Int.cast_pos.mp l).ne']
  · intro h k l; rw [le_antisymm k h, zero_zpow n (by exact_mod_cast l.ne)]

theorem powEven (k : ℕ) : Even (k + k) := ⟨_, rfl⟩
theorem powOdd (k : ℕ) : Odd (2 * k + 1) := ⟨_, rfl⟩

theorem powEvenRules (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.pow_nonneg x, fun h => lt_of_le_of_ne (hn.pow_nonneg x) (pow_ne_zero n h.ne).symm⟩

theorem powOddRules (x : ℝ) (n : ℕ) (hn : Odd n) :
    (x ≤ 0 → x ^ n ≤ 0) ∧ (x < 0 → x ^ n < 0) :=
  ⟨hn.pow_nonpos, hn.pow_neg⟩

theorem powEither (x : ℝ) (n : ℕ) :
    x < 0 → 0 ≤ x ^ n → 0 < x ^ n :=
  fun h g => lt_of_le_of_ne g (pow_ne_zero n h.ne).symm

theorem powAbs (x : ℝ) (n : ℕ) :
    0 < |x| → 0 < |x ^ n| :=
  fun h => abs_pos.mpr (pow_ne_zero n (abs_pos.mp h))

theorem zpowEven (k : ℤ) : Even (k + k) := ⟨_, rfl⟩
theorem zpowOdd (k : ℤ) : Odd (2 * k + 1) := ⟨_, rfl⟩

theorem zpowEvenRules (x : ℝ) (n : ℤ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.zpow_nonneg x, fun h => lt_of_le_of_ne (hn.zpow_nonneg x) (zpow_ne_zero n h.ne).symm⟩

theorem zpowOddRules (x : ℝ) (n : ℤ) (hn : Odd n) :
    (x ≤ 0 → x ^ n ≤ 0) ∧ (x < 0 → x ^ n < 0) :=
  ⟨hn.zpow_nonpos, hn.zpow_neg⟩

theorem zpowEither (x : ℝ) (n : ℤ) :
    x < 0 → 0 ≤ x ^ n → 0 < x ^ n :=
  fun h g => lt_of_le_of_ne g (zpow_ne_zero n h.ne).symm

theorem zpowAbs (x : ℝ) (n : ℤ) :
    0 < |x| → 0 < |x ^ n| :=
  fun h => abs_pos.mpr (zpow_ne_zero n (abs_pos.mp h))

theorem sqrt_rule (x : ℝ) :
    Real.sqrt x = (max 0 x) ^ (1 / (2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m + n := Nat.cast_add ..
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_succ : (m.succ : ℝ) = m + 1 := Nat.cast_succ _
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
theorem nat_sub : ((m - n : ℕ):ℝ) = max ((m : ℝ) - n) 0 := by
  rcases le_total m n with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right]
    exact sub_nonpos_of_le (by exact_mod_cast h)
  · rw [Nat.cast_sub h, max_eq_left]
    exact sub_nonneg_of_le (by exact_mod_cast h)
theorem nat_min : ((min m n : ℕ):ℝ) = min (m : ℝ) n := by simp
theorem nat_max : ((max m n : ℕ):ℝ) = max (m : ℝ) n := by simp

theorem nat_div :
    ((m / n : ℕ):ℝ) ≤ (m : ℝ) / n ∧ (m : ℝ) / n < ((m / n : ℕ):ℝ) + 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    have h : m < (m / n + 1) * n := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)).mp (Nat.lt_succ_self _)
    exact_mod_cast And.intro (Nat.div_mul_le_self m n) h

theorem nat_floor (x : ℝ) :
    (⌊x⌋₊ : ℝ) ≤ max x 0 ∧ x < (⌊x⌋₊ : ℝ) + 1 := by
  refine ⟨?_, Nat.lt_floor_add_one x⟩
  rcases le_total x 0 with h|h
  · simp [Nat.floor_of_nonpos h]
  · rw [max_eq_left h]; exact Nat.floor_le h

theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) + 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
end Natural

section Integer
variable (m n : ℤ)

theorem int_nat (n : ℕ) : ((n : ℤ):ℝ) = n := by simp
theorem int_rules : (0 < (m : ℝ) → 1 ≤ (m : ℝ)) ∧ ((m : ℝ) < 0 → (m : ℝ) + 1 ≤ 0) := by
  constructor
  · exact_mod_cast (show 0 < m → 1 ≤ m by omega)
  · exact_mod_cast (show m < 0 → m + 1 ≤ 0 by omega)

theorem int_toNat : (m.toNat : ℝ) = max (m : ℝ) 0 := by exact_mod_cast (show (m.toNat : ℤ) = max m 0 by omega)
theorem int_natAbs : (m.natAbs : ℝ) = |(m : ℝ)| := by simp

theorem int_add : ((m + n : ℤ):ℝ) = m + n := Int.cast_add ..
theorem int_mul : ((m * n : ℤ):ℝ) = m * n := Int.cast_mul ..
theorem int_neg : ((-m : ℤ):ℝ) = - m := Int.cast_neg ..
theorem int_pow (k : ℕ) : ((m ^ k : ℤ):ℝ) = (m : ℝ) ^ k := by simp
theorem int_sub : ((m - n : ℤ):ℝ) = m + (- n) := by
  simp [sub_eq_add_neg]
theorem int_min : ((min m n : ℤ):ℝ) = min (m : ℝ) n := by simp
theorem int_max : ((max m n : ℤ):ℝ) = max (m : ℝ) n := by simp
theorem int_abs : ((|m|:ℤ) : ℝ) = |(m : ℝ)| := by simp

theorem int_floor (x : ℝ) :
    (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 :=
  ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
theorem int_ceil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x + 1 :=
  ⟨Int.le_ceil x, Int.ceil_lt_add_one x⟩
end Integer

theorem complex_norm (z : ℂ) : 0 ≤ ‖z‖ := norm_nonneg _

theorem pi_rules : 2 ≤ Real.pi ∧ Real.pi ≤ 4 := ⟨Real.two_le_pi, Real.pi_le_four⟩

end
end OAI.NumberTheory.Transcendence.Arith.LiftBounds.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds.Asym
open Filter Asymptotics

universe u v w

/-- Even the first n iterated logs beat t. -/
def Wide (b : Bool) (t : ℝ) : ℕ → ℝ → Prop
  | 0, x => t < x
  | n + 1, x => t < x ∧ Wide b t n (Rules.L b x)

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

private theorem eventually_wide : ∀ᶠ x in atTop, Wide b t n x := by
  induction n with
  | zero => simpa [Wide] using eventually_gt_atTop t
  | succ n ih =>
    have ht : Tendsto (Rules.L b) atTop atTop := by
      cases b
      · simpa [← funext Rules.real_log_false] using Real.tendsto_log_atTop
      · simpa [← funext Rules.logb_two_rule] using (Real.tendsto_logb_atTop (b:=2) (by norm_num))
    simpa [Wide] using (eventually_gt_atTop t).and (ht.eventually ih)

private theorem hasEscape : ∃ x, 0 < x ∧ Wide b t n x :=
  ((eventually_gt_atTop (0 : ℝ)).and (eventually_wide b t n)).exists

def escape : ℝ := (hasEscape b t n).choose

private theorem escape_ok : 0 < escape b t n ∧ Wide b t n (escape b t n) :=
  (hasEscape b t n).choose_spec

-- Specialize asymptotic hypotheses

theorem realTop (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  h.eventually (eventually_wide ..)

theorem realBot (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : Tendsto f l atBot) : ∀ᶠ i in l, Wide b t n (- f i) :=
  realTop b t n α l (fun i => - f i) (tendsto_neg_atBot_atTop.comp h)

theorem natTop (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  realTop b t n α l _ (tendsto_natCast_atTop_atTop.comp h)

theorem intTop (α : Type u) (l : Filter α) (f : α → ℤ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  realTop b t n α l _ (tendsto_intCast_atTop_atTop.comp h)

theorem intBot (α : Type u) (l : Filter α) (f : α → ℤ)
    (h : Tendsto f l atBot) : ∀ᶠ i in l, Wide b t n (- f i : ℤ) :=
  intTop b t n α l (fun i => - f i) (tendsto_neg_atBot_atTop.comp h)

theorem realNhds (α : Type u) (l : Filter α) (f : α → ℝ)
    (x : ℝ) (h : Tendsto f l (nhds x)) :
    ∀ᶠ i in l, Wide b t n (escape b t n) ∧ |f i - x| * escape b t n < 1 := by
  obtain ⟨he, hw⟩ := escape_ok b t n
  exact (Metric.tendsto_nhds.mp h (1 / escape b t n) (by positivity)).mono
    (fun i hi => ⟨hw, (lt_div_iff₀ he).mp (by simpa [Real.dist_eq] using hi)⟩)

theorem idTendsto (α : Type u) (l : Filter α) :
    Tendsto (fun x => x) l l := tendsto_id

section
variable (α : Type u) (E : Type v) (F : Type w) [Norm E] [Norm F]
    (l : Filter α) (f : α → E) (g : α → F)

theorem little (h : IsLittleO l f g) :
    ∀ᶠ i in l, Wide b t n (escape b t n) ∧ ‖f i‖ * escape b t n ≤ ‖g i‖ := by
  obtain ⟨he, hw⟩ := escape_ok b t n
  refine (h.def (show 0 < (escape b t n)⁻¹ by positivity)).mono ?_
  intro i hi
  exact ⟨hw, (le_div_iff₀ he).mp (by simpa [div_eq_inv_mul] using hi)⟩

open Classical in
def cost : ℝ := if h : IsBigO l f g then 1+|h.bound.choose| else 1

theorem big (h : IsBigO l f g) :
    ∀ᶠ i in l, 0 < cost α E F l f g ∧ ‖f i‖ ≤ cost α E F l f g * |‖g i‖| := by
  rw [cost, dite_eq_left h]
  refine h.bound.choose_spec.mono ?_
  intro i hi
  refine ⟨by positivity, hi.trans <| (le_abs_self _).trans ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem bigIntro
    (h : ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, ‖f i‖ ≤ C * ‖g i‖) :
    IsBigO l f g :=
  isBigO_iff.mpr h.exists

theorem littleIntro
    (h : ∀ C : ℝ, 0 < C → ∀ᶠ i in l, ‖f i‖ ≤ C * ‖g i‖) :
    IsLittleO l f g :=
  isLittleO_iff.mpr (fun {_} => h _)
end

theorem realNhdsIntro (α : Type u) (l : Filter α) (f : α → ℝ) (x : ℝ)
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ i in l, |f i - x| < c) :
    Tendsto f l (nhds x) :=
  Metric.tendsto_nhds.mpr fun _ he => by simpa [Real.dist_eq] using h _ he

theorem realTopIntro (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : ∀ c : ℝ, ∀ᶠ i in l, c ≤ f i) :
    Tendsto f l atTop := tendsto_atTop.mpr h

theorem realBotIntro (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : ∀ c : ℝ, ∀ᶠ i in l, f i ≤ c) :
    Tendsto f l atBot := tendsto_atBot.mpr h

theorem natTopIntro (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : ∀ c : ℕ, ∀ᶠ i in l, c ≤ f i) :
    Tendsto f l atTop := tendsto_atTop.mpr h

theorem natBot (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : Tendsto f l atBot) : ∀ᶠ i in l, f i ≤ 0 := tendsto_atBot.mp h 0

theorem natBotIntro (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : ∀ c : ℕ, ∀ᶠ i in l, f i ≤ c) :
    Tendsto f l atBot := tendsto_atBot.mpr h

theorem intTopIntro (α : Type u) (l : Filter α) (f : α → ℤ)
    (h : ∀ c : ℤ, ∀ᶠ i in l, c ≤ f i) :
    Tendsto f l atTop := tendsto_atTop.mpr h

theorem intBotIntro (α : Type u) (l : Filter α) (f : α → ℤ)
    (h : ∀ c : ℤ, ∀ᶠ i in l, f i ≤ c) :
    Tendsto f l atBot := tendsto_atBot.mpr h

-- Pack events
theorem andEvent (α : Type u) (l : Filter α) (p q : α → Prop)
    (h : ∀ᶠ i in l, p i) (k : ∀ᶠ i in l, q i) :
    ∀ᶠ i in l, p i ∧ q i :=
  h.and k

-- Build envelope of outer terms
def costOf (n : ℕ) (x : ℝ) : ℝ := |n * x|
def envelope (x y : ℝ) := max x y

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

-- Plain comparisons, including negated comparisons (for goals)
theorem realNLe (a b : ℝ) (h : ¬a ≤ b) : b < a := lt_of_not_ge h
theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h
theorem realNEq (a b : ℝ) (h : ¬a = b) :
    (a ≤ b → a < b) ∧ (b ≤ a → b < a) :=
  ⟨fun h' => lt_of_le_of_ne h' h, fun h' => lt_of_le_of_ne h' (Ne.symm h)⟩

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem natEq (a b : ℕ) (h : a = b) : (a : ℝ) = b := by rw [h]
theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)
theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)
theorem natNLt (a b : ℕ) (h : ¬a < b) : (b : ℝ) ≤ a := natLe b a (le_of_not_gt h)

theorem intLe (a b : ℤ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem intEq (a b : ℤ) (h : a = b) : (a : ℝ) = b := by rw [h]
theorem intLt (a b : ℤ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)
theorem intNLe (a b : ℤ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  intLt b a (lt_of_not_ge h)
theorem intNLt (a b : ℤ) (h : ¬a < b) : (b : ℝ) ≤ a := intLe b a (le_of_not_gt h)

theorem natNEq (a b : ℕ) (h : ¬a = b) :
    ((a : ℝ) ≤ b → RealTerm.add a 1 ≤ b) ∧ ((b : ℝ) ≤ a → RealTerm.add b 1 ≤ a) := by
  constructor
  · intro g
    exact (natLt a b (lt_of_le_of_ne (by exact_mod_cast g) h)).2
  · intro g
    exact (natLt b a (lt_of_le_of_ne (by exact_mod_cast g) (Ne.symm h))).2

theorem intNEq (a b : ℤ) (h : ¬a = b) :
    ((a : ℝ) ≤ b → RealTerm.add a 1 ≤ b) ∧ ((b : ℝ) ≤ a → RealTerm.add b 1 ≤ a) := by
  constructor
  · intro g
    exact (intLt a b (lt_of_le_of_ne (by exact_mod_cast g) h)).2
  · intro g
    exact (intLt b a (lt_of_le_of_ne (by exact_mod_cast g) (Ne.symm h))).2

theorem elimFalse (_h : False) : (0 : ℝ) < 0 := _h.elim

-- Arithmetic antecedents as guards
theorem notLe (a b : ℝ) (h : b < a) : ¬a ≤ b := h.not_ge
theorem notLt (a b : ℝ) (h : b ≤ a) : ¬a < b := h.not_gt
theorem ne (a b : ℝ) (h : 0 < |a - b|) : a ≠ b := sub_ne_zero.mp (abs_pos.mp h)
theorem neR (a : ℝ) (h : 0 < |a|) : a ≠ 0 := abs_pos.mp h
theorem neL (a : ℝ) (h : 0 < |a|) : 0 ≠ a := Ne.symm (neR a h)
theorem neR' (a : ℝ) (h : a ≠ 0) : 0 < |a| := abs_pos.mpr h
theorem neL' (a : ℝ) (h : 0 ≠ a) : 0 < |a| := abs_pos.mpr h.symm
theorem doubleNeg (p : Prop) (h : p) : ¬¬p := fun f => f h

namespace Nat

variable (a b : Nat)

theorem le (h : (a : ℝ) ≤ b) : a ≤ b := by exact_mod_cast h
theorem lt (h : (a : ℝ) < b) : a < b := by exact_mod_cast h
theorem eq (h : (a : ℝ) ≤ b) (g : (b : ℝ) ≤ a) : a = b :=
  le_antisymm (le _ _ h) (le _ _ g)
theorem notLe (h : (b : ℝ) < a) : ¬a ≤ b := (lt _ _ h).not_ge
theorem notLt (h : (b : ℝ) ≤ a) : ¬a < b := (le _ _ h).not_gt
theorem ne (h : 0 < |(a : ℝ) - b|) : a ≠ b :=
  fun e => Asym.ne _ _ h (by rw [e])

end Nat

namespace Int

variable (a b : Int)

theorem le (h : (a : ℝ) ≤ b) : a ≤ b := by exact_mod_cast h
theorem lt (h : (a : ℝ) < b) : a < b := by exact_mod_cast h
theorem eq (h : (a : ℝ) ≤ b) (g : (b : ℝ) ≤ a) : a = b :=
  le_antisymm (le _ _ h) (le _ _ g)
theorem notLe (h : (b : ℝ) < a) : ¬a ≤ b := (lt _ _ h).not_ge
theorem notLt (h : (b : ℝ) ≤ a) : ¬a < b := (le _ _ h).not_gt
theorem ne (h : 0 < |(a : ℝ) - b|) : a ≠ b :=
  fun e => Asym.ne _ _ h (by rw [e])

end Int

end OAI.NumberTheory.Transcendence.Arith.LiftBounds.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into proof assistant proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds

noncomputable section
section
namespace RealTerm

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h
theorem notLe (a b : ℝ) (h : a ≤ b → False) : b < a := lt_of_not_ge h

theorem reflex (a : ℝ) : a ≤ a := le_refl _
theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge
theorem antisymm (a b : ℝ) (h : a ≤ b) (g : b ≤ a) : a = b := le_antisymm h g

end RealTerm
end
end
end OAI.NumberTheory.Transcendence.Arith.LiftBounds
end

-- OAI.NumberTheory.Transcendence.Arith.Scl.Generate
section
namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem zero (d : ℝ) : d * 0 = 0 := mul_zero d
theorem neg (d x y : ℝ) (e : d * x = y) : d * (-x) = -y := by rw [mul_neg, e]

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem scaleR (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (x * n) = n * y :=
  by rw [mul_comm x]; exact scale d n x y e
theorem nat (d : ℝ) (n : Nat) (y : ℝ) (e : d * 1 = y) : d * n = n * y :=
  by simpa using scale d n 1 y e

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

theorem gap (x y : ℝ) : y = x + (y - x) := (add_sub_cancel _ _).symm
theorem gapL (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    a = b + -(d * (y - x)) := by rw [mul_sub, e, f]; ring

theorem gapR (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    b = a + d * (y - x) := by rw [mul_sub, e, f]; ring

theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.LiftBounds.Monomial
end

-- OAI.NumberTheory.Transcendence.Arith.Scl.Cuts
section
namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
theorem negLe (p : d < 0) (h : x ≤ y) : b ≤ a := by
  rw [← e, ← f]; exact mul_le_mul_of_nonpos_left h p.le
theorem negLt (p : d < 0) (h : x < y) : b < a := by
  rw [← e, ← f]; exact mul_lt_mul_of_neg_left h p
end
end OAI.NumberTheory.Transcendence.Arith.LiftBounds.Project
end

-- OAI.NumberTheory.Transcendence.Arith.Scl.Search
section
namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
theorem revLe (f : P → a ≤ b) (x : b < a) (p : P) : False := x.not_ge (f p)
theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
theorem revEq' (f : P → a = b) (x : a < b) (p : P) : False := x.ne (f p)
end

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f
theorem eqId (x : ℝ) : x = x := rfl
theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h
theorem liftLt (b : Bool) (x y : ℝ) (h : x < y) (p : 0 < x) : Rules.L b x < Rules.L b y :=
  Rules.compareLt b false false 0 0 x y p h
theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y
end OAI.NumberTheory.Transcendence.Arith.LiftBounds
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

variable {b c d : ℕ} {s : Slots b c} {t : Slots b d} {x y : ℝ}

abbrev stack (x : ℝ) (t : Slots b d) : Slots b (up b d) := Slots.cons d x t

theorem start (s : Slots b c) : Suffix s s := full b c s

theorem step (h : Suffix s (.cons d x t)) : Suffix s t := tail b c s d x t h

theorem plusW (h : Suffix s (.cons d x t)) : Word ⟨b,c,s⟩ x (pos c d) :=
  atomP b c s d x t h

theorem minusW (h : Suffix s (.cons d x t)) : Word ⟨b,c,s⟩ (RealTerm.neg x) (neg c d) :=
  atomM b c s d x t h

variable {e : Env} {k l : ℕ} {r r' : Bool}

abbrev aP (h : Word e x k) (g : Word e y l) := addP e x y k l h g
abbrev aM (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) := addM e x y k l h g
abbrev nM (h : Word e x k) := negM e x k h
abbrev sP (n : ℕ) (h : Word e x k) := scaleP e x k n h
abbrev sM (n : ℕ) (h : Word e (RealTerm.neg x) k) := scaleM e x k n h
abbrev testLE (h : Word e (RealTerm.neg x) k) (g : Word e y l) (p : x ≤ y) := ofLE e x y k l h g p
abbrev testLT (h : Word e (RealTerm.neg x) k) (g : Word e y l) (p : x < y) := ofLT e x y k l h g p
abbrev testEq (h : Word e (RealTerm.neg x) k) (g : Word e y l) (p : x = y) := ofEq e x y k l h g p
abbrev testRev (h : Word e (RealTerm.neg x) k) (g : Word e y l) (p : y = x) := ofEqRev e x y k l h g p
abbrev sumW (h : Pass e k r) (g : Pass e l r') := Pack.sum e k l r r' h g
abbrev mulW (n : ℕ) (h : Pass e k r) := Pack.mul e k r n h
abbrev endW (h : Pass ⟨b,c,s⟩ k true) := finish b c s k h

variable {kx ky : ℕ}
theorem endLE (hx : Word ⟨b,c,s⟩ x kx) (hy : Word ⟨b,c,s⟩ (RealTerm.neg y) ky)
    (n : ℕ) (h : Pass ⟨b,c,s⟩ k r)
    (hc : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true) : x ≤ y :=
  concludeLE b c s k x y kx ky hx hy n hc r h

theorem endLT (hx : Word ⟨b,c,s⟩ x kx) (hy : Word ⟨b,c,s⟩ (RealTerm.neg y) ky)
    (n : ℕ) (h : Pass ⟨b,c,s⟩ k true)
    (hc : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true) : x < y :=
  concludeLT b c s k x y kx ky hx hy n hc h

end OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

end
end

section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.LiftBounds
open Pack

structure StrongLT (x y : ℝ) : Prop where
  lt : x < y

theorem strict_iff {a b : ℝ} : StrongLT a b ↔ a < b :=
  ⟨StrongLT.lt, StrongLT.mk⟩

theorem strongTest {e : Env} {x y : ℝ} {k l : ℕ} (h : Word e (RealTerm.neg x) k)
    (g : Word e y l) (p : StrongLT x y) : Pass e (Nat.add k l) true :=
  ofLT e x y k l h g p.lt

theorem strongAsymnatLt : ∀ (a b : ℕ), a < b → StrongLT (↑a) (↑b) ∧ RealTerm.add (↑a) 1 ≤ ↑b := by
  simpa only [strict_iff] using @Asym.natLt

theorem strongAsymnatNLe : ∀ (a b : ℕ), ¬a ≤ b → StrongLT (↑b) (↑a) ∧ RealTerm.add (↑b) 1 ≤ ↑a := by
  simpa only [strict_iff] using @Asym.natNLe

theorem strongAsymrealNLe : ∀ (a b : ℝ), ¬a ≤ b → StrongLT (b) (a) := by
  simpa only [strict_iff] using @Asym.realNLe

theorem strongAsymwideHead : ∀ (b : Bool) (t : ℝ) (n : ℕ) (x : ℝ), Asym.Wide b t n x → StrongLT (t) (x) := by
  simpa only [strict_iff] using @Asym.wideHead

theorem strongProjectposLe : ∀ (d x y a b : ℝ), d * x = a → d * y = b → StrongLT (0) (d) → x ≤ y → a ≤ b := by
  simpa only [strict_iff] using @Project.posLe

theorem strongRealTermnotLe : ∀ (a b : ℝ), (a ≤ b → False) → StrongLT (b) (a) := by
  simpa only [strict_iff] using @RealTerm.notLe

theorem strongRealTermnotLt : ∀ (a b : ℝ), ( StrongLT (a) (b) → False) → b ≤ a := by
  simpa only [strict_iff] using @RealTerm.notLt

theorem strongRealTermweaken : ∀ (a b : ℝ), StrongLT (a) (b) → a ≤ b := by
  simpa only [strict_iff] using @RealTerm.weaken

theorem strongRulesScalelift : ∀ (b : Bool) (z x : ℝ) (s : Bool) (n d : ℕ), Rules.Scale z x s n d → (Nat.ble 1 n && Nat.ble 1 d) = true → ( StrongLT (0) (x) → Rules.L b z = RealTerm.add (Rules.L b x) (Rules.Scale.K b n d)) ∧ ( StrongLT (x) (0) → Rules.L b z = RealTerm.add (Rules.L b x) (Rules.Scale.K b n d)) := by
  simpa only [strict_iff] using @Rules.Scale.lift

theorem strongRulescompareLe : ∀ (b sx sy : Bool) (m n : ℕ) (x y : ℝ), StrongLT (0) (Rules.sgn sx x) → Rules.swell m (Rules.sgn sx x) ≤ Rules.swell n (Rules.sgn sy y) → Rules.amount b m x ≤ Rules.amount b n y := by
  simpa only [strict_iff] using @Rules.compareLe

theorem strongRulescompareLt : ∀ (b sx sy : Bool) (m n : ℕ) (x y : ℝ), StrongLT (0) (Rules.sgn sx x) → StrongLT (Rules.swell m (Rules.sgn sx x)) (Rules.swell n (Rules.sgn sy y)) → StrongLT (Rules.amount b m x) (Rules.amount b n y) := by
  simpa only [strict_iff] using @Rules.compareLt

theorem strongRulesexp_false : ∀ (x : ℝ), StrongLT (0) (Real.exp x) ∧ Rules.L false (Real.exp x) = x := by
  simpa only [strict_iff] using @Rules.exp_false

theorem strongRulesinv_rules : ∀ (b : Bool) (x : ℝ), Rules.L b x⁻¹ = RealTerm.neg (Rules.L b x) ∧ ( StrongLT (0) (x) → StrongLT (0) (x⁻¹) ) ∧ ( StrongLT (x) (0) → StrongLT (x⁻¹) (0) ) ∧ (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  simpa only [strict_iff] using @Rules.inv_rules

theorem strongRuleslog_rules : ∀ (b : Bool) (x : ℝ), (x ≤ 0 → 0 ≤ x → Rules.L b x = 0) ∧ (0 ≤ x → StrongLT (RealTerm.scale 65536 (Rules.L b x)) (RealTerm.add x (RealTerm.scale 1048576 1)) ) ∧ (x ≤ 0 → StrongLT (RealTerm.scale 65536 (Rules.L b x)) (RealTerm.add (RealTerm.neg x) (RealTerm.scale 1048576 1)) ) := by
  simpa only [strict_iff] using @Rules.log_rules

theorem strongRuleslog_two_false : StrongLT (RealTerm.scale 69 1) (RealTerm.scale 100 (Rules.L false 2)) ∧ StrongLT (RealTerm.scale 100 (Rules.L false 2)) (RealTerm.scale 70 1) := by
  simpa only [strict_iff] using @Rules.log_two_false

theorem strongRulesmul_rules : ∀ (b : Bool) (x y : ℝ), ( StrongLT (0) (x) → StrongLT (0) (y) → StrongLT (0) (x * y) ) ∧ ( StrongLT (0) (x) → StrongLT (y) (0) → StrongLT (x * y) (0) ) ∧ ( StrongLT (x) (0) → StrongLT (0) (y) → StrongLT (x * y) (0) ) ∧ ( StrongLT (x) (0) → StrongLT (y) (0) → StrongLT (0) (x * y) ) ∧ (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧ (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧ (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧ (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧ (0 ≤ x → x ≤ 0 → x * y = 0) ∧ (0 ≤ y → y ≤ 0 → x * y = 0) ∧ ( StrongLT (0) (x * y) → Rules.L b (x * y) = RealTerm.add (Rules.L b x) (Rules.L b y)) ∧ ( StrongLT (x * y) (0) → Rules.L b (x * y) = RealTerm.add (Rules.L b x) (Rules.L b y)) := by
  simpa only [strict_iff] using @Rules.mul_rules

theorem strongRulesnat_ceil : ∀ (x : ℝ), x ≤ ↑⌈x⌉₊ ∧ StrongLT (↑⌈x⌉₊) (RealTerm.add (max x 0) 1) ∧ (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  simpa only [strict_iff] using @Rules.nat_ceil

theorem strongRulesnat_rules : ∀ (m : ℕ), 0 ≤ (m:ℝ) ∧ ( StrongLT (0) (↑m) → 1 ≤ (m:ℝ)) := by
  simpa only [strict_iff] using @Rules.nat_rules

theorem strongRulesnpowLit : ∀ (b : Bool) (x : ℝ) (n : ℕ), Nat.ble 1 n = true → (0 ≤ x → 0 ≤ x ^ n) ∧ ( StrongLT (0) (x) → StrongLT (0) (x ^ n) ) ∧ Rules.L b (x ^ n) = RealTerm.scale n (Rules.L b x) ∧ (0 ≤ x → x ≤ 0 → x ^ n = 0) := by
  simpa only [strict_iff] using @Rules.npowLit

theorem strongRulesone_rule : StrongLT (0) (1) := by
  simpa only [strict_iff] using @Rules.one_rule

theorem strongRulespowEvenRules : ∀ (x : ℝ) (n : ℕ), Even n → 0 ≤ x ^ n ∧ ( StrongLT (x) (0) → StrongLT (0) (x ^ n) ) := by
  simpa only [strict_iff] using @Rules.powEvenRules

theorem strongRulespow_rules : ∀ (b : Bool) (x : ℝ) (n : ℕ), (0 ≤ x → 0 ≤ x ^ n) ∧ ( StrongLT (0) (x) → StrongLT (0) (x ^ n) ) ∧ Rules.L b (x ^ n) = ↑n * Rules.L b x ∧ ((n:ℝ) ≤ 0 → x ^ n = 1) ∧ (0 ≤ x → x ≤ 0 → StrongLT (0) (↑n) → x ^ n = 0) := by
  simpa only [strict_iff] using @Rules.pow_rules

theorem strongRulesrpow_rules : ∀ (b : Bool) (x y : ℝ), (0 ≤ x → 0 ≤ x ^ y) ∧ ( StrongLT (0) (x) → StrongLT (0) (x ^ y) ) ∧ (0 ≤ x → Rules.L b (x ^ y) = y * Rules.L b x) ∧ (0 ≤ y → y ≤ 0 → x ^ y = 1) ∧ (0 ≤ x → x ≤ 0 → StrongLT (y) (0) → x ^ y = 0) ∧ (0 ≤ x → x ≤ 0 → StrongLT (0) (y) → x ^ y = 0) := by
  simpa only [strict_iff] using @Rules.rpow_rules

theorem strongchainSW : ∀ (a b c : ℝ), StrongLT (a) (b) → b ≤ c → StrongLT (a) (c) := by
  simpa only [strict_iff] using @chainSW

theorem strongchainWS : ∀ (a b c : ℝ), a ≤ b → StrongLT (b) (c) → StrongLT (a) (c) := by
  simpa only [strict_iff] using @chainWS

theorem strongliftLe : ∀ (b : Bool) (x y : ℝ), x ≤ y → StrongLT (0) (x) → Rules.L b x ≤ Rules.L b y := by
  simpa only [strict_iff] using @liftLe

theorem strongliftLt : ∀ (b : Bool) (x y : ℝ), StrongLT (x) (y) → StrongLT (0) (x) → StrongLT (Rules.L b x) (Rules.L b y) := by
  simpa only [strict_iff] using @liftLt

theorem strongrevEq : ∀ (P : Prop) (a b : ℝ), (P → a = b) → StrongLT (b) (a) → P → False := by
  simpa only [strict_iff] using @revEq

theorem strongrevEq' : ∀ (P : Prop) (a b : ℝ), (P → a = b) → StrongLT (a) (b) → P → False := by
  simpa only [strict_iff] using @revEq'

theorem strongrevLe : ∀ (P : Prop) (a b : ℝ), (P → a ≤ b) → StrongLT (b) (a) → P → False := by
  simpa only [strict_iff] using @revLe

theorem strongrevLt : ∀ (P : Prop) (a b : ℝ), (P → StrongLT (a) (b) ) → b ≤ a → P → False := by
  simpa only [strict_iff] using @revLt

theorem strongsplitGuard : ∀ (a b : ℝ), (a ≤ b → False) → ( StrongLT (b) (a) → False) → False := by
  simpa only [strict_iff] using @splitGuard

variable {b c k kx ky : ℕ} {s : Slots b c} {x y : ℝ}
theorem strongEndLT (hx : Word ⟨b,c,s⟩ x kx) (hy : Word ⟨b,c,s⟩ (RealTerm.neg y) ky)
    (n : ℕ) (h : Pass ⟨b,c,s⟩ k true)
    (hc : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true) : StrongLT x y :=
  ⟨endLT hx hy n h hc⟩

end OAI.NumberTheory.Transcendence.Arith.LiftBounds

end
end

