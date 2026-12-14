import Mathlib
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
namespace OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
section
namespace RealTerm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev zero : ℝ := 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev one : ℝ := 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev neg (a : ℝ) := -a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev add (a b : ℝ) := a + b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev scale (n : Nat) (a : ℝ) := n * a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev le (a b : ℝ) := a ≤ b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev lt (a b : ℝ) := a < b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev eq (a b : ℝ) := a = b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev scaleRight (a : ℝ) (n : Nat) := a * n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev nat (n : Nat) : ℝ := n

end RealTerm
end
end

namespace Pack
open RealTerm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def up (b d : Nat) : Nat := Nat.mul b.succ d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
inductive Slots (b : Nat) : Nat → Type where
  | nil : Slots b 1
  | cons (d : Nat) (x : ℝ) (s : Slots b d) : Slots b (up b d)

variable {b c : Nat}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private def Reps {c : Nat} (s : Slots b c) (m : Nat) (x : ℝ) (z : ℤ) : Prop :=
  match s with
  | .nil => x = 0 ∧ z = 0
  | .cons d y t => ∃ a : ℤ, |a| ≤ m ∧ Reps t m (x - a * y) (z - a * d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure Env where
  b : Nat
  cap : Nat
  slots : Slots b cap

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Word (e : Env) (x : ℝ) (k : Nat) : Prop :=
  ∃ (m : Nat) (z : ℤ), Reps e.slots m x z ∧
    (e.cap : ℤ) ∣ k - z ∧ m * e.cap ≤ k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def check (b c k : Nat) : Bool :=
  Nat.ble k.succ (up b c) && Nat.beq (Nat.mod k c) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Suffix (s : Slots b c) {d : Nat} (t : Slots b d) : Prop :=
  d ≤ c ∧ ∀ m x z, Reps t m x z → Reps s m x z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def pos (c d : Nat) := Nat.add (Nat.add c c) d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def neg (c d : Nat) := Nat.sub (Nat.add c c) d

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem addM (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) :
    Word e (RealTerm.neg (add x y)) (Nat.add k l) := by
  rw [RealTerm.neg, add, neg_add]
  exact addP e _ _ k l h g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem rightP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scaleRight x n) (Nat.mul n k) := by
  rw [scaleRight, mul_comm]; exact scaleP e x k n h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem rightM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scaleRight x n)) (Nat.mul n k) := by
  rw [scaleRight, mul_comm]; exact scaleM e x k n h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natP (k n : Nat) (h : Word e 1 k) :
    Word e (RealTerm.nat n) (Nat.mul n k) := by
  simpa using scaleP e 1 k n h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natM (k n : Nat) (h : Word e (RealTerm.neg 1) k) :
    Word e (RealTerm.neg (RealTerm.nat n)) (Nat.mul n k) := by
  simpa using scaleM e 1 k n h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Pass (k : Nat) (s : Bool) : Prop :=
  ∃ x, Word e x k ∧ (bif s then 0 < x else 0 ≤ x)

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ofEq (p : x = y) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem empty : Pass e 0 false := ⟨0, zeroP e, le_refl _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem concludeZero (x : ℝ) (k : Nat) (h : Word ⟨b, c, slots⟩ x k)
    (d : check b c k = true) : x = 0 :=
  decode _ x k h d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem concludeLT (h : Pass ⟨b, c, slots⟩ k true) : x < y := by
  by_contra! p
  exact finish b c slots _
    (sum _ _ _ true false h (mul _ _ false n (ofLE _ _ _ _ _ hy hx p))) d

end

end Pack
end OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private def den (binary : Bool) : ℝ := bif binary then Real.log 2 else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def L (binary : Bool) (x : ℝ) : ℝ :=
  bif binary then Real.logb 2 x else Real.log x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem L_eq (b : Bool) (x : ℝ) : L b x = Real.log x / den b := by
  cases b
  · simp [L, den]
  · rfl

variable {b : Bool} {x y : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev sgn (neg : Bool) (x : ℝ) : ℝ := bif neg then -x else x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev swell (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then x else (↑(2 ^ n : Nat):ℝ) * x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev amount (b : Bool) (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then L b x else L b x + (n : ℝ) * L b 2
end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem log_rules (b : Bool) (x : ℝ) :
    (x ≤ 0 → 0 ≤ x → L b x = 0) ∧
    (0 ≤ x → (↑(65536 : ℕ) : ℝ) * L b x < x + ((↑(1048576 : ℕ) : ℝ) * 1)) ∧
    (x ≤ 0 → (↑(65536 : ℕ) : ℝ) * L b x < (-x) + ((↑(1048576 : ℕ) : ℝ) * 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro h g; simp [le_antisymm h g, L_eq]
  · simpa [RealTerm.add, RealTerm.scale] using L_bound (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using L_bound (b := b) (neg_nonneg.mpr h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem weak_growth (b : Bool) (x : ℝ) :
    (0 ≤ x → (↑(4 : ℕ) : ℝ) * L b x < x + ((↑(8 : ℕ) : ℝ) * 1)) ∧
    (x ≤ 0 → (↑(4 : ℕ) : ℝ) * L b x < (-x) + ((↑(8 : ℕ) : ℝ) * 1)) := by
  constructor <;> intro h
  · simpa [RealTerm.add, RealTerm.scale] using L_small (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using
      L_small (b := b) (neg_nonneg.mpr h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem one_rule : (0 : ℝ) < 1 := by norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem log_one_rule (b : Bool) : L b 1 = 0 := by simp [L_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem add_rule (x y : ℝ) : x + y = x + y := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem neg_rule (x : ℝ) : -x = -x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem sub_rule (x y : ℝ) : x - y = x + (-y) := sub_eq_add_neg x y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem weak_mul {x y : ℝ} (hy : 1 ≤ y) :
    L b (x * y) ≤ L b x + L b y := by
  by_cases e : x = 0
  · have := L_le (b := b) zero_lt_one hy
    rw [e, zero_mul]
    rw [log_one_rule] at this
    exact le_add_of_nonneg_right this
  · exact (L_mul e (zero_lt_one.trans_le hy).ne').le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem weak_mul_rules (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x + L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x + L b y) :=
  ⟨weak_mul, fun h => by rw [add_comm, mul_comm]; exact weak_mul h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem weak_le (b : Bool) (x y : ℝ) (h : x ≤ y) (hx : 0 ≤ x) (hy : 0 ≤ L b y) :
    L b x ≤ L b y := by
  rcases hx.eq_or_lt with e|p
  · simpa [← e, L_eq] using hy
  · exact L_le p h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mulAbs (b : Bool) (x y : ℝ) :
    (0 < |x * y| → 0 < |x|) ∧
    (0 < |x * y| → 0 < |y|) ∧
    (0 < |x| → 0 < |y| → 0 < |x * y|) ∧
    (0 < |x * y| → L b (x * y) = L b x + L b y) := by
  simp only [abs_pos]
  exact ⟨left_ne_zero_of_mul, right_ne_zero_of_mul, mul_ne_zero,
    fun h => L_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem invAbs (x : ℝ) :
    (0 < |x| → 0 < |x⁻¹|) ∧
    (0 < |x⁻¹| → 0 < |x|) := by simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem negAbs (x : ℝ) : |-x| = |x| := abs_neg x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem div_rule (x y : ℝ) : x / y = x * y⁻¹ := div_eq_mul_inv x y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem abs_rules (b : Bool) (x : ℝ) :
    0 ≤ |x| ∧ x ≤ |x| ∧ (-x) ≤ |x| ∧
    (0 ≤ x → |x| = x) ∧ (x ≤ 0 → |x| = -x) ∧
    L b |x| = L b x :=
  ⟨abs_nonneg x, le_abs_self x, neg_le_abs x, abs_of_nonneg,
    abs_of_nonpos, by simp [L_eq]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem min_rules (x y : ℝ) :
    min x y ≤ x ∧ min x y ≤ y ∧
    (x ≤ y → min x y = x) ∧ (y ≤ x → min x y = y) :=
  ⟨min_le_left .., min_le_right .., min_eq_left, min_eq_right⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem norm_rule (x : ℝ) : ‖x‖ = |x| := Real.norm_eq_abs _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Scale (z x : ℝ) (s : Bool) (n d : Nat) : Prop := z = sgn s ((n : ℝ) / d * x)

namespace Scale

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zero : Scale 0 1 false 0 1 := by simp [Scale, sgn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem one : Scale 1 1 false 1 1 := by simp [Scale, sgn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem logOne (b : Bool) : Scale (L b 1) 1 false 0 1 := by rw [log_one_rule]; exact zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int (n : Nat) : Scale ((n : ℤ):ℝ) 1 false n 1 := by simp [Scale, sgn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intNeg (n : Nat) : Scale ((-(n : ℤ):ℤ) : ℝ) 1 true n 1 := by simp [Scale, sgn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem decimal (m e : Nat) : Scale (OfScientific.ofScientific m true e) 1 false m (10 ^ e) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl]
  simp [Scale, sgn, NNRat.cast_divNat]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem decimalPos (m e : Nat) : Scale (OfScientific.ofScientific m false e) 1 false (m * 10 ^ e) 1 := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true]
  simp [Scale, sgn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem negate (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (-x) 1 (!s) n d := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem pow (x : ℝ) (k n d : Nat) (h : Scale x 1 false n d) :
    Scale (x ^ k) 1 false (n ^ k) (d ^ k) := by
  unfold Scale at *
  rw [h]
  simp [sgn, div_pow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mul (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x * y) 1 (s != t) (n * p) (d * q) := by
  unfold Scale at *
  rw [h, g]
  cases s <;> cases t <;> simp [sgn, div_mul_div_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem div (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x / y) 1 (s != t) (n * q) (d * p) := by
  rw [div_eq_mul_inv]; exact mul _ _ _ _ _ _ _ _ h (inv _ _ _ _ g)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def coeff (n : Nat) (x : ℝ) := bif n.beq 1 then x else (↑(n : ℕ) : ℝ) * x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem coeff_eq (n : Nat) (x : ℝ) : coeff n x = n * x := by
  by_cases h : n = 1
  · simp [h]; rfl
  · have : n.beq 1 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [coeff, this]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem linear (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n (d + 1)) :
    coeff (d + 1) z = sgn s (coeff n x) := by
  unfold Scale at h
  rw [coeff_eq, h, coeff_eq]
  cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, mul_neg, ← mul_assoc,
    mul_div_cancel₀ _ (show ((d + 1 : Nat):ℝ) ≠ 0 by positivity)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def K (b : Bool) (n d : Nat) := L b ((n : ℝ) / d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x + K b n d) ∧
    (x < 0 → L b z = L b x + K b n d) := by
  unfold Scale at h
  rw [h, Lsign, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem liftUnit (b : Bool) (z : ℝ) (s : Bool) (n d : Nat) (h : Scale z 1 s n d) :
    L b z = K b n d := by
  unfold Scale at h
  rw [h, Lsign, mul_one, K]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem liftZero (b : Bool) (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) :
    L b z = 0 := by simp [zeroLinear _ _ _ _ h, L_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem liftSame (b : Bool) (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s (d + 1) (d + 1)) :
    L b z = L b x := by
  unfold Scale at h
  rw [h, Lsign, div_self (by positivity), one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem scaleAbs (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (↑(d : ℕ) : ℝ) * |z| = (↑(n : ℕ) : ℝ) * |x| ∧
    (0 < |x| → L b z = L b x + K b n d) := by
  constructor
  · unfold Scale at h; rw [h]
    cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, abs_neg, abs_mul,
      abs_of_pos (div_pos (pos p).1 (pos p).2), ← mul_assoc, mul_div_cancel₀ _ (pos p).2.ne']
  · intro hx
    rcases (lt_or_gt_of_ne (abs_pos.mp hx)) with g|g
    · exact (lift b z x s n d h p).2 g
    · exact (lift b z x s n d h p).1 g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem K1 (b : Bool) : K b 1 1 = 0 := by simp [K, L_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem Kdiv (b : Bool) (n d : Nat) (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    K b n d = K b n 1 + (-(K b d 1)) := by
  simp [K, L_eq, Real.log_div (pos p).1.ne' (pos p).2.ne', sub_eq_add_neg, add_div, neg_div, RealTerm.add, RealTerm.neg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -(K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = (↑(k : ℕ) : ℝ) * K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = (↑(k : ℕ) : ℝ) * K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = ((↑(k : ℕ) : ℝ) * K b u 1) + K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K, RealTerm.add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    (↑(l : ℕ) : ℝ) * L b 2 ≤ (↑(d : ℕ) : ℝ) * K b n 1 ∧
    (↑(d : ℕ) : ℝ) * K b n 1 ≤ (↑(u : ℕ) : ℝ) * L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Priced (b : Bool) (m n : Nat) (l : ℝ) :=
  0 < (m : ℝ) ∧ 0 < (n : ℝ) ∧ K b m n = l

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem charge (b : Bool) (m n : Nat) (p : ((1 : Nat).ble m && (1 : Nat).ble n) = true) :
    Priced b m n (K b m n) := ⟨(pos p).1, (pos p).2, rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem chargeInv (b : Bool) (m n : Nat) (p : ((1 : Nat).ble m && (1 : Nat).ble n) = true) :
    Priced b n m (-K b m n) := by
  refine ⟨(pos p).2, (pos p).1, ?_⟩
  simp [K, L_eq, Real.log_div (pos p).1.ne' (pos p).2.ne', Real.log_div (pos p).2.ne' (pos p).1.ne',
    ← neg_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ratioLe (b sx sy : Bool) (x y : ℝ) (m n : Nat) (l : ℝ) (p : Priced b m n l)
    (hx : 0 < sgn sx x) (h : m * sgn sx x ≤ n * sgn sy y) : L b x + l ≤ L b y := by
  rw [add_comm, ← p.2.2, K, ← Lsign sx x, ← L_mul (div_pos p.1 p.2.1).ne' hx.ne', ← Lsign sy y]
  apply L_le (mul_pos (div_pos p.1 p.2.1) hx)
  rwa [div_mul_eq_mul_div, div_le_iff₀ p.2.1, mul_comm _ (n : ℝ)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ratioLt (b sx sy : Bool) (x y : ℝ) (m n : Nat) (l : ℝ) (p : Priced b m n l)
    (hx : 0 < sgn sx x) (h : m * sgn sx x < n * sgn sy y) : L b x + l < L b y := by
  rw [add_comm, ← p.2.2, K, ← Lsign sx x, ← L_mul (div_pos p.1 p.2.1).ne' hx.ne', ← Lsign sy y]
  apply L_lt (mul_pos (div_pos p.1 p.2.1) hx)
  rwa [div_mul_eq_mul_div, div_lt_iff₀ p.2.1, mul_comm _ (n : ℝ)]

end Scale

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem log_two_false :
    (↑(69 : ℕ) : ℝ) * 1 < (↑(100 : ℕ) : ℝ) * L false 2 ∧ (↑(100 : ℕ) : ℝ) * L false 2 < (↑(70 : ℕ) : ℝ) * 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem real_log_false (x : ℝ) : Real.log x = L false x := by simp [L_eq, den]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem real_log_true (x : ℝ) : Real.log x = Real.log 2 * L true x := by
  rw [L_eq]
  exact (mul_div_cancel₀ _ (den_pos true).ne').symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem real_log_two :
    (↑(69 : ℕ) : ℝ) * 1 < (↑(100 : ℕ) : ℝ) * Real.log 2 ∧ (↑(100 : ℕ) : ℝ) * Real.log 2 < (↑(70 : ℕ) : ℝ) * 1 := by
  rw [real_log_false]
  exact log_two_false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem logb_rule (b : Bool) (x y : ℝ) : Real.logb x y = L b y / L b x := by
  rw [L_eq, L_eq, div_div_div_cancel_right₀ (den_pos b).ne']
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem logb_two_rule (x : ℝ) : Real.logb 2 x = L true x := by rw [L_eq]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exp_true (x : ℝ) :
    0 < Real.exp x ∧ L true (Real.exp x) = x / Real.log 2 := by simp [L_eq, den, Real.exp_pos]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem npowLit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = ((↑(n : ℕ) : ℝ) * L b x) ∧
    (0 ≤ x → x ≤ 0 → x ^ n = 0) :=
  ⟨fun p => pow_nonneg p n, fun p => pow_pos p n, npowLog b x n,
    fun p q => by rw [le_antisymm q p, zero_pow (show 0 < n from Nat.le_of_ble_eq_true hn).ne']⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem npowTwo (x : ℝ) (n : ℕ) (e : x = 2) :
    0 < x ^ n ∧ L true (x ^ n) = n := by
  rw [e, npowLog]
  norm_num [L_eq, den]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem rpowTwo (x y : ℝ) (e : x = 2) :
    0 < x ^ y ∧ L true (x ^ y) = y := by
  rw [e]
  refine ⟨by positivity, ?_⟩
  change Real.logb 2 ((2 : ℝ) ^ y) = y
  exact Real.logb_rpow (by norm_num) (by norm_num)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem powEven (k : ℕ) : Even (k + k) := ⟨_, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem powOdd (k : ℕ) : Odd (2 * k + 1) := ⟨_, rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem powEvenRules (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.pow_nonneg x, fun h => lt_of_le_of_ne (hn.pow_nonneg x) (pow_ne_zero n h.ne).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem powOddRules (x : ℝ) (n : ℕ) (hn : Odd n) :
    (x ≤ 0 → x ^ n ≤ 0) ∧ (x < 0 → x ^ n < 0) :=
  ⟨hn.pow_nonpos, hn.pow_neg⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem powEither (x : ℝ) (n : ℕ) :
    x < 0 → 0 ≤ x ^ n → 0 < x ^ n :=
  fun h g => lt_of_le_of_ne g (pow_ne_zero n h.ne).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem powAbs (x : ℝ) (n : ℕ) :
    0 < |x| → 0 < |x ^ n| :=
  fun h => abs_pos.mpr (pow_ne_zero n (abs_pos.mp h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zpowEven (k : ℤ) : Even (k + k) := ⟨_, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zpowOdd (k : ℤ) : Odd (2 * k + 1) := ⟨_, rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zpowEvenRules (x : ℝ) (n : ℤ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.zpow_nonneg x, fun h => lt_of_le_of_ne (hn.zpow_nonneg x) (zpow_ne_zero n h.ne).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zpowOddRules (x : ℝ) (n : ℤ) (hn : Odd n) :
    (x ≤ 0 → x ^ n ≤ 0) ∧ (x < 0 → x ^ n < 0) :=
  ⟨hn.zpow_nonpos, hn.zpow_neg⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zpowEither (x : ℝ) (n : ℤ) :
    x < 0 → 0 ≤ x ^ n → 0 < x ^ n :=
  fun h g => lt_of_le_of_ne g (zpow_ne_zero n h.ne).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zpowAbs (x : ℝ) (n : ℤ) :
    0 < |x| → 0 < |x ^ n| :=
  fun h => abs_pos.mpr (zpow_ne_zero n (abs_pos.mp h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem sqrt_rule (x : ℝ) :
    Real.sqrt x = (max 0 x) ^ (1 / (2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]

section Natural
variable (m n : ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_add : ((m + n : ℕ):ℝ) = m + n := Nat.cast_add ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_succ : (m.succ : ℝ) = m + 1 := Nat.cast_succ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_sub : ((m - n : ℕ):ℝ) = max ((m : ℝ) - n) 0 := by
  rcases le_total m n with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right]
    exact sub_nonpos_of_le (by exact_mod_cast h)
  · rw [Nat.cast_sub h, max_eq_left]
    exact sub_nonneg_of_le (by exact_mod_cast h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_min : ((min m n : ℕ):ℝ) = min (m : ℝ) n := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_max : ((max m n : ℕ):ℝ) = max (m : ℝ) n := by simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_div :
    ((m / n : ℕ):ℝ) ≤ (m : ℝ) / n ∧ (m : ℝ) / n < ((m / n : ℕ):ℝ) + 1 := by
  by_cases hn : n = 0
  · simp [hn, RealTerm.add]
  · rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    have h : m < (m / n + 1) * n := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)).mp (Nat.lt_succ_self _)
    exact_mod_cast And.intro (Nat.div_mul_le_self m n) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_floor (x : ℝ) :
    (⌊x⌋₊ : ℝ) ≤ max x 0 ∧ x < (⌊x⌋₊ : ℝ) + 1 := by
  refine ⟨?_, Nat.lt_floor_add_one x⟩
  rcases le_total x 0 with h|h
  · simp [Nat.floor_of_nonpos h]
  · rw [max_eq_left h]; exact Nat.floor_le h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) + 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h, RealTerm.add]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
end Natural

section Integer
variable (m n : ℤ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_nat (n : ℕ) : ((n : ℤ):ℝ) = n := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_rules : (0 < (m : ℝ) → 1 ≤ (m : ℝ)) ∧ ((m : ℝ) < 0 → (m : ℝ) + 1 ≤ 0) := by
  constructor
  · exact_mod_cast (show 0 < m → 1 ≤ m by omega)
  · skip
    exact_mod_cast (show m < 0 → m + 1 ≤ 0 by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_toNat : (m.toNat : ℝ) = max (m : ℝ) 0 := by exact_mod_cast (show (m.toNat : ℤ) = max m 0 by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_natAbs : (m.natAbs : ℝ) = |(m : ℝ)| := by simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_add : ((m + n : ℤ):ℝ) = m + n := Int.cast_add ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_mul : ((m * n : ℤ):ℝ) = m * n := Int.cast_mul ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_neg : ((-m : ℤ):ℝ) = -m := Int.cast_neg ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_pow (k : ℕ) : ((m ^ k : ℤ):ℝ) = (m : ℝ) ^ k := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_sub : ((m - n : ℤ):ℝ) = m + (-n) := by
  simp [RealTerm.add, RealTerm.neg, sub_eq_add_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_min : ((min m n : ℤ):ℝ) = min (m : ℝ) n := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_max : ((max m n : ℤ):ℝ) = max (m : ℝ) n := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_abs : ((|m|:ℤ) : ℝ) = |(m : ℝ)| := by simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_floor (x : ℝ) :
    (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 :=
  ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem int_ceil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x + 1 :=
  ⟨Int.le_ceil x, Int.ceil_lt_add_one x⟩
end Integer

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem complex_norm (z : ℂ) : 0 ≤ ‖z‖ := norm_nonneg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem pi_rules : 2 ≤ Real.pi ∧ Real.pi ≤ 4 := ⟨Real.two_le_pi, Real.pi_le_four⟩

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end
noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Wide (b : Bool) (t : ℝ) : ℕ → ℝ → Prop
  | 0, x => t < x
  | n + 1, x => t < x ∧ Wide b t n (Rules.L b x)

variable (b : Bool) (t : ℝ) (n : ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem eventually_wide : ∀ᶠ x in atTop, Wide b t n x := by
  induction n with
  | zero => simpa [Wide] using eventually_gt_atTop t
  | succ n ih =>
    have ht : Tendsto (Rules.L b) atTop atTop := by
      cases b
      · simpa [← funext Rules.real_log_false] using Real.tendsto_log_atTop
      · simpa [← funext Rules.logb_two_rule] using (Real.tendsto_logb_atTop (b:=2) (by norm_num))
    simpa [Wide] using (eventually_gt_atTop t).and (ht.eventually ih)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem hasEscape : ∃ x, 0 < x ∧ Wide b t n x :=
  ((eventually_gt_atTop (0 : ℝ)).and (eventually_wide b t n)).exists

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def escape : ℝ := (hasEscape b t n).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem escape_ok : 0 < escape b t n ∧ Wide b t n (escape b t n) :=
  (hasEscape b t n).choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realTop (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  h.eventually (eventually_wide ..)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realBot (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : Tendsto f l atBot) : ∀ᶠ i in l, Wide b t n (- f i) :=
  realTop b t n α l (fun i => - f i) (tendsto_neg_atBot_atTop.comp h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natTop (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  realTop b t n α l _ (tendsto_natCast_atTop_atTop.comp h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intTop (α : Type u) (l : Filter α) (f : α → ℤ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  realTop b t n α l _ (tendsto_intCast_atTop_atTop.comp h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intBot (α : Type u) (l : Filter α) (f : α → ℤ)
    (h : Tendsto f l atBot) : ∀ᶠ i in l, Wide b t n (- f i : ℤ) :=
  intTop b t n α l (fun i => - f i) (tendsto_neg_atBot_atTop.comp h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realNhds (α : Type u) (l : Filter α) (f : α → ℝ)
    (x : ℝ) (h : Tendsto f l (nhds x)) :
    ∀ᶠ i in l, Wide b t n (escape b t n) ∧ |f i - x| * escape b t n < 1 := by
  obtain ⟨he, hw⟩ := escape_ok b t n
  exact (Metric.tendsto_nhds.mp h (1 / escape b t n) (by positivity)).mono
    (fun i hi => ⟨hw, (lt_div_iff₀ he).mp (by simpa [Real.dist_eq] using hi)⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem idTendsto (α : Type u) (l : Filter α) :
    Tendsto (fun x => x) l l := tendsto_id

section
variable (α : Type u) (E : Type v) (F : Type w) [Norm E] [Norm F]
    (l : Filter α) (f : α → E) (g : α → F)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem little (h : IsLittleO l f g) :
    ∀ᶠ i in l, Wide b t n (escape b t n) ∧ ‖f i‖ * escape b t n ≤ ‖g i‖ := by
  obtain ⟨he, hw⟩ := escape_ok b t n
  refine (h.def (show 0 < (escape b t n)⁻¹ by positivity)).mono ?_
  intro i hi
  exact ⟨hw, (le_div_iff₀ he).mp (by simpa [div_eq_inv_mul] using hi)⟩

open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def cost : ℝ := if h : IsBigO l f g then 1+|h.bound.choose| else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem big (h : IsBigO l f g) :
    ∀ᶠ i in l, 0 < cost α E F l f g ∧ ‖f i‖ ≤ cost α E F l f g * |‖g i‖| := by
  rw [cost, dite_eq_left h]
  refine h.bound.choose_spec.mono ?_
  intro i hi
  refine ⟨by positivity, hi.trans <| (le_abs_self _).trans ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem bigIntro
    (h : ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, ‖f i‖ ≤ C * ‖g i‖) :
    IsBigO l f g :=
  isBigO_iff.mpr h.exists

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem littleIntro
    (h : ∀ C : ℝ, 0 < C → ∀ᶠ i in l, ‖f i‖ ≤ C * ‖g i‖) :
    IsLittleO l f g :=
  isLittleO_iff.mpr (fun {_} => h _)
end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realNhdsIntro (α : Type u) (l : Filter α) (f : α → ℝ) (x : ℝ)
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ i in l, |f i - x| < c) :
    Tendsto f l (nhds x) :=
  Metric.tendsto_nhds.mpr fun _ he => by simpa [Real.dist_eq] using h _ he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realTopIntro (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : ∀ c : ℝ, ∀ᶠ i in l, c ≤ f i) :
    Tendsto f l atTop := tendsto_atTop.mpr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realBotIntro (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : ∀ c : ℝ, ∀ᶠ i in l, f i ≤ c) :
    Tendsto f l atBot := tendsto_atBot.mpr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natTopIntro (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : ∀ c : ℕ, ∀ᶠ i in l, c ≤ f i) :
    Tendsto f l atTop := tendsto_atTop.mpr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natBot (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : Tendsto f l atBot) : ∀ᶠ i in l, f i ≤ 0 := tendsto_atBot.mp h 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natBotIntro (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : ∀ c : ℕ, ∀ᶠ i in l, f i ≤ c) :
    Tendsto f l atBot := tendsto_atBot.mpr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intTopIntro (α : Type u) (l : Filter α) (f : α → ℤ)
    (h : ∀ c : ℤ, ∀ᶠ i in l, c ≤ f i) :
    Tendsto f l atTop := tendsto_atTop.mpr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intBotIntro (α : Type u) (l : Filter α) (f : α → ℤ)
    (h : ∀ c : ℤ, ∀ᶠ i in l, f i ≤ c) :
    Tendsto f l atBot := tendsto_atBot.mpr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem andEvent (α : Type u) (l : Filter α) (p q : α → Prop)
    (h : ∀ᶠ i in l, p i) (k : ∀ᶠ i in l, q i) :
    ∀ᶠ i in l, p i ∧ q i :=
  h.and k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def costOf (n : ℕ) (x : ℝ) : ℝ := |n * x|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def envelope (x y : ℝ) := max x y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realNLe (a b : ℝ) (h : ¬a ≤ b) : b < a := lt_of_not_ge h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem realNEq (a b : ℝ) (h : ¬a = b) :
    (a ≤ b → a < b) ∧ (b ≤ a → b < a) :=
  ⟨fun h' => lt_of_le_of_ne h' h, fun h' => lt_of_le_of_ne h' (Ne.symm h)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natEq (a b : ℕ) (h : a = b) : (a : ℝ) = b := by rw [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natNLt (a b : ℕ) (h : ¬a < b) : (b : ℝ) ≤ a := natLe b a (le_of_not_gt h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intLe (a b : ℤ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intEq (a b : ℤ) (h : a = b) : (a : ℝ) = b := by rw [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intLt (a b : ℤ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intNLe (a b : ℤ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  intLt b a (lt_of_not_ge h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intNLt (a b : ℤ) (h : ¬a < b) : (b : ℝ) ≤ a := intLe b a (le_of_not_gt h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem natNEq (a b : ℕ) (h : ¬a = b) :
    ((a : ℝ) ≤ b → RealTerm.add a 1 ≤ b) ∧ ((b : ℝ) ≤ a → RealTerm.add b 1 ≤ a) := by
  constructor
  · intro g
    exact (natLt a b (lt_of_le_of_ne (by exact_mod_cast g) h)).2
  · intro g
    exact (natLt b a (lt_of_le_of_ne (by exact_mod_cast g) (Ne.symm h))).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem intNEq (a b : ℤ) (h : ¬a = b) :
    ((a : ℝ) ≤ b → RealTerm.add a 1 ≤ b) ∧ ((b : ℝ) ≤ a → RealTerm.add b 1 ≤ a) := by
  constructor
  · intro g
    exact (intLt a b (lt_of_le_of_ne (by exact_mod_cast g) h)).2
  · intro g
    exact (intLt b a (lt_of_le_of_ne (by exact_mod_cast g) (Ne.symm h))).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem elimFalse (_h : False) : (0 : ℝ) < 0 := _h.elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem notLe (a b : ℝ) (h : b < a) : ¬a ≤ b := h.not_ge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem notLt (a b : ℝ) (h : b ≤ a) : ¬a < b := h.not_gt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ne (a b : ℝ) (h : 0 < |a - b|) : a ≠ b := sub_ne_zero.mp (abs_pos.mp h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem neR (a : ℝ) (h : 0 < |a|) : a ≠ 0 := abs_pos.mp h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem neL (a : ℝ) (h : 0 < |a|) : 0 ≠ a := Ne.symm (neR a h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem neR' (a : ℝ) (h : a ≠ 0) : 0 < |a| := abs_pos.mpr h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem neL' (a : ℝ) (h : 0 ≠ a) : 0 < |a| := abs_pos.mpr h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem doubleNeg (p : Prop) (h : p) : ¬¬p := fun f => f h

namespace Nat

variable (a b : Nat)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le (h : (a : ℝ) ≤ b) : a ≤ b := by exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem lt (h : (a : ℝ) < b) : a < b := by exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eq (h : (a : ℝ) ≤ b) (g : (b : ℝ) ≤ a) : a = b :=
  le_antisymm (le _ _ h) (le _ _ g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem notLe (h : (b : ℝ) < a) : ¬a ≤ b := (lt _ _ h).not_ge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem notLt (h : (b : ℝ) ≤ a) : ¬a < b := (le _ _ h).not_gt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ne (h : 0 < |(a : ℝ) - b|) : a ≠ b :=
  fun e => Asym.ne _ _ h (by rw [e])

end Nat

namespace Int

variable (a b : Int)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le (h : (a : ℝ) ≤ b) : a ≤ b := by exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem lt (h : (a : ℝ) < b) : a < b := by exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eq (h : (a : ℝ) ≤ b) (g : (b : ℝ) ≤ a) : a = b :=
  le_antisymm (le _ _ h) (le _ _ g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem notLe (h : (b : ℝ) < a) : ¬a ≤ b := (lt _ _ h).not_ge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem notLt (h : (b : ℝ) ≤ a) : ¬a < b := (le _ _ h).not_gt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ne (h : 0 < |(a : ℝ) - b|) : a ≠ b :=
  fun e => Asym.ne _ _ h (by rw [e])

end Int

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end
namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem notLe (a b : ℝ) (h : a ≤ b → False) : b < a := lt_of_not_ge h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem reflex (a : ℝ) : a ≤ a := le_refl _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem antisymm (a b : ℝ) (h : a ≤ b) (g : b ≤ a) : a = b := le_antisymm h g

end RealTerm
end
end
end OAI.NumberTheory.Transcendence.Arith.Scl
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem rfl' (x : ℝ) : x = x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem left (x : ℝ) : 1 * x = x := one_mul x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem right (x : ℝ) : x * 1 = x := mul_one x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem zero (d : ℝ) : d * 0 = 0 := mul_zero d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem neg (d x y : ℝ) (e : d * x = y) : d * (-x) = -y := by rw [mul_neg, e]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem scaleR (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (x * n) = n * y :=
  by rw [mul_comm x]; exact scale d n x y e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nat (d : ℝ) (n : Nat) (y : ℝ) (e : d * 1 = y) : d * n = n * y :=
  by simpa using scale d n 1 y e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem gap (x y : ℝ) : y = x + (y - x) := (add_sub_cancel _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem gapL (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    a = b + -(d * (y - x)) := by rw [mul_sub, e, f]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem gapR (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    b = a + d * (y - x) := by rw [mul_sub, e, f]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem negLe (p : d < 0) (h : x ≤ y) : b ≤ a := by
  rw [← e, ← f]; exact mul_le_mul_of_nonpos_left h p.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem negLt (p : d < 0) (h : x < y) : b < a := by
  rw [← e, ← f]; exact mul_lt_mul_of_neg_left h p
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y
section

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
end OAI.NumberTheory.Transcendence.Arith.Scl
