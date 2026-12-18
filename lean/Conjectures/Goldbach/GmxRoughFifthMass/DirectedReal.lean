import Conjectures.Goldbach.GmxRoughFifthMass.WeightCore

/-!
Integer arithmetic used by the numerical certificates. A nonnegative endpoint
is stored as a numerator with denominator Q. Divisors of an unscaled ratio
are always proved positive. In particular the upper endpoint of a reciprocal
requires a strictly positive *lower* endpoint of the original enclosure.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Directed

def Q : ℕ := 10^24

noncomputable def val (a : ℕ) : ℝ := (a : ℝ) / Q
noncomputable def ival (a : ℤ) : ℝ := (a : ℝ) / Q

theorem Q_pos : 0 < Q := by decide
theorem Q_pos_real : (0 : ℝ) < Q := by exact_mod_cast Q_pos

@[simp] lemma val_zero : val 0 = 0 := by simp [val]
@[simp] lemma val_Q : val Q = 1 := div_self Q_pos_real.ne'
lemma val_nonneg (a : ℕ) : 0 ≤ val a := div_nonneg (Nat.cast_nonneg a) Q_pos_real.le
lemma val_pos {a : ℕ} (ha : 0 < a) : 0 < val a :=
  div_pos (by exact_mod_cast ha) Q_pos_real

@[simp] theorem val_le_val {a b : ℕ} : val a ≤ val b ↔ a ≤ b :=
  (div_le_div_iff_of_pos_right Q_pos_real).trans Nat.cast_le

@[simp] theorem val_lt_val {a b : ℕ} : val a < val b ↔ a < b :=
  (div_lt_div_iff_of_pos_right Q_pos_real).trans Nat.cast_lt

theorem val_le_iff {a : ℕ} {x : ℝ} : val a ≤ x ↔ (a : ℝ) ≤ x * Q :=
  div_le_iff₀ Q_pos_real
theorem le_val_iff {a : ℕ} {x : ℝ} : x ≤ val a ↔ x * Q ≤ (a : ℝ) :=
  le_div_iff₀ Q_pos_real

theorem val_add (a b : ℕ) : val (a+b) = val a + val b := by
  simp only [val, Nat.cast_add, add_div]

theorem val_sub {a b : ℕ} (h : b ≤ a) : val (a-b) = val a - val b := by
  simp only [val, Nat.cast_sub h, sub_div]

theorem val_tsub (a b : ℕ) : val (a-b) = max (val a - val b) 0 := by
  rcases le_total b a with h|h
  · rw [val_sub h, max_eq_left (sub_nonneg.mpr (val_le_val.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, val_zero, max_eq_right (sub_nonpos.mpr (val_le_val.mpr h))]

theorem val_mul (a b : ℕ) : val (a*b) = val a * b := by
  rw [val, val, Nat.cast_mul, div_mul_eq_mul_div]

theorem val_mul_left (a b : ℕ) : val (a*b) = a * val b := by
  rw [Nat.mul_comm, val_mul, mul_comm]

@[simp] theorem val_mul_Q (a : ℕ) : val (a*Q) = a := by rw [val_mul_left, val_Q, mul_one]
@[simp] theorem val_Q_mul (a : ℕ) : val (Q*a) = a := by rw [val_mul, val_Q, one_mul]

@[simp] theorem ival_nat (a : ℕ) : ival a = val a := by simp [ival, val]
@[simp] theorem ival_neg (a : ℤ) : ival (-a) = -ival a := by simp [ival, neg_div]
theorem ival_add (a b : ℤ) : ival (a+b) = ival a + ival b := by
  simp only [ival, Int.cast_add, add_div]
theorem ival_sub (a b : ℤ) : ival (a-b) = ival a - ival b := by
  simp only [ival, Int.cast_sub, sub_div]
@[simp] theorem ival_le_ival {a b : ℤ} : ival a ≤ ival b ↔ a ≤ b :=
  (div_le_div_iff_of_pos_right Q_pos_real).trans Int.cast_le

/-- Ceiling division, also when the numerator is zero. -/
def up (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_up_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ up a b * b := by
  have h := Nat.lt_div_mul_add (a := a+b-1) hb
  unfold up
  omega

theorem up_le_iff {a b c : ℕ} (hb : 0 < b) : up a b ≤ c ↔ a ≤ c*b := by
  constructor
  · exact fun h => (le_up_mul a hb).trans (Nat.mul_le_mul_right _ h)
  · intro h
    apply Nat.le_of_lt_succ
    rw [up, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
    omega

theorem cast_div_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_cast_up (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ (up a b : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  exact_mod_cast le_up_mul a hb

theorem scaled_arithmetic (a : ℕ) {b : ℕ} (hb : 0 < b) :
    val (a / b) ≤ val a / b ∧ val a / b ≤ val (up a b) := by
  unfold val
  rw [div_right_comm (a : ℝ) (Q : ℝ) (b : ℝ)]
  exact ⟨(div_le_div_iff_of_pos_right Q_pos_real).mpr (cast_div_le a hb),
    (div_le_div_iff_of_pos_right Q_pos_real).mpr (le_cast_up a hb)⟩

theorem ratio_lower (a : ℕ) {b : ℕ} (hb : 0 < b) :
    val (a*Q / b) ≤ (a : ℝ) / b := by
  simpa only [val_mul_Q] using (scaled_arithmetic (a*Q) hb).1

theorem ratio_upper (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ val (up (a*Q) b) := by
  simpa only [val_mul_Q] using (scaled_arithmetic (a*Q) hb).2

theorem scale_lower (a n : ℕ) {d : ℕ} (hd : 0 < d) :
    val (a*n / d) ≤ val a * (n / (d : ℝ)) := by
  rw [← mul_div_assoc, ← val_mul]
  exact (scaled_arithmetic _ hd).1

theorem scale_upper (a n : ℕ) {d : ℕ} (hd : 0 < d) :
    val a * (n / (d : ℝ)) ≤ val (up (a*n) d) := by
  rw [← mul_div_assoc, ← val_mul]
  exact (scaled_arithmetic _ hd).2

theorem mul_lower (a b : ℕ) : val (a*b / Q) ≤ val a * val b :=
  scale_lower _ _ Q_pos

theorem mul_upper (a b : ℕ) : val a * val b ≤ val (up (a*b) Q) :=
  scale_upper _ _ Q_pos

theorem div_val (a b : ℕ) : val a / val b = (a : ℝ) / b := by
  rw [val, val, div_div_div_comm, div_self Q_pos_real.ne', div_one]

theorem div_lower (a : ℕ) {b : ℕ} (hb : 0 < b) :
    val (a*Q / b) ≤ val a / val b := by rw [div_val]; exact ratio_lower _ hb

theorem div_upper (a : ℕ) {b : ℕ} (hb : 0 < b) :
    val a / val b ≤ val (up (a*Q) b) := by rw [div_val]; exact ratio_upper _ hb

/-- Integer inputs use Euclidean division, including for negative numerators. -/
def iup (a b : ℤ) : ℤ := -((-a) / b)

theorem ival_div_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ival (a/b) ≤ ival a / b := by
  unfold ival
  rw [div_right_comm (a : ℝ) (Q : ℝ) (b : ℝ), div_le_div_iff_of_pos_right Q_pos_real,
    le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem le_ival_iup (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ival a / b ≤ ival (iup a b) := by
  have h := ival_div_le (-a) hb
  rw [ival_neg, neg_div] at h
  rw [iup, ival_neg]
  exact le_neg.mpr h

theorem imul_enclosed (a b : ℤ) :
    ival (a*b / Q) ≤ ival a * ival b ∧ ival a * ival b ≤ ival (iup (a*b) Q) := by
  have hq : (0 : ℤ) < Q := by exact_mod_cast Q_pos
  have h : ival a * ival b = ival (a*b) / (Q : ℤ) := by
    simp only [ival, Int.cast_mul, Int.cast_natCast, div_mul_div_comm,
      div_div]
  rw [h]
  exact ⟨ival_div_le _ hq, le_ival_iup _ hq⟩

/-- The checker returns two natural endpoints. Soundness also implies
their ordering and nonnegativity of the represented real. -/
structure Bounds where
  lo : ℕ
  hi : ℕ
  deriving Repr, DecidableEq

namespace Bounds

def Encloses (r : Bounds) (x : ℝ) : Prop := val r.lo ≤ x ∧ x ≤ val r.hi

def point (a : ℕ) : Bounds := ⟨a, a⟩
def add (r s : Bounds) : Bounds := ⟨r.lo + s.lo, r.hi + s.hi⟩
def sub (r s : Bounds) : Bounds := ⟨r.lo - s.hi, r.hi - s.lo⟩
def scale (r : Bounds) (a b : ℕ) : Bounds := ⟨r.lo*a / b, up (r.hi*a) b⟩
def times (r : Bounds) (n : ℕ) : Bounds := ⟨n*r.lo, n*r.hi⟩
def mul (r s : Bounds) : Bounds := ⟨r.lo*s.lo / Q, up (r.hi*s.hi) Q⟩
def quot (r s : Bounds) : Bounds := ⟨r.lo*Q / s.hi, up (r.hi*Q) s.lo⟩
def recip (r : Bounds) : Bounds := (point Q).quot r

theorem encloses_point (n : ℕ) : (point n).Encloses (val n) := ⟨le_rfl, le_rfl⟩
theorem encloses_one : (point Q).Encloses 1 := val_Q ▸ encloses_point Q
theorem encloses_zero : (point 0).Encloses 0 := val_zero ▸ encloses_point 0

namespace Encloses
variable {r s : Bounds} {x y : ℝ}

theorem nonneg (h : r.Encloses x) : 0 ≤ x := (val_nonneg _).trans h.1
theorem ordered (h : r.Encloses x) : r.lo ≤ r.hi := val_le_val.mp (h.1.trans h.2)
theorem pos (h : r.Encloses x) (hp : 0 < r.lo) : 0 < x := (val_pos hp).trans_le h.1
theorem weaken (h : r.Encloses x) (hl : s.lo ≤ r.lo) (hu : r.hi ≤ s.hi) :
    s.Encloses x :=
  ⟨(val_le_val.mpr hl).trans h.1, h.2.trans (val_le_val.mpr hu)⟩

theorem add (h : r.Encloses x) (k : s.Encloses y) : (r.add s).Encloses (x+y) := by
  simp only [Encloses, Bounds.add, val_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem sub (h : r.Encloses x) (k : s.Encloses y) :
    (r.sub s).Encloses (max (x-y) 0) := by
  simp only [Encloses, Bounds.sub, val_tsub]
  exact ⟨max_le_max (sub_le_sub h.1 k.2) le_rfl, max_le_max (sub_le_sub h.2 k.1) le_rfl⟩

theorem scale (h : r.Encloses x) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (r.scale a b).Encloses (x * (a / (b : ℝ))) := by
  have h0 : 0 ≤ (a : ℝ)/b := by positivity
  exact ⟨(scale_lower _ a hb).trans (mul_le_mul_of_nonneg_right h.1 h0),
    (mul_le_mul_of_nonneg_right h.2 h0).trans (scale_upper _ a hb)⟩

theorem times (h : r.Encloses x) (n : ℕ) : (r.times n).Encloses (n*x) := by
  simp only [Encloses, Bounds.times, val_mul_left]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg n)⟩

theorem mul (h : r.Encloses x) (k : s.Encloses y) : (r.mul s).Encloses (x*y) :=
  ⟨(mul_lower _ _).trans (mul_le_mul h.1 k.1 (val_nonneg _) h.nonneg),
    (mul_le_mul h.2 k.2 k.nonneg (val_nonneg _)).trans (mul_upper _ _)⟩

theorem quot (h : r.Encloses x) (k : s.Encloses y) (hp : 0 < s.lo) :
    (r.quot s).Encloses (x/y) := by
  have hhi := hp.trans_le k.ordered
  exact ⟨(div_lower _ hhi).trans (div_le_div₀ h.nonneg h.1 (k.pos hp) k.2),
    (div_le_div₀ (val_nonneg _) h.2 (val_pos hp) k.1).trans (div_upper _ hp)⟩

theorem recip (h : r.Encloses x) (hp : 0 < r.lo) : r.recip.Encloses x⁻¹ := by
  rw [← one_div]
  exact encloses_one.quot h hp

end Encloses
end Bounds

/-- Force evaluation of a numerical argument before passing it to a
continuation that will use it more than once in a kernel check. -/
def forceNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (Nat.add x 1) (f 0) (fun n => f n)

@[simp] theorem forceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := rfl

end Conjectures.Goldbach.GmxRoughFifthMass.Directed
