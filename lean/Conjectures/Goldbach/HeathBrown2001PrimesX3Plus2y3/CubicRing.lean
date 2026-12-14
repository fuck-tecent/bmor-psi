import Mathlib

/-!
# The Pure Cubic Ring Z[cbrt 2]

Explicit algebraic arithmetic for the ring of integers Z[theta] of Q(cbrt 2),
where theta^3 = 2. We construct:
1. The CommRing structure on triples (a, b, c : Int) representing a + b*theta + c*theta^2.
2. The multiplicative norm N(a + b*theta + c*theta^2) = a^3 + 2*b^3 + 4*c^3 - 6*a*b*c.
3. Proof that N(z) = 0 <-> z = 0 via 2-adic infinite descent, yielding IsDomain CubicInt.
4. Fundamental unit eps = 1 + theta + theta^2 with inverse -1 + theta, and IsUnit <-> |N(z)| = 1.
5. Explicit Norm-Euclidean division algorithm on CubicInt, yielding EuclideanDomain,
   IsPrincipalIdealRing, and UniqueFactorizationMonoid instances.
-/

namespace HeathBrown2001

/-- Elements of Z[cbrt 2], represented as a + b*theta + c*theta^2 with theta^3 = 2. -/
structure CubicInt where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

namespace CubicInt

lemma ext_iff {x y : CubicInt} : x = y ↔ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c := by
  cases x; cases y; simp

lemma ext {x y : CubicInt} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y :=
  ext_iff.mpr ⟨ha, hb, hc⟩

def zero : CubicInt := ⟨0, 0, 0⟩
def one : CubicInt := ⟨1, 0, 0⟩
def theta : CubicInt := ⟨0, 1, 0⟩
def thetaSq : CubicInt := ⟨0, 0, 1⟩
def fundUnit : CubicInt := ⟨1, 1, 1⟩
def fundUnitInv : CubicInt := ⟨-1, 1, 0⟩

def add (x y : CubicInt) : CubicInt :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩

def neg (x : CubicInt) : CubicInt :=
  ⟨-x.a, -x.b, -x.c⟩

def sub (x y : CubicInt) : CubicInt :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩

def mul (x y : CubicInt) : CubicInt :=
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + 2 * (x.c * y.c),
   x.a * y.c + x.b * y.b + x.c * y.a⟩

instance : Zero CubicInt := ⟨zero⟩
instance : One CubicInt := ⟨one⟩
instance : Add CubicInt := ⟨add⟩
instance : Neg CubicInt := ⟨neg⟩
instance : Sub CubicInt := ⟨sub⟩
instance : Mul CubicInt := ⟨mul⟩

@[simp] lemma zero_a : (0 : CubicInt).a = 0 := rfl
@[simp] lemma zero_b : (0 : CubicInt).b = 0 := rfl
@[simp] lemma zero_c : (0 : CubicInt).c = 0 := rfl
@[simp] lemma one_a : (1 : CubicInt).a = 1 := rfl
@[simp] lemma one_b : (1 : CubicInt).b = 0 := rfl
@[simp] lemma one_c : (1 : CubicInt).c = 0 := rfl
@[simp] lemma add_a (x y : CubicInt) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : CubicInt) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : CubicInt) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : CubicInt) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : CubicInt) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : CubicInt) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : CubicInt) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : CubicInt) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : CubicInt) : (x - y).c = x.c - y.c := rfl
@[simp] lemma mul_a (x y : CubicInt) :
    (x * y).a = x.a * y.a + 2 * (x.b * y.c + x.c * y.b) := rfl
@[simp] lemma mul_b (x y : CubicInt) :
    (x * y).b = x.a * y.b + x.b * y.a + 2 * (x.c * y.c) := rfl
@[simp] lemma mul_c (x y : CubicInt) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl

instance : CommRing CubicInt :=
  { add := (· + ·), add_assoc := fun x y z => by apply ext <;> simp <;> ring,
    zero := 0, zero_add := fun x => by apply ext <;> simp, add_zero := fun x => by apply ext <;> simp,
    nsmul := nsmulRec, neg := (-·), sub := (· - ·),
    sub_eq_add_neg := fun x y => by apply ext <;> simp [sub_eq_add_neg],
    zsmul := zsmulRec, neg_add_cancel := fun x => by apply ext <;> simp, add_comm := fun x y => by apply ext <;> simp <;> ring,
    mul := (· * ·), left_distrib := fun x y z => by apply ext <;> simp <;> ring,
    right_distrib := fun x y z => by apply ext <;> simp <;> ring,
    zero_mul := fun x => by apply ext <;> simp,
    mul_zero := fun x => by apply ext <;> simp,
    mul_assoc := fun x y z => by apply ext <;> simp <;> ring,
    one := 1, one_mul := fun x => by apply ext <;> simp,
    mul_one := fun x => by apply ext <;> simp,
    mul_comm := fun x y => by apply ext <;> simp <;> ring }

instance : Nontrivial CubicInt :=
  ⟨⟨0, 1, fun h => by have := congrArg CubicInt.a h; norm_num at this⟩⟩

/-- Canonical embedding of integers into CubicInt. -/
def ofInt (n : ℤ) : CubicInt := ⟨n, 0, 0⟩

@[simp] lemma natCast_eq (n : ℕ) : (n : CubicInt) = ⟨(n : ℤ), 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    push_cast
    rw [ih]
    apply ext <;> simp

@[simp] lemma intCast_eq (n : ℤ) : (n : CubicInt) = ⟨n, 0, 0⟩ := by
  cases n with
  | ofNat k =>
    simp
  | negSucc k =>
    rw [Int.cast_negSucc, natCast_eq]
    apply ext <;> simp [Int.negSucc_eq]

lemma theta_pow_three : theta ^ 3 = (2 : CubicInt) := by
  rw [pow_three]
  apply ext <;> decide

lemma fundUnit_mul_inv : fundUnit * fundUnitInv = 1 := by
  apply ext <;> decide

lemma inv_mul_fundUnit : fundUnitInv * fundUnit = 1 := by
  apply ext <;> decide

/-- The field norm N_{Q(cbrt 2)/Q}(a + b*theta + c*theta^2). -/
def norm (z : CubicInt) : ℤ :=
  z.a ^ 3 + 2 * z.b ^ 3 + 4 * z.c ^ 3 - 6 * z.a * z.b * z.c

/-- The cofactor z* = z' * z'' such that z * cofactor z = norm z. -/
def cofactor (z : CubicInt) : CubicInt :=
  ⟨z.a ^ 2 - 2 * z.b * z.c,
   2 * z.c ^ 2 - z.a * z.b,
   z.b ^ 2 - z.a * z.c⟩

lemma mul_cofactor (z : CubicInt) : z * cofactor z = (norm z : CubicInt) := by
  rw [intCast_eq]
  apply ext <;> simp [cofactor, norm] <;> ring

lemma cofactor_mul (z : CubicInt) : cofactor z * z = (norm z : CubicInt) := by
  rw [mul_comm, mul_cofactor]

@[simp] lemma norm_zero : norm 0 = 0 := by
  simp [norm]

@[simp] lemma norm_one : norm 1 = 1 := by
  simp [norm]

@[simp] lemma norm_neg (z : CubicInt) : norm (-z) = -norm z := by
  simp [norm]; ring

@[simp] lemma norm_intCast (n : ℤ) : norm (n : CubicInt) = n ^ 3 := by
  rw [intCast_eq]; simp [norm]

lemma norm_mul (x y : CubicInt) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b, mul_c]
  ring

lemma norm_fundUnit : norm fundUnit = 1 := by decide
lemma norm_fundUnitInv : norm fundUnitInv = 1 := by decide

/-- Binary cubic form a^3 + 2*b^3 equals the norm of a + b*theta. -/
lemma norm_binary (a b : ℤ) : norm ⟨a, b, 0⟩ = a ^ 3 + 2 * b ^ 3 := by
  simp [norm]

/-- 2-adic descent: a^3 + 2*b^3 + 4*c^3 - 6*a*b*c = 0 in Z implies a = b = c = 0. -/
private lemma norm_eq_zero_aux :
    ∀ n : ℕ, ∀ a b c : ℤ,
      a.natAbs + b.natAbs + c.natAbs ≤ n →
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hsum h0
    by_cases hzero : a = 0 ∧ b = 0 ∧ c = 0
    · exact hzero
    · have ha_even : 2 ∣ a := by
        have h2 : (2 : ℤ) ∣ a ^ 3 := by
          refine ⟨-(b ^ 3) - 2 * c ^ 3 + 3 * a * b * c, ?_⟩
          linarith
        exact Int.prime_two.dvd_of_dvd_pow h2
      rcases ha_even with ⟨a1, rfl⟩
      have h1 : b ^ 3 + 2 * c ^ 3 + 4 * a1 ^ 3 - 6 * b * c * a1 = 0 := by linarith
      have hb_even : 2 ∣ b := by
        have h2 : (2 : ℤ) ∣ b ^ 3 := by
          refine ⟨-(c ^ 3) - 2 * a1 ^ 3 + 3 * b * c * a1, ?_⟩
          linarith
        exact Int.prime_two.dvd_of_dvd_pow h2
      rcases hb_even with ⟨b1, rfl⟩
      have h2 : c ^ 3 + 2 * a1 ^ 3 + 4 * b1 ^ 3 - 6 * c * a1 * b1 = 0 := by linarith
      have hc_even : 2 ∣ c := by
        have h3 : (2 : ℤ) ∣ c ^ 3 := by
          refine ⟨-(a1 ^ 3) - 2 * b1 ^ 3 + 3 * c * a1 * b1, ?_⟩
          linarith
        exact Int.prime_two.dvd_of_dvd_pow h3
      rcases hc_even with ⟨c1, rfl⟩
      have h3 : a1 ^ 3 + 2 * b1 ^ 3 + 4 * c1 ^ 3 - 6 * a1 * b1 * c1 = 0 := by linarith
      have hpos : 0 < a1.natAbs + b1.natAbs + c1.natAbs := by
        by_contra hle
        push Not at hle
        have ha1 : a1 = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hb1 : b1 = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hc1 : c1 = 0 := Int.natAbs_eq_zero.mp (by omega)
        exact hzero ⟨by omega, by omega, by omega⟩
      have hlt : a1.natAbs + b1.natAbs + c1.natAbs < n := by
        have h2a : (2 * a1).natAbs = 2 * a1.natAbs := by simp [Int.natAbs_mul]
        have h2b : (2 * b1).natAbs = 2 * b1.natAbs := by simp [Int.natAbs_mul]
        have h2c : (2 * c1).natAbs = 2 * c1.natAbs := by simp [Int.natAbs_mul]
        omega
      have hsub := ih (a1.natAbs + b1.natAbs + c1.natAbs) hlt a1 b1 c1 le_rfl h3
      rcases hsub with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

lemma norm_eq_zero_iff (z : CubicInt) : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have ⟨ha, hb, hc⟩ := norm_eq_zero_aux (z.a.natAbs + z.b.natAbs + z.c.natAbs)
      z.a z.b z.c le_rfl h
    exact ext ha hb hc
  · rintro rfl
    exact norm_zero

instance : NoZeroDivisors CubicInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have h : norm x * norm y = 0 := by
      rw [← norm_mul, hxy, norm_zero]
    rcases mul_eq_zero.mp h with hx | hy
    · exact Or.inl ((norm_eq_zero_iff x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff y).mp hy)

instance : IsDomain CubicInt := NoZeroDivisors.to_isDomain CubicInt

/-- Units of Z[cbrt 2] are precisely elements of norm +1 or -1. -/
lemma isUnit_iff_norm_abs_eq_one (z : CubicInt) :
    IsUnit z ↔ |norm z| = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : norm u.val * norm u.inv = 1 := by
      rw [← norm_mul, u.val_inv, norm_one]
    have hd : norm u.val = 1 ∨ norm u.val = -1 := Int.eq_one_or_neg_one_of_mul_eq_one h
    rcases hd with h1 | h1 <;> simp [h1]
  · intro h
    have hd : norm z = 1 ∨ norm z = -1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
    rcases hd with h1 | h1
    · refine isUnit_iff_exists_inv.mpr ⟨cofactor z, ?_⟩
      rw [mul_cofactor, h1]; rfl
    · refine isUnit_iff_exists_inv.mpr ⟨-cofactor z, ?_⟩
      rw [mul_neg, mul_cofactor, h1]
      apply ext <;> simp

/-- Real-valued norm form on R^3. -/
def realNorm (x y z : ℝ) : ℝ :=
  x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z

lemma realNorm_cast (w : CubicInt) :
    realNorm (w.a : ℝ) (w.b : ℝ) (w.c : ℝ) = (norm w : ℝ) := by
  simp only [realNorm, norm]
  push_cast
  ring

/-- AM-GM lower bound: u^3 + 2*v^3 + 4*w^3 - 6*u*v*w >= 0 for u, v, w >= 0. -/
private lemma realNorm_nonneg_of_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ realNorm u v w := by
  unfold realNorm
  set t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht3 : t ^ 3 = 2 := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ht6 : t ^ 6 = 4 := by
    calc t ^ 6 = (t ^ 3) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [ht3]
      _ = 4 := by norm_num
  have hid : u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w =
      (u + t * v + t ^ 2 * w) *
        ((u - t * v) ^ 2 + (t * v - t ^ 2 * w) ^ 2 + (t ^ 2 * w - u) ^ 2) / 2 := by
    have : (u + t * v + t ^ 2 * w) *
        ((u - t * v) ^ 2 + (t * v - t ^ 2 * w) ^ 2 + (t ^ 2 * w - u) ^ 2) / 2 =
        u ^ 3 + t ^ 3 * v ^ 3 + t ^ 6 * w ^ 3 - 3 * t ^ 3 * u * v * w := by ring
    rw [this, ht3, ht6]
    ring
  rw [hid]
  positivity

private lemma abs_cube_le_eighth {x : ℝ} (hx : |x| ≤ 1 / 2) : |x ^ 3| ≤ 1 / 8 := by
  calc |x ^ 3| = |x| ^ 3 := abs_pow x 3
    _ ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
    _ = 1 / 8 := by norm_num

private lemma cube_le_eighth {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : x ^ 3 ≤ 1 / 8 := by
  calc x ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ h0 h1 3
    _ = 1 / 8 := by norm_num

private lemma euclid_caseA {a b c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hN : 1 ≤ a ^ 3 - 2 * b ^ 3 + 4 * c ^ 3 + 6 * a * b * c) :
    |realNorm (a - 1) (-b) c| < 1 := by
  have hb3_nn : 0 ≤ b ^ 3 := pow_nonneg hb0 3
  have hc3 : c ^ 3 ≤ 1 / 8 := cube_le_eighth hc0 hc1
  have hbc : b * c ≤ 1 / 4 := by nlinarith
  have hbc_nn : 0 ≤ b * c := mul_nonneg hb0 hc0
  have ha_lo : 2 / 7 ≤ a := by
    have h1 : 1 / 2 ≤ a ^ 3 + 6 * a * b * c := by linarith
    have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 : a ^ 3 ≤ a / 4 := by
      have : a ^ 3 = a * a ^ 2 := by ring
      rw [this]; nlinarith
    have h3 : 6 * a * b * c ≤ 3 / 2 * a := by
      have : 6 * a * b * c = 6 * a * (b * c) := by ring
      rw [this]; nlinarith
    linarith
  have hquad : 3 * a ^ 2 - 3 * a + 1 ≤ 19 / 49 := by nlinarith
  rw [abs_lt]
  unfold realNorm
  constructor
  · have hdiff : (a - 1) ^ 3 + 2 * (-b) ^ 3 + 4 * c ^ 3 - 6 * (a - 1) * (-b) * c =
        (a ^ 3 - 2 * b ^ 3 + 4 * c ^ 3 + 6 * a * b * c) - (3 * a ^ 2 - 3 * a + 1) - 6 * b * c := by
      ring
    linarith
  · have h1 : (a - 1) ^ 3 ≤ -(1 / 8) := by
      have hsub : 1 / 2 ≤ 1 - a := by linarith
      have hpow : (1 / 2 : ℝ) ^ 3 ≤ (1 - a) ^ 3 := pow_le_pow_left₀ (by norm_num) hsub 3
      have hneg : (a - 1) ^ 3 = -((1 - a) ^ 3) := by ring
      linarith
    have h2 : 2 * (-b) ^ 3 ≤ 0 := by
      have : (-b) ^ 3 = -(b ^ 3) := by ring
      linarith
    have h3 : -6 * (a - 1) * (-b) * c ≤ 0 := by
      have hrewrite : -6 * (a - 1) * (-b) * c = 6 * (a - 1) * (b * c) := by ring
      rw [hrewrite]
      have : a - 1 ≤ 0 := by linarith
      nlinarith
    linarith

private lemma euclid_caseB {a b c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hN : 1 ≤ -a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 + 6 * a * b * c) :
    |realNorm (1 - a) b c| < 1 := by
  have hnn : 0 ≤ realNorm (1 - a) b c :=
    realNorm_nonneg_of_nonneg (by linarith) hb0 hc0
  rw [abs_of_nonneg hnn]
  unfold realNorm
  have ha3_nn : 0 ≤ a ^ 3 := pow_nonneg ha0 3
  have hb3 : b ^ 3 ≤ 1 / 8 := cube_le_eighth hb0 hb1
  have hc3 : c ^ 3 ≤ 1 / 8 := cube_le_eighth hc0 hc1
  have h6abc : 1 / 4 ≤ 6 * a * b * c := by linarith
  have hb_lo : 1 / 3 ≤ b := by
    by_contra hblt
    push Not at hblt
    have h1 : b ^ 3 < 1 / 27 := by
      calc b ^ 3 < (1 / 3) ^ 3 := pow_lt_pow_left₀ hblt hb0 (by norm_num)
        _ = 1 / 27 := by norm_num
    have hbc_lt : 6 * b * c ≤ 1 := by nlinarith
    have ha_poly : a - a ^ 3 ≤ 3 / 8 := by
      have hid : 3 / 8 - (a - a ^ 3) = (1 / 2 - a) * (3 / 4 - a / 2 - a ^ 2) := by ring
      have hpos : 0 ≤ 3 / 4 - a / 2 - a ^ 2 := by nlinarith
      nlinarith
    have h2 : 6 * a * b * c ≤ a := by
      have : 6 * a * b * c = a * (6 * b * c) := by ring
      rw [this]; nlinarith
    linarith
  have hc_lo : 1 / 3 ≤ c := by
    by_contra hclt
    push Not at hclt
    have h1 : c ^ 3 < 1 / 27 := by
      calc c ^ 3 < (1 / 3) ^ 3 := pow_lt_pow_left₀ hclt hc0 (by norm_num)
        _ = 1 / 27 := by norm_num
    have hab : a * b ≤ 1 / 4 := by nlinarith
    have h2 : 6 * a * b * c ≤ 3 / 2 * c := by
      have : 6 * a * b * c = 6 * c * (a * b) := by ring
      rw [this]; nlinarith
    linarith
  have hbc2 : 1 / 9 ≤ b * c := by nlinarith
  have hbc_hi : b * c ≤ 1 / 4 := by nlinarith
  have ha_lo : 1 / 6 ≤ a := by
    have : 6 * a * b * c ≤ 3 / 2 * a := by
      have hre : 6 * a * b * c = 6 * a * (b * c) := by ring
      rw [hre]; nlinarith
    linarith
  have hu_lo : 1 / 2 ≤ 1 - a := by linarith
  have hu_hi : 1 - a ≤ 5 / 6 := by linarith
  have hu_bnd : (1 - a) ^ 3 - 6 * (1 - a) * (1 / 9) ≤ 5 / 216 := by
    have hfac : (1 - a) ^ 3 - 6 * (1 - a) * (1 / 9) - 5 / 216 =
        ((1 - a) - 5 / 6) * ((1 - a) ^ 2 + 5 / 6 * (1 - a) + 1 / 36) := by ring
    have hpos : 0 ≤ (1 - a) ^ 2 + 5 / 6 * (1 - a) + 1 / 36 := by nlinarith
    have hneg : (1 - a) - 5 / 6 ≤ 0 := by linarith
    nlinarith
  have h6u : 6 * (1 - a) * (1 / 9) ≤ 6 * (1 - a) * (b * c) := by nlinarith
  linarith

private lemma euclid_caseC {a b c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    a ^ 3 + 2 * b ^ 3 - 4 * c ^ 3 + 6 * a * b * c < 1 := by
  have ha3 : a ^ 3 ≤ 1 / 8 := cube_le_eighth ha0 ha1
  have hb3 : b ^ 3 ≤ 1 / 8 := cube_le_eighth hb0 hb1
  have hab0 : a * b ≤ 1 / 4 := by nlinarith
  have hab : 6 * a * b * c ≤ 3 / 2 * c := by
    have : 6 * a * b * c = 6 * c * (a * b) := by ring
    rw [this]; nlinarith
  have hc_poly : 3 / 2 * c - 4 * c ^ 3 ≤ 1 / 2 := by
    have hid : 1 / 2 - (3 / 2 * c - 4 * c ^ 3) =
        (2 * c - 1 / 2) ^ 2 * (c + 1 / 2) + 3 / 4 * (1 / 2 - c) := by ring
    have h1 : 0 ≤ (2 * c - 1 / 2) ^ 2 * (c + 1 / 2) := by positivity
    have h2 : 0 ≤ 3 / 4 * (1 / 2 - c) := by linarith
    linarith
  linarith

private lemma exists_int_approx_of_nonneg (x0 x1 x2 : ℝ)
    (hx0 : |x0| ≤ 1 / 2) (hx1 : |x1| ≤ 1 / 2) (hx2 : |x2| ≤ 1 / 2)
    (hnn : 0 ≤ realNorm x0 x1 x2) :
    ∃ d0 : ℤ, |realNorm (x0 - d0) x1 x2| < 1 := by
  by_cases hlt : realNorm x0 x1 x2 < 1
  · refine ⟨0, ?_⟩
    simpa [abs_of_nonneg hnn] using hlt
  · push Not at hlt
    have hx0_lo : -(1 / 2 : ℝ) ≤ x0 := (abs_le.mp hx0).1
    have hx0_hi : x0 ≤ 1 / 2 := (abs_le.mp hx0).2
    have hx1_lo : -(1 / 2 : ℝ) ≤ x1 := (abs_le.mp hx1).1
    have hx1_hi : x1 ≤ 1 / 2 := (abs_le.mp hx1).2
    have hx2_lo : -(1 / 2 : ℝ) ≤ x2 := (abs_le.mp hx2).1
    have hx2_hi : x2 ≤ 1 / 2 := (abs_le.mp hx2).2
    have hprod_neg : x0 * x1 * x2 < 0 := by
      by_contra hge
      push Not at hge
      have h03 := (abs_le.mp (abs_cube_le_eighth hx0)).2
      have h13 := (abs_le.mp (abs_cube_le_eighth hx1)).2
      have h23 := (abs_le.mp (abs_cube_le_eighth hx2)).2
      unfold realNorm at hlt
      linarith
    have hx0_ne : x0 ≠ 0 := fun h => by simp [h] at hprod_neg
    have hx1_ne : x1 ≠ 0 := fun h => by simp [h] at hprod_neg
    have hx2_ne : x2 ≠ 0 := fun h => by simp [h] at hprod_neg
    rcases lt_or_gt_of_ne hx0_ne with hx0n | hx0p <;>
    rcases lt_or_gt_of_ne hx1_ne with hx1n | hx1p <;>
    rcases lt_or_gt_of_ne hx2_ne with hx2n | hx2p
    · -- (-, -, -): AM-GM gives realNorm <= 0, contradicting 1 <= realNorm
      have hpos : 0 ≤ realNorm (-x0) (-x1) (-x2) :=
        realNorm_nonneg_of_nonneg (by linarith) (by linarith) (by linarith)
      have hneg : realNorm x0 x1 x2 = -realNorm (-x0) (-x1) (-x2) := by
        unfold realNorm; ring
      linarith
    · have : 0 < x0 * x1 * x2 := mul_pos (mul_pos_of_neg_of_neg hx0n hx1n) hx2p
      linarith
    · have : 0 < x0 * x1 * x2 := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hx0n hx1p) hx2n
      linarith
    · -- (-, +, +): shift by d0 = -1
      refine ⟨-1, ?_⟩
      have hcast : x0 - ((-1 : ℤ) : ℝ) = 1 - (-x0) := by push_cast; ring
      rw [hcast]
      have hN : 1 ≤ -(-x0) ^ 3 + 2 * x1 ^ 3 + 4 * x2 ^ 3 + 6 * (-x0) * x1 * x2 := by
        unfold realNorm at hlt; linarith
      exact euclid_caseB (by linarith) (by linarith) (by linarith) hx1_hi (by linarith) hx2_hi hN
    · have : 0 < x0 * x1 * x2 := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx0p hx1n) hx2n
      linarith
    · -- (+, -, +): shift by d0 = 1
      refine ⟨1, ?_⟩
      have hcast : x0 - ((1 : ℤ) : ℝ) = x0 - 1 := by push_cast; ring
      rw [hcast]
      have hx1eq : x1 = -(-x1) := by ring
      rw [hx1eq]
      have hN : 1 ≤ x0 ^ 3 - 2 * (-x1) ^ 3 + 4 * x2 ^ 3 + 6 * x0 * (-x1) * x2 := by
        unfold realNorm at hlt; linarith
      exact euclid_caseA (by linarith) hx0_hi (by linarith) (by linarith) (by linarith) hx2_hi hN
    · -- (+, +, -): euclid_caseC contradicts 1 <= realNorm
      have hC := euclid_caseC (by linarith : 0 ≤ x0) hx0_hi (by linarith : 0 ≤ x1) hx1_hi
        (by linarith : 0 ≤ -x2) (by linarith : -x2 ≤ 1 / 2)
      unfold realNorm at hlt
      linarith
    · have : 0 < x0 * x1 * x2 := mul_pos (mul_pos hx0p hx1p) hx2p
      linarith

/-- Key analytic lemma for Norm-Euclidean division in Z[cbrt 2]:
    for any (r0, r1, r2) in R^3, there exist integers (q0, q1, q2) with |realNorm(r - q)| < 1. -/
private lemma exists_int_approx_realNorm_lt_one (r0 r1 r2 : ℝ) :
    ∃ q0 q1 q2 : ℤ, |realNorm (r0 - q0) (r1 - q1) (r2 - q2)| < 1 := by
  let q0 : ℤ := round r0
  let q1 : ℤ := round r1
  let q2 : ℤ := round r2
  set x0 : ℝ := r0 - q0
  set x1 : ℝ := r1 - q1
  set x2 : ℝ := r2 - q2
  have hx0 : |x0| ≤ 1 / 2 := abs_sub_round r0
  have hx1 : |x1| ≤ 1 / 2 := abs_sub_round r1
  have hx2 : |x2| ≤ 1 / 2 := abs_sub_round r2
  rcases le_or_gt 0 (realNorm x0 x1 x2) with hnn | hneg
  · obtain ⟨d0, hd0⟩ := exists_int_approx_of_nonneg x0 x1 x2 hx0 hx1 hx2 hnn
    refine ⟨q0 + d0, q1, q2, ?_⟩
    have hcast : r0 - ((q0 + d0 : ℤ) : ℝ) = x0 - (d0 : ℝ) := by push_cast; dsimp [x0]; ring
    rw [hcast]
    exact hd0
  · have hnn' : 0 ≤ realNorm (-x0) (-x1) (-x2) := by
      have : realNorm (-x0) (-x1) (-x2) = -realNorm x0 x1 x2 := by unfold realNorm; ring
      linarith
    obtain ⟨d0, hd0⟩ := exists_int_approx_of_nonneg (-x0) (-x1) (-x2)
      (by simpa [abs_neg] using hx0) (by simpa [abs_neg] using hx1)
      (by simpa [abs_neg] using hx2) hnn'
    refine ⟨q0 - d0, q1, q2, ?_⟩
    have hcast : r0 - ((q0 - d0 : ℤ) : ℝ) = -((-x0) - (d0 : ℝ)) := by push_cast; dsimp [x0]; ring
    rw [hcast]
    have hsym : realNorm (-((-x0) - (d0 : ℝ))) x1 x2 = -realNorm ((-x0) - (d0 : ℝ)) (-x1) (-x2) := by
      unfold realNorm; ring
    rw [hsym, abs_neg]
    exact hd0

/-- Norm-Euclidean division on Z[cbrt 2]: for any x and y != 0,
    there exists q with |norm(x - q*y)| < |norm(y)|. -/
lemma exists_quot_norm_lt (x y : CubicInt) (hy : y ≠ 0) :
    ∃ q : CubicInt, (norm (x - q * y)).natAbs < (norm y).natAbs := by
  have hny_ne : norm y ≠ 0 := fun h => hy ((norm_eq_zero_iff y).mp h)
  have hny_real_ne : (norm y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hny_ne
  set p : CubicInt := x * cofactor y
  obtain ⟨q0, q1, q2, hlt⟩ := exists_int_approx_realNorm_lt_one
    ((p.a : ℝ) / (norm y : ℝ)) ((p.b : ℝ) / (norm y : ℝ)) ((p.c : ℝ) / (norm y : ℝ))
  let q : CubicInt := ⟨q0, q1, q2⟩
  refine ⟨q, ?_⟩
  have hmul : (x - q * y) * cofactor y = p - q * (norm y : CubicInt) := by
    rw [sub_mul, mul_assoc, mul_cofactor]
  have hnorm_eq : norm (x - q * y) * norm (cofactor y) =
      norm (p - q * (norm y : CubicInt)) := by
    rw [← norm_mul, hmul]
  have hcof_norm : norm (cofactor y) = norm y ^ 2 := by
    have h1 : norm y * norm (cofactor y) = norm y ^ 3 := by
      rw [← norm_mul, mul_cofactor, norm_intCast]
    have h2 : norm y * (norm (cofactor y) - norm y ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hny_ne
    · linarith
  have hscale : realNorm ((p.a : ℝ) / (norm y : ℝ) - q0)
      ((p.b : ℝ) / (norm y : ℝ) - q1) ((p.c : ℝ) / (norm y : ℝ) - q2) =
      (norm (p - q * (norm y : CubicInt)) : ℝ) / (norm y : ℝ) ^ 3 := by
    have hpa : ((p - q * (norm y : CubicInt)).a : ℝ) = (p.a : ℝ) - (q0 : ℝ) * (norm y : ℝ) := by
      rw [intCast_eq]; simp [q]
    have hpb : ((p - q * (norm y : CubicInt)).b : ℝ) = (p.b : ℝ) - (q1 : ℝ) * (norm y : ℝ) := by
      rw [intCast_eq]; simp [q]
    have hpc : ((p - q * (norm y : CubicInt)).c : ℝ) = (p.c : ℝ) - (q2 : ℝ) * (norm y : ℝ) := by
      rw [intCast_eq]; simp [q]
    rw [← realNorm_cast (p - q * (norm y : CubicInt)), hpa, hpb, hpc]
    unfold realNorm
    field_simp [hny_real_ne]
  rw [hscale, abs_div, abs_pow] at hlt
  have hny_abs_pos : (0 : ℝ) < |(norm y : ℝ)| := abs_pos.mpr hny_real_ne
  have hnum_lt : |(norm (p - q * (norm y : CubicInt)) : ℝ)| < |(norm y : ℝ)| ^ 3 := by
    exact (div_lt_one (pow_pos hny_abs_pos 3)).mp hlt
  have hnorm_real : (norm (p - q * (norm y : CubicInt)) : ℝ) =
      (norm (x - q * y) : ℝ) * (norm y : ℝ) ^ 2 := by
    rw [← hnorm_eq, hcof_norm]; push_cast; ring
  rw [hnorm_real, abs_mul, abs_pow] at hnum_lt
  have hsq_pos : (0 : ℝ) < |(norm y : ℝ)| ^ 2 := pow_pos hny_abs_pos 2
  have hlt_real : |(norm (x - q * y) : ℝ)| < |(norm y : ℝ)| := by
    nlinarith
  have hlt_int : |norm (x - q * y)| < |norm y| := by
    exact_mod_cast hlt_real
  exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hlt_int)

noncomputable def divQuot (x y : CubicInt) : CubicInt :=
  if hy : y = 0 then 0 else Classical.choose (exists_quot_norm_lt x y hy)

noncomputable def divRem (x y : CubicInt) : CubicInt :=
  x - divQuot x y * y

lemma divRem_norm_lt (x y : CubicInt) (hy : y ≠ 0) :
    (norm (divRem x y)).natAbs < (norm y).natAbs := by
  unfold divRem divQuot
  simp only [hy, ↓reduceDIte]
  exact Classical.choose_spec (exists_quot_norm_lt x y hy)

noncomputable instance : EuclideanDomain CubicInt where
  quotient := divQuot
  quotient_zero x := by unfold divQuot; simp
  remainder := divRem
  quotient_mul_add_remainder_eq x y := by
    unfold divRem
    rw [mul_comm]
    ring
  r x y := (norm x).natAbs < (norm y).natAbs
  r_wellFounded := InvImage.wf (fun x => (norm x).natAbs) wellFounded_lt
  remainder_lt x y hy := divRem_norm_lt x y hy
  mul_left_not_lt x y hy := by
    have hny_pos : 1 ≤ (norm y).natAbs := by
      have hne : norm y ≠ 0 := fun h => hy ((norm_eq_zero_iff y).mp h)
      exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
    change ¬ ((norm (x * y)).natAbs < (norm x).natAbs)
    rw [norm_mul, Int.natAbs_mul]
    push Not
    exact Nat.le_mul_of_pos_right _ (by omega)

end CubicInt

end HeathBrown2001
