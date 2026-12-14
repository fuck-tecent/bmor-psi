import Mathlib

/-!
# The Eisenstein Integer Ring Z[omega] and the Cubic Character chi_3

Explicit arithmetic for Z[omega] where omega^2 + omega + 1 = 0:
1. CommRing, conj, norm N(a + b*omega) = a^2 - a*b + b^2, IsDomain, IsUnit <-> norm = 1.
2. Norm-Euclidean division on EisInt (yielding EuclideanDomain, PID, UFD).
3. Primary elements (z = 1 mod 3): closed under multiplication and conjugation, and
   unique primary associate for every element coprime to 3.
4. The explicit cubic character chi3 : EisInt -> Complex of conductor 2 on primary
   elements (period mod 6), completely multiplicative on primary elements, with
   chi3(conj z) = star(chi3 z).
-/

namespace HeathBrown2001

/-- Elements of Z[omega], represented as a + b*omega with omega^2 + omega + 1 = 0. -/
structure EisInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace EisInt

lemma ext_iff {x y : EisInt} : x = y ↔ x.a = y.a ∧ x.b = y.b := by
  cases x; cases y; simp

lemma ext {x y : EisInt} (ha : x.a = y.a) (hb : x.b = y.b) : x = y :=
  ext_iff.mpr ⟨ha, hb⟩

def zero : EisInt := ⟨0, 0⟩
def one : EisInt := ⟨1, 0⟩
def omega : EisInt := ⟨0, 1⟩
def add (x y : EisInt) : EisInt := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : EisInt) : EisInt := ⟨-x.a, -x.b⟩
def sub (x y : EisInt) : EisInt := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : EisInt) : EisInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

instance : Zero EisInt := ⟨zero⟩
instance : One EisInt := ⟨one⟩
instance : Add EisInt := ⟨add⟩
instance : Neg EisInt := ⟨neg⟩
instance : Sub EisInt := ⟨sub⟩
instance : Mul EisInt := ⟨mul⟩

@[simp] lemma zero_a : (0 : EisInt).a = 0 := rfl
@[simp] lemma zero_b : (0 : EisInt).b = 0 := rfl
@[simp] lemma one_a : (1 : EisInt).a = 1 := rfl
@[simp] lemma one_b : (1 : EisInt).b = 0 := rfl
@[simp] lemma add_a (x y : EisInt) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : EisInt) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : EisInt) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : EisInt) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : EisInt) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : EisInt) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : EisInt) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] lemma mul_b (x y : EisInt) :
    (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

instance : CommRing EisInt :=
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

instance : Nontrivial EisInt :=
  ⟨⟨0, 1, fun h => by have := congrArg EisInt.a h; norm_num at this⟩⟩

@[simp] lemma natCast_eq (n : ℕ) : (n : EisInt) = ⟨(n : ℤ), 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    push_cast
    rw [ih]
    apply ext <;> simp

@[simp] lemma intCast_eq (n : ℤ) : (n : EisInt) = ⟨n, 0⟩ := by
  cases n with
  | ofNat k => simp
  | negSucc k =>
    rw [Int.cast_negSucc, natCast_eq]
    apply ext <;> simp [Int.negSucc_eq]

lemma omega_sq : omega ^ 2 + omega + 1 = 0 := by
  rw [sq]
  apply ext <;> decide

lemma omega_cube : omega ^ 3 = 1 := by
  rw [pow_three]
  apply ext <;> decide

/-- Complex conjugation on Z[omega]: a + b*omega -> (a - b) - b*omega. -/
def conj (z : EisInt) : EisInt := ⟨z.a - z.b, -z.b⟩

@[simp] lemma conj_a (z : EisInt) : (conj z).a = z.a - z.b := rfl
@[simp] lemma conj_b (z : EisInt) : (conj z).b = -z.b := rfl

lemma conj_conj (z : EisInt) : conj (conj z) = z := by
  apply ext <;> simp

lemma conj_add (x y : EisInt) : conj (x + y) = conj x + conj y := by
  apply ext <;> simp <;> ring

lemma conj_neg (z : EisInt) : conj (-z) = -conj z := by
  apply ext
  · simp; ring
  · simp

lemma conj_mul (x y : EisInt) : conj (x * y) = conj x * conj y := by
  apply ext <;> simp <;> ring

/-- Norm N(a + b*omega) = a^2 - a*b + b^2. -/
def norm (z : EisInt) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

@[simp] lemma norm_zero : norm 0 = 0 := by simp [norm]
@[simp] lemma norm_one : norm 1 = 1 := by simp [norm]
@[simp] lemma norm_neg (z : EisInt) : norm (-z) = norm z := by simp [norm]
@[simp] lemma norm_conj (z : EisInt) : norm (conj z) = norm z := by simp [norm]; ring
@[simp] lemma norm_intCast (n : ℤ) : norm (n : EisInt) = n ^ 2 := by simp [norm]

lemma mul_conj (z : EisInt) : z * conj z = (norm z : EisInt) := by
  rw [intCast_eq]
  apply ext <;> simp [conj, norm] <;> ring

lemma norm_mul (x y : EisInt) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]
  ring

lemma norm_nonneg (z : EisInt) : 0 ≤ norm z := by
  unfold norm
  nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]

lemma norm_eq_zero_iff (z : EisInt) : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold norm at h
    have hb : z.b = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]
    have ha : z.a = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b)]
    exact ext ha hb
  · rintro rfl; exact norm_zero

instance : NoZeroDivisors EisInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have h : norm x * norm y = 0 := by rw [← norm_mul, hxy, norm_zero]
    rcases mul_eq_zero.mp h with hx | hy
    · exact Or.inl ((norm_eq_zero_iff x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff y).mp hy)

instance : IsDomain EisInt := NoZeroDivisors.to_isDomain EisInt

lemma isUnit_iff_norm_eq_one (z : EisInt) : IsUnit z ↔ norm z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : norm u.val * norm u.inv = 1 := by rw [← norm_mul, u.val_inv, norm_one]
    have hnn := norm_nonneg u.val
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h1 | h1 <;> omega
  · intro h
    refine isUnit_iff_exists_inv.mpr ⟨conj z, ?_⟩
    rw [mul_conj, h]; rfl

/-- The 6 units of Z[omega]. -/
lemma norm_eq_one_iff (z : EisInt) :
    norm z = 1 ↔
      z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, 1⟩ ∨ z = ⟨-1, -1⟩ := by
  constructor
  · intro h
    unfold norm at h
    have hb_lo : -1 ≤ z.b := by nlinarith [sq_nonneg (2 * z.a - z.b)]
    have hb_hi : z.b ≤ 1 := by nlinarith [sq_nonneg (2 * z.a - z.b)]
    have ha_lo : -1 ≤ z.a := by nlinarith [sq_nonneg (2 * z.b - z.a)]
    have ha_hi : z.a ≤ 1 := by nlinarith [sq_nonneg (2 * z.b - z.a)]
    have hbr : z.b = -1 ∨ z.b = 0 ∨ z.b = 1 := by omega
    have har : z.a = -1 ∨ z.a = 0 ∨ z.a = 1 := by omega
    rcases har with ha | ha | ha <;> rcases hbr with hb | hb | hb <;>
      simp [ha, hb] at h ⊢
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext ha hb)))))
    · exact Or.inr (Or.inl (ext ha hb))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ext ha hb))))
    · exact Or.inr (Or.inr (Or.inl (ext ha hb)))
    · exact Or.inl (ext ha hb)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext ha hb)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Norm-Euclidean division in Z[omega]. -/
lemma exists_quot_norm_lt (x y : EisInt) (hy : y ≠ 0) :
    ∃ q : EisInt, (norm (x - q * y)).natAbs < (norm y).natAbs := by
  have hny_pos : 0 < norm y := lt_of_le_of_ne (norm_nonneg y) (Ne.symm (fun h => hy ((norm_eq_zero_iff y).mp h)))
  have hny_real_pos : (0 : ℝ) < (norm y : ℝ) := by exact_mod_cast hny_pos
  set p : EisInt := x * conj y
  let q0 : ℤ := round ((p.a : ℝ) / (norm y : ℝ))
  let q1 : ℤ := round ((p.b : ℝ) / (norm y : ℝ))
  let q : EisInt := ⟨q0, q1⟩
  refine ⟨q, ?_⟩
  set r0 : ℝ := (p.a : ℝ) / (norm y : ℝ) - (q0 : ℝ)
  set r1 : ℝ := (p.b : ℝ) / (norm y : ℝ) - (q1 : ℝ)
  have hr0 : |r0| ≤ 1 / 2 := abs_sub_round _
  have hr1 : |r1| ≤ 1 / 2 := abs_sub_round _
  have hlt_real : r0 ^ 2 - r0 * r1 + r1 ^ 2 < 1 := by
    have h0 : r0 ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hr0]
    have h1 : r1 ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hr1]
    have h01 : -r0 * r1 ≤ 1 / 4 := by nlinarith [abs_le.mp hr0, abs_le.mp hr1]
    linarith
  have hmul : (x - q * y) * conj y = p - q * (norm y : EisInt) := by
    rw [sub_mul, mul_assoc, mul_conj]
  have hnorm_eq : norm (x - q * y) * norm y = norm (p - q * (norm y : EisInt)) := by
    have h1 : norm (x - q * y) * norm (conj y) = norm (p - q * (norm y : EisInt)) := by
      rw [← norm_mul, hmul]
    simpa [norm_conj] using h1
  have hscale : r0 ^ 2 - r0 * r1 + r1 ^ 2 =
      (norm (p - q * (norm y : EisInt)) : ℝ) / (norm y : ℝ) ^ 2 := by
    have hpa : ((p - q * (norm y : EisInt)).a : ℝ) = (p.a : ℝ) - (q0 : ℝ) * (norm y : ℝ) := by
      rw [intCast_eq]; simp [q]
    have hpb : ((p - q * (norm y : EisInt)).b : ℝ) = (p.b : ℝ) - (q1 : ℝ) * (norm y : ℝ) := by
      rw [intCast_eq]; simp [q]
    have hnorm_cast : (norm (p - q * (norm y : EisInt)) : ℝ) =
        ((p - q * (norm y : EisInt)).a : ℝ) ^ 2 -
        ((p - q * (norm y : EisInt)).a : ℝ) * ((p - q * (norm y : EisInt)).b : ℝ) +
        ((p - q * (norm y : EisInt)).b : ℝ) ^ 2 := by
      unfold norm; push_cast; ring
    rw [hnorm_cast, hpa, hpb]
    dsimp [r0, r1]
    field_simp [hny_real_pos.ne']
  rw [hscale, div_lt_one (pow_pos hny_real_pos 2)] at hlt_real
  have hnorm_cast2 : (norm (p - q * (norm y : EisInt)) : ℝ) =
      (norm (x - q * y) : ℝ) * (norm y : ℝ) := by
    rw [← hnorm_eq]; push_cast; ring
  rw [hnorm_cast2] at hlt_real
  have hlt_int_real : (norm (x - q * y) : ℝ) < (norm y : ℝ) := by nlinarith
  have hlt_int : norm (x - q * y) < norm y := by exact_mod_cast hlt_int_real
  have hnn_rem : 0 ≤ norm (x - q * y) := norm_nonneg _
  omega

noncomputable def divQuot (x y : EisInt) : EisInt :=
  if hy : y = 0 then 0 else Classical.choose (exists_quot_norm_lt x y hy)

noncomputable def divRem (x y : EisInt) : EisInt :=
  x - divQuot x y * y

noncomputable instance : EuclideanDomain EisInt where
  quotient := divQuot
  quotient_zero x := by unfold divQuot; simp
  remainder := divRem
  quotient_mul_add_remainder_eq x y := by unfold divRem; rw [mul_comm]; ring
  r x y := (norm x).natAbs < (norm y).natAbs
  r_wellFounded := InvImage.wf (fun x => (norm x).natAbs) wellFounded_lt
  remainder_lt x y hy := by
    unfold divRem divQuot
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (exists_quot_norm_lt x y hy)
  mul_left_not_lt x y hy := by
    have hny_pos : 1 ≤ (norm y).natAbs := by
      have hne : norm y ≠ 0 := fun h => hy ((norm_eq_zero_iff y).mp h)
      exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
    change ¬ ((norm (x * y)).natAbs < (norm x).natAbs)
    rw [norm_mul, Int.natAbs_mul]
    push Not
    exact Nat.le_mul_of_pos_right _ (by omega)

/-- Primary Eisenstein integer: z = 1 mod 3 (i.e., a = 1 mod 3 and b = 0 mod 3). -/
def IsPrimary (z : EisInt) : Prop := z.a % 3 = 1 ∧ z.b % 3 = 0

instance (z : EisInt) : Decidable (IsPrimary z) :=
  inferInstanceAs (Decidable (z.a % 3 = 1 ∧ z.b % 3 = 0))

lemma isPrimary_one : IsPrimary 1 := ⟨by decide, by decide⟩

lemma isPrimary_mul {x y : EisInt} (hx : IsPrimary x) (hy : IsPrimary y) :
    IsPrimary (x * y) := by
  rcases hx with ⟨hxa, hxb⟩
  rcases hy with ⟨hya, hyb⟩
  constructor
  · rw [mul_a, Int.sub_emod, Int.mul_emod x.a y.a, hxa, hya, Int.mul_emod x.b y.b, hxb, hyb]; decide
  · rw [mul_b, Int.sub_emod, Int.add_emod, Int.mul_emod x.a y.b, hxa, hyb,
        Int.mul_emod x.b y.a, hxb, hya, Int.mul_emod x.b y.b, hxb, hyb]; decide

lemma isPrimary_conj {z : EisInt} (hz : IsPrimary z) : IsPrimary (conj z) := by
  rcases hz with ⟨ha, hb⟩
  constructor <;> simp only [conj_a, conj_b] <;> omega

/-- If two primary elements are associates (x = u * y with u a unit), then x = y. -/
lemma eq_of_isPrimary_of_unit_mul {x y u : EisInt}
    (hx : IsPrimary x) (hy : IsPrimary y) (hu : IsUnit u) (hxy : x = u * y) :
    x = y := by
  have hun : norm u = 1 := (isUnit_iff_norm_eq_one u).mp hu
  have hcases := (norm_eq_one_iff u).mp hun
  rcases hx with ⟨hxa, hxb⟩
  rcases hy with ⟨hya, hyb⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : (⟨1, 0⟩ : EisInt) = 1 := rfl
    rw [h1, one_mul] at hxy
    exact hxy
  · exfalso
    have ha := congrArg EisInt.a hxy
    simp [mul_a] at ha
    omega
  · exfalso
    have ha := congrArg EisInt.a hxy
    have hb := congrArg EisInt.b hxy
    simp [mul_a, mul_b] at ha hb
    omega
  · exfalso
    have ha := congrArg EisInt.a hxy
    have hb := congrArg EisInt.b hxy
    simp [mul_a, mul_b] at ha hb
    omega
  · exfalso
    have ha := congrArg EisInt.a hxy
    have hb := congrArg EisInt.b hxy
    simp [mul_a, mul_b] at ha hb
    omega
  · exfalso
    have ha := congrArg EisInt.a hxy
    have hb := congrArg EisInt.b hxy
    simp [mul_a, mul_b] at ha hb
    omega

/-- Primitive cube root of unity in C. -/
noncomputable def zeta3 : ℂ :=
  ((-(1 / 2) : ℝ) : ℂ) + (((Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I

lemma zeta3_sq_add_zeta3_add_one : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  unfold zeta3
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  rw [Complex.I_sq]
  push_cast
  linear_combination (1 / 4 : ℂ) * (-hsq)

lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  have h := zeta3_sq_add_zeta3_add_one
  linear_combination (zeta3 - 1) * h

lemma zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [zeta3] at him

lemma conj_zeta3 : starRingEnd ℂ zeta3 = zeta3 ^ 2 := by
  unfold zeta3
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  rw [Complex.I_sq]
  push_cast
  linear_combination (1 / 4 : ℂ) * hsq

lemma norm_zeta3 : ‖zeta3‖ = 1 := by
  have h : ‖zeta3‖ ^ 3 = 1 := by
    rw [← norm_pow, zeta3_cube]
    simp
  have hnn : 0 ≤ ‖zeta3‖ := by positivity
  nlinarith [sq_nonneg (‖zeta3‖ - 1)]

/-- Canonical ring homomorphism Z[omega] -> C sending omega to zeta3. -/
noncomputable def toComplex (z : EisInt) : ℂ := (z.a : ℂ) + (z.b : ℂ) * zeta3

lemma toComplex_add (x y : EisInt) : toComplex (x + y) = toComplex x + toComplex y := by
  unfold toComplex; simp; ring

lemma toComplex_mul (x y : EisInt) : toComplex (x * y) = toComplex x * toComplex y := by
  unfold toComplex
  simp only [mul_a, mul_b]
  push_cast
  have h := zeta3_sq_add_zeta3_add_one
  linear_combination (x.b : ℂ) * (y.b : ℂ) * (-h)

lemma toComplex_conj (z : EisInt) : toComplex (conj z) = starRingEnd ℂ (toComplex z) := by
  unfold toComplex conj
  simp only [map_add, map_mul, map_intCast, conj_zeta3]
  push_cast
  have h := zeta3_sq_add_zeta3_add_one
  linear_combination -(z.b : ℂ) * h

lemma normSq_toComplex (z : EisInt) : Complex.normSq (toComplex z) = (norm z : ℝ) := by
  have h1 : (Complex.normSq (toComplex z) : ℂ) = toComplex z * starRingEnd ℂ (toComplex z) :=
    (Complex.mul_conj (toComplex z)).symm
  rw [← toComplex_conj, ← toComplex_mul, mul_conj] at h1
  have h2 : toComplex (norm z : EisInt) = (norm z : ℂ) := by
    rw [intCast_eq]; unfold toComplex; simp
  rw [h2] at h1
  exact_mod_cast h1

/-- The explicit cubic character mod 2 on Z[omega]:
    maps a + b*omega (mod 2) in F_4^* = {1, omega, omega^2} to {1, zeta3, zeta3^2},
    and 0 mod 2 to 0. -/
noncomputable def chi3Mod2 (z : EisInt) : ℂ :=
  match z.a % 2, z.b % 2 with
  | 1, 0 => 1
  | 0, 1 => zeta3
  | 1, 1 => zeta3 ^ 2
  | _, _ => 0

lemma chi3Mod2_one : chi3Mod2 1 = 1 := by
  unfold chi3Mod2; simp

lemma chi3Mod2_zero : chi3Mod2 0 = 0 := by
  unfold chi3Mod2; simp

lemma chi3Mod2_mul (x y : EisInt) : chi3Mod2 (x * y) = chi3Mod2 x * chi3Mod2 y := by
  unfold chi3Mod2
  have hxa : x.a % 2 = 0 ∨ x.a % 2 = 1 := Int.emod_two_eq_zero_or_one x.a
  have hxb : x.b % 2 = 0 ∨ x.b % 2 = 1 := Int.emod_two_eq_zero_or_one x.b
  have hya : y.a % 2 = 0 ∨ y.a % 2 = 1 := Int.emod_two_eq_zero_or_one y.a
  have hyb : y.b % 2 = 0 ∨ y.b % 2 = 1 := Int.emod_two_eq_zero_or_one y.b
  have hma : (x * y).a % 2 = ((x.a % 2) * (y.a % 2) - (x.b % 2) * (y.b % 2)) % 2 := by
    rw [mul_a, Int.sub_emod, Int.mul_emod x.a y.a, Int.mul_emod x.b y.b, ← Int.sub_emod]
  have hmb : (x * y).b % 2 =
      ((x.a % 2) * (y.b % 2) + (x.b % 2) * (y.a % 2) - (x.b % 2) * (y.b % 2)) % 2 := by
    rw [mul_b, Int.sub_emod, Int.add_emod, Int.mul_emod x.a y.b, Int.mul_emod x.b y.a,
        Int.mul_emod x.b y.b, ← Int.add_emod, ← Int.sub_emod]
  rw [hma, hmb]
  rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb <;>
  rcases hya with hya | hya <;> rcases hyb with hyb | hyb <;>
  simp only [hxa, hxb, hya, hyb] <;> norm_num
  · ring
  · linear_combination -zeta3_cube
  · linear_combination -zeta3_cube
  · linear_combination -zeta3 * zeta3_cube

lemma chi3Mod2_conj (z : EisInt) : chi3Mod2 (conj z) = starRingEnd ℂ (chi3Mod2 z) := by
  unfold chi3Mod2
  have hza : z.a % 2 = 0 ∨ z.a % 2 = 1 := Int.emod_two_eq_zero_or_one z.a
  have hzb : z.b % 2 = 0 ∨ z.b % 2 = 1 := Int.emod_two_eq_zero_or_one z.b
  have hca : (conj z).a % 2 = ((z.a % 2) - (z.b % 2)) % 2 := by
    rw [conj_a, Int.sub_emod]
  have hcb : (conj z).b % 2 = (-(z.b % 2)) % 2 := by
    rw [conj_b]; omega
  rw [hca, hcb]
  rcases hza with hza | hza <;> rcases hzb with hzb | hzb <;>
  simp only [hza, hzb] <;> norm_num
  · exact conj_zeta3.symm
  · rw [conj_zeta3]
    linear_combination -zeta3 * zeta3_cube

lemma chi3Mod2_eq_of_mod2 {x y : EisInt}
    (ha : x.a % 2 = y.a % 2) (hb : x.b % 2 = y.b % 2) :
    chi3Mod2 x = chi3Mod2 y := by
  unfold chi3Mod2
  rw [ha, hb]

/-- The cubic character on primary Eisenstein integers (0 if not primary). -/
noncomputable def chi3 (z : EisInt) : ℂ :=
  if IsPrimary z then chi3Mod2 z else 0

lemma chi3_mul_of_isPrimary {x y : EisInt} (hx : IsPrimary x) (hy : IsPrimary y) :
    chi3 (x * y) = chi3 x * chi3 y := by
  have hxy : IsPrimary (x * y) := isPrimary_mul hx hy
  simp only [chi3, hx, hy, hxy, ↓reduceIte]
  exact chi3Mod2_mul x y

lemma chi3_conj (z : EisInt) : chi3 (conj z) = starRingEnd ℂ (chi3 z) := by
  by_cases hz : IsPrimary z
  · have hzc : IsPrimary (conj z) := isPrimary_conj hz
    simp only [chi3, hz, hzc, ↓reduceIte]
    exact chi3Mod2_conj z
  · have hnc : ¬ IsPrimary (conj z) := fun hc => hz (by simpa [conj_conj] using isPrimary_conj hc)
    simp only [chi3, hz, hnc, ↓reduceIte, map_zero]

end EisInt

end HeathBrown2001
