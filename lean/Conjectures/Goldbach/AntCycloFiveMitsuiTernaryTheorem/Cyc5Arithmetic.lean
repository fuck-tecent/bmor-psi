import Mathlib

/-!
# Arithmetic Foundation for `ℤ[ζ₅] ≅ 𝒪_{ℚ(ζ₅)}`

Concrete 4-tuple model `Cyc5` of the ring of integers `𝒪_{ℚ(ζ₅)}` of the fifth
cyclotomic field, together with:
* Ring isomorphism `cyc5Equiv : Cyc5 ≃+* NumberField.RingOfIntegers (CyclotomicField 5 ℚ)`
* `IsDomain`, `IsPrincipalIdealRing`, `EuclideanDomain` (via norm-Euclidean rounding)
* Explicit complex embeddings `emb1`, `emb2 : Cyc5 →+* ℂ` and algebraic norm `cyc5Norm`
* Complete unit group classification `⟨-ζ, φ⟩` (`10` torsion units × rank-1 free unit `φ`)
* Proof that every prime element has norm `≥ 5` (`five_le_cyc5Norm_of_prime`)
* Canonical primary representatives `IsPrimary`, `toPrimary`, `cPrimaryBall`
* Divisors, Möbius `cMu`, von Mangoldt `cLambda`, and unit-balancing reduction
  `main_of_primary_targets`.
-/

namespace Cyc5Mitsui

open Complex Real Finset NumberField

/-- Concrete integer-coordinate model of `ℤ[ζ₅]`: `⟨c0, c1, c2, c3⟩` represents
`c0 + c1·ζ + c2·ζ² + c3·ζ³` where `ζ⁴ + ζ³ + ζ² + ζ + 1 = 0`. -/
structure Cyc5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq

namespace Cyc5

lemma ext {x y : Cyc5} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp only [Cyc5.mk.injEq]; exact ⟨h0, h1, h2, h3⟩

def zero : Cyc5 := ⟨0, 0, 0, 0⟩
def one : Cyc5 := ⟨1, 0, 0, 0⟩
def zeta : Cyc5 := ⟨0, 1, 0, 0⟩

/-- Golden ratio unit `φ = -ζ² - ζ³ = (1 + √5)/2`. -/
def phiUnit : Cyc5 := ⟨0, 0, -1, -1⟩

/-- Inverse of `φ`: `φ⁻¹ = -1 - ζ² - ζ³`. -/
def phiUnitInv : Cyc5 := ⟨-1, 0, -1, -1⟩

/-- Square of `φ`: `φ² = 1 + φ = 1 - ζ² - ζ³`. -/
def epsUnit : Cyc5 := ⟨1, 0, -1, -1⟩

def add (x y : Cyc5) : Cyc5 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Cyc5) : Cyc5 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : Cyc5) : Cyc5 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def mul (x y : Cyc5) : Cyc5 :=
  let s4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  ⟨x.c0 * y.c0 + (x.c2 * y.c3 + x.c3 * y.c2) - s4,
   (x.c0 * y.c1 + x.c1 * y.c0) + x.c3 * y.c3 - s4,
   (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) - s4,
   (x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0) - s4⟩

def ofInt (n : ℤ) : Cyc5 := ⟨n, 0, 0, 0⟩

instance : Zero Cyc5 := ⟨zero⟩
instance : One Cyc5 := ⟨one⟩
instance : Add Cyc5 := ⟨add⟩
instance : Neg Cyc5 := ⟨neg⟩
instance : Sub Cyc5 := ⟨sub⟩
instance : Mul Cyc5 := ⟨mul⟩
instance : NatCast Cyc5 := ⟨fun n => ⟨(n : ℤ), 0, 0, 0⟩⟩
instance : IntCast Cyc5 := ⟨ofInt⟩

@[simp] lemma zero_c0 : (0 : Cyc5).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Cyc5).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Cyc5).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Cyc5).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : Cyc5).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Cyc5).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Cyc5).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Cyc5).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : Cyc5) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Cyc5) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Cyc5) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Cyc5) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : Cyc5) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Cyc5) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Cyc5) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Cyc5) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : Cyc5) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Cyc5) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Cyc5) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : Cyc5) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma intCast_c0 (n : ℤ) : ((n : Cyc5)).c0 = n := rfl
@[simp] lemma intCast_c1 (n : ℤ) : ((n : Cyc5)).c1 = 0 := rfl
@[simp] lemma intCast_c2 (n : ℤ) : ((n : Cyc5)).c2 = 0 := rfl
@[simp] lemma intCast_c3 (n : ℤ) : ((n : Cyc5)).c3 = 0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : ((n : Cyc5)).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : ((n : Cyc5)).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : ((n : Cyc5)).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : ((n : Cyc5)).c3 = 0 := rfl

lemma mul_c0 (x y : Cyc5) :
    (x * y).c0 = x.c0 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := by
  show x.c0 * y.c0 + (x.c2 * y.c3 + x.c3 * y.c2) - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) = _
  ring

lemma mul_c1 (x y : Cyc5) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + x.c3 * y.c3 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := by
  show (x.c0 * y.c1 + x.c1 * y.c0) + x.c3 * y.c3 - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) = _
  ring

lemma mul_c2 (x y : Cyc5) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl

lemma mul_c3 (x y : Cyc5) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl

instance : CommRing Cyc5 := {
  zero_add := fun a => by apply Cyc5.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring, add_assoc := fun a b c => by apply Cyc5.ext <;> simp only [add_c0, add_c1, add_c2, add_c3] <;> ring, add_zero := fun a => by apply Cyc5.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring, add_comm := fun a b => by apply Cyc5.ext <;> simp only [add_c0, add_c1, add_c2, add_c3] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => by apply Cyc5.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, neg_c0, neg_c1, neg_c2, neg_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  sub_eq_add_neg := fun a b => by apply Cyc5.ext <;> simp only [sub_c0, sub_c1, sub_c2, sub_c3, add_c0, add_c1, add_c2, add_c3, neg_c0, neg_c1, neg_c2, neg_c3] <;> ring
  mul_assoc := fun a b c => by apply Cyc5.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  one_mul := fun a => by apply Cyc5.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3] <;> ring
  mul_one := fun a => by apply Cyc5.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3] <;> ring
  left_distrib := fun a b c => by apply Cyc5.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring
  right_distrib := fun a b c => by apply Cyc5.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring
  zero_mul := fun a => by apply Cyc5.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  mul_zero := fun a => by apply Cyc5.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  mul_comm := fun a b => by apply Cyc5.ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  natCast_zero := rfl
  natCast_succ := fun n => by apply Cyc5.ext <;> simp only [natCast_c0, natCast_c1, natCast_c2, natCast_c3, add_c0, add_c1, add_c2, add_c3, one_c0, one_c1, one_c2, one_c3] <;> push_cast <;> ring
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun n => by apply Cyc5.ext <;> simp only [intCast_c0, intCast_c1, intCast_c2, intCast_c3, natCast_c0, natCast_c1, natCast_c2, natCast_c3, neg_c0, neg_c1, neg_c2, neg_c3] <;> omega
}

lemma zeta_pow_two : zeta ^ 2 = ⟨0, 0, 1, 0⟩ := by decide
lemma zeta_pow_three : zeta ^ 3 = ⟨0, 0, 0, 1⟩ := by decide
lemma zeta_pow_four : zeta ^ 4 = ⟨-1, -1, -1, -1⟩ := by decide
lemma zeta_pow_five : zeta ^ 5 = 1 := by decide
lemma zeta_cyclotomic : 1 + zeta + zeta ^ 2 + zeta ^ 3 + zeta ^ 4 = 0 := by decide
lemma phiUnit_mul_inv : phiUnit * phiUnitInv = 1 := by decide
lemma phiUnit_sq : phiUnit ^ 2 = epsUnit := by decide

lemma decompose (x : Cyc5) :
    x = (x.c0 : Cyc5) + (x.c1 : Cyc5) * zeta + (x.c2 : Cyc5) * zeta ^ 2 + (x.c3 : Cyc5) * zeta ^ 3 := by
  rw [zeta_pow_two, zeta_pow_three]
  apply Cyc5.ext <;> simp only [add_c0, add_c1, add_c2, add_c3, mul_c0, mul_c1, mul_c2, mul_c3,
    intCast_c0, intCast_c1, intCast_c2, intCast_c3, zeta] <;> ring

lemma zsmul_c0 (n : ℤ) (x : Cyc5) : (n • x).c0 = n * x.c0 := by
  rw [zsmul_eq_mul, mul_c0]; simp [intCast_c0, intCast_c1, intCast_c2, intCast_c3]
lemma zsmul_c1 (n : ℤ) (x : Cyc5) : (n • x).c1 = n * x.c1 := by
  rw [zsmul_eq_mul, mul_c1]; simp [intCast_c0, intCast_c1, intCast_c2, intCast_c3]
lemma zsmul_c2 (n : ℤ) (x : Cyc5) : (n • x).c2 = n * x.c2 := by
  rw [zsmul_eq_mul, mul_c2]; simp [intCast_c0, intCast_c1, intCast_c2, intCast_c3]
lemma zsmul_c3 (n : ℤ) (x : Cyc5) : (n • x).c3 = n * x.c3 := by
  rw [zsmul_eq_mul, mul_c3]; simp [intCast_c0, intCast_c1, intCast_c2, intCast_c3]

end Cyc5

/-! ### Section 2: Golden Ratio, Complex Embeddings, and Algebraic Norm -/

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def phiBar : ℝ := (1 - Real.sqrt 5) / 2

lemma phi_pos : 0 < phi := by
  unfold phi; positivity

lemma phi_gt_one : 1 < phi := by
  unfold phi
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma phiBar_sq : phiBar ^ 2 = phiBar + 1 := by
  unfold phiBar
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma phi_add_phiBar : phi + phiBar = 1 := by unfold phi phiBar; ring

lemma phi_mul_phiBar : phi * phiBar = -1 := by
  unfold phi phiBar
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma phi_bounds : (1.61 : ℝ) < phi ∧ phi < 1.62 := by
  unfold phi
  have h1 : (2.22 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

lemma phiBar_bounds : (-0.62 : ℝ) < phiBar ∧ phiBar < -0.61 := by
  have h := phi_bounds
  have hs := phi_add_phiBar
  constructor <;> linarith

/-- Explicit primitive 5th roots of unity in `ℂ`. -/
noncomputable def z1 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
noncomputable def z2 : ℂ := Complex.exp (4 * Real.pi * Complex.I / 5)

lemma z2_eq_z1_sq : z2 = z1 ^ 2 := by
  unfold z1 z2
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma z1_pow_five : z1 ^ 5 = 1 := by
  unfold z1
  rw [← Complex.exp_nat_mul]
  have : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma z2_pow_five : z2 ^ 5 = 1 := by
  rw [z2_eq_z1_sq, ← pow_mul, mul_comm 2 5, pow_mul, z1_pow_five, one_pow]

lemma z1_ne_one : z1 ≠ 1 := by
  unfold z1
  intro h
  have hre := congrArg Complex.re h
  have hcos : Complex.re (Complex.exp (2 * ↑Real.pi * Complex.I / 5)) = Real.cos (2 * Real.pi / 5) := by
    have : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [hcos, Complex.one_re] at hre
  have hlt : Real.cos (2 * Real.pi / 5) < 1 := by
    have h1 : 0 < 2 * Real.pi / 5 := by positivity
    have h2 : 2 * Real.pi / 5 < Real.pi := by linarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / 5) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl _, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩) h1
    simpa using hcos_lt
  linarith

lemma z2_ne_one : z2 ≠ 1 := by
  unfold z2
  intro h
  have hre := congrArg Complex.re h
  have hcos : Complex.re (Complex.exp (4 * ↑Real.pi * Complex.I / 5)) = Real.cos (4 * Real.pi / 5) := by
    have : (4 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(4 * Real.pi / 5 : ℝ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [hcos, Complex.one_re] at hre
  have hlt : Real.cos (4 * Real.pi / 5) < 1 := by
    have h1 : 0 < 4 * Real.pi / 5 := by positivity
    have h2 : 4 * Real.pi / 5 < Real.pi := by linarith [Real.pi_pos]
    have hcos_lt : Real.cos (4 * Real.pi / 5) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl _, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨h1.le, h2.le⟩) h1
    simpa using hcos_lt
  linarith

lemma z1_cyclotomic : 1 + z1 + z1 ^ 2 + z1 ^ 3 + z1 ^ 4 = 0 := by
  have h : (z1 - 1) * (1 + z1 + z1 ^ 2 + z1 ^ 3 + z1 ^ 4) = 0 := by
    calc (z1 - 1) * (1 + z1 + z1 ^ 2 + z1 ^ 3 + z1 ^ 4) = z1 ^ 5 - 1 := by ring
      _ = 0 := by rw [z1_pow_five, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr z1_ne_one)

lemma z2_cyclotomic : 1 + z2 + z2 ^ 2 + z2 ^ 3 + z2 ^ 4 = 0 := by
  have h : (z2 - 1) * (1 + z2 + z2 ^ 2 + z2 ^ 3 + z2 ^ 4) = 0 := by
    calc (z2 - 1) * (1 + z2 + z2 ^ 2 + z2 ^ 3 + z2 ^ 4) = z2 ^ 5 - 1 := by ring
      _ = 0 := by rw [z2_pow_five, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr z2_ne_one)

lemma norm_z1 : ‖z1‖ = 1 := by
  unfold z1
  have : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_z2 : ‖z2‖ = 1 := by
  rw [z2_eq_z1_sq, norm_pow, norm_z1, one_pow]

lemma conj_z1 : starRingEnd ℂ z1 = z1 ^ 4 := by
  have hmul : starRingEnd ℂ z1 * z1 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_z1]
    simp
  have h5 : z1 ^ 4 * z1 = 1 := by
    calc z1 ^ 4 * z1 = z1 ^ 5 := by ring
      _ = 1 := z1_pow_five
  have hz : z1 ≠ 0 := by
    intro h0; have h := norm_z1; rw [h0, norm_zero] at h; norm_num at h
  exact mul_right_cancel₀ hz (hmul.trans h5.symm)

lemma conj_z2 : starRingEnd ℂ z2 = z2 ^ 4 := by
  have hmul : starRingEnd ℂ z2 * z2 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_z2]
    simp
  have h5 : z2 ^ 4 * z2 = 1 := by
    calc z2 ^ 4 * z2 = z2 ^ 5 := by ring
      _ = 1 := z2_pow_five
  have hz : z2 ≠ 0 := by
    intro h0; have h := norm_z2; rw [h0, norm_zero] at h; norm_num at h
  exact mul_right_cancel₀ hz (hmul.trans h5.symm)

lemma z1_add_z1_pow_four : z1 + z1 ^ 4 = ((phi - 1 : ℝ) : ℂ) := by
  have hreal : (z1 + z1 ^ 4).im = 0 := by
    rw [← conj_z1]; simp
  have hre : (z1 + z1 ^ 4).re = 2 * Real.cos (2 * Real.pi / 5) := by
    rw [← conj_z1]
    have h1 : Complex.re z1 = Real.cos (2 * Real.pi / 5) := by
      unfold z1
      have : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    simp [h1]; ring
  have hquad : (z1 + z1 ^ 4) ^ 2 + (z1 + z1 ^ 4) - 1 = 0 := by
    have h5 := z1_pow_five
    have hc := z1_cyclotomic
    calc (z1 + z1 ^ 4) ^ 2 + (z1 + z1 ^ 4) - 1
        = z1 ^ 2 + 2 * z1 ^ 5 + z1 ^ 5 * z1 ^ 3 + z1 + z1 ^ 4 - 1 := by ring
      _ = 1 + z1 + z1 ^ 2 + z1 ^ 3 + z1 ^ 4 := by rw [h5]; ring
      _ = 0 := hc
  have hre_quad : (2 * Real.cos (2 * Real.pi / 5)) ^ 2 + 2 * Real.cos (2 * Real.pi / 5) - 1 = 0 := by
    have := congrArg Complex.re hquad
    have hsq : ((z1 + z1 ^ 4) ^ 2).re = (z1 + z1 ^ 4).re ^ 2 := by
      rw [sq, Complex.mul_re, hreal]; ring
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.zero_re, hsq, hre] at this
    exact this
  have hpos : 0 < Real.cos (2 * Real.pi / 5) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hval : 2 * Real.cos (2 * Real.pi / 5) = phi - 1 := by
    have h5 : (phi - 1) ^ 2 + (phi - 1) - 1 = 0 := by
      have := phi_sq; linarith
    have hfac : (2 * Real.cos (2 * Real.pi / 5) - (phi - 1)) *
        (2 * Real.cos (2 * Real.pi / 5) + (phi - 1) + 1) = 0 := by linarith
    have hpos2 : 0 < 2 * Real.cos (2 * Real.pi / 5) + (phi - 1) + 1 := by
      have := phi_pos; linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  apply Complex.ext
  · simp [hre, hval]
  · simp [hreal]

lemma z1_sq_add_z1_cube : z1 ^ 2 + z1 ^ 3 = ((-phi : ℝ) : ℂ) := by
  have hc := z1_cyclotomic
  have h14 := z1_add_z1_pow_four
  have : z1 ^ 2 + z1 ^ 3 = -(1 + (z1 + z1 ^ 4)) := by linear_combination hc
  rw [this, h14]
  push_cast; ring

lemma z2_add_z2_pow_four : z2 + z2 ^ 4 = ((-phi : ℝ) : ℂ) := by
  have : z2 + z2 ^ 4 = z1 ^ 2 + z1 ^ 3 := by
    rw [z2_eq_z1_sq]
    have h5 := z1_pow_five
    calc z1 ^ 2 + (z1 ^ 2) ^ 4 = z1 ^ 2 + z1 ^ 5 * z1 ^ 3 := by ring
      _ = z1 ^ 2 + z1 ^ 3 := by rw [h5, one_mul]
  rw [this, z1_sq_add_z1_cube]

lemma z2_sq_add_z2_cube : z2 ^ 2 + z2 ^ 3 = ((phi - 1 : ℝ) : ℂ) := by
  have : z2 ^ 2 + z2 ^ 3 = z1 + z1 ^ 4 := by
    rw [z2_eq_z1_sq]
    have h5 := z1_pow_five
    calc (z1 ^ 2) ^ 2 + (z1 ^ 2) ^ 3 = z1 ^ 4 + z1 ^ 5 * z1 := by ring
      _ = z1 + z1 ^ 4 := by rw [h5, one_mul]; ring
  rw [this, z1_add_z1_pow_four]

/-- First complex embedding `σ₁ : Cyc5 →+* ℂ` sending `ζ ↦ exp(2πi/5)`. -/
noncomputable def emb1 : Cyc5 →+* ℂ where
  toFun x := (x.c0 : ℂ) + (x.c1 : ℂ) * z1 + (x.c2 : ℂ) * z1 ^ 2 + (x.c3 : ℂ) * z1 ^ 3
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    simp only [Cyc5.add_c0, Cyc5.add_c1, Cyc5.add_c2, Cyc5.add_c3, Int.cast_add]
    ring
  map_mul' x y := by
    simp only [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
      Int.cast_sub, Int.cast_add, Int.cast_mul]
    have hc := z1_cyclotomic
    have h5 := z1_pow_five
    linear_combination
      -((x.c1 : ℂ) * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) * hc -
      ((x.c2 : ℂ) * y.c3 + x.c3 * y.c2) * (h5) -
      ((x.c3 : ℂ) * y.c3) * z1 * (h5)

/-- Second complex embedding `σ₂ : Cyc5 →+* ℂ` sending `ζ ↦ exp(4πi/5)`. -/
noncomputable def emb2 : Cyc5 →+* ℂ where
  toFun x := (x.c0 : ℂ) + (x.c1 : ℂ) * z2 + (x.c2 : ℂ) * z2 ^ 2 + (x.c3 : ℂ) * z2 ^ 3
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    simp only [Cyc5.add_c0, Cyc5.add_c1, Cyc5.add_c2, Cyc5.add_c3, Int.cast_add]
    ring
  map_mul' x y := by
    simp only [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
      Int.cast_sub, Int.cast_add, Int.cast_mul]
    have hc := z2_cyclotomic
    have h5 := z2_pow_five
    linear_combination
      -((x.c1 : ℂ) * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) * hc -
      ((x.c2 : ℂ) * y.c3 + x.c3 * y.c2) * (h5) -
      ((x.c3 : ℂ) * y.c3) * z2 * (h5)

lemma emb1_zeta : emb1 Cyc5.zeta = z1 := by simp [emb1, Cyc5.zeta]
lemma emb2_zeta : emb2 Cyc5.zeta = z2 := by simp [emb2, Cyc5.zeta]

lemma emb1_phiUnit : emb1 Cyc5.phiUnit = (phi : ℂ) := by
  simp only [emb1, Cyc5.phiUnit, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Int.cast_zero, Int.cast_neg, Int.cast_one]
  have h := z1_sq_add_z1_cube
  rw [Complex.ofReal_neg] at h
  linear_combination -h

lemma emb2_phiUnit : emb2 Cyc5.phiUnit = (phiBar : ℂ) := by
  simp only [emb2, Cyc5.phiUnit, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Int.cast_zero, Int.cast_neg, Int.cast_one]
  have h := z2_sq_add_z2_cube
  have hp := phi_add_phiBar
  have hcast : ((phiBar : ℝ) : ℂ) = -(((phi - 1 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_neg]; congr 1; linarith
  rw [hcast]
  linear_combination -h

lemma norm_emb1_phiUnit : ‖emb1 Cyc5.phiUnit‖ = phi := by
  rw [emb1_phiUnit, Complex.norm_real, Real.norm_of_nonneg phi_pos.le]

lemma norm_emb2_phiUnit : ‖emb2 Cyc5.phiUnit‖ = phi⁻¹ := by
  rw [emb2_phiUnit, Complex.norm_real]
  have hneg : phiBar < 0 := phiBar_bounds.2.trans (by norm_num)
  rw [Real.norm_of_nonpos hneg.le]
  have hmul : phi * (-phiBar) = 1 := by linarith [phi_mul_phiBar]
  exact eq_inv_of_mul_eq_one_right hmul

lemma emb1_epsUnit : emb1 Cyc5.epsUnit = ((phi ^ 2 : ℝ) : ℂ) := by
  rw [← Cyc5.phiUnit_sq, map_pow, emb1_phiUnit]; push_cast; rfl

lemma emb2_epsUnit : emb2 Cyc5.epsUnit = ((phiBar ^ 2 : ℝ) : ℂ) := by
  rw [← Cyc5.phiUnit_sq, map_pow, emb2_phiUnit]; push_cast; rfl

/-- Relative norm coordinates `|emb1 x|² = cyc5A x + cyc5B x * phi`. -/
def cyc5A (x : Cyc5) : ℤ :=
  x.c0 ^ 2 + x.c1 ^ 2 + x.c2 ^ 2 + x.c3 ^ 2 - (x.c0 * x.c1 + x.c1 * x.c2 + x.c2 * x.c3)

def cyc5B (x : Cyc5) : ℤ :=
  (x.c0 * x.c1 + x.c1 * x.c2 + x.c2 * x.c3) - (x.c0 * x.c2 + x.c1 * x.c3 + x.c0 * x.c3)

/-- Exact integer algebraic norm `N_{ℚ(ζ₅)/ℚ}(x) = A² + AB - B²`. -/
def cyc5NormInt (x : Cyc5) : ℤ :=
  (cyc5A x) ^ 2 + (cyc5A x) * (cyc5B x) - (cyc5B x) ^ 2

/-- Natural-number algebraic norm `|N(x)|` (equals `cyc5NormInt x` since `r₁ = 0`). -/
def cyc5Norm (x : Cyc5) : ℕ := (cyc5NormInt x).natAbs

lemma normSq_emb1 (x : Cyc5) :
    ‖emb1 x‖ ^ 2 = (cyc5A x : ℝ) + (cyc5B x : ℝ) * phi := by
  have hmul : emb1 x * starRingEnd ℂ (emb1 x) =
      (((cyc5A x : ℝ) + (cyc5B x : ℝ) * phi : ℝ) : ℂ) := by
    simp only [emb1, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_add, map_mul, map_pow, Complex.conj_ofReal, map_intCast, conj_z1]
    have h5 := z1_pow_five
    have h14 := z1_add_z1_pow_four
    have h23 := z1_sq_add_z1_cube
    simp only [cyc5A, cyc5B, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_intCast]
    have hp1 : (z1 + z1 ^ 4 : ℂ) = (phi : ℂ) - 1 := by simpa using h14
    have hp2 : (z1 ^ 2 + z1 ^ 3 : ℂ) = -(phi : ℂ) := by simpa using h23
    -- Expand all powers mod z1^5 = 1
    have h6 : z1 ^ 6 = z1 := by
      calc z1 ^ 6 = z1 ^ 5 * z1 := by ring
        _ = z1 := by rw [h5, one_mul]
    have h7 : z1 ^ 7 = z1 ^ 2 := by
      calc z1 ^ 7 = z1 ^ 5 * z1 ^ 2 := by ring
        _ = z1 ^ 2 := by rw [h5, one_mul]
    have h8 : z1 ^ 8 = z1 ^ 3 := by
      calc z1 ^ 8 = z1 ^ 5 * z1 ^ 3 := by ring
        _ = z1 ^ 3 := by rw [h5, one_mul]
    have h9 : z1 ^ 9 = z1 ^ 4 := by
      calc z1 ^ 9 = z1 ^ 5 * z1 ^ 4 := by ring
        _ = z1 ^ 4 := by rw [h5, one_mul]
    have h10 : z1 ^ 10 = 1 := by
      calc z1 ^ 10 = (z1 ^ 5) ^ 2 := by ring
        _ = 1 := by rw [h5, one_pow]
    have h11 : z1 ^ 11 = z1 := by
      calc z1 ^ 11 = z1 ^ 10 * z1 := by ring
        _ = z1 := by rw [h10, one_mul]
    have h12 : z1 ^ 12 = z1 ^ 2 := by
      calc z1 ^ 12 = z1 ^ 10 * z1 ^ 2 := by ring
        _ = z1 ^ 2 := by rw [h10, one_mul]
    have h13 : z1 ^ 13 = z1 ^ 3 := by
      calc z1 ^ 13 = z1 ^ 10 * z1 ^ 3 := by ring
        _ = z1 ^ 3 := by rw [h10, one_mul]
    have h14p : z1 ^ 14 = z1 ^ 4 := by
      calc z1 ^ 14 = z1 ^ 10 * z1 ^ 4 := by ring
        _ = z1 ^ 4 := by rw [h10, one_mul]
    have h15 : z1 ^ 15 = 1 := by
      calc z1 ^ 15 = (z1 ^ 5) ^ 3 := by ring
        _ = 1 := by rw [h5, one_pow]
    ring_nf
    rw [h5, h6, h7, h8, h9, h10, h11, h12, h13, h14p, h15]
    linear_combination
      ((x.c0 : ℂ) * x.c1 + x.c1 * x.c2 + x.c2 * x.c3) * hp1 +
      ((x.c0 : ℂ) * x.c2 + x.c1 * x.c3 + x.c0 * x.c3) * hp2
  have hre := congrArg Complex.re hmul
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

lemma normSq_emb2 (x : Cyc5) :
    ‖emb2 x‖ ^ 2 = (cyc5A x : ℝ) + (cyc5B x : ℝ) * phiBar := by
  have hmul : emb2 x * starRingEnd ℂ (emb2 x) =
      (((cyc5A x : ℝ) + (cyc5B x : ℝ) * phiBar : ℝ) : ℂ) := by
    simp only [emb2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_add, map_mul, map_pow, map_intCast, conj_z2]
    have h5 := z2_pow_five
    have h14 := z2_add_z2_pow_four
    have h23 := z2_sq_add_z2_cube
    have hp := phi_add_phiBar
    simp only [cyc5A, cyc5B, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_intCast]
    have hp1 : (z2 + z2 ^ 4 : ℂ) = (phiBar : ℂ) - 1 := by
      have : ((-phi : ℝ) : ℂ) = (phiBar : ℂ) - 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; linarith
      rw [← this]; exact h14
    have hp2 : (z2 ^ 2 + z2 ^ 3 : ℂ) = -(phiBar : ℂ) := by
      have : ((phi - 1 : ℝ) : ℂ) = -(phiBar : ℂ) := by
        rw [← Complex.ofReal_neg]; congr 1; linarith
      rw [← this]; exact h23
    have h6 : z2 ^ 6 = z2 := by
      calc z2 ^ 6 = z2 ^ 5 * z2 := by ring
        _ = z2 := by rw [h5, one_mul]
    have h7 : z2 ^ 7 = z2 ^ 2 := by
      calc z2 ^ 7 = z2 ^ 5 * z2 ^ 2 := by ring
        _ = z2 ^ 2 := by rw [h5, one_mul]
    have h8 : z2 ^ 8 = z2 ^ 3 := by
      calc z2 ^ 8 = z2 ^ 5 * z2 ^ 3 := by ring
        _ = z2 ^ 3 := by rw [h5, one_mul]
    have h9 : z2 ^ 9 = z2 ^ 4 := by
      calc z2 ^ 9 = z2 ^ 5 * z2 ^ 4 := by ring
        _ = z2 ^ 4 := by rw [h5, one_mul]
    have h10 : z2 ^ 10 = 1 := by
      calc z2 ^ 10 = (z2 ^ 5) ^ 2 := by ring
        _ = 1 := by rw [h5, one_pow]
    have h11 : z2 ^ 11 = z2 := by
      calc z2 ^ 11 = z2 ^ 10 * z2 := by ring
        _ = z2 := by rw [h10, one_mul]
    have h12 : z2 ^ 12 = z2 ^ 2 := by
      calc z2 ^ 12 = z2 ^ 10 * z2 ^ 2 := by ring
        _ = z2 ^ 2 := by rw [h10, one_mul]
    have h13 : z2 ^ 13 = z2 ^ 3 := by
      calc z2 ^ 13 = z2 ^ 10 * z2 ^ 3 := by ring
        _ = z2 ^ 3 := by rw [h10, one_mul]
    have h14p : z2 ^ 14 = z2 ^ 4 := by
      calc z2 ^ 14 = z2 ^ 10 * z2 ^ 4 := by ring
        _ = z2 ^ 4 := by rw [h10, one_mul]
    have h15 : z2 ^ 15 = 1 := by
      calc z2 ^ 15 = (z2 ^ 5) ^ 3 := by ring
        _ = 1 := by rw [h5, one_pow]
    ring_nf
    rw [h5, h6, h7, h8, h9, h10, h11, h12, h13, h14p, h15]
    linear_combination
      ((x.c0 : ℂ) * x.c1 + x.c1 * x.c2 + x.c2 * x.c3) * hp1 +
      ((x.c0 : ℂ) * x.c2 + x.c1 * x.c3 + x.c0 * x.c3) * hp2
  have hre := congrArg Complex.re hmul
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

lemma cyc5NormInt_cast (x : Cyc5) :
    (cyc5NormInt x : ℝ) = ‖emb1 x‖ ^ 2 * ‖emb2 x‖ ^ 2 := by
  rw [normSq_emb1, normSq_emb2]
  simp only [cyc5NormInt, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow]
  have hs := phi_add_phiBar
  have hp := phi_mul_phiBar
  linear_combination -((cyc5A x : ℝ) * (cyc5B x : ℝ)) * hs - (cyc5B x : ℝ) ^ 2 * hp

lemma cyc5NormInt_nonneg (x : Cyc5) : 0 ≤ cyc5NormInt x := by
  have h : (0 : ℝ) ≤ (cyc5NormInt x : ℝ) := by
    rw [cyc5NormInt_cast]; positivity
  exact_mod_cast h

lemma cyc5Norm_eq_normInt (x : Cyc5) : (cyc5Norm x : ℤ) = cyc5NormInt x :=
  Int.natAbs_of_nonneg (cyc5NormInt_nonneg x)

lemma cyc5Norm_cast (x : Cyc5) :
    (cyc5Norm x : ℝ) = ‖emb1 x‖ ^ 2 * ‖emb2 x‖ ^ 2 := by
  have := cyc5NormInt_cast x
  rw [← cyc5Norm_eq_normInt] at this
  exact_mod_cast this

lemma cyc5NormInt_mul (x y : Cyc5) :
    cyc5NormInt (x * y) = cyc5NormInt x * cyc5NormInt y := by
  have h : (cyc5NormInt (x * y) : ℝ) = (cyc5NormInt x : ℝ) * (cyc5NormInt y : ℝ) := by
    rw [cyc5NormInt_cast, cyc5NormInt_cast, cyc5NormInt_cast, map_mul, map_mul,
      norm_mul, norm_mul]
    ring
  exact_mod_cast h

lemma cyc5Norm_mul (x y : Cyc5) :
    cyc5Norm (x * y) = cyc5Norm x * cyc5Norm y := by
  have h : ((cyc5Norm (x * y) : ℤ)) = (cyc5Norm x : ℤ) * (cyc5Norm y : ℤ) := by
    rw [cyc5Norm_eq_normInt, cyc5Norm_eq_normInt, cyc5Norm_eq_normInt, cyc5NormInt_mul]
  exact_mod_cast h

lemma cyc5Norm_zero : cyc5Norm 0 = 0 := by decide
lemma cyc5Norm_one : cyc5Norm 1 = 1 := by decide
lemma cyc5Norm_neg (x : Cyc5) : cyc5Norm (-x) = cyc5Norm x := by
  have h : (-x) = (-1 : Cyc5) * x := by ring
  rw [h, cyc5Norm_mul]
  have h1 : cyc5Norm (-1 : Cyc5) = 1 := by decide
  rw [h1, one_mul]

lemma cyc5Norm_intCast (n : ℤ) : cyc5Norm (n : Cyc5) = n.natAbs ^ 4 := by
  have h : cyc5NormInt (n : Cyc5) = n ^ 4 := by
    simp only [cyc5NormInt, cyc5A, cyc5B, Cyc5.intCast_c0, Cyc5.intCast_c1,
      Cyc5.intCast_c2, Cyc5.intCast_c3]
    ring
  simp only [cyc5Norm, h, Int.natAbs_pow]

lemma cyc5Norm_natCast (n : ℕ) : cyc5Norm (n : Cyc5) = n ^ 4 := by
  have := cyc5Norm_intCast (n : ℤ)
  simpa using this

/-- Quadratic-form comparison between embeddings and coordinates:
`‖emb1 x‖² + ‖emb2 x‖² = (5/2) ∑ cᵢ² - (1/2) (∑ cᵢ)²`. -/
lemma normSq_sum_eq (x : Cyc5) :
    ‖emb1 x‖ ^ 2 + ‖emb2 x‖ ^ 2 =
      (5 / 2 : ℝ) * ((x.c0 : ℝ) ^ 2 + (x.c1 : ℝ) ^ 2 + (x.c2 : ℝ) ^ 2 + (x.c3 : ℝ) ^ 2) -
      (1 / 2 : ℝ) * ((x.c0 : ℝ) + (x.c1 : ℝ) + (x.c2 : ℝ) + (x.c3 : ℝ)) ^ 2 := by
  rw [normSq_emb1, normSq_emb2]
  have hs := phi_add_phiBar
  have : (cyc5A x : ℝ) + (cyc5B x : ℝ) * phi + ((cyc5A x : ℝ) + (cyc5B x : ℝ) * phiBar) =
      2 * (cyc5A x : ℝ) + (cyc5B x : ℝ) := by
    linear_combination (cyc5B x : ℝ) * hs
  rw [this]
  simp only [cyc5A, cyc5B, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow]
  ring

lemma coord_sq_sum_le_two_normSq_sum (x : Cyc5) :
    (x.c0 : ℝ) ^ 2 + (x.c1 : ℝ) ^ 2 + (x.c2 : ℝ) ^ 2 + (x.c3 : ℝ) ^ 2 ≤
      2 * (‖emb1 x‖ ^ 2 + ‖emb2 x‖ ^ 2) := by
  rw [normSq_sum_eq]
  nlinarith [sq_nonneg ((x.c0 : ℝ) - x.c1), sq_nonneg ((x.c0 : ℝ) - x.c2),
    sq_nonneg ((x.c0 : ℝ) - x.c3), sq_nonneg ((x.c1 : ℝ) - x.c2),
    sq_nonneg ((x.c1 : ℝ) - x.c3), sq_nonneg ((x.c2 : ℝ) - x.c3)]

lemma normSq_sum_le_three_coord_sq_sum (x : Cyc5) :
    ‖emb1 x‖ ^ 2 + ‖emb2 x‖ ^ 2 ≤
      (5 / 2 : ℝ) * ((x.c0 : ℝ) ^ 2 + (x.c1 : ℝ) ^ 2 + (x.c2 : ℝ) ^ 2 + (x.c3 : ℝ) ^ 2) := by
  rw [normSq_sum_eq]
  nlinarith [sq_nonneg ((x.c0 : ℝ) + x.c1 + x.c2 + x.c3)]

lemma norm_emb1_le_coord (x : Cyc5) :
    ‖emb1 x‖ ≤ |(x.c0 : ℝ)| + |(x.c1 : ℝ)| + |(x.c2 : ℝ)| + |(x.c3 : ℝ)| := by
  simp only [emb1, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  calc ‖(x.c0 : ℂ) + x.c1 * z1 + x.c2 * z1 ^ 2 + x.c3 * z1 ^ 3‖
      ≤ ‖(x.c0 : ℂ) + x.c1 * z1 + x.c2 * z1 ^ 2‖ + ‖(x.c3 : ℂ) * z1 ^ 3‖ := norm_add_le _ _
    _ ≤ ‖(x.c0 : ℂ) + x.c1 * z1‖ + ‖(x.c2 : ℂ) * z1 ^ 2‖ + ‖(x.c3 : ℂ) * z1 ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖(x.c0 : ℂ)‖ + ‖(x.c1 : ℂ) * z1‖ + ‖(x.c2 : ℂ) * z1 ^ 2‖ + ‖(x.c3 : ℂ) * z1 ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ = |(x.c0 : ℝ)| + |(x.c1 : ℝ)| + |(x.c2 : ℝ)| + |(x.c3 : ℝ)| := by
        simp [norm_mul, norm_pow, norm_z1]

lemma norm_emb2_le_coord (x : Cyc5) :
    ‖emb2 x‖ ≤ |(x.c0 : ℝ)| + |(x.c1 : ℝ)| + |(x.c2 : ℝ)| + |(x.c3 : ℝ)| := by
  simp only [emb2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  calc ‖(x.c0 : ℂ) + x.c1 * z2 + x.c2 * z2 ^ 2 + x.c3 * z2 ^ 3‖
      ≤ ‖(x.c0 : ℂ) + x.c1 * z2 + x.c2 * z2 ^ 2‖ + ‖(x.c3 : ℂ) * z2 ^ 3‖ := norm_add_le _ _
    _ ≤ ‖(x.c0 : ℂ) + x.c1 * z2‖ + ‖(x.c2 : ℂ) * z2 ^ 2‖ + ‖(x.c3 : ℂ) * z2 ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖(x.c0 : ℂ)‖ + ‖(x.c1 : ℂ) * z2‖ + ‖(x.c2 : ℂ) * z2 ^ 2‖ + ‖(x.c3 : ℂ) * z2 ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ = |(x.c0 : ℝ)| + |(x.c1 : ℝ)| + |(x.c2 : ℝ)| + |(x.c3 : ℝ)| := by
        simp [norm_mul, norm_pow, norm_z2]

lemma cyc5Norm_eq_zero_iff (x : Cyc5) : cyc5Norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : (cyc5Norm x : ℝ) = 0 := by exact_mod_cast h
    rw [cyc5Norm_cast] at h0
    have h12 : ‖emb1 x‖ = 0 ∨ ‖emb2 x‖ = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h2
      · left; exact sq_eq_zero_iff.mp h1
      · right; exact sq_eq_zero_iff.mp h2
    -- If either embedding vanishes, then A + B φ = 0 or A + B φ̄ = 0; since √5 is irrational, A = B = 0.
    have hAB : cyc5A x = 0 ∧ cyc5B x = 0 := by
      have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt Nat.prime_five
      have hcase : (cyc5A x : ℝ) + (cyc5B x : ℝ) * phi = 0 ∨
          (cyc5A x : ℝ) + (cyc5B x : ℝ) * phiBar = 0 := by
        rcases h12 with h1 | h2
        · left; rw [← normSq_emb1, h1]; norm_num
        · right; rw [← normSq_emb2, h2]; norm_num
      rcases hcase with h1 | h2
      · by_cases hB : cyc5B x = 0
        · simp only [hB, Int.cast_zero, zero_mul, add_zero] at h1
          exact ⟨by exact_mod_cast h1, hB⟩
        · exfalso
          have hB' : (cyc5B x : ℝ) ≠ 0 := by exact_mod_cast hB
          let q : ℚ := ((-2 * cyc5A x - cyc5B x : ℤ) : ℚ) / ((cyc5B x : ℤ) : ℚ)
          have hrat : (q : ℝ) = Real.sqrt 5 := by
            push_cast [q]
            unfold phi at h1
            rw [div_eq_iff hB']
            linear_combination -2 * h1
          exact hirr ⟨q, hrat⟩
      · by_cases hB : cyc5B x = 0
        · simp only [hB, Int.cast_zero, zero_mul, add_zero] at h2
          exact ⟨by exact_mod_cast h2, hB⟩
        · exfalso
          have hB' : (cyc5B x : ℝ) ≠ 0 := by exact_mod_cast hB
          let q : ℚ := ((2 * cyc5A x + cyc5B x : ℤ) : ℚ) / ((cyc5B x : ℤ) : ℚ)
          have hrat : (q : ℝ) = Real.sqrt 5 := by
            push_cast [q]
            unfold phiBar at h2
            rw [div_eq_iff hB']
            linear_combination 2 * h2
          exact hirr ⟨q, hrat⟩
    have hsum : ‖emb1 x‖ ^ 2 + ‖emb2 x‖ ^ 2 = 0 := by
      rw [normSq_emb1, normSq_emb2, hAB.1, hAB.2]; simp
    have hsq := coord_sq_sum_le_two_normSq_sum x
    rw [hsum, mul_zero] at hsq
    have hc0 : (x.c0 : ℝ) = 0 := by nlinarith [sq_nonneg (x.c0 : ℝ), sq_nonneg (x.c1 : ℝ), sq_nonneg (x.c2 : ℝ), sq_nonneg (x.c3 : ℝ)]
    have hc1 : (x.c1 : ℝ) = 0 := by nlinarith [sq_nonneg (x.c0 : ℝ), sq_nonneg (x.c1 : ℝ), sq_nonneg (x.c2 : ℝ), sq_nonneg (x.c3 : ℝ)]
    have hc2 : (x.c2 : ℝ) = 0 := by nlinarith [sq_nonneg (x.c0 : ℝ), sq_nonneg (x.c1 : ℝ), sq_nonneg (x.c2 : ℝ), sq_nonneg (x.c3 : ℝ)]
    have hc3 : (x.c3 : ℝ) = 0 := by nlinarith [sq_nonneg (x.c0 : ℝ), sq_nonneg (x.c1 : ℝ), sq_nonneg (x.c2 : ℝ), sq_nonneg (x.c3 : ℝ)]
    apply Cyc5.ext
    · exact_mod_cast hc0
    · exact_mod_cast hc1
    · exact_mod_cast hc2
    · exact_mod_cast hc3
  · rintro rfl; exact cyc5Norm_zero

lemma cyc5Norm_pos {x : Cyc5} (hx : x ≠ 0) : 0 < cyc5Norm x :=
  Nat.pos_of_ne_zero (mt (cyc5Norm_eq_zero_iff x).mp hx)

lemma emb1_ne_zero {x : Cyc5} (hx : x ≠ 0) : emb1 x ≠ 0 := by
  intro h0
  have h := cyc5Norm_cast x
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul] at h
  have hn : cyc5Norm x = 0 := by exact_mod_cast h
  exact hx ((cyc5Norm_eq_zero_iff x).mp hn)

lemma emb2_ne_zero {x : Cyc5} (hx : x ≠ 0) : emb2 x ≠ 0 := by
  intro h0
  have h := cyc5Norm_cast x
  rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h
  have hn : cyc5Norm x = 0 := by exact_mod_cast h
  exact hx ((cyc5Norm_eq_zero_iff x).mp hn)

instance : Nontrivial Cyc5 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors Cyc5 where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b hab
    have h := cyc5Norm_mul a b
    rw [hab, cyc5Norm_zero] at h
    rcases mul_eq_zero.mp h.symm with ha | hb
    · left; exact (cyc5Norm_eq_zero_iff a).mp ha
    · right; exact (cyc5Norm_eq_zero_iff b).mp hb

instance : IsDomain Cyc5 := NoZeroDivisors.to_isDomain Cyc5

/-- Explicit Galois conjugates `σ₂, σ₃, σ₄ : Cyc5 →+* Cyc5` (automorphisms of `ℤ[ζ₅]`)
giving the explicit algebraic adjoint `cyc5Adj x` with `x * cyc5Adj x = cyc5NormInt x`. -/
def gal2 (x : Cyc5) : Cyc5 :=
  (x.c0 : Cyc5) + (x.c1 : Cyc5) * Cyc5.zeta ^ 2 +
    (x.c2 : Cyc5) * Cyc5.zeta ^ 4 + (x.c3 : Cyc5) * Cyc5.zeta

def gal3 (x : Cyc5) : Cyc5 :=
  (x.c0 : Cyc5) + (x.c1 : Cyc5) * Cyc5.zeta ^ 3 +
    (x.c2 : Cyc5) * Cyc5.zeta + (x.c3 : Cyc5) * Cyc5.zeta ^ 4

def gal4 (x : Cyc5) : Cyc5 :=
  (x.c0 : Cyc5) + (x.c1 : Cyc5) * Cyc5.zeta ^ 4 +
    (x.c2 : Cyc5) * Cyc5.zeta ^ 3 + (x.c3 : Cyc5) * Cyc5.zeta ^ 2

def cyc5Adj (x : Cyc5) : Cyc5 := gal2 x * gal3 x * gal4 x

lemma mul_cyc5Adj (x : Cyc5) : x * cyc5Adj x = (cyc5NormInt x : Cyc5) := by
  unfold cyc5Adj gal2 gal3 gal4 cyc5NormInt cyc5A cyc5B
  rw [Cyc5.zeta_pow_two, Cyc5.zeta_pow_three, Cyc5.zeta_pow_four]
  apply Cyc5.ext <;> simp only [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
    Cyc5.add_c0, Cyc5.add_c1, Cyc5.add_c2, Cyc5.add_c3,
    Cyc5.intCast_c0, Cyc5.intCast_c1, Cyc5.intCast_c2, Cyc5.intCast_c3, Cyc5.zeta] <;> ring

lemma isUnit_iff_cyc5Norm_eq_one (x : Cyc5) : IsUnit x ↔ cyc5Norm x = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h := cyc5Norm_mul u v
    rw [huv, cyc5Norm_one] at h
    exact Nat.eq_one_of_mul_eq_one_right h.symm
  · intro hn
    have hni : cyc5NormInt x = 1 := by rw [← cyc5Norm_eq_normInt, hn]; rfl
    have hmul : x * cyc5Adj x = 1 := by rw [mul_cyc5Adj, hni]; rfl
    exact isUnit_iff_exists_inv.mpr ⟨cyc5Adj x, hmul⟩

lemma cyc5Norm_pow (x : Cyc5) (k : ℕ) : cyc5Norm (x ^ k) = cyc5Norm x ^ k := by
  induction k with
  | zero => simp [cyc5Norm_one]
  | succ n ih => rw [pow_succ, cyc5Norm_mul, ih, pow_succ]

lemma eq_zero_of_associated_zero {x : Cyc5} (h : Associated 0 x) : x = 0 := by
  rcases h with ⟨u, hu⟩; simp [← hu]

lemma eq_zero_of_associated_zero' {x : Cyc5} (h : Associated x 0) : x = 0 :=
  eq_zero_of_associated_zero h.symm

lemma cyc5Norm_of_associated {x y : Cyc5} (h : Associated x y) :
    cyc5Norm x = cyc5Norm y := by
  rcases h with ⟨u, rfl⟩
  rw [cyc5Norm_mul, (isUnit_iff_cyc5Norm_eq_one (u : Cyc5)).mp u.isUnit, mul_one]

/-! ### Section 3: Ring Isomorphism `Cyc5 ≃+* 𝒪_{ℚ(ζ₅)}` and PID / Norm-Euclidean Structure -/

/-- Exact ring isomorphism between concrete `Cyc5` and `NumberField.RingOfIntegers (CyclotomicField 5 ℚ)`. -/
noncomputable def cyc5Equiv :
    Cyc5 ≃+* NumberField.RingOfIntegers (CyclotomicField 5 ℚ) := by
  classical
  let K := CyclotomicField 5 ℚ
  let R := NumberField.RingOfIntegers K
  have hcyc : IsCyclotomicExtension {5} ℚ K := by
    convert! CyclotomicField.isCyclotomicExtension 5 ℚ using 1
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let ζK : K := IsCyclotomicExtension.zeta 5 ℚ K
  have hζK : IsPrimitiveRoot ζK 5 := IsCyclotomicExtension.zeta_spec 5 ℚ K
  have hζK_int : IsIntegral ℤ ζK := hζK.isIntegral (by norm_num)
  let ζR : R := ⟨ζK, hζK_int⟩
  have hζR_pow5 : ζR ^ 5 = 1 := by
    apply Subtype.ext
    change ζK ^ 5 = 1
    exact hζK.pow_eq_one
  have hζR_ne1 : ζR ≠ 1 := by
    intro h
    have hK : ζK = 1 := congrArg Subtype.val h
    exact hζK.ne_one (by decide) hK
  have hζR_cyc : 1 + ζR + ζR ^ 2 + ζR ^ 3 + ζR ^ 4 = 0 := by
    have h : (ζR - 1) * (1 + ζR + ζR ^ 2 + ζR ^ 3 + ζR ^ 4) = 0 := by
      calc (ζR - 1) * (1 + ζR + ζR ^ 2 + ζR ^ 3 + ζR ^ 4) = ζR ^ 5 - 1 := by ring
        _ = 0 := by rw [hζR_pow5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζR_ne1)
  let toR : Cyc5 →+* R := {
    toFun := fun x => (x.c0 : R) + (x.c1 : R) * ζR + (x.c2 : R) * ζR ^ 2 + (x.c3 : R) * ζR ^ 3
    map_one' := by simp
    map_zero' := by simp
    map_add' := fun x y => by
      simp only [Cyc5.add_c0, Cyc5.add_c1, Cyc5.add_c2, Cyc5.add_c3, Int.cast_add]; ring
    map_mul' := fun x y => by
      simp only [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
        Int.cast_sub, Int.cast_add, Int.cast_mul]
      linear_combination
        -((x.c1 : R) * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) * hζR_cyc -
        ((x.c2 : R) * y.c3 + x.c3 * y.c2) * hζR_pow5 -
        ((x.c3 : R) * y.c3) * ζR * hζR_pow5
  }
  -- PowerBasis of K over ℚ generated by ζK has dim = φ(5) = 4
  let pbK := hζK.powerBasis ℚ
  have hdim : pbK.dim = 4 := by
    rw [IsPrimitiveRoot.powerBasis_dim]
    have hdeg : (minpoly ℚ ζK).natDegree = Nat.totient 5 := by
      rw [← hζK.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (by decide)),
        Polynomial.natDegree_cyclotomic]
    rw [hdeg]; decide
  have hbij : Function.Bijective toR := by
    constructor
    · -- Injective via linear independence of {1, ζK, ζK², ζK³} over ℚ
      intro x y hxy
      have hsub : toR (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hK0 : ((x.c0 - y.c0 : ℤ) : ℚ) • (1 : K) + ((x.c1 - y.c1 : ℤ) : ℚ) • ζK +
          ((x.c2 - y.c2 : ℤ) : ℚ) • ζK ^ 2 + ((x.c3 - y.c3 : ℤ) : ℚ) • ζK ^ 3 = 0 := by
        have hval : ∀ w : Cyc5, algebraMap R K (toR w) =
            (w.c0 : K) + (w.c1 : K) * ζK + (w.c2 : K) * ζK ^ 2 + (w.c3 : K) * ζK ^ 3 := by
          intro w
          change algebraMap R K ((w.c0 : R) + (w.c1 : R) * ζR + (w.c2 : R) * ζR ^ 2 + (w.c3 : R) * ζR ^ 3) = _
          simp only [map_add, map_mul, map_pow, map_intCast]
          rfl
        have hv : algebraMap R K (toR (x - y)) = 0 := by rw [hsub, map_zero]
        rw [hval] at hv
        have hsm : ∀ (n : ℤ) (v : K), ((n : ℤ) : ℚ) • v = (n : K) * v := fun n v =>
          (Algebra.smul_def ((n : ℤ) : ℚ) v).trans (by rw [map_intCast])
        simp only [Cyc5.sub_c0, Cyc5.sub_c1, Cyc5.sub_c2, Cyc5.sub_c3] at hv
        rw [hsm, hsm, hsm, hsm, mul_one]
        exact hv
      let f : Fin pbK.dim → ℚ := fun i =>
        match i.val with
        | 0 => ((x.c0 - y.c0 : ℤ) : ℚ)
        | 1 => ((x.c1 - y.c1 : ℤ) : ℚ)
        | 2 => ((x.c2 - y.c2 : ℤ) : ℚ)
        | _ => ((x.c3 - y.c3 : ℤ) : ℚ)
      have hsum : ∑ i : Fin pbK.dim, f i • pbK.basis i = 0 := by
        have hfin : (Finset.univ : Finset (Fin pbK.dim)) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
          ext ⟨i, hi⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
          omega
        rw [hfin]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
          OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
          Finset.sum_singleton, f, PowerBasis.coe_basis, pbK, IsPrimitiveRoot.powerBasis_gen]
        simpa [pow_zero, pow_one, add_assoc] using hK0
      have hf0 := Fintype.linearIndependent_iff.mp pbK.basis.linearIndependent f hsum
      have h0 : x.c0 - y.c0 = 0 := by
        have := hf0 ⟨0, by omega⟩; simp only [f] at this; exact_mod_cast this
      have h1 : x.c1 - y.c1 = 0 := by
        have := hf0 ⟨1, by omega⟩; simp only [f] at this; exact_mod_cast this
      have h2 : x.c2 - y.c2 = 0 := by
        have := hf0 ⟨2, by omega⟩; simp only [f] at this; exact_mod_cast this
      have h3 : x.c3 - y.c3 = 0 := by
        have := hf0 ⟨3, by omega⟩; simp only [f] at this; exact_mod_cast this
      apply Cyc5.ext <;> omega
    · -- Surjective via IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime
      intro r
      have hic := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime hζK
      have hmem : (r : K) ∈ Algebra.adjoin ℤ ({ζK} : Set K) := by
        obtain ⟨y, hy⟩ := hic.isIntegral_iff.mp r.2
        have hy' : (y : K) = (r : K) := hy
        exact hy' ▸ y.2
      rw [Algebra.adjoin_singleton_eq_range_aeval ℤ ζK] at hmem
      rcases hmem with ⟨P, hP⟩
      have hpoly : ∀ Q : Polynomial ℤ, ∃ x : Cyc5, (toR x : K) = Polynomial.aeval ζK Q := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨x₁, hx₁⟩; rcases ih₂ with ⟨x₂, hx₂⟩
          refine ⟨x₁ + x₂, ?_⟩
          rw [map_add, map_add]
          change (toR x₁ : K) + (toR x₂ : K) = _
          rw [hx₁, hx₂]
        | monomial n a =>
          refine ⟨(a : Cyc5) * Cyc5.zeta ^ n, ?_⟩
          have hzt : (toR Cyc5.zeta : K) = ζK := by
            simp only [toR, Cyc5.zeta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              Int.cast_zero, Int.cast_one, zero_add, one_mul, zero_mul, add_zero]; rfl
          rw [map_mul, map_pow, map_intCast, Polynomial.aeval_monomial]
          change ((a : R) : K) * (toR Cyc5.zeta : K) ^ n = _
          rw [hzt]
          simp [Algebra.algebraMap_eq_smul_one]
      rcases hpoly P with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      exact hx.trans hP
  exact RingEquiv.ofBijective toR hbij

instance : IsPrincipalIdealRing Cyc5 := by
  have hcyc : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) := by
    convert! CyclotomicField.isCyclotomicExtension 5 ℚ using 1
  haveI : IsPrincipalIdealRing (NumberField.RingOfIntegers (CyclotomicField 5 ℚ)) :=
    IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ)
  exact IsPrincipalIdealRing.of_surjective cyc5Equiv.symm.toRingHom cyc5Equiv.symm.surjective

/-- The algebraic norm of `cyc5Equiv x` equals `cyc5NormInt x`. -/
lemma algebraNorm_cyc5Equiv (x : Cyc5) :
    Algebra.norm ℤ (cyc5Equiv x) = cyc5NormInt x := by
  classical
  let K := CyclotomicField 5 ℚ
  let R := NumberField.RingOfIntegers K
  have hcyc : IsCyclotomicExtension {5} ℚ K := by
    convert! CyclotomicField.isCyclotomicExtension 5 ℚ using 1
  have hrank : Module.finrank ℤ R = 4 := by
    rw [NumberField.RingOfIntegers.rank, IsCyclotomicExtension.Rat.finrank 5]
    decide
  -- Use Algebra.norm ℤ (y * adj) = norm(y) * norm(adj) and norm(intCast m) = m^4
  have hnorm_int : ∀ m : ℤ, Algebra.norm ℤ (m : R) = m ^ 4 := by
    intro m
    have h1 : (m : R) = algebraMap ℤ R m := rfl
    rw [h1, Algebra.norm_algebraMap, hrank]
  -- Compute norm via minimal / characteristic polynomial: norm(x) = det(mulLeft x) in the ℤ-basis {1, ζ, ζ², ζ³}!
  -- Direct basis computation via cyc5Equiv!
  let bC : Module.Basis (Fin 4) ℤ Cyc5 :=
    Module.Basis.ofEquivFun {
      toFun := fun y i => match i with | 0 => y.c0 | 1 => y.c1 | 2 => y.c2 | 3 => y.c3
      invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun y => by apply Cyc5.ext <;> rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun y z => by ext i; fin_cases i <;> rfl
      map_smul' := fun n y => by
        ext i; fin_cases i <;>
          simp [RingHom.id_apply, zsmul_eq_mul, Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
            Cyc5.intCast_c0, Cyc5.intCast_c1, Cyc5.intCast_c2, Cyc5.intCast_c3]
    }
  let eLin : Cyc5 ≃ₗ[ℤ] R := {
    toFun := cyc5Equiv
    invFun := cyc5Equiv.symm
    left_inv := cyc5Equiv.symm_apply_apply
    right_inv := cyc5Equiv.apply_symm_apply
    map_add' := map_add cyc5Equiv
    map_smul' := fun n y => by
      simp only [zsmul_eq_mul, map_mul, map_intCast, RingHom.id_apply]
  }
  let bR : Module.Basis (Fin 4) ℤ R := bC.map eLin
  rw [Algebra.norm_eq_matrix_det bR]
  have hmat : Algebra.leftMulMatrix bR (cyc5Equiv x) = Algebra.leftMulMatrix bC x := by
    ext i j
    simp only [Algebra.leftMulMatrix_eq_repr_mul, bR, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply]
    change bC.repr (cyc5Equiv.symm (cyc5Equiv x * cyc5Equiv (bC j))) i = bC.repr (x * bC j) i
    rw [← map_mul, RingEquiv.symm_apply_apply]
  rw [hmat]
  have hcol : ∀ (j : Fin 4) (i : Fin 4),
      Algebra.leftMulMatrix bC x i j =
        match i with
        | 0 => (x * bC j).c0
        | 1 => (x * bC j).c1
        | 2 => (x * bC j).c2
        | 3 => (x * bC j).c3 := by
    intro j i
    simp [Algebra.leftMulMatrix_eq_repr_mul, bC]
  have hb0 : bC 0 = ⟨1, 0, 0, 0⟩ := by apply Cyc5.ext <;> simp [bC]
  have hb1 : bC 1 = ⟨0, 1, 0, 0⟩ := by apply Cyc5.ext <;> simp [bC]
  have hb2 : bC 2 = ⟨0, 0, 1, 0⟩ := by apply Cyc5.ext <;> simp [bC]
  have hb3 : bC 3 = ⟨0, 0, 0, 1⟩ := by apply Cyc5.ext <;> simp [bC]
  have hdet4 : ∀ M : Matrix (Fin 4) (Fin 4) ℤ, M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
    intro M
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three]
    have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
    have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
    have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
    have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
    have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
    have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
    have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
    have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
    have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
    have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
    have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
    have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2]
    norm_num; ring
  rw [hdet4]
  simp only [hcol, hb0, hb1, hb2, hb3, Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
    cyc5NormInt, cyc5A, cyc5B]
  ring

lemma natAbs_algebraNorm_cyc5Equiv (x : Cyc5) :
    (Algebra.norm ℤ (cyc5Equiv x)).natAbs = cyc5Norm x := by
  rw [algebraNorm_cyc5Equiv]; rfl

/-! ### Section 4: Every Prime Element Has Norm `≥ 5` -/

lemma cyc5NormInt_mod_five (x : Cyc5) :
    cyc5NormInt x % 5 = 0 ∨ cyc5NormInt x % 5 = 1 ∨ cyc5NormInt x % 5 = 4 := by
  have h : cyc5NormInt x = (cyc5A x + 3 * cyc5B x) ^ 2 - 5 * (cyc5A x * cyc5B x + 2 * cyc5B x ^ 2) := by
    unfold cyc5NormInt; ring
  have hm : cyc5NormInt x % 5 = ((cyc5A x + 3 * cyc5B x) % 5) ^ 2 % 5 := by
    rw [h, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod, sq, Int.mul_emod, ← sq]
  rw [hm]
  have hr : 0 ≤ (cyc5A x + 3 * cyc5B x) % 5 ∧ (cyc5A x + 3 * cyc5B x) % 5 < 5 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  set r := (cyc5A x + 3 * cyc5B x) % 5
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases this with h | h | h | h | h <;> rw [h] <;> decide

lemma two_dvd_coords_of_two_dvd_norm (x : Cyc5) (h2 : (2 : ℤ) ∣ cyc5NormInt x) :
    (2 : ℤ) ∣ x.c0 ∧ (2 : ℤ) ∣ x.c1 ∧ (2 : ℤ) ∣ x.c2 ∧ (2 : ℤ) ∣ x.c3 := by
  have hmod : ∀ a0 a1 a2 a3 : ZMod 2,
      let A := a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 - (a0 * a1 + a1 * a2 + a2 * a3)
      let B := (a0 * a1 + a1 * a2 + a2 * a3) - (a0 * a2 + a1 * a3 + a0 * a3)
      A ^ 2 + A * B - B ^ 2 = 0 → a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    decide
  have hz : ((cyc5NormInt x : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
  simp only [cyc5NormInt, cyc5A, cyc5B, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] at hz
  have ⟨h0, h1, h2', h3⟩ := hmod (x.c0 : ZMod 2) (x.c1 : ZMod 2) (x.c2 : ZMod 2) (x.c3 : ZMod 2) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2',
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h3⟩

lemma sixteen_dvd_norm_of_two_dvd_norm (x : Cyc5) (h2 : 2 ∣ cyc5Norm x) :
    16 ∣ cyc5Norm x := by
  have h2z : (2 : ℤ) ∣ cyc5NormInt x := by
    rw [← cyc5Norm_eq_normInt]; exact_mod_cast h2
  obtain ⟨⟨d0, h0⟩, ⟨d1, h1⟩, ⟨d2, h2'⟩, ⟨d3, h3⟩⟩ := two_dvd_coords_of_two_dvd_norm x h2z
  have hx : x = ((2 : ℕ) : Cyc5) * ⟨d0, d1, d2, d3⟩ := by
    apply Cyc5.ext <;> simp only [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
      Cyc5.natCast_c0, Cyc5.natCast_c1, Cyc5.natCast_c2, Cyc5.natCast_c3] <;> omega
  rw [hx, cyc5Norm_mul, cyc5Norm_natCast]
  exact dvd_mul_right 16 _

lemma five_le_cyc5Norm_of_not_isUnit {x : Cyc5} (hx0 : x ≠ 0) (hnu : ¬ IsUnit x) :
    5 ≤ cyc5Norm x := by
  have hpos := cyc5Norm_pos hx0
  have hne1 : cyc5Norm x ≠ 1 := mt (isUnit_iff_cyc5Norm_eq_one x).mpr hnu
  have hm5 := cyc5NormInt_mod_five x
  rw [← cyc5Norm_eq_normInt] at hm5
  have hne2 : cyc5Norm x ≠ 2 := by
    intro h; rw [h] at hm5; norm_num at hm5
  have hne3 : cyc5Norm x ≠ 3 := by
    intro h; rw [h] at hm5; norm_num at hm5
  have hne4 : cyc5Norm x ≠ 4 := by
    intro h
    have h16 := sixteen_dvd_norm_of_two_dvd_norm x (by rw [h]; decide)
    rw [h] at h16; norm_num at h16
  omega

lemma five_le_cyc5Norm_of_prime {p : Cyc5} (hp : Prime p) : 5 ≤ cyc5Norm p :=
  five_le_cyc5Norm_of_not_isUnit hp.ne_zero hp.not_unit

/-! ### Section 5: Complete Unit Group Classification `⟨-ζ, φ⟩` -/

/-- The 10 torsion units `(-ζ)^r` (`r : Fin 10`), generating `μ₁₀`. -/
def negZeta : Cyc5 := -Cyc5.zeta

lemma negZeta_pow_ten : negZeta ^ 10 = 1 := by decide
lemma isUnit_negZeta : IsUnit negZeta :=
  isUnit_iff_exists_inv.mpr ⟨negZeta ^ 9, by rw [← pow_succ', negZeta_pow_ten]⟩
lemma isUnit_phiUnit : IsUnit Cyc5.phiUnit :=
  isUnit_iff_exists_inv.mpr ⟨Cyc5.phiUnitInv, Cyc5.phiUnit_mul_inv⟩

noncomputable def negZetaUnit : Cyc5ˣ := isUnit_negZeta.unit
noncomputable def phiUnitU : Cyc5ˣ := isUnit_phiUnit.unit

lemma coe_negZetaUnit : (negZetaUnit : Cyc5) = negZeta := isUnit_negZeta.unit_spec
lemma coe_phiUnitU : (phiUnitU : Cyc5) = Cyc5.phiUnit := isUnit_phiUnit.unit_spec

/-- Integer power of `φ` in `Cyc5`. -/
def phiZpow (k : ℤ) : Cyc5 :=
  match k with
  | Int.ofNat n => Cyc5.phiUnit ^ n
  | Int.negSucc n => Cyc5.phiUnitInv ^ (n + 1)

lemma phiZpow_zero : phiZpow 0 = 1 := rfl
lemma phiZpow_one : phiZpow 1 = Cyc5.phiUnit := by decide
lemma phiZpow_neg_one : phiZpow (-1) = Cyc5.phiUnitInv := by decide

lemma phiZpow_add (j k : ℤ) : phiZpow (j + k) = phiZpow j * phiZpow k := by
  have hcast : ∀ n : ℤ, phiZpow n = ((phiUnitU ^ n : Cyc5ˣ) : Cyc5) := by
    intro n
    cases n with
    | ofNat m =>
      simp only [phiZpow, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, coe_phiUnitU]
    | negSucc m =>
      simp only [phiZpow, zpow_negSucc, Units.val_pow_eq_pow_val]
      have hinv : ((phiUnitU⁻¹ : Cyc5ˣ) : Cyc5) = Cyc5.phiUnitInv := by
        apply mul_left_cancel₀ (a := Cyc5.phiUnit) (by decide)
        rw [← coe_phiUnitU, ← Units.val_mul, mul_inv_cancel, Units.val_one, coe_phiUnitU, Cyc5.phiUnit_mul_inv]
      rw [← inv_pow, Units.val_pow_eq_pow_val, hinv]
  rw [hcast, hcast, hcast, zpow_add, Units.val_mul]

lemma isUnit_phiZpow (k : ℤ) : IsUnit (phiZpow k) := by
  refine isUnit_iff_exists_inv.mpr ⟨phiZpow (-k), ?_⟩
  rw [← phiZpow_add, add_neg_cancel, phiZpow_zero]

lemma emb1_phiZpow (k : ℤ) : emb1 (phiZpow k) = ((phi ^ k : ℝ) : ℂ) := by
  cases k with
  | ofNat n =>
    simp only [phiZpow, Int.ofNat_eq_natCast, map_pow, emb1_phiUnit, zpow_natCast, Complex.ofReal_pow]
  | negSucc n =>
    simp only [phiZpow, map_pow, zpow_negSucc, Complex.ofReal_inv, Complex.ofReal_pow]
    have hinv : emb1 Cyc5.phiUnitInv = ((phi⁻¹ : ℝ) : ℂ) := by
      have hm := congrArg emb1 Cyc5.phiUnit_mul_inv
      rw [map_mul, map_one, emb1_phiUnit] at hm
      have hp0 : (phi : ℂ) ≠ 0 := by exact_mod_cast phi_pos.ne'
      apply mul_left_cancel₀ hp0
      rw [hm, ← Complex.ofReal_mul, mul_inv_cancel₀ phi_pos.ne', Complex.ofReal_one]
    rw [hinv, Complex.ofReal_inv, inv_pow]

lemma emb2_phiZpow (k : ℤ) : emb2 (phiZpow k) = ((phiBar ^ k : ℝ) : ℂ) := by
  cases k with
  | ofNat n =>
    simp only [phiZpow, Int.ofNat_eq_natCast, map_pow, emb2_phiUnit, zpow_natCast, Complex.ofReal_pow]
  | negSucc n =>
    simp only [phiZpow, map_pow, zpow_negSucc, Complex.ofReal_inv, Complex.ofReal_pow]
    have hinv : emb2 Cyc5.phiUnitInv = ((phiBar⁻¹ : ℝ) : ℂ) := by
      have hm := congrArg emb2 Cyc5.phiUnit_mul_inv
      rw [map_mul, map_one, emb2_phiUnit] at hm
      have hp0 : (phiBar : ℂ) ≠ 0 := by
        have hneg : phiBar < 0 := phiBar_bounds.2.trans (by norm_num)
        exact_mod_cast hneg.ne
      apply mul_left_cancel₀ hp0
      rw [hm, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [phiBar_bounds.2]), Complex.ofReal_one]
    rw [hinv, Complex.ofReal_inv, inv_pow]

lemma norm_emb1_phiZpow (k : ℤ) : ‖emb1 (phiZpow k)‖ = phi ^ k := by
  rw [emb1_phiZpow, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg phi_pos.le k)]

lemma norm_emb2_phiZpow (k : ℤ) : ‖emb2 (phiZpow k)‖ = phi ^ (-k) := by
  rw [emb2_phiZpow, Complex.norm_real, norm_zpow]
  have hnb : ‖phiBar‖ = phi⁻¹ := by
    have hneg : phiBar < 0 := phiBar_bounds.2.trans (by norm_num)
    rw [Real.norm_of_nonpos hneg.le]
    exact eq_inv_of_mul_eq_one_right (by linarith [phi_mul_phiBar])
  rw [hnb, inv_zpow, ← zpow_neg]

lemma norm_emb1_negZeta : ‖emb1 negZeta‖ = 1 := by
  simp [negZeta, emb1_zeta, norm_z1]

lemma norm_emb2_negZeta : ‖emb2 negZeta‖ = 1 := by
  simp [negZeta, emb2_zeta, norm_z2]

lemma norm_emb1_negZeta_pow (r : ℕ) : ‖emb1 (negZeta ^ r)‖ = 1 := by
  rw [map_pow, norm_pow, norm_emb1_negZeta, one_pow]

lemma norm_emb2_negZeta_pow (r : ℕ) : ‖emb2 (negZeta ^ r)‖ = 1 := by
  rw [map_pow, norm_pow, norm_emb2_negZeta, one_pow]

lemma emb1_negZeta : emb1 negZeta = Complex.exp (7 * Real.pi * Complex.I / 5) := by
  unfold negZeta
  rw [map_neg, emb1_zeta]
  unfold z1
  have hneg : (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) := Complex.exp_pi_mul_I.symm
  calc -Complex.exp (2 * ↑Real.pi * Complex.I / 5)
      = (-1 : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I / 5) := by ring
    _ = Complex.exp (↑Real.pi * Complex.I) * Complex.exp (2 * ↑Real.pi * Complex.I / 5) := by rw [hneg]
    _ = Complex.exp (↑Real.pi * Complex.I + 2 * ↑Real.pi * Complex.I / 5) := (Complex.exp_add _ _).symm
    _ = Complex.exp (7 * ↑Real.pi * Complex.I / 5) := by congr 1; ring

/-- The 10 torsion units are precisely the elements with `cyc5A v = 1 ∧ cyc5B v = 0`. -/
lemma eq_negZeta_pow_of_cyc5A_one_cyc5B_zero {v : Cyc5}
    (hA : cyc5A v = 1) (hB : cyc5B v = 0) :
    ∃ r : Fin 10, v = negZeta ^ r.val := by
  have hsum : ‖emb1 v‖ ^ 2 + ‖emb2 v‖ ^ 2 = 2 := by
    rw [normSq_emb1, normSq_emb2, hA, hB]; norm_num
  have hsq := coord_sq_sum_le_two_normSq_sum v
  rw [hsum] at hsq
  have hle : v.c0 ^ 2 + v.c1 ^ 2 + v.c2 ^ 2 + v.c3 ^ 2 ≤ 4 := by
    have : ((v.c0 ^ 2 + v.c1 ^ 2 + v.c2 ^ 2 + v.c3 ^ 2 : ℤ) : ℝ) ≤ 4 := by
      push_cast; linarith
    exact_mod_cast this
  have h0 : -2 ≤ v.c0 ∧ v.c0 ≤ 2 := by
    have : v.c0 ^ 2 ≤ 4 := by nlinarith [sq_nonneg v.c1, sq_nonneg v.c2, sq_nonneg v.c3]
    constructor <;> nlinarith
  have h1 : -2 ≤ v.c1 ∧ v.c1 ≤ 2 := by
    have : v.c1 ^ 2 ≤ 4 := by nlinarith [sq_nonneg v.c0, sq_nonneg v.c2, sq_nonneg v.c3]
    constructor <;> nlinarith
  have h2 : -2 ≤ v.c2 ∧ v.c2 ≤ 2 := by
    have : v.c2 ^ 2 ≤ 4 := by nlinarith [sq_nonneg v.c0, sq_nonneg v.c1, sq_nonneg v.c3]
    constructor <;> nlinarith
  have h3 : -2 ≤ v.c3 ∧ v.c3 ≤ 2 := by
    have : v.c3 ^ 2 ≤ 4 := by nlinarith [sq_nonneg v.c0, sq_nonneg v.c1, sq_nonneg v.c2]
    constructor <;> nlinarith
  have hfin : ∀ a0 a1 a2 a3 : Fin 5,
      let x : Cyc5 := ⟨(a0.val : ℤ) - 2, (a1.val : ℤ) - 2, (a2.val : ℤ) - 2, (a3.val : ℤ) - 2⟩
      cyc5A x = 1 → cyc5B x = 0 → ∃ r : Fin 10, x = negZeta ^ r.val := by
    decide
  let a0 : Fin 5 := ⟨(v.c0 + 2).toNat, by omega⟩
  let a1 : Fin 5 := ⟨(v.c1 + 2).toNat, by omega⟩
  let a2 : Fin 5 := ⟨(v.c2 + 2).toNat, by omega⟩
  let a3 : Fin 5 := ⟨(v.c3 + 2).toNat, by omega⟩
  have hv : v = ⟨(a0.val : ℤ) - 2, (a1.val : ℤ) - 2, (a2.val : ℤ) - 2, (a3.val : ℤ) - 2⟩ := by
    apply Cyc5.ext <;> simp [a0, a1, a2, a3] <;> omega
  rw [hv] at hA hB ⊢
  exact hfin a0 a1 a2 a3 hA hB

/-- Complete classification of units in `Cyc5`: every unit is `negZeta^r * phiZpow k`. -/
lemma unit_classification {u : Cyc5} (hu : IsUnit u) :
    ∃ (r : Fin 10) (k : ℤ), u = negZeta ^ r.val * phiZpow k := by
  have hnorm : cyc5Norm u = 1 := (isUnit_iff_cyc5Norm_eq_one u).mp hu
  have hu0 : u ≠ 0 := hu.ne_zero
  have h1pos : 0 < ‖emb1 u‖ := norm_pos_iff.mpr (emb1_ne_zero hu0)
  have hlog_pos : 0 < Real.log phi := Real.log_pos phi_gt_one
  let k : ℤ := ⌊Real.log ‖emb1 u‖ / Real.log phi⌋
  let v : Cyc5 := u * phiZpow (-k)
  have hv_norm : cyc5Norm v = 1 := by
    rw [cyc5Norm_mul, hnorm, (isUnit_iff_cyc5Norm_eq_one _).mp (isUnit_phiZpow (-k)), mul_one]
  have hv1 : 1 ≤ ‖emb1 v‖ ∧ ‖emb1 v‖ < phi := by
    have heq : ‖emb1 v‖ = ‖emb1 u‖ * phi ^ (-k) := by
      simp [v, map_mul, norm_mul, norm_emb1_phiZpow]
    rw [heq]
    have hk1 : (k : ℝ) ≤ Real.log ‖emb1 u‖ / Real.log phi := Int.floor_le _
    have hk2 : Real.log ‖emb1 u‖ / Real.log phi < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hlog1 : (k : ℝ) * Real.log phi ≤ Real.log ‖emb1 u‖ := (le_div_iff₀ hlog_pos).mp hk1
    have hlog2 : Real.log ‖emb1 u‖ < ((k : ℝ) + 1) * Real.log phi := (div_lt_iff₀ hlog_pos).mp hk2
    have hpow : phi ^ (-k) = Real.exp (-((k : ℝ) * Real.log phi)) := by
      rw [zpow_neg, ← Real.rpow_intCast, Real.rpow_def_of_pos phi_pos, ← Real.exp_neg]
      congr 1; ring
    rw [hpow, ← Real.exp_log h1pos, ← Real.exp_add]
    constructor
    · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    · have hlog2' : Real.log ‖emb1 u‖ < (k : ℝ) * Real.log phi + Real.log phi := by
        calc Real.log ‖emb1 u‖ < ((k : ℝ) + 1) * Real.log phi := hlog2
          _ = (k : ℝ) * Real.log phi + Real.log phi := by ring
      conv_rhs => rw [← Real.exp_log phi_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
  have hA1 : cyc5A v = 1 ∧ cyc5B v = 0 := by
    have hAB : (cyc5A v) ^ 2 + (cyc5A v) * (cyc5B v) - (cyc5B v) ^ 2 = 1 := by
      have := cyc5Norm_eq_normInt v
      rw [hv_norm] at this
      exact this.symm
    have hge1 : (1 : ℝ) ≤ (cyc5A v : ℝ) + (cyc5B v : ℝ) * phi := by
      rw [← normSq_emb1]; nlinarith [hv1.1]
    have hlt2 : (cyc5A v : ℝ) + (cyc5B v : ℝ) * phi < phi ^ 2 := by
      rw [← normSq_emb1]; nlinarith [hv1.1, hv1.2]
    have hprod : ((cyc5A v : ℝ) + (cyc5B v : ℝ) * phi) *
        ((cyc5A v : ℝ) + (cyc5B v : ℝ) * phiBar) = 1 := by
      rw [← normSq_emb1, ← normSq_emb2, ← cyc5Norm_cast, hv_norm]; norm_num
    have h2pos : 0 < (cyc5A v : ℝ) + (cyc5B v : ℝ) * phiBar := by
      have h1p : 0 < (cyc5A v : ℝ) + (cyc5B v : ℝ) * phi := by linarith
      nlinarith
    have h2le1 : (cyc5A v : ℝ) + (cyc5B v : ℝ) * phiBar ≤ 1 := by nlinarith
    have hdiff : (cyc5B v : ℝ) * (phi - phiBar) < phi ^ 2 := by linarith
    have hdiff2 : -(1 : ℝ) < (cyc5B v : ℝ) * (phi - phiBar) := by linarith
    have hpp : phi - phiBar = Real.sqrt 5 := by unfold phi phiBar; ring
    rw [hpp] at hdiff hdiff2
    have hsqrt5 : (2.2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.25 := by
      constructor
      · rw [Real.lt_sqrt (by norm_num)]; norm_num
      · rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hphi2 : phi ^ 2 < 2.63 := by
      rw [phi_sq]; linarith [phi_bounds.2]
    have hB_lo : -1 < (cyc5B v : ℝ) := by nlinarith
    have hB_hi : (cyc5B v : ℝ) < 2 := by nlinarith
    have hB01 : cyc5B v = 0 ∨ cyc5B v = 1 := by
      have h1 : (0 : ℤ) ≤ cyc5B v := by
        have : (-1 : ℤ) < cyc5B v := by exact_mod_cast hB_lo
        omega
      have h2 : cyc5B v < 2 := by exact_mod_cast hB_hi
      omega
    rcases hB01 with hB0 | hB1
    · rw [hB0] at hAB hge1
      have hA_eq : cyc5A v = 1 ∨ cyc5A v = -1 := by
        have : (cyc5A v - 1) * (cyc5A v + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
      rcases hA_eq with hA | hA
      · exact ⟨hA, hB0⟩
      · simp [hA] at hge1; linarith
    · exfalso
      rw [hB1] at hAB hlt2 h2pos
      have hA_eq : cyc5A v = 1 ∨ cyc5A v = -2 := by
        have : (cyc5A v - 1) * (cyc5A v + 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
      rcases hA_eq with hA | hA
      · rw [hA, phi_sq] at hlt2; push_cast at hlt2; linarith
      · rw [hA] at h2pos; push_cast at h2pos; linarith [phiBar_bounds.2]
  obtain ⟨r, hr⟩ := eq_negZeta_pow_of_cyc5A_one_cyc5B_zero hA1.1 hA1.2
  refine ⟨r, k, ?_⟩
  calc u = v * phiZpow k := by
        simp only [v, mul_assoc, ← phiZpow_add, neg_add_cancel, phiZpow_zero, mul_one]
    _ = negZeta ^ r.val * phiZpow k := by rw [hr]

/-! ### Section 6: Canonical Primary Representatives and Unit Balancing -/

/-- Angle in `[0, 2π)` of a complex number. -/
noncomputable def arg2Pi (w : ℂ) : ℝ :=
  if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi

lemma arg2Pi_nonneg (w : ℂ) : 0 ≤ arg2Pi w := by
  unfold arg2Pi
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]

lemma arg2Pi_lt_two_pi (w : ℂ) : arg2Pi w < 2 * Real.pi := by
  unfold arg2Pi
  split_ifs with h
  · linarith [Complex.arg_le_pi w, Real.pi_pos]
  · linarith

lemma exp_arg2Pi_mul_I (w : ℂ) (hw : w ≠ 0) :
    (‖w‖ : ℂ) * Complex.exp (↑(arg2Pi w) * Complex.I) = w := by
  unfold arg2Pi
  split_ifs with h
  · exact Complex.norm_mul_exp_arg_mul_I w
  · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 := by
      simpa [mul_assoc] using Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact Complex.norm_mul_exp_arg_mul_I w

/-- Canonical fundamental domain for associates in `Cyc5`:
1. `1 ≤ ‖emb1 z‖ / ‖emb2 z‖ < φ²` (fixes the `φ^k` unit factor uniquely),
2. `0 ≤ arg2Pi (emb1 z) < 2π / 10` (fixes the 10-th root of unity `(-ζ)^r` uniquely). -/
def IsPrimary (z : Cyc5) : Prop :=
  z ≠ 0 ∧
  ‖emb2 z‖ ≤ ‖emb1 z‖ ∧
  ‖emb1 z‖ < phi ^ 2 * ‖emb2 z‖ ∧
  arg2Pi (emb1 z) < 2 * Real.pi / 10

lemma isPrimary_ne_zero {z : Cyc5} (hz : IsPrimary z) : z ≠ 0 := hz.1

lemma exists_unique_negZeta_arg (w : ℂ) (hw : w ≠ 0) :
    ∃! r : Fin 10, arg2Pi (w * emb1 (negZeta ^ r.val)) < 2 * Real.pi / 10 := by
  -- Note emb1 (negZeta^r) = exp(2πi * (7r mod 10) / 10), and gcd(7, 10) = 1!
  have hrot : ∀ r : ℕ, ∃ m : ℤ,
      arg2Pi (w * emb1 (negZeta ^ r)) = arg2Pi w + (7 * r : ℝ) * (2 * Real.pi / 10) - m * (2 * Real.pi) := by
    intro r
    have hne : w * emb1 (negZeta ^ r) ≠ 0 :=
      mul_ne_zero hw (by rw [← norm_ne_zero_iff, norm_emb1_negZeta_pow]; norm_num)
    have hexp : Complex.exp (↑(arg2Pi (w * emb1 (negZeta ^ r))) * Complex.I) =
        Complex.exp (↑(arg2Pi w + (7 * r : ℝ) * (2 * Real.pi / 10)) * Complex.I) := by
      have h1 := exp_arg2Pi_mul_I (w * emb1 (negZeta ^ r)) hne
      have h2 := exp_arg2Pi_mul_I w hw
      have hnorm : ‖w * emb1 (negZeta ^ r)‖ = ‖w‖ := by
        rw [norm_mul, norm_emb1_negZeta_pow, mul_one]
      have hz : emb1 (negZeta ^ r) = Complex.exp (↑((7 * r : ℝ) * (2 * Real.pi / 10)) * Complex.I) := by
        rw [map_pow, emb1_negZeta, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hnorm] at h1
      have hnw : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hw).ne'
      apply mul_left_cancel₀ hnw
      conv_lhs => rw [h1, ← h2, hz, mul_assoc, ← Complex.exp_add]
      apply congrArg (fun z => (‖w‖ : ℂ) * Complex.exp z)
      push_cast; ring
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hmul : arg2Pi (w * emb1 (negZeta ^ r)) =
        arg2Pi w + (7 * (r : ℝ)) * (2 * Real.pi / 10) + (m : ℝ) * (2 * Real.pi) := by
      linarith
    rw [hmul]; push_cast; ring
  -- Choose the unique k ∈ {0..9} such that (arg2Pi w / (2π/10)) + k ∈ [10, 11) mod 10
  have hpi : 0 < 2 * Real.pi / 10 := by positivity
  let idx : ℕ := (10 - ⌊arg2Pi w / (2 * Real.pi / 10)⌋₊ % 10) % 10
  -- Solve 7 * r ≡ idx (mod 10): inverse of 7 mod 10 is 3!
  let r0 : Fin 10 := ⟨(3 * idx) % 10, Nat.mod_lt _ (by decide)⟩
  have hlt10 : ⌊arg2Pi w / (2 * Real.pi / 10)⌋₊ < 10 := by
    have h1 : arg2Pi w / (2 * Real.pi / 10) < 10 := by
      rw [div_lt_iff₀ hpi]; linarith [arg2Pi_lt_two_pi w]
    exact (Nat.floor_lt (div_nonneg (arg2Pi_nonneg w) hpi.le)).mpr h1
  have hcong : (7 * r0.val + ⌊arg2Pi w / (2 * Real.pi / 10)⌋₊) % 10 = 0 := by
    have : (7 * ((3 * ((10 - ⌊arg2Pi w / (2 * Real.pi / 10)⌋₊ % 10) % 10)) % 10) +
        ⌊arg2Pi w / (2 * Real.pi / 10)⌋₊) % 10 = 0 := by omega
    exact this
  refine ⟨r0, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hrot r0.val
    have hfl1 := Nat.floor_le (div_nonneg (arg2Pi_nonneg w) hpi.le)
    have hfl2 := Nat.lt_floor_add_one (arg2Pi w / (2 * Real.pi / 10))
    set q := ⌊arg2Pi w / (2 * Real.pi / 10)⌋₊
    obtain ⟨t, ht⟩ : ∃ t : ℕ, 7 * r0.val + q = 10 * t :=
      ⟨(7 * r0.val + q) / 10, by omega⟩
    have hsub : arg2Pi w + (7 * r0.val : ℝ) * (2 * Real.pi / 10) - (t : ℝ) * (2 * Real.pi) =
        (arg2Pi w / (2 * Real.pi / 10) - (q : ℝ)) * (2 * Real.pi / 10) := by
      have htR : (7 * r0.val : ℝ) + (q : ℝ) = 10 * (t : ℝ) := by exact_mod_cast ht
      have h1 : arg2Pi w / (2 * Real.pi / 10) * (2 * Real.pi / 10) = arg2Pi w :=
        div_mul_cancel₀ _ hpi.ne'
      nlinarith
    have hrange_lo : 0 ≤ arg2Pi w + (7 * r0.val : ℝ) * (2 * Real.pi / 10) - (t : ℝ) * (2 * Real.pi) := by
      rw [hsub]; exact mul_nonneg (by linarith) hpi.le
    have hrange_hi : arg2Pi w + (7 * r0.val : ℝ) * (2 * Real.pi / 10) - (t : ℝ) * (2 * Real.pi) < 2 * Real.pi / 10 := by
      rw [hsub]
      calc (arg2Pi w / (2 * Real.pi / 10) - (q : ℝ)) * (2 * Real.pi / 10)
          < 1 * (2 * Real.pi / 10) := by gcongr; linarith
        _ = 2 * Real.pi / 10 := one_mul _
    have hmt : m = (t : ℤ) := by
      have ha1 := arg2Pi_nonneg (w * emb1 (negZeta ^ r0.val))
      have ha2 := arg2Pi_lt_two_pi (w * emb1 (negZeta ^ r0.val))
      rw [hm] at ha1 ha2
      have hlt1 : ((m : ℝ) - (t : ℝ)) * (2 * Real.pi) < 2 * Real.pi := by linarith
      have hgt1 : -(2 * Real.pi) < ((m : ℝ) - (t : ℝ)) * (2 * Real.pi) := by linarith
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hm1 : (m : ℝ) - (t : ℝ) < 1 := by nlinarith
      have hm2 : -1 < (m : ℝ) - (t : ℝ) := by nlinarith
      have hm1z : m - (t : ℤ) < 1 := by exact_mod_cast hm1
      have hm2z : -1 < m - (t : ℤ) := by exact_mod_cast hm2
      omega
    rw [hm, hmt]; exact_mod_cast hrange_hi
  · intro r hr
    obtain ⟨m, hm⟩ := hrot r.val
    obtain ⟨m0, hm0⟩ := hrot r0.val
    have hr0_hi : arg2Pi (w * emb1 (negZeta ^ r0.val)) < 2 * Real.pi / 10 := by
      have hfl1 := Nat.floor_le (div_nonneg (arg2Pi_nonneg w) hpi.le)
      have hfl2 := Nat.lt_floor_add_one (arg2Pi w / (2 * Real.pi / 10))
      set q := ⌊arg2Pi w / (2 * Real.pi / 10)⌋₊
      obtain ⟨t, ht⟩ : ∃ t : ℕ, 7 * r0.val + q = 10 * t :=
        ⟨(7 * r0.val + q) / 10, by omega⟩
      have hsub : arg2Pi w + (7 * r0.val : ℝ) * (2 * Real.pi / 10) - (t : ℝ) * (2 * Real.pi) =
          (arg2Pi w / (2 * Real.pi / 10) - (q : ℝ)) * (2 * Real.pi / 10) := by
        have htR : (7 * r0.val : ℝ) + (q : ℝ) = 10 * (t : ℝ) := by exact_mod_cast ht
        have h1 : arg2Pi w / (2 * Real.pi / 10) * (2 * Real.pi / 10) = arg2Pi w :=
          div_mul_cancel₀ _ hpi.ne'
        nlinarith
      have hlo : 0 ≤ arg2Pi w + (7 * r0.val : ℝ) * (2 * Real.pi / 10) - (t : ℝ) * (2 * Real.pi) := by
        rw [hsub]; exact mul_nonneg (by linarith) hpi.le
      have hhi : arg2Pi w + (7 * r0.val : ℝ) * (2 * Real.pi / 10) - (t : ℝ) * (2 * Real.pi) < 2 * Real.pi / 10 := by
        rw [hsub]
        calc (arg2Pi w / (2 * Real.pi / 10) - (q : ℝ)) * (2 * Real.pi / 10)
            < 1 * (2 * Real.pi / 10) := by gcongr; linarith
          _ = 2 * Real.pi / 10 := one_mul _
      have ha1 := arg2Pi_nonneg (w * emb1 (negZeta ^ r0.val))
      have ha2 := arg2Pi_lt_two_pi (w * emb1 (negZeta ^ r0.val))
      rw [hm0] at ha1 ha2
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hm1z : m0 - (t : ℤ) < 1 := by exact_mod_cast (by nlinarith : (m0 : ℝ) - (t : ℝ) < 1)
      have hm2z : -1 < m0 - (t : ℤ) := by exact_mod_cast (by nlinarith : -1 < (m0 : ℝ) - (t : ℝ))
      have hmt : m0 = (t : ℤ) := by omega
      rw [hm0, hmt]; exact_mod_cast hhi
    have hd_lo : -(2 * Real.pi / 10) < arg2Pi (w * emb1 (negZeta ^ r.val)) -
        arg2Pi (w * emb1 (negZeta ^ r0.val)) := by
      linarith [arg2Pi_nonneg (w * emb1 (negZeta ^ r.val)), hr0_hi]
    have hd_hi : arg2Pi (w * emb1 (negZeta ^ r.val)) -
        arg2Pi (w * emb1 (negZeta ^ r0.val)) < 2 * Real.pi / 10 := by
      linarith [arg2Pi_nonneg (w * emb1 (negZeta ^ r0.val)), hr]
    rw [hm, hm0] at hd_lo hd_hi
    have hdiff_eq : (7 * (r.val : ℝ) - 7 * (r0.val : ℝ) - 10 * ((m : ℝ) - (m0 : ℝ))) *
        (2 * Real.pi / 10) =
        (arg2Pi w + (7 * r.val : ℝ) * (2 * Real.pi / 10) - m * (2 * Real.pi)) -
        (arg2Pi w + (7 * r0.val : ℝ) * (2 * Real.pi / 10) - m0 * (2 * Real.pi)) := by ring
    rw [← hdiff_eq] at hd_lo hd_hi
    have hz1 : -1 < (7 * (r.val : ℤ) - 7 * (r0.val : ℤ) - 10 * (m - m0)) := by
      have : (-1 : ℝ) < 7 * (r.val : ℝ) - 7 * (r0.val : ℝ) - 10 * ((m : ℝ) - (m0 : ℝ)) := by nlinarith
      exact_mod_cast this
    have hz2 : (7 * (r.val : ℤ) - 7 * (r0.val : ℤ) - 10 * (m - m0)) < 1 := by
      have : 7 * (r.val : ℝ) - 7 * (r0.val : ℝ) - 10 * ((m : ℝ) - (m0 : ℝ)) < 1 := by nlinarith
      exact_mod_cast this
    have hz0 : 7 * (r.val : ℤ) - 7 * (r0.val : ℤ) = 10 * (m - m0) := by omega
    ext; omega

/-- Every non-zero `z : Cyc5` has a unique primary associate `toPrimary z`. -/
lemma exists_unique_primary_associate {z : Cyc5} (hz : z ≠ 0) :
    ∃! w : Cyc5, Associated z w ∧ IsPrimary w := by
  have h1pos : 0 < ‖emb1 z‖ := norm_pos_iff.mpr (emb1_ne_zero hz)
  have h2pos : 0 < ‖emb2 z‖ := norm_pos_iff.mpr (emb2_ne_zero hz)
  have hlog2 : 0 < 2 * Real.log phi := by linarith [Real.log_pos phi_gt_one]
  let k : ℤ := -⌊Real.log (‖emb1 z‖ / ‖emb2 z‖) / (2 * Real.log phi)⌋
  let z' : Cyc5 := z * phiZpow k
  have hz' : z' ≠ 0 := mul_ne_zero hz (isUnit_phiZpow k).ne_zero
  obtain ⟨r, hr, hruniq⟩ := exists_unique_negZeta_arg (emb1 z') (emb1_ne_zero hz')
  let w0 : Cyc5 := z' * negZeta ^ r.val
  have hasso : Associated z w0 := by
    have hu : IsUnit (phiZpow k * negZeta ^ r.val) :=
      (isUnit_phiZpow k).mul (isUnit_negZeta.pow r.val)
    exact ⟨hu.unit, by simp [w0, z', mul_assoc, hu.unit_spec]⟩
  have hw0_prim : IsPrimary w0 := by
    refine ⟨mul_ne_zero hz' (isUnit_negZeta.pow r.val).ne_zero, ?_, ?_, ?_⟩
    · have hratio : ‖emb1 w0‖ / ‖emb2 w0‖ = (‖emb1 z‖ / ‖emb2 z‖) * (phi ^ (2 * k)) := by
        simp only [w0, z', map_mul, norm_mul, norm_emb1_negZeta_pow, norm_emb2_negZeta_pow,
          mul_one, norm_emb1_phiZpow, norm_emb2_phiZpow]
        have hpos1 : (0 : ℝ) < phi ^ (-k) := zpow_pos phi_pos (-k)
        rw [div_eq_iff (mul_ne_zero h2pos.ne' hpos1.ne')]
        have hz2 : phi ^ (2 * k) * phi ^ (-k) = phi ^ k := by
          rw [← zpow_add₀ phi_pos.ne']; congr 1; omega
        calc ‖emb1 z‖ * phi ^ k = (‖emb1 z‖ / ‖emb2 z‖) * ‖emb2 z‖ * phi ^ k := by
              rw [div_mul_cancel₀ _ h2pos.ne']
          _ = ‖emb1 z‖ / ‖emb2 z‖ * phi ^ (2 * k) * (‖emb2 z‖ * phi ^ (-k)) := by
              rw [← hz2]; ring
      have hge1 : 1 ≤ ‖emb1 w0‖ / ‖emb2 w0‖ := by
        rw [hratio]
        have hk1 : ((-k : ℤ) : ℝ) ≤ Real.log (‖emb1 z‖ / ‖emb2 z‖) / (2 * Real.log phi) := by
          simp only [k, neg_neg]; exact Int.floor_le _
        have hlog1 : ((-k : ℤ) : ℝ) * (2 * Real.log phi) ≤ Real.log (‖emb1 z‖ / ‖emb2 z‖) :=
          (le_div_iff₀ hlog2).mp hk1
        have hpow : phi ^ (2 * k) = Real.exp ((2 * k : ℝ) * Real.log phi) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos phi_pos]
          congr 1; push_cast; ring
        rw [hpow, ← Real.exp_log (div_pos h1pos h2pos), ← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        push_cast at hlog1; linarith
      exact (one_le_div (norm_pos_iff.mpr (emb2_ne_zero (mul_ne_zero hz' (isUnit_negZeta.pow r.val).ne_zero)))).mp hge1
    · have hratio : ‖emb1 w0‖ / ‖emb2 w0‖ = (‖emb1 z‖ / ‖emb2 z‖) * (phi ^ (2 * k)) := by
        simp only [w0, z', map_mul, norm_mul, norm_emb1_negZeta_pow, norm_emb2_negZeta_pow,
          mul_one, norm_emb1_phiZpow, norm_emb2_phiZpow]
        have hpos1 : (0 : ℝ) < phi ^ (-k) := zpow_pos phi_pos (-k)
        rw [div_eq_iff (mul_ne_zero h2pos.ne' hpos1.ne')]
        have hz2 : phi ^ (2 * k) * phi ^ (-k) = phi ^ k := by
          rw [← zpow_add₀ phi_pos.ne']; congr 1; omega
        calc ‖emb1 z‖ * phi ^ k = (‖emb1 z‖ / ‖emb2 z‖) * ‖emb2 z‖ * phi ^ k := by
              rw [div_mul_cancel₀ _ h2pos.ne']
          _ = ‖emb1 z‖ / ‖emb2 z‖ * phi ^ (2 * k) * (‖emb2 z‖ * phi ^ (-k)) := by
              rw [← hz2]; ring
      have hlt2 : ‖emb1 w0‖ / ‖emb2 w0‖ < phi ^ 2 := by
        rw [hratio]
        have hk2 : Real.log (‖emb1 z‖ / ‖emb2 z‖) / (2 * Real.log phi) < ((-k : ℤ) : ℝ) + 1 := by
          simp only [k, neg_neg]; exact Int.lt_floor_add_one _
        have hlog2' : Real.log (‖emb1 z‖ / ‖emb2 z‖) < (((-k : ℤ) : ℝ) + 1) * (2 * Real.log phi) :=
          (div_lt_iff₀ hlog2).mp hk2
        have hpow : phi ^ (2 * k) = Real.exp ((2 * k : ℝ) * Real.log phi) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos phi_pos]
          congr 1; push_cast; ring
        have hphi2 : phi ^ 2 = Real.exp (2 * Real.log phi) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos phi_pos]; push_cast; ring
        rw [hpow, hphi2, ← Real.exp_log (div_pos h1pos h2pos), ← Real.exp_add]
        apply Real.exp_lt_exp.mpr
        push_cast at hlog2'; linarith
      exact (div_lt_iff₀ (norm_pos_iff.mpr (emb2_ne_zero (mul_ne_zero hz' (isUnit_negZeta.pow r.val).ne_zero)))).mp hlt2
    · simpa [w0, map_mul] using hr
  refine ⟨w0, ⟨hasso, hw0_prim⟩, ?_⟩
  have huniq_prim : ∀ a b : Cyc5, IsPrimary a → IsPrimary b → Associated a b → b = a := by
    intro a b ha hb hab
    rcases hab with ⟨u, rfl⟩
    obtain ⟨r', k', hu⟩ := unit_classification u.isUnit
    have hk0 : k' = 0 := by
      have h1 := ha.2.1
      have h2 := ha.2.2.1
      have h3 := hb.2.1
      have h4 := hb.2.2.1
      have h1pos' : 0 < ‖emb1 a‖ := norm_pos_iff.mpr (emb1_ne_zero ha.1)
      have h2pos' : 0 < ‖emb2 a‖ := norm_pos_iff.mpr (emb2_ne_zero ha.1)
      have he1 : ‖emb1 (a * (u : Cyc5))‖ = ‖emb1 a‖ * phi ^ k' := by
        rw [map_mul, norm_mul, hu, map_mul, norm_mul, norm_emb1_negZeta_pow, one_mul, norm_emb1_phiZpow]
      have he2 : ‖emb2 (a * (u : Cyc5))‖ = ‖emb2 a‖ * phi ^ (-k') := by
        rw [map_mul, norm_mul, hu, map_mul, norm_mul, norm_emb2_negZeta_pow, one_mul, norm_emb2_phiZpow]
      rw [he1, he2] at h3 h4
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : k' ≤ -1 := by omega
        have hpow : phi ^ (2 * k') ≤ phi ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ phi_gt_one.le (by omega)
        have hm : ‖emb1 a‖ * phi ^ k' < ‖emb2 a‖ * phi ^ (-k') := by
          have hpos_k : 0 < phi ^ (-k') := zpow_pos phi_pos (-k')
          have hkey : phi ^ k' = phi ^ (2 * k') * phi ^ (-k') := by
            rw [← zpow_add₀ phi_pos.ne']; congr 1; omega
          rw [hkey, ← mul_assoc]
          have hphi2 : phi ^ 2 * phi ^ (-2 : ℤ) = 1 := by
            rw [show (phi ^ 2 : ℝ) = phi ^ (2 : ℤ) by norm_cast, ← zpow_add₀ phi_pos.ne']; simp
          have hlt' : ‖emb1 a‖ * phi ^ (2 * k') < ‖emb2 a‖ := by
            calc ‖emb1 a‖ * phi ^ (2 * k')
                < (phi ^ 2 * ‖emb2 a‖) * phi ^ (2 * k') :=
                  mul_lt_mul_of_pos_right h2 (zpow_pos phi_pos _)
              _ ≤ (phi ^ 2 * ‖emb2 a‖) * phi ^ (-2 : ℤ) :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = ‖emb2 a‖ * (phi ^ 2 * phi ^ (-2 : ℤ)) := by ring
              _ = ‖emb2 a‖ := by rw [hphi2, mul_one]
          exact mul_lt_mul_of_pos_right hlt' hpos_k
        linarith
      · have hge : 1 ≤ k' := by omega
        have hpow : phi ^ (2 : ℤ) ≤ phi ^ (2 * k') :=
          zpow_le_zpow_right₀ phi_gt_one.le (by omega)
        have hm : phi ^ 2 * (‖emb2 a‖ * phi ^ (-k')) ≤ ‖emb1 a‖ * phi ^ k' := by
          have hpos_k : 0 < phi ^ (-k') := zpow_pos phi_pos (-k')
          have hkey : phi ^ k' = phi ^ (2 * k') * phi ^ (-k') := by
            rw [← zpow_add₀ phi_pos.ne']; congr 1; omega
          have hge' : phi ^ 2 * ‖emb2 a‖ ≤ ‖emb1 a‖ * phi ^ (2 * k') := by
            calc phi ^ 2 * ‖emb2 a‖
                ≤ phi ^ 2 * ‖emb1 a‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = ‖emb1 a‖ * phi ^ (2 : ℤ) := by rw [zpow_ofNat]; ring
              _ ≤ ‖emb1 a‖ * phi ^ (2 * k') := mul_le_mul_of_nonneg_left hpow h1pos'.le
          calc phi ^ 2 * (‖emb2 a‖ * phi ^ (-k'))
              = (phi ^ 2 * ‖emb2 a‖) * phi ^ (-k') := by ring
            _ ≤ (‖emb1 a‖ * phi ^ (2 * k')) * phi ^ (-k') := mul_le_mul_of_nonneg_right hge' hpos_k.le
            _ = ‖emb1 a‖ * (phi ^ (2 * k') * phi ^ (-k')) := by ring
            _ = ‖emb1 a‖ * phi ^ k' := by rw [← hkey]
        linarith
    have hr0 : r' = ⟨0, by decide⟩ := by
      have hu' : (u : Cyc5) = negZeta ^ r'.val := by rw [hu, hk0, phiZpow_zero, mul_one]
      have harg1 : arg2Pi (emb1 a * emb1 (negZeta ^ r'.val)) < 2 * Real.pi / 10 := by
        rw [← map_mul, ← hu']; exact hb.2.2.2
      have harg0 : arg2Pi (emb1 a * emb1 (negZeta ^ (0 : ℕ))) < 2 * Real.pi / 10 := by
        simp [ha.2.2.2]
      obtain ⟨r_star, _, huniq_a⟩ := exists_unique_negZeta_arg (emb1 a) (emb1_ne_zero ha.1)
      exact (huniq_a r' harg1).trans (huniq_a ⟨0, by decide⟩ harg0).symm
    rw [hu, hk0, hr0]; simp [phiZpow_zero]
  rintro w ⟨hass, hw⟩
  exact huniq_prim w0 w hw0_prim hw (hasso.symm.trans hass)

/-- Canonical primary associate of `z` (and `0` if `z = 0`). -/
noncomputable def toPrimary (z : Cyc5) : Cyc5 :=
  if h : z = 0 then 0 else Classical.choose (exists_unique_primary_associate h)

lemma toPrimary_zero : toPrimary 0 = 0 := by simp [toPrimary]

lemma toPrimary_spec {z : Cyc5} (hz : z ≠ 0) :
    Associated z (toPrimary z) ∧ IsPrimary (toPrimary z) := by
  have h := Classical.choose_spec (exists_unique_primary_associate hz)
  simpa [toPrimary, hz] using h.1

lemma toPrimary_associated {z : Cyc5} (hz : z ≠ 0) : Associated z (toPrimary z) :=
  (toPrimary_spec hz).1

lemma isPrimary_toPrimary {z : Cyc5} (hz : z ≠ 0) : IsPrimary (toPrimary z) :=
  (toPrimary_spec hz).2

lemma toPrimary_eq_self {z : Cyc5} (hz : IsPrimary z) : toPrimary z = z := by
  have huniq := (Classical.choose_spec (exists_unique_primary_associate hz.1)).2
  have hdef : toPrimary z = Classical.choose (exists_unique_primary_associate hz.1) := by
    simp [toPrimary, hz.1]
  rw [hdef]
  exact (huniq z ⟨Associated.refl z, hz⟩).symm

lemma toPrimary_eq_of_associated {x y : Cyc5} (h : Associated x y) :
    toPrimary x = toPrimary y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := eq_zero_of_associated_zero h
    subst hy; rfl
  · have hy : y ≠ 0 := by
      intro h0; subst h0; exact hx (eq_zero_of_associated_zero h.symm)
    have huniq := (Classical.choose_spec (exists_unique_primary_associate hx)).2
    have hy_spec := toPrimary_spec hy
    have heq := huniq (toPrimary y) ⟨h.trans hy_spec.1, hy_spec.2⟩
    have hdef : toPrimary x = Classical.choose (exists_unique_primary_associate hx) := by
      simp [toPrimary, hx]
    rw [hdef]; exact heq.symm

lemma cyc5Norm_toPrimary (z : Cyc5) : cyc5Norm (toPrimary z) = cyc5Norm z := by
  by_cases hz : z = 0
  · subst hz; simp [toPrimary_zero]
  · exact (cyc5Norm_of_associated (toPrimary_associated hz)).symm

/-- Embedding and coordinate bounds for any primary element `z`. -/
lemma emb1_bounds_of_isPrimary {z : Cyc5} (hz : IsPrimary z) :
    (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ ‖emb1 z‖ ∧
    ‖emb1 z‖ < phi * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
  have hN : (cyc5Norm z : ℝ) = ‖emb1 z‖ ^ 2 * ‖emb2 z‖ ^ 2 := cyc5Norm_cast z
  have h1pos : 0 < ‖emb1 z‖ := norm_pos_iff.mpr (emb1_ne_zero hz.1)
  have h2pos : 0 < ‖emb2 z‖ := norm_pos_iff.mpr (emb2_ne_zero hz.1)
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast cyc5Norm_pos hz.1
  have h4 : ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (cyc5Norm z : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hpow4_pos : 0 < (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
  constructor
  · have hle4 : ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ ‖emb1 z‖ ^ 4 := by
      rw [h4, hN]
      have : ‖emb2 z‖ ^ 2 ≤ ‖emb1 z‖ ^ 2 := by nlinarith [hz.2.1]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) h1pos.le hle4
  · have hlt4 : ‖emb1 z‖ ^ 4 < (phi * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [mul_pow, h4, hN]
      have hsq : ‖emb1 z‖ ^ 2 < phi ^ 4 * ‖emb2 z‖ ^ 2 := by
        have := hz.2.2.1
        nlinarith [sq_nonneg ‖emb1 z‖, sq_nonneg ‖emb2 z‖, phi_pos]
      nlinarith [sq_pos_of_pos h1pos]
    exact lt_of_pow_lt_pow_left₀ 4 (mul_nonneg phi_pos.le hpow4_pos.le) hlt4

lemma emb2_bounds_of_isPrimary {z : Cyc5} (hz : IsPrimary z) :
    phi⁻¹ * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) < ‖emb2 z‖ ∧
    ‖emb2 z‖ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
  have hN : (cyc5Norm z : ℝ) = ‖emb1 z‖ ^ 2 * ‖emb2 z‖ ^ 2 := cyc5Norm_cast z
  have h1pos : 0 < ‖emb1 z‖ := norm_pos_iff.mpr (emb1_ne_zero hz.1)
  have h2pos : 0 < ‖emb2 z‖ := norm_pos_iff.mpr (emb2_ne_zero hz.1)
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast cyc5Norm_pos hz.1
  have h4 : ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (cyc5Norm z : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have h1 := emb1_bounds_of_isPrimary hz
  have hprod : ‖emb1 z‖ * ‖emb2 z‖ = ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    have hsq : (‖emb1 z‖ * ‖emb2 z‖) ^ 2 = (((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 := by
      calc (‖emb1 z‖ * ‖emb2 z‖) ^ 2 = ‖emb1 z‖ ^ 2 * ‖emb2 z‖ ^ 2 := by ring
        _ = (cyc5Norm z : ℝ) := hN.symm
        _ = ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := h4.symm
        _ = (((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 := by ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  constructor
  · have hmul : (phi * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) * (phi⁻¹ * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) =
        ‖emb1 z‖ * ‖emb2 z‖ := by
      rw [hprod]
      have : phi * phi⁻¹ = 1 := mul_inv_cancel₀ phi_pos.ne'
      calc (phi * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) * (phi⁻¹ * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ))
          = (phi * phi⁻¹) * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
        _ = ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by rw [this, one_mul]
    nlinarith [h1.2, h2pos]
  · have h4pos : 0 < (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
    nlinarith [h1.1, hprod, h2pos, h4pos]

lemma coord_bound_of_isPrimary {z : Cyc5} (hz : IsPrimary z) :
    |(z.c0 : ℝ)| ≤ 3 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ∧
    |(z.c1 : ℝ)| ≤ 3 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ∧
    |(z.c2 : ℝ)| ≤ 3 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ∧
    |(z.c3 : ℝ)| ≤ 3 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 := emb1_bounds_of_isPrimary hz
  have h2 := emb2_bounds_of_isPrimary hz
  have hsq := coord_sq_sum_le_two_normSq_sum z
  have hphi2 : phi ^ 2 < 2.63 := by rw [phi_sq]; linarith [phi_bounds.2]
  have hr : 0 ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hsum_le : ‖emb1 z‖ ^ 2 + ‖emb2 z‖ ^ 2 ≤ 4 * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    have h1sq : ‖emb1 z‖ ^ 2 ≤ phi ^ 2 * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      have : ‖emb1 z‖ ≤ phi * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := h1.2.le
      nlinarith
    have h2sq : ‖emb2 z‖ ^ 2 ≤ ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      nlinarith [h2.2, norm_nonneg (emb2 z)]
    nlinarith
  have h9 : (z.c0 : ℝ) ^ 2 + (z.c1 : ℝ) ^ 2 + (z.c2 : ℝ) ^ 2 + (z.c3 : ℝ) ^ 2 ≤
      (3 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact abs_le_of_sq_le_sq
      (by nlinarith [sq_nonneg (z.c0 : ℝ), sq_nonneg (z.c1 : ℝ), sq_nonneg (z.c2 : ℝ), sq_nonneg (z.c3 : ℝ)])
      (by positivity)

/-! ### Section 7: Primary Balls, Divisors, Möbius `cMu`, and von Mangoldt `cLambda` -/

/-- Explicit integer bounding box containing all primary elements of norm `≤ X`. -/
noncomputable def cPrimaryBox (X : ℕ) : Finset Cyc5 :=
  let B : ℤ := (Nat.ceil (3 * (X : ℝ) ^ (1 / 4 : ℝ)) : ℤ)
  (((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B) ×ˢ Finset.Icc (-B) B) ×ˢ Finset.Icc (-B) B).image
    fun p => ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩

lemma mem_cPrimaryBox_of_isPrimary {X : ℕ} {z : Cyc5} (hz : IsPrimary z) (hX : cyc5Norm z ≤ X) :
    z ∈ cPrimaryBox X := by
  classical
  have ⟨h0, h1, h2, h3⟩ := coord_bound_of_isPrimary hz
  have hmono : (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) (by norm_num)
  let B : ℤ := (Nat.ceil (3 * (X : ℝ) ^ (1 / 4 : ℝ)) : ℤ)
  have hleB : 3 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ (B : ℝ) := by
    calc 3 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * (X : ℝ) ^ (1 / 4 : ℝ) := by linarith
      _ ≤ (Nat.ceil (3 * (X : ℝ) ^ (1 / 4 : ℝ)) : ℝ) := Nat.le_ceil _
      _ = (B : ℝ) := by simp [B]
  have hint_abs : ∀ c : ℤ, |(c : ℝ)| ≤ (B : ℝ) → -B ≤ c ∧ c ≤ B := by
    intro c habs
    have h1 := (abs_le.mp habs).1
    have h2 := (abs_le.mp habs).2
    exact ⟨by exact_mod_cast (show ((-B : ℤ) : ℝ) ≤ (c : ℝ) by simpa using h1),
           by exact_mod_cast h2⟩
  have hc0 := hint_abs z.c0 (h0.trans hleB)
  have hc1 := hint_abs z.c1 (h1.trans hleB)
  have hc2 := hint_abs z.c2 (h2.trans hleB)
  have hc3 := hint_abs z.c3 (h3.trans hleB)
  unfold cPrimaryBox
  refine Finset.mem_image.mpr ⟨(((z.c0, z.c1), z.c2), z.c3), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩

/-- All primary elements of `Cyc5` with norm `≤ X`. -/
noncomputable def cPrimaryBall (X : ℕ) : Finset Cyc5 := by
  classical
  exact (cPrimaryBox X).filter (fun z => IsPrimary z ∧ cyc5Norm z ≤ X)

lemma mem_cPrimaryBall {X : ℕ} {z : Cyc5} :
    z ∈ cPrimaryBall X ↔ IsPrimary z ∧ cyc5Norm z ≤ X := by
  classical
  simp only [cPrimaryBall, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_cPrimaryBox_of_isPrimary h.1 h.2, h⟩⟩

/-- All primary primes of `Cyc5` with norm `≤ X`. -/
noncomputable def cPrimaryPrimes (X : ℕ) : Finset Cyc5 := by
  classical
  exact (cPrimaryBall X).filter Prime

lemma mem_cPrimaryPrimes {X : ℕ} {p : Cyc5} :
    p ∈ cPrimaryPrimes X ↔ IsPrimary p ∧ Prime p ∧ cyc5Norm p ≤ X := by
  classical
  simp only [cPrimaryPrimes, Finset.mem_filter, mem_cPrimaryBall]
  tauto

/-- Finite set of primary divisors of `z` (empty if `z = 0`). -/
noncomputable def cDivisors (z : Cyc5) : Finset Cyc5 := by
  classical
  exact if z = 0 then ∅ else (cPrimaryBall (cyc5Norm z)).filter (fun d => d ∣ z)

lemma mem_cDivisors {z d : Cyc5} (hz : z ≠ 0) :
    d ∈ cDivisors z ↔ IsPrimary d ∧ d ∣ z := by
  classical
  simp only [cDivisors, if_neg hz, Finset.mem_filter, mem_cPrimaryBall]
  constructor
  · exact fun ⟨⟨hp, _⟩, hd⟩ => ⟨hp, hd⟩
  · rintro ⟨hp, ⟨c, rfl⟩⟩
    have hc0 : c ≠ 0 := right_ne_zero_of_mul hz
    have hnorm : cyc5Norm d ≤ cyc5Norm (d * c) := by
      rw [cyc5Norm_mul]
      exact Nat.le_mul_of_pos_right _ (cyc5Norm_pos hc0)
    exact ⟨⟨hp, hnorm⟩, dvd_mul_right d c⟩

lemma cDivisors_of_associated {x y : Cyc5} (h : Associated x y) :
    cDivisors x = cDivisors y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := eq_zero_of_associated_zero h
    subst hy; rfl
  · have hy : y ≠ 0 := by intro h0; subst h0; exact hx (eq_zero_of_associated_zero h.symm)
    ext d
    rw [mem_cDivisors hx, mem_cDivisors hy, h.dvd_iff_dvd_right]

/-- Primary prime divisors of `z`. -/
noncomputable def cPrimeDivisors (z : Cyc5) : Finset Cyc5 := by
  classical
  exact (cDivisors z).filter Prime

lemma mem_cPrimeDivisors {z p : Cyc5} (hz : z ≠ 0) :
    p ∈ cPrimeDivisors z ↔ IsPrimary p ∧ Prime p ∧ p ∣ z := by
  classical
  simp only [cPrimeDivisors, Finset.mem_filter, mem_cDivisors hz]
  tauto

lemma cPrimeDivisors_of_associated {x y : Cyc5} (h : Associated x y) :
    cPrimeDivisors x = cPrimeDivisors y := by
  classical
  simp [cPrimeDivisors, cDivisors_of_associated h]

/-- Möbius function on `Cyc5` (associate-invariant). -/
noncomputable def cMu (z : Cyc5) : ℤ := by
  classical
  exact if z = 0 then 0 else if Squarefree z then (-1 : ℤ) ^ (cPrimeDivisors z).card else 0

lemma cMu_zero : cMu 0 = 0 := by classical simp [cMu]

lemma cMu_one : cMu 1 = 1 := by
  classical
  have hemp : cPrimeDivisors 1 = ∅ := by
    ext p; simp only [mem_cPrimeDivisors one_ne_zero, Finset.notMem_empty, iff_false]
    rintro ⟨_, hp, hdvd⟩
    exact hp.not_unit (isUnit_of_dvd_one hdvd)
  simp [cMu, hemp]

lemma cMu_of_associated {x y : Cyc5} (h : Associated x y) : cMu x = cMu y := by
  classical
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := eq_zero_of_associated_zero h
    subst hy; rfl
  · have hy : y ≠ 0 := by intro h0; subst h0; exact hx (eq_zero_of_associated_zero h.symm)
    simp only [cMu, if_neg hx, if_neg hy, h.squarefree_iff,
      cPrimeDivisors_of_associated h]

/-- von Mangoldt function on `Cyc5`: `log(N(p))` if `z` is an associate of `p^k` (`k ≥ 1`), else `0`. -/
noncomputable def cLambda (z : Cyc5) : ℝ := by
  classical
  exact if h : ∃ p : Cyc5, ∃ k : ℕ, Prime p ∧ 1 ≤ k ∧ Associated z (p ^ k)
    then Real.log (cyc5Norm (Classical.choose h) : ℝ)
    else 0

lemma cLambda_nonneg (z : Cyc5) : 0 ≤ cLambda z := by
  classical
  unfold cLambda
  split_ifs with h
  · obtain ⟨k, hp, _, _⟩ := Classical.choose_spec h
    have h5 := five_le_cyc5Norm_of_prime hp
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cyc5Norm (Classical.choose h)))
  · exact le_refl 0

lemma cLambda_zero : cLambda 0 = 0 := by
  classical
  unfold cLambda
  rw [dite_eq_right_iff]
  rintro ⟨p, k, hp, _, hass⟩
  exact absurd (eq_zero_of_associated_zero hass) (pow_ne_zero k hp.ne_zero)

lemma cLambda_of_prime {p : Cyc5} (hp : Prime p) :
    cLambda p = Real.log (cyc5Norm p : ℝ) := by
  classical
  have hex : ∃ q : Cyc5, ∃ k : ℕ, Prime q ∧ 1 ≤ k ∧ Associated p (q ^ k) :=
    ⟨p, 1, hp, le_refl 1, by simp⟩
  have hdef : cLambda p = Real.log (cyc5Norm (Classical.choose hex) : ℝ) := by
    unfold cLambda
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  obtain ⟨k, hq, hk, hass⟩ := Classical.choose_spec hex
  have hdvd : Classical.choose hex ∣ p :=
    (dvd_pow_self _ (by omega : k ≠ 0)).trans hass.symm.dvd
  have hqp : Associated (Classical.choose hex) p := by
    obtain ⟨c, hc⟩ := hdvd
    rcases hp.irreducible.isUnit_or_isUnit hc with hu | hu
    · exact absurd hu hq.not_isUnit
    · exact ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
  rw [cyc5Norm_of_associated hqp]

lemma cLambda_of_associated {x y : Cyc5} (h : Associated x y) :
    cLambda x = cLambda y := by
  classical
  have hiff : (∃ p : Cyc5, ∃ k : ℕ, Prime p ∧ 1 ≤ k ∧ Associated x (p ^ k)) ↔
      (∃ p : Cyc5, ∃ k : ℕ, Prime p ∧ 1 ≤ k ∧ Associated y (p ^ k)) :=
    ⟨fun ⟨p, k, hp, hk, ha⟩ => ⟨p, k, hp, hk, h.symm.trans ha⟩,
     fun ⟨p, k, hp, hk, ha⟩ => ⟨p, k, hp, hk, h.trans ha⟩⟩
  unfold cLambda
  split_ifs with hx hy hy
  · obtain ⟨kx, hpx, hkx, hax⟩ := Classical.choose_spec hx
    obtain ⟨ky, hpy, hky, hay⟩ := Classical.choose_spec hy
    have hpow : Associated (Classical.choose hx ^ kx) (Classical.choose hy ^ ky) :=
      hax.symm.trans (h.trans hay)
    have hdvd : Classical.choose hx ∣ Classical.choose hy :=
      hpx.dvd_of_dvd_pow ((dvd_pow_self _ (by omega : kx ≠ 0)).trans hpow.dvd)
    have hasso : Associated (Classical.choose hx) (Classical.choose hy) := by
      obtain ⟨c, hc⟩ := hdvd
      rcases hpy.irreducible.isUnit_or_isUnit hc with hu | hu
      · exact absurd hu hpx.not_isUnit
      · exact ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
    rw [cyc5Norm_of_associated hasso]
  · exact absurd (hiff.mp hx) hy
  · exact absurd (hiff.mpr hy) hx
  · rfl

lemma cLambda_le_log_cyc5Norm (z : Cyc5) :
    cLambda z ≤ Real.log (cyc5Norm z : ℝ) := by
  classical
  by_cases hz : z = 0
  · subst hz; simp [cLambda_zero, cyc5Norm_zero]
  · unfold cLambda
    split_ifs with h
    · obtain ⟨k, hp, hk, hass⟩ := Classical.choose_spec h
      have hpow : ∀ m : ℕ, cyc5Norm (Classical.choose h ^ m) = cyc5Norm (Classical.choose h) ^ m := by
        intro m
        induction m with
        | zero => simp [cyc5Norm_one]
        | succ n ih => rw [pow_succ, cyc5Norm_mul, ih, pow_succ]
      have hnorm : cyc5Norm z = cyc5Norm (Classical.choose h) ^ k := by
        rw [cyc5Norm_of_associated hass, hpow]
      have hle : cyc5Norm (Classical.choose h) ≤ cyc5Norm z := by
        rw [hnorm]
        exact Nat.le_self_pow (by omega) _
      have hp_pos : (0 : ℝ) < (cyc5Norm (Classical.choose h) : ℝ) := by
        exact_mod_cast cyc5Norm_pos hp.ne_zero
      exact Real.log_le_log hp_pos (by exact_mod_cast hle)
    · exact Real.log_nonneg (by exact_mod_cast cyc5Norm_pos hz)

lemma cLambda_pos_iff (z : Cyc5) :
    0 < cLambda z ↔ ∃ p : Cyc5, ∃ k : ℕ, Prime p ∧ 1 ≤ k ∧ Associated z (p ^ k) := by
  classical
  unfold cLambda
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      obtain ⟨k, hp, _, _⟩ := Classical.choose_spec h
      have h5 := five_le_cyc5Norm_of_prime hp
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < cyc5Norm (Classical.choose h)))
  · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun hex => absurd hex h⟩

/-! ### Section 8: Unit-Balancing Reduction to Primary Targets and Bridge to `𝒪_{ℚ(ζ₅)}` -/

/-- Reduction of the target theorem on `NumberField.RingOfIntegers (CyclotomicField 5 ℚ)`
to primary targets in concrete `Cyc5`. -/
theorem main_of_primary_targets
    (hmain : ∃ N0 : ℕ, ∀ z : Cyc5, IsPrimary z → N0 ≤ cyc5Norm z →
      ∃ p q r : Cyc5, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z) :
    ∃ N : ℕ,
      ∀ z : NumberField.RingOfIntegers (CyclotomicField 5 ℚ),
        N ≤ (Algebra.norm ℤ z).natAbs →
        ∃ p q r : NumberField.RingOfIntegers (CyclotomicField 5 ℚ),
          Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  obtain ⟨N0, hN0⟩ := hmain
  refine ⟨max N0 1, fun zR hNR => ?_⟩
  let z : Cyc5 := cyc5Equiv.symm zR
  have hzR : cyc5Equiv z = zR := cyc5Equiv.apply_symm_apply zR
  have hNz : max N0 1 ≤ cyc5Norm z := by
    rw [← natAbs_algebraNorm_cyc5Equiv, hzR]; exact hNR
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, cyc5Norm_zero] at hNz; omega
  let w : Cyc5 := toPrimary z
  have hw_prim : IsPrimary w := isPrimary_toPrimary hz0
  have hzw : Associated z w := toPrimary_associated hz0
  have hNw : N0 ≤ cyc5Norm w := by
    rw [← cyc5Norm_of_associated hzw]; exact le_trans (le_max_left _ _) hNz
  obtain ⟨p, q, r, hp, hq, hr, hpqr⟩ := hN0 w hw_prim hNw
  rcases hzw.symm with ⟨u, hu⟩
  refine ⟨cyc5Equiv (p * (u : Cyc5)), cyc5Equiv (q * (u : Cyc5)), cyc5Equiv (r * (u : Cyc5)),
    ?_, ?_, ?_, ?_⟩
  · exact (MulEquiv.prime_iff cyc5Equiv.toMulEquiv).mpr ((associated_mul_unit_right p (u : Cyc5) u.isUnit).prime_iff.mp hp)
  · exact (MulEquiv.prime_iff cyc5Equiv.toMulEquiv).mpr ((associated_mul_unit_right q (u : Cyc5) u.isUnit).prime_iff.mp hq)
  · exact (MulEquiv.prime_iff cyc5Equiv.toMulEquiv).mpr ((associated_mul_unit_right r (u : Cyc5) u.isUnit).prime_iff.mp hr)
  · rw [← map_add, ← map_add, ← add_mul, ← add_mul, hpqr, hu, hzR]

end Cyc5Mitsui
