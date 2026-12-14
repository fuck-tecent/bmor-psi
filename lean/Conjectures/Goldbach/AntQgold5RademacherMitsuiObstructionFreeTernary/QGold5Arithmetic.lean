import Mathlib

namespace QGold5Mitsui

open scoped BigOperators Classical

abbrev QGold := QuadraticAlgebra ℤ 1 1

/-! ### Section 1: Basic algebraic properties and real embeddings -/

private theorem discr_not_square : ¬ IsSquare (QuadraticAlgebra.discr (1 : ℤ) 1) := by
  rintro ⟨x, hx⟩
  change (1 : ℤ) ^ 2 + 4 * 1 = x * x at hx
  have h1 : x ≤ 2 := by
    by_contra h
    have : 3 ≤ x := by omega
    nlinarith
  have h2 : -2 ≤ x := by
    by_contra h
    have : x ≤ -3 := by omega
    nlinarith
  interval_cases x <;> norm_num at hx

instance instIsDomainQGold : IsDomain QGold :=
  QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square

lemma qgold_norm_eq_zero_iff (z : QGold) : z.norm = 0 ↔ z = 0 := by
  simpa only [mem_nonZeroDivisors_iff_ne_zero, not_iff_not] using
    not_congr (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff (z := z))

lemma qgold_norm_ne_zero {z : QGold} (hz : z ≠ 0) : z.norm ≠ 0 :=
  mt (qgold_norm_eq_zero_iff z).mp hz

lemma qgold_mul_star (z : QGold) : z * star z = (z.norm : QGold) := by
  simpa using (QuadraticAlgebra.algebraMap_norm_eq_mul_star z).symm

lemma qgold_isUnit_iff (z : QGold) : IsUnit z ↔ z.norm.natAbs = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]

def qnorm (z : QGold) : ℕ := z.norm.natAbs

@[simp] lemma qnorm_zero : qnorm 0 = 0 := by simp [qnorm]
@[simp] lemma qnorm_one : qnorm 1 = 1 := by simp [qnorm]
@[simp] lemma qnorm_neg (z : QGold) : qnorm (-z) = qnorm z := by
  simp [qnorm, QuadraticAlgebra.norm_def]

lemma qnorm_mul (x y : QGold) : qnorm (x * y) = qnorm x * qnorm y := by
  simp [qnorm, map_mul, Int.natAbs_mul]

lemma qnorm_pow (x : QGold) (k : ℕ) : qnorm (x ^ k) = qnorm x ^ k := by
  simp [qnorm, map_pow, Int.natAbs_pow]

lemma qnorm_eq_zero_iff (z : QGold) : qnorm z = 0 ↔ z = 0 := by
  simp [qnorm, qgold_norm_eq_zero_iff]

lemma qnorm_pos_iff (z : QGold) : 0 < qnorm z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, qnorm_eq_zero_iff]

lemma qnorm_eq_one_iff (z : QGold) : qnorm z = 1 ↔ IsUnit z :=
  (qgold_isUnit_iff z).symm

lemma qnorm_dvd_of_dvd {a b : QGold} (h : a ∣ b) : qnorm a ∣ qnorm b := by
  rcases h with ⟨c, rfl⟩
  rw [qnorm_mul]
  exact dvd_mul_right _ _

lemma qnorm_eq_of_associated {a b : QGold} (h : Associated a b) : qnorm a = qnorm b := by
  rcases h with ⟨u, rfl⟩
  rw [qnorm_mul, (qnorm_eq_one_iff _).mpr u.isUnit, mul_one]

/-- No element of `QGold` has norm with absolute value 2 or 3 (since 4N = (2a+b)^2 - 5b^2). -/
lemma qnorm_ne_two (z : QGold) : qnorm z ≠ 2 := by
  intro h
  have h1 : z.norm = 2 ∨ z.norm = -2 := by
    have hna : z.norm.natAbs = 2 := h
    rcases Int.natAbs_eq z.norm with heq | heq <;> omega
  have hdef : 4 * z.norm = (2 * z.re + z.im) ^ 2 - 5 * z.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  have key : ∀ t : ZMod 5, t ^ 2 ≠ (3 : ZMod 5) ∧ t ^ 2 ≠ (2 : ZMod 5) := by decide
  rcases h1 with h2 | h2
  · have hmod := congrArg (fun n : ℤ => (n : ZMod 5)) hdef
    rw [h2] at hmod
    push_cast at hmod
    have hsq : ((2 * z.re + z.im : ℤ) : ZMod 5) ^ 2 = 3 := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      have h8 : ((4 * 2 : ℤ) : ZMod 5) = 3 := by decide
      rw [h5, zero_mul, sub_zero] at hmod
      have h8' : (8 : ZMod 5) = 3 := by decide
      rw [show ((2 * z.re + z.im : ℤ) : ZMod 5) = 2 * (z.re : ZMod 5) + (z.im : ZMod 5) by push_cast; rfl]
      rw [← hmod, h8']
    exact (key _).1 hsq
  · have hmod := congrArg (fun n : ℤ => (n : ZMod 5)) hdef
    rw [h2] at hmod
    push_cast at hmod
    have hsq : ((2 * z.re + z.im : ℤ) : ZMod 5) ^ 2 = 2 := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      rw [h5, zero_mul, sub_zero] at hmod
      have h8' : (-8 : ZMod 5) = 2 := by decide
      rw [show ((2 * z.re + z.im : ℤ) : ZMod 5) = 2 * (z.re : ZMod 5) + (z.im : ZMod 5) by push_cast; rfl]
      rw [← hmod, h8']
    exact (key _).2 hsq

lemma qnorm_ne_three (z : QGold) : qnorm z ≠ 3 := by
  intro h
  have h1 : z.norm = 3 ∨ z.norm = -3 := by
    have hna : z.norm.natAbs = 3 := h
    rcases Int.natAbs_eq z.norm with heq | heq <;> omega
  have hdef : 4 * z.norm = (2 * z.re + z.im) ^ 2 - 5 * z.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  have key : ∀ t : ZMod 5, t ^ 2 ≠ (2 : ZMod 5) ∧ t ^ 2 ≠ (3 : ZMod 5) := by decide
  rcases h1 with h3 | h3
  · have hmod := congrArg (fun n : ℤ => (n : ZMod 5)) hdef
    rw [h3] at hmod
    push_cast at hmod
    have hsq : ((2 * z.re + z.im : ℤ) : ZMod 5) ^ 2 = 2 := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      rw [h5, zero_mul, sub_zero] at hmod
      have h12' : (12 : ZMod 5) = 2 := by decide
      rw [show ((2 * z.re + z.im : ℤ) : ZMod 5) = 2 * (z.re : ZMod 5) + (z.im : ZMod 5) by push_cast; rfl]
      rw [← hmod, h12']
    exact (key _).1 hsq
  · have hmod := congrArg (fun n : ℤ => (n : ZMod 5)) hdef
    rw [h3] at hmod
    push_cast at hmod
    have hsq : ((2 * z.re + z.im : ℤ) : ZMod 5) ^ 2 = 3 := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      rw [h5, zero_mul, sub_zero] at hmod
      have h12' : (-12 : ZMod 5) = 3 := by decide
      rw [show ((2 * z.re + z.im : ℤ) : ZMod 5) = 2 * (z.re : ZMod 5) + (z.im : ZMod 5) by push_cast; rfl]
      rw [← hmod, h12']
    exact (key _).2 hsq

lemma four_le_qnorm_of_prime {p : QGold} (hp : Prime p) : 4 ≤ qnorm p := by
  have h0 : qnorm p ≠ 0 := (qnorm_eq_zero_iff p).not.mpr hp.ne_zero
  have h1 : qnorm p ≠ 1 := (qnorm_eq_one_iff p).not.mpr hp.not_isUnit
  have h2 : qnorm p ≠ 2 := qnorm_ne_two p
  have h3 : qnorm p ≠ 3 := qnorm_ne_three p
  omega

/-! ### Section 2: Euclidean division, PID, and UFD structure -/

private lemma int_round_sq (x n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, 4 * (x - q * n) ^ 2 ≤ n ^ 2 := by
  have hpos : ∀ (y m : ℤ), 0 < m → ∃ q : ℤ, 4 * (y - q * m) ^ 2 ≤ m ^ 2 := by
    intro y m hm
    set r := y % m
    have hr0 : 0 ≤ r := Int.emod_nonneg y (ne_of_gt hm)
    have hrm : r < m := Int.emod_lt_of_pos y hm
    have hdiv : m * (y / m) + r = y := Int.mul_ediv_add_emod y m
    by_cases hle : 2 * r ≤ m
    · refine ⟨y / m, ?_⟩
      have hsub : y - (y / m) * m = r := by linarith
      rw [hsub]; nlinarith
    · refine ⟨y / m + 1, ?_⟩
      have hsub : y - (y / m + 1) * m = r - m := by linarith
      rw [hsub]; nlinarith
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rcases hpos x (-n) (by omega) with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have heq : x - -q * n = x - q * -n := by ring
    rw [heq]; nlinarith
  · exact hpos x n hgt

lemma qgold_div_rem (a b : QGold) (hb : b ≠ 0) :
    ∃ q r : QGold, a = b * q + r ∧ qnorm r < qnorm b := by
  set n : ℤ := b.norm
  have hn : n ≠ 0 := qgold_norm_ne_zero hb
  set c : QGold := a * star b
  rcases int_round_sq c.re n hn with ⟨q1, hq1⟩
  rcases int_round_sq c.im n hn with ⟨q2, hq2⟩
  set q : QGold := ⟨q1, q2⟩
  set r : QGold := a - b * q
  refine ⟨q, r, by ring, ?_⟩
  have hrb : r * star b = ⟨c.re - q1 * n, c.im - q2 * n⟩ := by
    have h1 : r * star b = c - (b * star b) * q := by dsimp [r, c]; ring
    rw [h1, qgold_mul_star]
    ext <;> simp <;> ring
  have hnorm_lhs : (r * star b).norm = r.norm * n := by
    rw [map_mul, QuadraticAlgebra.norm_star]
  let X := c.re - q1 * n
  let Y := c.im - q2 * n
  have hnorm_rhs : (r * star b).norm = X ^ 2 + X * Y - Y ^ 2 := by
    rw [hrb]; simp [QuadraticAlgebra.norm_def, X, Y]; ring
  have hn2 : (0 : ℤ) < n ^ 2 := sq_pos_of_ne_zero hn
  have hlt_sq : |r.norm * n| < n ^ 2 := by
    rw [← hnorm_lhs, hnorm_rhs, abs_lt]
    constructor <;> nlinarith only [hq1, hq2, hn2, sq_nonneg (X + Y), sq_nonneg (X - Y),
      sq_nonneg X, sq_nonneg Y]
  have hlt_abs : |r.norm| * |n| < |n| * |n| := by
    rw [← abs_mul, ← sq, sq_abs]; exact hlt_sq
  have hrlt : |r.norm| < |n| := lt_of_mul_lt_mul_right hlt_abs (abs_pos.mpr hn).le
  dsimp [qnorm]
  zify
  simpa [Int.natCast_natAbs] using hrlt

noncomputable instance instEuclideanDomainQGold : EuclideanDomain QGold where
  quotient := fun a b =>
    if hb : b = 0 then 0 else Classical.choose (qgold_div_rem a b hb)
  remainder := fun a b =>
    if hb : b = 0 then a else Classical.choose (Classical.choose_spec (qgold_div_rem a b hb))
  quotient_zero := fun a => by simp
  quotient_mul_add_remainder_eq := fun a b => by
    by_cases hb : b = 0
    · simp [hb]
    · simp only [dif_neg hb]
      exact (Classical.choose_spec (Classical.choose_spec (qgold_div_rem a b hb))).1.symm
  r := fun a b => qnorm a < qnorm b
  r_wellFounded := InvImage.wf qnorm wellFounded_lt
  remainder_lt := fun a b hb => by
    simp only [dif_neg hb]
    exact (Classical.choose_spec (Classical.choose_spec (qgold_div_rem a b hb))).2
  mul_left_not_lt := fun a b hb => by
    show ¬ qnorm (a * b) < qnorm a
    rw [qnorm_mul]
    have hbp : 1 ≤ qnorm b := (qnorm_pos_iff b).mpr hb
    nlinarith

/-! ### Section 3: Golden ratio and the two real embeddings -/

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def phiBar : ℝ := (1 - Real.sqrt 5) / 2

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [sqrt5_pos]

lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [sqrt5_pos]

lemma phi_add_phiBar : phi + phiBar = 1 := by unfold phi phiBar; ring

lemma phi_sub_phiBar : phi - phiBar = Real.sqrt 5 := by unfold phi phiBar; ring

lemma phi_mul_phiBar : phi * phiBar = -1 := by
  unfold phi phiBar
  nlinarith [sqrt5_sq]

lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [sqrt5_sq]

lemma phiBar_sq : phiBar ^ 2 = phiBar + 1 := by
  unfold phiBar
  nlinarith [sqrt5_sq]

lemma phi_pos : 0 < phi := by unfold phi; linarith [sqrt5_pos]
lemma one_lt_phi : 1 < phi := by unfold phi; linarith [sqrt5_gt_two]
lemma phi_lt_two : phi < 2 := by unfold phi; linarith [sqrt5_lt_three]
lemma phiBar_neg : phiBar < 0 := by unfold phiBar; linarith [sqrt5_gt_two]
lemma neg_one_lt_phiBar : -1 < phiBar := by unfold phiBar; linarith [sqrt5_lt_three]
lemma phi_inv : phi⁻¹ = -phiBar := by
  have h := phi_mul_phiBar
  have hp : phi ≠ 0 := phi_pos.ne'
  field_simp [hp]
  linarith

lemma log_phi_pos : 0 < Real.log phi := Real.log_pos one_lt_phi

noncomputable def emb1 (z : QGold) : ℝ := (z.re : ℝ) + (z.im : ℝ) * phi
noncomputable def emb2 (z : QGold) : ℝ := (z.re : ℝ) + (z.im : ℝ) * phiBar

@[simp] lemma emb1_zero : emb1 0 = 0 := by simp [emb1]
@[simp] lemma emb2_zero : emb2 0 = 0 := by simp [emb2]
@[simp] lemma emb1_one : emb1 1 = 1 := by simp [emb1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
@[simp] lemma emb2_one : emb2 1 = 1 := by simp [emb2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma emb1_add (x y : QGold) : emb1 (x + y) = emb1 x + emb1 y := by
  simp only [emb1, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; ring

lemma emb2_add (x y : QGold) : emb2 (x + y) = emb2 x + emb2 y := by
  simp only [emb2, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; ring

lemma emb1_neg (x : QGold) : emb1 (-x) = -emb1 x := by
  simp only [emb1, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, Int.cast_neg]; ring

lemma emb2_neg (x : QGold) : emb2 (-x) = -emb2 x := by
  simp only [emb2, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, Int.cast_neg]; ring

lemma emb1_sub (x y : QGold) : emb1 (x - y) = emb1 x - emb1 y := by
  rw [sub_eq_add_neg, emb1_add, emb1_neg, sub_eq_add_neg]

lemma emb2_sub (x y : QGold) : emb2 (x - y) = emb2 x - emb2 y := by
  rw [sub_eq_add_neg, emb2_add, emb2_neg, sub_eq_add_neg]

lemma emb1_mul (x y : QGold) : emb1 (x * y) = emb1 x * emb1 y := by
  simp only [emb1, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul,
    one_mul]
  linear_combination -(x.im : ℝ) * (y.im : ℝ) * phi_sq

lemma emb2_mul (x y : QGold) : emb2 (x * y) = emb2 x * emb2 y := by
  simp only [emb2, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul,
    one_mul]
  linear_combination -(x.im : ℝ) * (y.im : ℝ) * phiBar_sq

noncomputable def emb1Hom : QGold →+* ℝ where
  toFun := emb1
  map_one' := emb1_one
  map_mul' := emb1_mul
  map_zero' := emb1_zero
  map_add' := emb1_add

noncomputable def emb2Hom : QGold →+* ℝ where
  toFun := emb2
  map_one' := emb2_one
  map_mul' := emb2_mul
  map_zero' := emb2_zero
  map_add' := emb2_add

lemma emb1_pow (x : QGold) (n : ℕ) : emb1 (x ^ n) = emb1 x ^ n :=
  emb1Hom.map_pow x n

lemma emb2_pow (x : QGold) (n : ℕ) : emb2 (x ^ n) = emb2 x ^ n :=
  emb2Hom.map_pow x n

lemma emb1_add_emb2 (z : QGold) : emb1 z + emb2 z = ((2 * z.re + z.im : ℤ) : ℝ) := by
  simp only [emb1, emb2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination (z.im : ℝ) * phi_add_phiBar

lemma emb1_sub_emb2 (z : QGold) : emb1 z - emb2 z = (z.im : ℝ) * Real.sqrt 5 := by
  simp only [emb1, emb2]
  linear_combination (z.im : ℝ) * phi_sub_phiBar

lemma emb1_mul_emb2 (z : QGold) : emb1 z * emb2 z = (z.norm : ℝ) := by
  simp only [emb1, emb2, QuadraticAlgebra.norm_def, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_one, one_mul]
  linear_combination (z.re : ℝ) * (z.im : ℝ) * phi_add_phiBar +
    (z.im : ℝ) ^ 2 * phi_mul_phiBar

lemma emb1_inj : Function.Injective emb1 := by
  intro x y h
  have h0 : emb1 (x - y) = 0 := by rw [emb1_sub, h, sub_self]
  have hn : ((x - y).norm : ℝ) = 0 := by rw [← emb1_mul_emb2, h0, zero_mul]
  have hn' : (x - y).norm = 0 := by exact_mod_cast hn
  exact sub_eq_zero.mp ((qgold_norm_eq_zero_iff (x - y)).mp hn')

lemma emb2_inj : Function.Injective emb2 := by
  intro x y h
  have h0 : emb2 (x - y) = 0 := by rw [emb2_sub, h, sub_self]
  have hn : ((x - y).norm : ℝ) = 0 := by rw [← emb1_mul_emb2, h0, mul_zero]
  have hn' : (x - y).norm = 0 := by exact_mod_cast hn
  exact sub_eq_zero.mp ((qgold_norm_eq_zero_iff (x - y)).mp hn')

lemma emb1_ne_zero {z : QGold} (hz : z ≠ 0) : emb1 z ≠ 0 := by
  intro h; exact hz (emb1_inj (by rw [h, emb1_zero]))

lemma emb2_ne_zero {z : QGold} (hz : z ≠ 0) : emb2 z ≠ 0 := by
  intro h; exact hz (emb2_inj (by rw [h, emb2_zero]))

lemma im_eq_emb_sub (z : QGold) : (z.im : ℝ) = (emb1 z - emb2 z) / Real.sqrt 5 := by
  rw [emb1_sub_emb2, mul_div_cancel_right₀ _ sqrt5_pos.ne']

lemma re_eq_emb_comb (z : QGold) :
    (z.re : ℝ) = (phi * emb2 z - phiBar * emb1 z) / Real.sqrt 5 := by
  have h : phi * emb2 z - phiBar * emb1 z = (z.re : ℝ) * Real.sqrt 5 := by
    simp only [emb1, emb2]
    linear_combination (z.re : ℝ) * phi_sub_phiBar
  rw [h, mul_div_cancel_right₀ _ sqrt5_pos.ne']

/-! ### Section 4: Total positivity and the unit group -/

def IsTP (z : QGold) : Prop := 0 < 2 * z.re + z.im ∧ 0 < z.norm

lemma isTP_iff_emb (z : QGold) : IsTP z ↔ 0 < emb1 z ∧ 0 < emb2 z := by
  constructor
  · rintro ⟨htr, hnm⟩
    have hs : 0 < emb1 z + emb2 z := by rw [emb1_add_emb2]; exact_mod_cast htr
    have hp : 0 < emb1 z * emb2 z := by rw [emb1_mul_emb2]; exact_mod_cast hnm
    constructor
    · by_contra h; push_neg at h
      have h2 : emb2 z ≤ 0 := by nlinarith
      nlinarith
    · by_contra h; push_neg at h
      have h1 : emb1 z ≤ 0 := by nlinarith
      nlinarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : (0 : ℝ) < ((2 * z.re + z.im : ℤ) : ℝ) := by rw [← emb1_add_emb2]; linarith
      exact_mod_cast this
    · have : (0 : ℝ) < (z.norm : ℝ) := by rw [← emb1_mul_emb2]; positivity
      exact_mod_cast this

lemma IsTP.emb1_pos {z : QGold} (h : IsTP z) : 0 < emb1 z := ((isTP_iff_emb z).mp h).1
lemma IsTP.emb2_pos {z : QGold} (h : IsTP z) : 0 < emb2 z := ((isTP_iff_emb z).mp h).2
lemma IsTP.ne_zero {z : QGold} (h : IsTP z) : z ≠ 0 := by
  intro hz; subst hz; exact lt_irrefl 0 h.1

lemma IsTP.norm_eq_qnorm {z : QGold} (h : IsTP z) : (qnorm z : ℝ) = emb1 z * emb2 z := by
  rw [emb1_mul_emb2, qnorm, ← Int.cast_natCast, Int.natAbs_of_nonneg h.2.le]

lemma IsTP.add {x y : QGold} (hx : IsTP x) (hy : IsTP y) : IsTP (x + y) := by
  rw [isTP_iff_emb, emb1_add, emb2_add]
  exact ⟨add_pos hx.emb1_pos hy.emb1_pos, add_pos hx.emb2_pos hy.emb2_pos⟩

lemma IsTP.mul {x y : QGold} (hx : IsTP x) (hy : IsTP y) : IsTP (x * y) := by
  rw [isTP_iff_emb, emb1_mul, emb2_mul]
  exact ⟨mul_pos hx.emb1_pos hy.emb1_pos, mul_pos hx.emb2_pos hy.emb2_pos⟩

lemma isTP_one : IsTP 1 := by
  rw [isTP_iff_emb, emb1_one, emb2_one]; exact ⟨zero_lt_one, zero_lt_one⟩

def u0 : QGold := ⟨0, 1⟩
def epsUnit : QGold := ⟨1, 1⟩

lemma u0_sq : u0 ^ 2 = epsUnit := by
  ext <;> simp [u0, epsUnit, sq]

lemma norm_u0 : u0.norm = -1 := by
  simp [u0, QuadraticAlgebra.norm_def]

lemma norm_epsUnit : epsUnit.norm = 1 := by
  simp [epsUnit, QuadraticAlgebra.norm_def]

lemma isUnit_u0 : IsUnit u0 := (qgold_isUnit_iff u0).mpr (by simp [norm_u0])

lemma isUnit_epsUnit : IsUnit epsUnit := (qgold_isUnit_iff epsUnit).mpr (by simp [norm_epsUnit])

lemma emb1_u0 : emb1 u0 = phi := by simp [emb1, u0]
lemma emb2_u0 : emb2 u0 = phiBar := by simp [emb2, u0]
lemma emb1_epsUnit : emb1 epsUnit = phi ^ 2 := by
  rw [← u0_sq, emb1_pow, emb1_u0]
lemma emb2_epsUnit : emb2 epsUnit = phiBar ^ 2 := by
  rw [← u0_sq, emb2_pow, emb2_u0]
lemma emb2_epsUnit_eq_inv : emb2 epsUnit = (phi ^ 2)⁻¹ := by
  rw [emb2_epsUnit]
  have hp : phi ^ 2 ≠ 0 := pow_ne_zero 2 phi_pos.ne'
  have h1 : phiBar ^ 2 * phi ^ 2 = 1 := by
    calc phiBar ^ 2 * phi ^ 2 = (phi * phiBar) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [phi_mul_phiBar]
      _ = 1 := by norm_num
  exact eq_inv_of_mul_eq_one_left h1

lemma isTP_epsUnit : IsTP epsUnit := by
  rw [isTP_iff_emb, emb1_epsUnit, emb2_epsUnit_eq_inv]
  exact ⟨pow_pos phi_pos 2, inv_pos.mpr (pow_pos phi_pos 2)⟩

noncomputable def u0Zpow (n : ℤ) : QGold := ((isUnit_u0.unit ^ n : QGoldˣ) : QGold)
noncomputable def epsZpow (k : ℤ) : QGold := ((isUnit_epsUnit.unit ^ k : QGoldˣ) : QGold)

lemma isUnit_u0Zpow (n : ℤ) : IsUnit (u0Zpow n) := (isUnit_u0.unit ^ n).isUnit
lemma isUnit_epsZpow (k : ℤ) : IsUnit (epsZpow k) := (isUnit_epsUnit.unit ^ k).isUnit

lemma u0Zpow_zero : u0Zpow 0 = 1 := by simp [u0Zpow]
lemma epsZpow_zero : epsZpow 0 = 1 := by simp [epsZpow]

lemma u0Zpow_one : u0Zpow 1 = u0 := by simp [u0Zpow]
lemma epsZpow_one : epsZpow 1 = epsUnit := by simp [epsZpow]

lemma u0Zpow_add (m n : ℤ) : u0Zpow (m + n) = u0Zpow m * u0Zpow n := by
  simp [u0Zpow, zpow_add]

lemma epsZpow_add (m n : ℤ) : epsZpow (m + n) = epsZpow m * epsZpow n := by
  simp [epsZpow, zpow_add]

lemma epsZpow_eq_u0Zpow (k : ℤ) : epsZpow k = u0Zpow (2 * k) := by
  have hunit : isUnit_epsUnit.unit = isUnit_u0.unit ^ (2 : ℤ) := by
    apply Units.ext
    simp [u0_sq]
  simp only [epsZpow, u0Zpow, hunit, ← zpow_mul]

lemma emb1_u0Zpow (n : ℤ) : emb1 (u0Zpow n) = phi ^ n := by
  change emb1Hom ((isUnit_u0.unit ^ n : QGoldˣ) : QGold) = phi ^ n
  have h1 : ∀ m : ℕ, emb1Hom ((isUnit_u0.unit ^ m : QGoldˣ) : QGold) = phi ^ m := by
    intro m; simp [emb1Hom, emb1_pow, emb1_u0]
  cases n with
  | ofNat m => simpa using h1 m
  | negSucc m =>
    have hmul : emb1Hom ((isUnit_u0.unit ^ (Int.negSucc m) : QGoldˣ) : QGold) *
        emb1Hom ((isUnit_u0.unit ^ (m + 1) : QGoldˣ) : QGold) = 1 := by
      rw [← emb1Hom.map_mul]
      have : ((isUnit_u0.unit ^ (Int.negSucc m) : QGoldˣ) : QGold) *
          ((isUnit_u0.unit ^ (m + 1) : QGoldˣ) : QGold) = 1 := by
        rw [← Units.val_mul]
        have h1u : isUnit_u0.unit ^ (Int.negSucc m) * isUnit_u0.unit ^ (m + 1) = 1 := by
          rw [← zpow_natCast, ← zpow_add, show Int.negSucc m + ((m + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
        rw [h1u, Units.val_one]
      rw [this, emb1Hom.map_one]
    rw [h1 (m + 1)] at hmul
    rw [zpow_negSucc]
    exact eq_inv_of_mul_eq_one_left hmul

lemma emb2_u0Zpow (n : ℤ) : emb2 (u0Zpow n) = phiBar ^ n := by
  change emb2Hom ((isUnit_u0.unit ^ n : QGoldˣ) : QGold) = phiBar ^ n
  have h1 : ∀ m : ℕ, emb2Hom ((isUnit_u0.unit ^ m : QGoldˣ) : QGold) = phiBar ^ m := by
    intro m; simp [emb2Hom, emb2_pow, emb2_u0]
  cases n with
  | ofNat m => simpa using h1 m
  | negSucc m =>
    have hmul : emb2Hom ((isUnit_u0.unit ^ (Int.negSucc m) : QGoldˣ) : QGold) *
        emb2Hom ((isUnit_u0.unit ^ (m + 1) : QGoldˣ) : QGold) = 1 := by
      rw [← emb2Hom.map_mul]
      have : ((isUnit_u0.unit ^ (Int.negSucc m) : QGoldˣ) : QGold) *
          ((isUnit_u0.unit ^ (m + 1) : QGoldˣ) : QGold) = 1 := by
        rw [← Units.val_mul]
        have h1u : isUnit_u0.unit ^ (Int.negSucc m) * isUnit_u0.unit ^ (m + 1) = 1 := by
          rw [← zpow_natCast, ← zpow_add, show Int.negSucc m + ((m + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
        rw [h1u, Units.val_one]
      rw [this, emb2Hom.map_one]
    rw [h1 (m + 1)] at hmul
    rw [zpow_negSucc]
    exact eq_inv_of_mul_eq_one_left hmul

lemma emb1_epsZpow (k : ℤ) : emb1 (epsZpow k) = phi ^ (2 * k) := by
  rw [epsZpow_eq_u0Zpow, emb1_u0Zpow]

lemma emb2_epsZpow (k : ℤ) : emb2 (epsZpow k) = phi ^ (-(2 * k)) := by
  rw [epsZpow_eq_u0Zpow, emb2_u0Zpow]
  have h : phiBar ^ (2 : ℤ) = phi ^ (-2 : ℤ) := by
    rw [zpow_two, zpow_neg, zpow_two]
    have h1 : (phiBar * phiBar) * (phi * phi) = 1 := by
      calc (phiBar * phiBar) * (phi * phi) = (phi * phiBar) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [phi_mul_phiBar]
        _ = 1 := by norm_num
    exact eq_inv_of_mul_eq_one_left h1
  calc phiBar ^ (2 * k) = (phiBar ^ (2 : ℤ)) ^ k := by rw [zpow_mul]
    _ = (phi ^ (-2 : ℤ)) ^ k := by rw [h]
    _ = phi ^ (-(2 * k)) := by rw [← zpow_mul]; congr 1; ring

lemma isTP_epsZpow (k : ℤ) : IsTP (epsZpow k) := by
  rw [isTP_iff_emb, emb1_epsZpow, emb2_epsZpow]
  exact ⟨zpow_pos phi_pos _, zpow_pos phi_pos _⟩

lemma norm_epsZpow (k : ℤ) : (epsZpow k).norm = 1 := by
  have h : ((epsZpow k).norm : ℝ) = 1 := by
    rw [← emb1_mul_emb2, emb1_epsZpow, emb2_epsZpow, ← zpow_add₀ phi_pos.ne', add_neg_cancel,
      zpow_zero]
  exact_mod_cast h

/-- No unit of `QGold` has `1 < emb1 u < phi`. -/
lemma unit_gap_lemma {u : QGold} (hu : IsUnit u) (h1 : 1 < emb1 u) : phi ≤ emb1 u := by
  by_contra hlt
  push_neg at hlt
  have hnorm : |emb1 u * emb2 u| = 1 := by
    rw [emb1_mul_emb2]
    have hna : u.norm.natAbs = 1 := (qgold_isUnit_iff u).mp hu
    have h12 : u.norm = 1 ∨ u.norm = -1 := by
      have := Int.natAbs_eq u.norm; omega
    rcases h12 with h | h <;> simp [h]
  have habs2 : |emb2 u| < 1 := by
    rw [abs_mul, abs_of_pos (by linarith)] at hnorm
    have h2 : |emb2 u| = (emb1 u)⁻¹ := by
      field_simp [(by linarith : emb1 u ≠ 0)] at hnorm ⊢; linarith
    rw [h2]
    exact inv_lt_one_of_one_lt₀ h1
  have him : |(u.im : ℝ)| * Real.sqrt 5 < 3 := by
    have hsub := emb1_sub_emb2 u
    have htri : |emb1 u - emb2 u| < 3 := by
      calc |emb1 u - emb2 u| ≤ |emb1 u| + |emb2 u| := abs_sub _ _
        _ < 2 + 1 := add_lt_add (by rw [abs_of_pos (by linarith)]; linarith [phi_lt_two]) habs2
        _ = 3 := by norm_num
    rw [hsub, abs_mul, abs_of_pos sqrt5_pos] at htri
    exact htri
  have him_le1 : |u.im| ≤ 1 := by
    by_contra h
    push_neg at h
    have h2 : (2 : ℝ) ≤ |(u.im : ℝ)| := by exact_mod_cast (by omega : 2 ≤ |u.im|)
    have : (4 : ℝ) < |(u.im : ℝ)| * Real.sqrt 5 := by nlinarith [sqrt5_gt_two]
    linarith
  have hre_bound : |(u.re : ℝ)| < 4 := by
    have : (u.re : ℝ) = emb1 u - (u.im : ℝ) * phi := by simp [emb1]
    rw [this]
    have himr : |(u.im : ℝ)| ≤ 1 := by exact_mod_cast him_le1
    calc |emb1 u - (u.im : ℝ) * phi| ≤ |emb1 u| + |(u.im : ℝ)| * |phi| := by
          simpa [abs_mul] using abs_sub (emb1 u) ((u.im : ℝ) * phi)
      _ < 2 + 1 * 2 := by
          have ha : |emb1 u| < 2 := by rw [abs_of_pos (by linarith)]; linarith [phi_lt_two]
          have hb : |(u.im : ℝ)| * |phi| ≤ 1 * 2 := by
            rw [abs_of_pos phi_pos]
            nlinarith [phi_lt_two, abs_nonneg (u.im : ℝ)]
          linarith
      _ = 4 := by norm_num
  have hre_le3 : |u.re| ≤ 3 := by
    have : |(u.re : ℝ)| < (4 : ℤ) := by simpa using hre_bound
    have : |u.re| < 4 := by exact_mod_cast this
    omega
  have hcase : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    rcases abs_le.mp him_le1 with ⟨hlo, hhi⟩; omega
  have hrcase : u.re = -3 ∨ u.re = -2 ∨ u.re = -1 ∨ u.re = 0 ∨ u.re = 1 ∨ u.re = 2 ∨ u.re = 3 := by
    rcases abs_le.mp hre_le3 with ⟨hlo, hhi⟩; omega
  have hna : u.norm.natAbs = 1 := (qgold_isUnit_iff u).mp hu
  have hnorm_def : u.norm = u.re ^ 2 + u.re * u.im - u.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  rcases hcase with hi | hi | hi <;> rcases hrcase with hr | hr | hr | hr | hr | hr | hr
  all_goals
    try (rw [hr, hi] at hnorm_def; norm_num at hnorm_def; rw [hnorm_def] at hna; norm_num at hna)
  all_goals
    simp only [emb1, hr, hi, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] at h1 hlt
    nlinarith [one_lt_phi, phi_lt_two]

lemma isUnit_iff_signed_u0Zpow (u : QGold) :
    IsUnit u ↔ ∃ (s : Bool) (n : ℤ), u = (if s then 1 else -1) * u0Zpow n := by
  constructor
  · intro hu
    have hne : emb1 u ≠ 0 := emb1_ne_zero hu.ne_zero
    set s : Bool := decide (0 < emb1 u)
    set v : QGold := (if s then 1 else -1) * u
    have hv_unit : IsUnit v := by
      dsimp [v]; split_ifs
      · simpa using hu
      · exact (isUnit_one.neg).mul hu
    have hv_pos : 0 < emb1 v := by
      dsimp [v, s]; split_ifs with h
      · simp only [decide_eq_true_eq] at h; simpa [emb1_mul] using h
      · simp only [decide_eq_true_eq, not_lt] at h
        have hlt : emb1 u < 0 := lt_of_le_of_ne h hne
        simp [emb1_mul, emb1_neg]; linarith
    set n : ℤ := ⌊Real.log (emb1 v) / Real.log phi⌋
    set w : QGold := v * u0Zpow (-n)
    have hw_unit : IsUnit w := hv_unit.mul (isUnit_u0Zpow (-n))
    have hw_emb1 : emb1 w = emb1 v * phi ^ (-n) := by
      rw [emb1_mul, emb1_u0Zpow]
    have hfloor_le : (n : ℝ) ≤ Real.log (emb1 v) / Real.log phi := Int.floor_le _
    have hlt_floor : Real.log (emb1 v) / Real.log phi < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hlog_ge : (n : ℝ) * Real.log phi ≤ Real.log (emb1 v) :=
      (le_div_iff₀ log_phi_pos).mp hfloor_le
    have hlog_lt : Real.log (emb1 v) < ((n : ℝ) + 1) * Real.log phi :=
      (div_lt_iff₀ log_phi_pos).mp hlt_floor
    have hw_ge1 : 1 ≤ emb1 w := by
      rw [hw_emb1, zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos phi_pos n)]
      have h1 : Real.exp ((n : ℝ) * Real.log phi) ≤ Real.exp (Real.log (emb1 v)) :=
        Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log hv_pos] at h1
      have h2 : phi ^ n = Real.exp ((n : ℝ) * Real.log phi) := by
        rw [← Real.rpow_intCast phi n, Real.rpow_def_of_pos phi_pos, mul_comm]
      linarith
    have hw_lt_phi : emb1 w < phi := by
      rw [hw_emb1, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (zpow_pos phi_pos n)]
      have h1 : Real.exp (Real.log (emb1 v)) < Real.exp (((n : ℝ) + 1) * Real.log phi) :=
        Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log hv_pos] at h1
      have h2 : phi * phi ^ n = Real.exp (((n : ℝ) + 1) * Real.log phi) := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log phi_pos,
          ← Real.rpow_intCast phi n, Real.rpow_def_of_pos phi_pos, mul_comm (n : ℝ), mul_comm]
      linarith
    have hw_eq1 : emb1 w = 1 := by
      by_contra hne1
      have hgt1 : 1 < emb1 w := lt_of_le_of_ne hw_ge1 (Ne.symm hne1)
      linarith [unit_gap_lemma hw_unit hgt1]
    have hw1 : w = 1 := emb1_inj (by rw [hw_eq1, emb1_one])
    refine ⟨s, n, ?_⟩
    have hv_eq : v = u0Zpow n := by
      calc v = v * (u0Zpow (-n) * u0Zpow n) := by
              rw [← u0Zpow_add, neg_add_cancel, u0Zpow_zero, mul_one]
        _ = w * u0Zpow n := by ring
        _ = u0Zpow n := by rw [hw1, one_mul]
    dsimp [v] at hv_eq
    split_ifs at hv_eq ⊢
    · simpa using hv_eq
    · calc u = -(-1 * u) := by ring
        _ = -u0Zpow n := by rw [hv_eq]
        _ = -1 * u0Zpow n := by ring
  · rintro ⟨s, n, rfl⟩
    split_ifs
    · simpa using isUnit_u0Zpow n
    · exact (isUnit_one.neg).mul (isUnit_u0Zpow n)

lemma isTP_unit_iff_exists_epsZpow (u : QGold) :
    (IsTP u ∧ IsUnit u) ↔ ∃ k : ℤ, u = epsZpow k := by
  constructor
  · rintro ⟨htp, hu⟩
    rcases (isUnit_iff_signed_u0Zpow u).mp hu with ⟨s, n, rfl⟩
    have hs : s = true := by
      cases s
      · exfalso
        have h1 := htp.emb1_pos
        simp only [Bool.false_eq_true, ↓reduceIte, emb1_mul, emb1_neg, emb1_one, emb1_u0Zpow] at h1
        have := zpow_pos phi_pos n
        linarith
      · rfl
    subst hs
    simp only [↓reduceIte, one_mul] at htp ⊢
    have h2 := htp.emb2_pos
    rw [emb2_u0Zpow] at h2
    have heven : Even n := by
      rcases Int.even_or_odd n with he | ⟨k, rfl⟩
      · exact he
      · exfalso
        have hneg : phiBar ^ (2 * k + 1) < 0 := by
          rw [zpow_add₀ phiBar_neg.ne, zpow_one, zpow_mul, zpow_two]
          have hpos : 0 < phiBar * phiBar := mul_pos_of_neg_of_neg phiBar_neg phiBar_neg
          exact mul_neg_of_pos_of_neg (zpow_pos hpos k) phiBar_neg
        linarith
    rcases heven with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [epsZpow_eq_u0Zpow, two_mul]
  · rintro ⟨k, rfl⟩
    exact ⟨isTP_epsZpow k, isUnit_epsZpow k⟩

/-! ### Section 5: Primary representatives and unit balancing -/

def IsPrimary (z : QGold) : Prop :=
  IsTP z ∧ emb2 z ≤ emb1 z ∧ emb1 z < phi ^ 4 * emb2 z

lemma IsPrimary.isTP {z : QGold} (h : IsPrimary z) : IsTP z := h.1
lemma IsPrimary.ne_zero {z : QGold} (h : IsPrimary z) : z ≠ 0 := h.1.ne_zero
lemma IsPrimary.emb1_pos {z : QGold} (h : IsPrimary z) : 0 < emb1 z := h.1.emb1_pos
lemma IsPrimary.emb2_pos {z : QGold} (h : IsPrimary z) : 0 < emb2 z := h.1.emb2_pos

lemma exists_unique_epsZpow_isPrimary {z : QGold} (hz : IsTP z) :
    ∃! k : ℤ, IsPrimary (epsZpow k * z) := by
  have h1 : 0 < emb1 z := hz.emb1_pos
  have h2 : 0 < emb2 z := hz.emb2_pos
  have h4log : 0 < 4 * Real.log phi := by positivity [log_phi_pos]
  let r : ℝ := Real.log (emb1 z / emb2 z) / (4 * Real.log phi)
  let k0 : ℤ := -⌊r⌋
  have hchar : ∀ k : ℤ, IsPrimary (epsZpow k * z) ↔ k = k0 := by
    intro k
    have htp : IsTP (epsZpow k * z) := (isTP_epsZpow k).mul hz
    have he1 : emb1 (epsZpow k * z) = phi ^ (2 * k) * emb1 z := by
      rw [emb1_mul, emb1_epsZpow]
    have he2 : emb2 (epsZpow k * z) = phi ^ (-(2 * k)) * emb2 z := by
      rw [emb2_mul, emb2_epsZpow]
    have hratio : emb1 (epsZpow k * z) / emb2 (epsZpow k * z) =
        phi ^ (4 * k) * (emb1 z / emb2 z) := by
      rw [he1, he2]
      have hne : phi ^ (-(2 * k)) ≠ 0 := (zpow_pos phi_pos _).ne'
      have hne2 : emb2 z ≠ 0 := h2.ne'
      rw [mul_div_mul_comm, ← zpow_sub₀ phi_pos.ne']
      congr 2; ring
    have hlog_ratio : Real.log (emb1 (epsZpow k * z) / emb2 (epsZpow k * z)) =
        (4 * (k : ℝ)) * Real.log phi + Real.log (emb1 z / emb2 z) := by
      rw [hratio, Real.log_mul (zpow_pos phi_pos _).ne' (div_pos h1 h2).ne',
        ← Real.rpow_intCast phi (4 * k), Real.log_rpow phi_pos]
      push_cast; ring
    constructor
    · rintro ⟨_, hle, hlt⟩
      have hr1 : 1 ≤ emb1 (epsZpow k * z) / emb2 (epsZpow k * z) :=
        (one_le_div htp.emb2_pos).mpr hle
      have hr2 : emb1 (epsZpow k * z) / emb2 (epsZpow k * z) < phi ^ 4 :=
        (div_lt_iff₀ htp.emb2_pos).mpr hlt
      have hl1 : 0 ≤ Real.log (emb1 (epsZpow k * z) / emb2 (epsZpow k * z)) :=
        Real.log_nonneg hr1
      have hl2 : Real.log (emb1 (epsZpow k * z) / emb2 (epsZpow k * z)) < 4 * Real.log phi := by
        have := Real.log_lt_log (div_pos htp.emb1_pos htp.emb2_pos) hr2
        rwa [Real.log_pow] at this
      rw [hlog_ratio] at hl1 hl2
      have hfl1 : (-k : ℤ) ≤ ⌊r⌋ := by
        rw [Int.le_floor]
        dsimp [r]
        rw [le_div_iff₀ h4log]
        push_cast; linarith
      have hfl2 : ⌊r⌋ < (-k : ℤ) + 1 := by
        have : r < ((-k : ℤ) : ℝ) + 1 := by
          dsimp [r]
          rw [div_lt_iff₀ h4log]
          push_cast; linarith
        exact Int.floor_lt.mpr (by exact_mod_cast this)
      dsimp [k0]; omega
    · intro hk
      subst hk
      refine ⟨htp, ?_, ?_⟩
      · have hle : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
        have hl1 : 0 ≤ Real.log (emb1 (epsZpow k0 * z) / emb2 (epsZpow k0 * z)) := by
          rw [hlog_ratio]
          dsimp [k0, r] at hle ⊢
          have := (le_div_iff₀ h4log).mp hle
          push_cast; linarith
        have hr1 : 1 ≤ emb1 (epsZpow k0 * z) / emb2 (epsZpow k0 * z) := by
          have := Real.exp_le_exp.mpr hl1
          rwa [Real.exp_zero, Real.exp_log (div_pos htp.emb1_pos htp.emb2_pos)] at this
        exact (one_le_div htp.emb2_pos).mp hr1
      · have hlt : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
        have hl2 : Real.log (emb1 (epsZpow k0 * z) / emb2 (epsZpow k0 * z)) < 4 * Real.log phi := by
          rw [hlog_ratio]
          dsimp [k0, r] at hlt ⊢
          have := (div_lt_iff₀ h4log).mp hlt
          push_cast; linarith
        have hr2 : emb1 (epsZpow k0 * z) / emb2 (epsZpow k0 * z) < phi ^ 4 := by
          have := Real.exp_lt_exp.mpr hl2
          rw [Real.exp_log (div_pos htp.emb1_pos htp.emb2_pos)] at this
          have hp4 : Real.exp (4 * Real.log phi) = phi ^ 4 := by
            have h4 : (4 : ℝ) * Real.log phi = Real.log (phi ^ 4) := by
              rw [Real.log_pow]; norm_num
            rw [h4, Real.exp_log (pow_pos phi_pos 4)]
          linarith
        exact (div_lt_iff₀ htp.emb2_pos).mp hr2
  exact ⟨k0, (hchar k0).mpr rfl, fun k hk => (hchar k).mp hk⟩

lemma exists_unique_primary_associate {z : QGold} (hz : z ≠ 0) :
    ∃! w : QGold, IsPrimary w ∧ Associated w z := by
  have h1ne : emb1 z ≠ 0 := emb1_ne_zero hz
  have h2ne : emb2 z ≠ 0 := emb2_ne_zero hz
  have hex_tp2 : ∃ u : QGold, IsUnit u ∧ IsTP (u * z) := by
    rcases lt_or_gt_of_ne h1ne with h1 | h1 <;> rcases lt_or_gt_of_ne h2ne with h2 | h2
    · refine ⟨-1, isUnit_one.neg, ?_⟩
      rw [isTP_iff_emb, emb1_mul, emb2_mul, emb1_neg, emb2_neg, emb1_one, emb2_one]
      exact ⟨by linarith, by linarith⟩
    · refine ⟨-u0, isUnit_u0.neg, ?_⟩
      rw [isTP_iff_emb, emb1_mul, emb2_mul, emb1_neg, emb2_neg, emb1_u0, emb2_u0]
      exact ⟨by nlinarith [phi_pos], by nlinarith [phiBar_neg]⟩
    · refine ⟨u0, isUnit_u0, ?_⟩
      rw [isTP_iff_emb, emb1_mul, emb2_mul, emb1_u0, emb2_u0]
      exact ⟨mul_pos phi_pos h1, mul_pos_of_neg_of_neg phiBar_neg h2⟩
    · exact ⟨1, isUnit_one, by rw [one_mul, isTP_iff_emb]; exact ⟨h1, h2⟩⟩
  rcases hex_tp2 with ⟨u, hu, htp⟩
  rcases exists_unique_epsZpow_isPrimary htp with ⟨k, hk, _⟩
  have hu' : IsUnit (epsZpow k * u) := (isUnit_epsZpow k).mul hu
  have hass_z : Associated (epsZpow k * (u * z)) z := by
    refine ⟨hu'.unit⁻¹, ?_⟩
    have hmul1 : ((hu'.unit : QGold) * (hu'.unit⁻¹ : QGoldˣ)) = 1 := by
      exact_mod_cast hu'.unit.mul_inv
    calc epsZpow k * (u * z) * (hu'.unit⁻¹ : QGoldˣ)
        = (epsZpow k * u) * (hu'.unit⁻¹ : QGoldˣ) * z := by ring
      _ = ((hu'.unit : QGold) * (hu'.unit⁻¹ : QGoldˣ)) * z := rfl
      _ = 1 * z := by rw [hmul1]
      _ = z := one_mul z
  refine ⟨epsZpow k * (u * z), ⟨hk, hass_z⟩, ?_⟩
  rintro w ⟨hw_prim, hw_assoc⟩
  have hassoc : Associated w (epsZpow k * (u * z)) := hw_assoc.trans hass_z.symm
  rcases hassoc with ⟨v, hv⟩
  have hv_tp : IsTP (v : QGold) := by
    rw [isTP_iff_emb]
    have he1 : emb1 w * emb1 (v : QGold) = emb1 (epsZpow k * (u * z)) := by
      rw [← emb1_mul, hv]
    have he2 : emb2 w * emb2 (v : QGold) = emb2 (epsZpow k * (u * z)) := by
      rw [← emb2_mul, hv]
    exact ⟨by nlinarith [hw_prim.emb1_pos, hk.emb1_pos],
           by nlinarith [hw_prim.emb2_pos, hk.emb2_pos]⟩
  rcases (isTP_unit_iff_exists_epsZpow (v : QGold)).mp ⟨hv_tp, v.isUnit⟩ with ⟨m, hm⟩
  have hprim_m : IsPrimary (epsZpow m * w) := by
    rw [mul_comm, ← hm, hv]; exact hk
  have hprim_0 : IsPrimary (epsZpow 0 * w) := by
    rw [epsZpow_zero, one_mul]; exact hw_prim
  have hm0 : m = 0 := (exists_unique_epsZpow_isPrimary hw_prim.isTP).unique hprim_m hprim_0
  subst hm0
  rw [epsZpow_zero] at hm
  rw [← hv, hm, mul_one]

noncomputable def toPrimary (z : QGold) : QGold :=
  if hz : z = 0 then 0 else Classical.choose (exists_unique_primary_associate hz)

@[simp] lemma toPrimary_zero : toPrimary 0 = 0 := by simp [toPrimary]

lemma toPrimary_isPrimary {z : QGold} (hz : z ≠ 0) : IsPrimary (toPrimary z) := by
  simp only [toPrimary, dif_neg hz]
  exact (Classical.choose_spec (exists_unique_primary_associate hz)).1.1

lemma toPrimary_associated (z : QGold) : Associated (toPrimary z) z := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [toPrimary, dif_neg hz]
    exact (Classical.choose_spec (exists_unique_primary_associate hz)).1.2

lemma toPrimary_eq_of_isPrimary {z : QGold} (hz : IsPrimary z) : toPrimary z = z := by
  have hne : z ≠ 0 := hz.ne_zero
  exact (exists_unique_primary_associate hne).unique
    ⟨toPrimary_isPrimary hne, toPrimary_associated z⟩ ⟨hz, Associated.refl z⟩

lemma toPrimary_eq_iff_associated {x y : QGold} :
    toPrimary x = toPrimary y ↔ Associated x y := by
  constructor
  · intro h
    exact (toPrimary_associated x).symm.trans (h ▸ toPrimary_associated y)
  · intro h
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        rcases h with ⟨u, hu⟩; simpa using hu.symm
      subst hy; rfl
    · have hy : y ≠ 0 := fun h0 => hx (by
        rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
      exact (exists_unique_primary_associate hx).unique
        ⟨toPrimary_isPrimary hx, toPrimary_associated x⟩
        ⟨toPrimary_isPrimary hy, (toPrimary_associated y).trans h.symm⟩

lemma qnorm_toPrimary (z : QGold) : qnorm (toPrimary z) = qnorm z :=
  qnorm_eq_of_associated (toPrimary_associated z)

lemma isPrimary_one : IsPrimary 1 := by
  refine ⟨isTP_one, by rw [emb1_one, emb2_one], ?_⟩
  rw [emb1_one, emb2_one, mul_one]
  exact one_lt_pow₀ one_lt_phi (by norm_num)

@[simp] lemma toPrimary_one : toPrimary 1 = 1 := toPrimary_eq_of_isPrimary isPrimary_one

lemma toPrimary_mul (x y : QGold) : toPrimary (x * y) = toPrimary (toPrimary x * toPrimary y) := by
  rw [toPrimary_eq_iff_associated]
  exact ((toPrimary_associated x).mul_mul (toPrimary_associated y)).symm

/-! ### Section 6: Geometric bounds for primary elements and finiteness of norm balls -/

lemma IsPrimary.emb_bounds {z : QGold} (hz : IsPrimary z) :
    Real.sqrt (qnorm z : ℝ) / phi ^ 2 < emb2 z ∧
    emb2 z ≤ Real.sqrt (qnorm z : ℝ) ∧
    Real.sqrt (qnorm z : ℝ) ≤ emb1 z ∧
    emb1 z < phi ^ 2 * Real.sqrt (qnorm z : ℝ) := by
  have h1 : 0 < emb1 z := hz.emb1_pos
  have h2 : 0 < emb2 z := hz.emb2_pos
  have hprod : emb1 z * emb2 z = (qnorm z : ℝ) := hz.isTP.norm_eq_qnorm.symm
  have hsq : Real.sqrt (qnorm z : ℝ) ^ 2 = emb1 z * emb2 z := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), hprod]
  have hp2 : 0 < phi ^ 2 := pow_pos phi_pos 2
  have hsr_nn : 0 ≤ Real.sqrt (qnorm z : ℝ) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hp2]
    have hlt2 : (Real.sqrt (qnorm z : ℝ)) ^ 2 < (emb2 z * phi ^ 2) ^ 2 := by
      rw [hsq]
      calc emb1 z * emb2 z < (phi ^ 4 * emb2 z) * emb2 z := by nlinarith [hz.2.2]
        _ = (emb2 z * phi ^ 2) ^ 2 := by ring
    nlinarith [mul_pos h2 hp2]
  · have : (emb2 z) ^ 2 ≤ (Real.sqrt (qnorm z : ℝ)) ^ 2 := by
      rw [hsq]; nlinarith [hz.2.1]
    nlinarith
  · have : (Real.sqrt (qnorm z : ℝ)) ^ 2 ≤ (emb1 z) ^ 2 := by
      rw [hsq]; nlinarith [hz.2.1]
    nlinarith
  · have hlt2 : (emb1 z) ^ 2 < (phi ^ 2 * Real.sqrt (qnorm z : ℝ)) ^ 2 := by
      rw [mul_pow, hsq]
      calc (emb1 z) ^ 2 = emb1 z * emb1 z := sq _
        _ < emb1 z * (phi ^ 4 * emb2 z) := by nlinarith [hz.2.2]
        _ = (phi ^ 2) ^ 2 * (emb1 z * emb2 z) := by ring
    nlinarith [mul_nonneg hp2.le hsr_nn]

lemma IsPrimary.coord_bounds {z : QGold} (hz : IsPrimary z) :
    |(z.re : ℝ)| ≤ 4 * Real.sqrt (qnorm z : ℝ) ∧
    |(z.im : ℝ)| ≤ 4 * Real.sqrt (qnorm z : ℝ) := by
  obtain ⟨_, h2le, _, h1lt⟩ := hz.emb_bounds
  have h1 : 0 < emb1 z := hz.emb1_pos
  have h2 : 0 < emb2 z := hz.emb2_pos
  have hsr : 0 ≤ Real.sqrt (qnorm z : ℝ) := Real.sqrt_nonneg _
  have hp2 : phi ^ 2 < 4 := by nlinarith [phi_lt_two, phi_pos]
  have he1_le : emb1 z ≤ 4 * Real.sqrt (qnorm z : ℝ) := by nlinarith
  constructor
  · rw [re_eq_emb_comb, abs_div, abs_of_pos sqrt5_pos]
    have hnum : |phi * emb2 z - phiBar * emb1 z| ≤ 2 * emb2 z + 1 * emb1 z := by
      calc |phi * emb2 z - phiBar * emb1 z|
          ≤ |phi * emb2 z| + |phiBar * emb1 z| := abs_sub _ _
        _ = phi * emb2 z + (-phiBar) * emb1 z := by
            rw [abs_mul, abs_mul, abs_of_pos phi_pos, abs_of_pos h2,
              abs_of_neg phiBar_neg, abs_of_pos h1]
        _ ≤ 2 * emb2 z + 1 * emb1 z := by
            nlinarith [phi_lt_two, neg_one_lt_phiBar]
    rw [div_le_iff₀ sqrt5_pos]
    nlinarith [sqrt5_gt_two]
  · rw [im_eq_emb_sub, abs_div, abs_of_pos sqrt5_pos, div_le_iff₀ sqrt5_pos]
    have hnum : |emb1 z - emb2 z| ≤ emb1 z := by
      rw [abs_of_nonneg (by linarith [hz.2.1])]; linarith
    nlinarith [sqrt5_gt_two]

noncomputable def qPrimaryBox (X : ℕ) : Finset QGold :=
  let B : ℤ := 4 * (Nat.sqrt X + 1)
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).image (fun p => (⟨p.1, p.2⟩ : QGold))

noncomputable def qPrimaryBall (X : ℕ) : Finset QGold :=
  (qPrimaryBox X).filter (fun z => IsPrimary z ∧ qnorm z ≤ X)

lemma mem_qPrimaryBall {X : ℕ} {z : QGold} :
    z ∈ qPrimaryBall X ↔ IsPrimary z ∧ qnorm z ≤ X := by
  simp only [qPrimaryBall, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hprim, hle⟩
  obtain ⟨hre, him⟩ := hprim.coord_bounds
  have hsr_le : Real.sqrt (qnorm z : ℝ) ≤ (Nat.sqrt X + 1 : ℝ) := by
    have h1 : (qnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
    have h2 : (X : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' X
    have h3 : Real.sqrt (qnorm z : ℝ) ≤ Real.sqrt (((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (h1.trans h2.le)
    rw [Real.sqrt_sq (by positivity)] at h3
    simpa using h3
  set B : ℤ := 4 * (Nat.sqrt X + 1)
  have hreB : |z.re| ≤ B := by
    have : |(z.re : ℝ)| ≤ (B : ℝ) := by
      dsimp [B]; push_cast; linarith
    exact_mod_cast this
  have himB : |z.im| ≤ B := by
    have : |(z.im : ℝ)| ≤ (B : ℝ) := by
      dsimp [B]; push_cast; linarith
    exact_mod_cast this
  rcases abs_le.mp hreB with ⟨hre1, hre2⟩
  rcases abs_le.mp himB with ⟨him1, him2⟩
  simp only [qPrimaryBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨z.re, z.im, ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩, by ext <;> rfl⟩

noncomputable def qPrimaryPrimes (X : ℕ) : Finset QGold :=
  (qPrimaryBall X).filter (fun p => Prime p)

lemma mem_qPrimaryPrimes {X : ℕ} {p : QGold} :
    p ∈ qPrimaryPrimes X ↔ IsPrimary p ∧ Prime p ∧ qnorm p ≤ X := by
  simp only [qPrimaryPrimes, Finset.mem_filter, mem_qPrimaryBall]
  tauto

noncomputable def qDivisors (z : QGold) : Finset QGold :=
  (qPrimaryBall (qnorm z)).filter (fun d => d ∣ z)

lemma mem_qDivisors {z d : QGold} (hz : z ≠ 0) :
    d ∈ qDivisors z ↔ IsPrimary d ∧ d ∣ z := by
  simp only [qDivisors, Finset.mem_filter, mem_qPrimaryBall]
  constructor
  · rintro ⟨⟨hp, _⟩, hd⟩; exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩
    refine ⟨⟨hp, ?_⟩, hd⟩
    exact Nat.le_of_dvd ((qnorm_pos_iff z).mpr hz) (qnorm_dvd_of_dvd hd)

/-! ### Section 7: Möbius and von Mangoldt functions on `QGold` -/

noncomputable def qPrimeDivisors (z : QGold) : Finset QGold :=
  (qDivisors z).filter (fun p => Prime p)

lemma mem_qPrimeDivisors {z p : QGold} (hz : z ≠ 0) :
    p ∈ qPrimeDivisors z ↔ IsPrimary p ∧ Prime p ∧ p ∣ z := by
  simp only [qPrimeDivisors, Finset.mem_filter, mem_qDivisors hz]
  tauto

noncomputable def qMu (z : QGold) : ℤ :=
  if z = 0 then 0
  else if Squarefree z then (-1 : ℤ) ^ (qPrimeDivisors z).card
  else 0

noncomputable def qLambda (z : QGold) : ℝ :=
  if h : ∃ (p : QGold) (k : ℕ), IsPrimary p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) z then
    Real.log (qnorm (Classical.choose h) : ℝ)
  else 0

lemma qMu_zero : qMu 0 = 0 := by simp [qMu]

lemma qMu_one : qMu 1 = 1 := by
  have hemp : qPrimeDivisors 1 = ∅ := by
    ext p
    simp only [mem_qPrimeDivisors one_ne_zero, Finset.notMem_empty, iff_false]
    rintro ⟨_, hp, hd⟩
    exact hp.not_isUnit (isUnit_of_dvd_one hd)
  simp [qMu, squarefree_one, hemp]

lemma qPrimeDivisors_of_associated {x y : QGold} (h : Associated x y) :
    qPrimeDivisors x = qPrimeDivisors y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by rcases h with ⟨u, hu⟩; simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun h0 => hx (by
      rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
    ext p
    simp only [mem_qPrimeDivisors hx, mem_qPrimeDivisors hy, h.dvd_iff_dvd_right]

lemma qMu_of_associated {x y : QGold} (h : Associated x y) : qMu x = qMu y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by rcases h with ⟨u, hu⟩; simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun h0 => hx (by
      rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
    simp only [qMu, ite_eq_right_iff, h.squarefree_iff, qPrimeDivisors_of_associated h]
    split_ifs <;> simp [hx, hy]

lemma qMu_abs_le_one (z : QGold) : |qMu z| ≤ 1 := by
  unfold qMu
  split_ifs <;> simp

lemma associated_of_prime_dvd_prime {p q : QGold} (hp : Prime p) (hq : Prime q) (h : p ∣ q) :
    Associated p q := by
  rcases h with ⟨c, rfl⟩
  have hc : IsUnit c := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
  exact ⟨hc.unit, rfl⟩

lemma associated_pow_of_associated {a b : QGold} (h : Associated a b) (k : ℕ) :
    Associated (a ^ k) (b ^ k) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u ^ k, by rw [mul_pow]; rfl⟩

lemma qLambda_nonneg (z : QGold) : 0 ≤ qLambda z := by
  unfold qLambda
  split_ifs with h
  · rcases Classical.choose_spec h with ⟨k, _, hp, _, _⟩
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ qnorm _ by
      have := four_le_qnorm_of_prime hp; omega))
  · exact le_rfl

lemma qLambda_of_associated {x y : QGold} (h : Associated x y) : qLambda x = qLambda y := by
  unfold qLambda
  have hiff : (∃ (p : QGold) (k : ℕ), IsPrimary p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) x) ↔
      (∃ (p : QGold) (k : ℕ), IsPrimary p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) y) := by
    constructor
    · rintro ⟨p, k, hp1, hp2, hk, ha⟩; exact ⟨p, k, hp1, hp2, hk, ha.trans h⟩
    · rintro ⟨p, k, hp1, hp2, hk, ha⟩; exact ⟨p, k, hp1, hp2, hk, ha.trans h.symm⟩
  by_cases hx : ∃ (p : QGold) (k : ℕ), IsPrimary p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) x
  · have hy := hiff.mp hx
    rw [dite_cond_eq_true (eq_true hx), dite_cond_eq_true (eq_true hy)]
    set p1 := Classical.choose hx
    set p2 := Classical.choose hy
    rcases Classical.choose_spec hx with ⟨k1, h1prim, h1p, hk1, ha1⟩
    rcases Classical.choose_spec hy with ⟨k2, h2prim, h2p, hk2, ha2⟩
    have ha12 : Associated (p1 ^ k1) (p2 ^ k2) := (ha1.trans h).trans ha2.symm
    have hdvd : p1 ∣ p2 ^ k2 :=
      (dvd_pow_self p1 (by omega)).trans ha12.dvd
    have hp1p2 : p1 ∣ p2 := h1p.dvd_of_dvd_pow hdvd
    have hass : Associated p1 p2 := associated_of_prime_dvd_prime h1p h2p hp1p2
    rw [qnorm_eq_of_associated hass]
  · rw [dite_cond_eq_false (eq_false hx), dite_cond_eq_false (eq_false (mt hiff.mpr hx))]

lemma qLambda_prime {p : QGold} (hp : Prime p) : qLambda p = Real.log (qnorm p : ℝ) := by
  have hne : p ≠ 0 := hp.ne_zero
  have h1 : qLambda p = qLambda (toPrimary p) := qLambda_of_associated (toPrimary_associated p).symm
  rw [h1]
  set q := toPrimary p
  have hqp : Prime q := (toPrimary_associated p).prime_iff.mpr hp
  have hqprim : IsPrimary q := toPrimary_isPrimary hne
  have hex : ∃ (r : QGold) (k : ℕ), IsPrimary r ∧ Prime r ∧ 1 ≤ k ∧ Associated (r ^ k) q :=
    ⟨q, 1, hqprim, hqp, le_rfl, by simp⟩
  unfold qLambda
  rw [dite_cond_eq_true (eq_true hex)]
  set r := Classical.choose hex
  rcases Classical.choose_spec hex with ⟨k, _, hrp, hk, ha⟩
  have hdvd : r ∣ q := (dvd_pow_self r (by omega)).trans ha.dvd
  have hass : Associated r q := associated_of_prime_dvd_prime hrp hqp hdvd
  rw [qnorm_eq_of_associated hass, qnorm_toPrimary]

lemma qLambda_prime_pow {p : QGold} (hp : Prime p) {k : ℕ} (hk : 1 ≤ k) :
    qLambda (p ^ k) = Real.log (qnorm p : ℝ) := by
  have hne : p ≠ 0 := hp.ne_zero
  set q := toPrimary p
  have hqp : Prime q := (toPrimary_associated p).prime_iff.mpr hp
  have hqprim : IsPrimary q := toPrimary_isPrimary hne
  have haq : Associated (q ^ k) (p ^ k) := associated_pow_of_associated (toPrimary_associated p) k
  have hex : ∃ (r : QGold) (j : ℕ), IsPrimary r ∧ Prime r ∧ 1 ≤ j ∧ Associated (r ^ j) (p ^ k) :=
    ⟨q, k, hqprim, hqp, hk, haq⟩
  unfold qLambda
  rw [dite_cond_eq_true (eq_true hex)]
  set r := Classical.choose hex
  rcases Classical.choose_spec hex with ⟨j, _, hrp, hj, ha⟩
  have hdvd : r ∣ p ^ k := (dvd_pow_self r (by omega)).trans ha.dvd
  have hrp_dvd : r ∣ p := hrp.dvd_of_dvd_pow hdvd
  have hass : Associated r p := associated_of_prime_dvd_prime hrp hp hrp_dvd
  rw [qnorm_eq_of_associated hass]

lemma qLambda_le_log_qnorm {z : QGold} (hz : z ≠ 0) :
    qLambda z ≤ Real.log (qnorm z : ℝ) := by
  unfold qLambda
  split_ifs with h
  · rcases Classical.choose_spec h with ⟨k, _, hp, hk, ha⟩
    set p := Classical.choose h
    have hp_pos : (0 : ℝ) < (qnorm p : ℝ) := by
      exact_mod_cast (qnorm_pos_iff p).mpr hp.ne_zero
    have hle : qnorm p ≤ qnorm z := by
      rw [← qnorm_eq_of_associated ha, qnorm_pow]
      exact Nat.le_self_pow (by omega) _
    exact Real.log_le_log hp_pos (by exact_mod_cast hle)
  · exact Real.log_nonneg (by exact_mod_cast (qnorm_pos_iff z).mpr hz)

/-! ### Section 8: Reduction of the main theorem to balanced (primary) targets -/

lemma main_of_primary_targets
    (hmain : ∃ N : ℕ, ∀ z : QGold, IsPrimary z → N ≤ qnorm z →
      ∃ p q r : QGold, Prime p ∧ Prime q ∧ Prime r ∧
        IsTP p ∧ IsTP q ∧ IsTP r ∧ p + q + r = z) :
    ∃ N : ℕ, ∀ z : QGold,
      0 < 2 * z.re + z.im → 0 < QuadraticAlgebra.norm z →
      (N : ℤ) ≤ QuadraticAlgebra.norm z →
      ∃ p q r : QGold,
        Prime p ∧ Prime q ∧ Prime r ∧
        0 < 2 * p.re + p.im ∧ 0 < QuadraticAlgebra.norm p ∧
        0 < 2 * q.re + q.im ∧ 0 < QuadraticAlgebra.norm q ∧
        0 < 2 * r.re + r.im ∧ 0 < QuadraticAlgebra.norm r ∧
        p + q + r = z := by
  rcases hmain with ⟨N, hN⟩
  refine ⟨N, fun z htr hnm hge => ?_⟩
  have htp : IsTP z := ⟨htr, hnm⟩
  rcases exists_unique_epsZpow_isPrimary htp with ⟨k, hk, _⟩
  set w : QGold := epsZpow k * z
  have hw_norm : qnorm w = qnorm z := by
    rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow k), one_mul]
  have hNle : N ≤ qnorm w := by
    rw [hw_norm, qnorm]
    have : (N : ℤ) ≤ (z.norm.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg hnm.le]; exact hge
    exact_mod_cast this
  rcases hN w hk hNle with ⟨p, q, r, hp, hq, hr, hptp, hqtp, hrtp, hsum⟩
  set u : QGold := epsZpow (-k)
  have hu : IsUnit u := isUnit_epsZpow (-k)
  have hutp : IsTP u := isTP_epsZpow (-k)
  refine ⟨u * p, u * q, u * r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Associated.symm ⟨hu.unit, by rw [mul_comm]; rfl⟩).prime_iff.mpr hp
  · exact (Associated.symm ⟨hu.unit, by rw [mul_comm]; rfl⟩).prime_iff.mpr hq
  · exact (Associated.symm ⟨hu.unit, by rw [mul_comm]; rfl⟩).prime_iff.mpr hr
  · exact (hutp.mul hptp).1
  · exact (hutp.mul hptp).2
  · exact (hutp.mul hqtp).1
  · exact (hutp.mul hqtp).2
  · exact (hutp.mul hrtp).1
  · exact (hutp.mul hrtp).2
  · calc u * p + u * q + u * r = u * (p + q + r) := by ring
      _ = epsZpow (-k) * (epsZpow k * z) := by rw [hsum]
      _ = (epsZpow (-k) * epsZpow k) * z := by ring
      _ = epsZpow (-k + k) * z := by rw [← epsZpow_add]
      _ = z := by rw [neg_add_cancel, epsZpow_zero, one_mul]

end QGold5Mitsui
