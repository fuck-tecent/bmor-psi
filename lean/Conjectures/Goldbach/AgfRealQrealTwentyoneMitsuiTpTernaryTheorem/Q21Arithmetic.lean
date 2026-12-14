import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Euclid

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui
open scoped BigOperators Classical

lemma sqrt21_pos : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt21_sq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)

lemma sqrt21_gt : (9 / 2 : ℝ) < Real.sqrt 21 := by
  have : (9 / 2 : ℝ) ^ 2 < Real.sqrt 21 ^ 2 := by rw [sqrt21_sq]; norm_num
  nlinarith [sqrt21_pos]

lemma sqrt21_lt : Real.sqrt 21 < 23 / 5 := by
  have : Real.sqrt 21 ^ 2 < (23 / 5 : ℝ) ^ 2 := by rw [sqrt21_sq]; norm_num
  nlinarith [sqrt21_pos]

lemma one_lt_sqrt21 : (1 : ℝ) < Real.sqrt 21 := by linarith [sqrt21_gt]

lemma sqrt21_lt_five : Real.sqrt 21 < 5 := by linarith [sqrt21_lt]

noncomputable def etaR : ℝ := (5 + Real.sqrt 21) / 2
lemma etaR_pos : 0 < etaR := by unfold etaR; linarith [sqrt21_pos]
lemma one_lt_etaR : 1 < etaR := by unfold etaR; linarith [sqrt21_pos]
lemma three_lt_etaR : 3 < etaR := by unfold etaR; linarith [sqrt21_gt]
lemma four_lt_etaR : 4 < etaR := by unfold etaR; linarith [sqrt21_gt]
lemma etaR_lt_five : etaR < 5 := by unfold etaR; linarith [sqrt21_lt]

lemma etaR_inv : etaR⁻¹ = (5 - Real.sqrt 21) / 2 := by
  apply inv_eq_of_mul_eq_one_right
  unfold etaR
  linear_combination (-1 / 4) * sqrt21_sq

lemma etaR_sq : etaR ^ 2 = 5 * etaR - 1 := by
  unfold etaR
  linear_combination (1 / 4) * sqrt21_sq

lemma etaR_add_inv : etaR + etaR⁻¹ = 5 := by rw [etaR_inv]; unfold etaR; ring
lemma etaR_sub_inv : etaR - etaR⁻¹ = Real.sqrt 21 := by rw [etaR_inv]; unfold etaR; ring
lemma log_etaR_pos : 0 < Real.log etaR := Real.log_pos one_lt_etaR

noncomputable def phi : ℝ := (1 + Real.sqrt 21) / 2
noncomputable def phiBar : ℝ := (1 - Real.sqrt 21) / 2
lemma phi_add_phiBar : phi + phiBar = 1 := by unfold phi phiBar; ring

lemma phi_sub_phiBar : phi - phiBar = Real.sqrt 21 := by unfold phi phiBar; ring

lemma phi_mul_phiBar : phi * phiBar = -5 := by
  unfold phi phiBar
  nlinarith [sqrt21_sq]

lemma phi_sq : phi ^ 2 = phi + 5 := by
  unfold phi
  nlinarith [sqrt21_sq]

lemma phiBar_sq : phiBar ^ 2 = phiBar + 5 := by
  unfold phiBar
  nlinarith [sqrt21_sq]

lemma phi_pos : 0 < phi := by unfold phi; linarith [sqrt21_pos]
lemma one_lt_phi : 1 < phi := by unfold phi; linarith [sqrt21_gt]
lemma phi_lt_three : phi < 3 := by unfold phi; linarith [sqrt21_lt]
lemma phiBar_neg : phiBar < 0 := by unfold phiBar; linarith [sqrt21_gt]
lemma neg_two_lt_phiBar : -2 < phiBar := by unfold phiBar; linarith [sqrt21_lt]

noncomputable def emb1 (z : Q21) : ℝ := (z.re : ℝ) + (z.im : ℝ) * phi
noncomputable def emb2 (z : Q21) : ℝ := (z.re : ℝ) + (z.im : ℝ) * phiBar

@[simp] lemma emb1_zero : emb1 0 = 0 := by simp [emb1]
@[simp] lemma emb2_zero : emb2 0 = 0 := by simp [emb2]
@[simp] lemma emb1_one : emb1 1 = 1 := by simp [emb1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
@[simp] lemma emb2_one : emb2 1 = 1 := by simp [emb2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma emb1_add (x y : Q21) : emb1 (x + y) = emb1 x + emb1 y := by
  simp only [emb1, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; ring

lemma emb2_add (x y : Q21) : emb2 (x + y) = emb2 x + emb2 y := by
  simp only [emb2, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; ring

lemma emb1_neg (x : Q21) : emb1 (-x) = -emb1 x := by
  simp only [emb1, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, Int.cast_neg]; ring

lemma emb2_neg (x : Q21) : emb2 (-x) = -emb2 x := by
  simp only [emb2, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, Int.cast_neg]; ring

lemma emb1_sub (x y : Q21) : emb1 (x - y) = emb1 x - emb1 y := by
  rw [sub_eq_add_neg, emb1_add, emb1_neg, sub_eq_add_neg]

lemma emb2_sub (x y : Q21) : emb2 (x - y) = emb2 x - emb2 y := by
  rw [sub_eq_add_neg, emb2_add, emb2_neg, sub_eq_add_neg]

lemma emb1_mul (x y : Q21) : emb1 (x * y) = emb1 x * emb1 y := by
  simp only [emb1, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul,
    one_mul, Int.cast_ofNat]
  linear_combination -(x.im : ℝ) * (y.im : ℝ) * phi_sq

lemma emb2_mul (x y : Q21) : emb2 (x * y) = emb2 x * emb2 y := by
  simp only [emb2, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul,
    one_mul, Int.cast_ofNat]
  linear_combination -(x.im : ℝ) * (y.im : ℝ) * phiBar_sq

noncomputable def emb1Hom : Q21 →+* ℝ where
  toFun := emb1
  map_one' := emb1_one
  map_mul' := emb1_mul
  map_zero' := emb1_zero
  map_add' := emb1_add

noncomputable def emb2Hom : Q21 →+* ℝ where
  toFun := emb2
  map_one' := emb2_one
  map_mul' := emb2_mul
  map_zero' := emb2_zero
  map_add' := emb2_add

@[simp] lemma emb1Hom_apply (z : Q21) : emb1Hom z = emb1 z := rfl
@[simp] lemma emb2Hom_apply (z : Q21) : emb2Hom z = emb2 z := rfl

lemma emb1_pow (x : Q21) (n : ℕ) : emb1 (x ^ n) = emb1 x ^ n :=
  emb1Hom.map_pow x n

lemma emb2_pow (x : Q21) (n : ℕ) : emb2 (x ^ n) = emb2 x ^ n :=
  emb2Hom.map_pow x n

lemma emb1_add_emb2 (z : Q21) : emb1 z + emb2 z = ((2 * z.re + z.im : ℤ) : ℝ) := by
  simp only [emb1, emb2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination (z.im : ℝ) * phi_add_phiBar

lemma emb1_sub_emb2 (z : Q21) : emb1 z - emb2 z = (z.im : ℝ) * Real.sqrt 21 := by
  simp only [emb1, emb2]
  linear_combination (z.im : ℝ) * phi_sub_phiBar

lemma emb1_mul_emb2 (z : Q21) : emb1 z * emb2 z = (z.norm : ℝ) := by
  simp only [emb1, emb2, QuadraticAlgebra.norm_def, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_one, Int.cast_ofNat, one_mul]
  linear_combination (z.re : ℝ) * (z.im : ℝ) * phi_add_phiBar +
    (z.im : ℝ) ^ 2 * phi_mul_phiBar

lemma emb1_inj : Function.Injective emb1 := by
  intro x y h
  have h0 : emb1 (x - y) = 0 := by rw [emb1_sub, h, sub_self]
  have hn : ((x - y).norm : ℝ) = 0 := by rw [← emb1_mul_emb2, h0, zero_mul]
  have hn' : (x - y).norm = 0 := by exact_mod_cast hn
  exact sub_eq_zero.mp ((q21_norm_eq_zero_iff (x - y)).mp hn')

lemma emb2_inj : Function.Injective emb2 := by
  intro x y h
  have h0 : emb2 (x - y) = 0 := by rw [emb2_sub, h, sub_self]
  have hn : ((x - y).norm : ℝ) = 0 := by rw [← emb1_mul_emb2, h0, mul_zero]
  have hn' : (x - y).norm = 0 := by exact_mod_cast hn
  exact sub_eq_zero.mp ((q21_norm_eq_zero_iff (x - y)).mp hn')

lemma emb1_ne_zero {z : Q21} (hz : z ≠ 0) : emb1 z ≠ 0 := by
  intro h; exact hz (emb1_inj (by rw [h, emb1_zero]))

lemma emb2_ne_zero {z : Q21} (hz : z ≠ 0) : emb2 z ≠ 0 := by
  intro h; exact hz (emb2_inj (by rw [h, emb2_zero]))

lemma im_eq_emb_sub (z : Q21) : (z.im : ℝ) = (emb1 z - emb2 z) / Real.sqrt 21 := by
  rw [emb1_sub_emb2, mul_div_cancel_right₀ _ sqrt21_pos.ne']

lemma re_eq_emb_comb (z : Q21) :
    (z.re : ℝ) = (phi * emb2 z - phiBar * emb1 z) / Real.sqrt 21 := by
  have h : phi * emb2 z - phiBar * emb1 z = (z.re : ℝ) * Real.sqrt 21 := by
    simp only [emb1, emb2]
    linear_combination (z.re : ℝ) * phi_sub_phiBar
  rw [h, mul_div_cancel_right₀ _ sqrt21_pos.ne']

lemma qnorm_eq_abs_emb (z : Q21) : (qnorm z : ℝ) = |emb1 z| * |emb2 z| := by
  rw [← abs_mul, emb1_mul_emb2, qnorm, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

def IsTP (z : Q21) : Prop := 0 < 2 * z.re + z.im ∧ 0 < z.norm

lemma isTP_iff_emb (z : Q21) : IsTP z ↔ 0 < emb1 z ∧ 0 < emb2 z := by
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

lemma IsTP.emb1_pos {z : Q21} (h : IsTP z) : 0 < emb1 z := ((isTP_iff_emb z).mp h).1
lemma IsTP.emb2_pos {z : Q21} (h : IsTP z) : 0 < emb2 z := ((isTP_iff_emb z).mp h).2
lemma IsTP.ne_zero {z : Q21} (h : IsTP z) : z ≠ 0 := by
  intro hz; subst hz; exact lt_irrefl 0 h.1

lemma IsTP.norm_eq_qnorm {z : Q21} (h : IsTP z) : (qnorm z : ℝ) = emb1 z * emb2 z := by
  rw [emb1_mul_emb2, qnorm, ← Int.cast_natCast, Int.natAbs_of_nonneg h.2.le]

lemma IsTP.add {x y : Q21} (hx : IsTP x) (hy : IsTP y) : IsTP (x + y) := by
  rw [isTP_iff_emb, emb1_add, emb2_add]
  exact ⟨add_pos hx.emb1_pos hy.emb1_pos, add_pos hx.emb2_pos hy.emb2_pos⟩

lemma IsTP.mul {x y : Q21} (hx : IsTP x) (hy : IsTP y) : IsTP (x * y) := by
  rw [isTP_iff_emb, emb1_mul, emb2_mul]
  exact ⟨mul_pos hx.emb1_pos hy.emb1_pos, mul_pos hx.emb2_pos hy.emb2_pos⟩

lemma isTP_one : IsTP 1 := by
  rw [isTP_iff_emb, emb1_one, emb2_one]; exact ⟨zero_lt_one, zero_lt_one⟩

def eta : Q21 := ⟨2, 1⟩

lemma norm_eta : eta.norm = 1 := by
  norm_num [eta, QuadraticAlgebra.norm_def]

lemma isUnit_eta : IsUnit eta := (q21_isUnit_iff eta).mpr (by simp [norm_eta])

lemma emb1_eta : emb1 eta = etaR := by simp [emb1, eta, etaR, phi]; ring
lemma emb2_eta : emb2 eta = etaR⁻¹ := by rw [etaR_inv]; simp [emb2, eta, phiBar]; ring

lemma isTP_eta : IsTP eta := by
  rw [isTP_iff_emb, emb1_eta, emb2_eta]
  exact ⟨etaR_pos, inv_pos.mpr etaR_pos⟩

noncomputable def etaZpow (k : ℤ) : Q21 := ((isUnit_eta.unit ^ k : Q21ˣ) : Q21)

lemma isUnit_etaZpow (k : ℤ) : IsUnit (etaZpow k) := (isUnit_eta.unit ^ k).isUnit

lemma etaZpow_zero : etaZpow 0 = 1 := by simp [etaZpow]

lemma etaZpow_one : etaZpow 1 = eta := by simp [etaZpow]

lemma etaZpow_add (m n : ℤ) : etaZpow (m + n) = etaZpow m * etaZpow n := by
  simp [etaZpow, zpow_add]

lemma etaZpow_neg_mul (k : ℤ) : etaZpow (-k) * etaZpow k = 1 := by
  rw [← etaZpow_add, neg_add_cancel, etaZpow_zero]

lemma etaZpow_mul_neg (k : ℤ) : etaZpow k * etaZpow (-k) = 1 := by
  rw [← etaZpow_add, add_neg_cancel, etaZpow_zero]

lemma etaZpow_natCast (n : ℕ) : etaZpow (n : ℤ) = eta ^ n := by
  simp [etaZpow]

lemma emb1_etaZpow (k : ℤ) : emb1 (etaZpow k) = etaR ^ k := by
  have h := congrArg Units.val (map_zpow (Units.map (emb1Hom : Q21 →* ℝ)) isUnit_eta.unit k)
  rw [Units.val_zpow_eq_zpow_val] at h
  simp only [Units.coe_map, IsUnit.unit_spec] at h
  have h2 : emb1 (etaZpow k) = emb1 eta ^ k := h
  rw [h2, emb1_eta]

lemma emb2_etaZpow (k : ℤ) : emb2 (etaZpow k) = etaR ^ (-k) := by
  have h := congrArg Units.val (map_zpow (Units.map (emb2Hom : Q21 →* ℝ)) isUnit_eta.unit k)
  rw [Units.val_zpow_eq_zpow_val] at h
  simp only [Units.coe_map, IsUnit.unit_spec] at h
  have h2 : emb2 (etaZpow k) = emb2 eta ^ k := h
  rw [zpow_neg, ← inv_zpow, h2, emb2_eta]

lemma isTP_etaZpow (k : ℤ) : IsTP (etaZpow k) := by
  rw [isTP_iff_emb, emb1_etaZpow, emb2_etaZpow]
  exact ⟨zpow_pos etaR_pos _, zpow_pos etaR_pos _⟩

lemma norm_etaZpow (k : ℤ) : (etaZpow k).norm = 1 := by
  have h : ((etaZpow k).norm : ℝ) = 1 := by
    rw [← emb1_mul_emb2, emb1_etaZpow, emb2_etaZpow, ← zpow_add₀ etaR_pos.ne', add_neg_cancel,
      zpow_zero]
  exact_mod_cast h

lemma norm_eq_one_of_isUnit {u : Q21} (hu : IsUnit u) : u.norm = 1 := by
  have hab := (q21_isUnit_iff u).mp hu
  have hs : u.norm = 1 ∨ u.norm = -1 := by omega
  rcases hs with hn|hn
  · exact hn
  have hy : (2 * u.re + u.im)^2 = 4 * u.norm + 21 * (u.im)^2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  rw [hn] at hy
  have hsq : ∀ a : ℤ, (a ^ 2) % 3 ≠ 2 := by
    intro a
    rw [sq, Int.mul_emod]
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h|h|h <;> rw [h] <;> decide
  have hx := hsq (2 * u.re + u.im)
  rw [hy] at hx
  omega

lemma unit_gap_lemma {u : Q21} (hu : IsUnit u) (h1 : 1 < emb1 u) : etaR ≤ emb1 u := by
  by_contra! hlt
  have hpos : 0 < emb1 u := by linarith
  have hi : emb2 u = (emb1 u)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [emb1_mul_emb2, norm_eq_one_of_isUnit hu, Int.cast_one]
  have h2 : emb2 u < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h1
  have h3 : etaR⁻¹ < emb2 u := by rw [hi]; exact (inv_lt_inv₀ etaR_pos hpos).mpr hlt
  have h4 := emb1_sub_emb2 u
  have h5 : (0 : ℝ) < (u.im : ℝ) :=
    pos_of_mul_pos_left (by linarith : 0 < (u.im : ℝ) * Real.sqrt 21) sqrt21_pos.le
  have h6 : (u.im : ℝ) < 1 := lt_of_mul_lt_mul_right
    (by linarith [etaR_sub_inv] : (u.im : ℝ) * Real.sqrt 21 < 1 * Real.sqrt 21) sqrt21_pos.le
  have h5' : 0 < u.im := by exact_mod_cast h5
  have h6' : u.im < 1 := by exact_mod_cast h6
  omega

lemma isUnit_iff_signed_etaZpow (u : Q21) :
    IsUnit u ↔ ∃ (s : Bool) (n : ℤ), u = (if s then 1 else -1) * etaZpow n := by
  constructor
  · intro hu
    have hne : emb1 u ≠ 0 := emb1_ne_zero hu.ne_zero
    set s : Bool := decide (0 < emb1 u)
    set v : Q21 := (if s then 1 else -1) * u
    have hv_unit : IsUnit v := by
      dsimp [v]; split_ifs
      · simpa using hu
      · exact (isUnit_one.neg).mul hu
    have hv_pos : 0 < emb1 v := by
      dsimp [v, s]; split_ifs with h
      · simp only [decide_eq_true_eq] at h; simpa [emb1_mul] using h
      · simp only [decide_eq_true_eq, not_lt] at h
        have hlt : emb1 u < 0 := lt_of_le_of_ne h hne
        simp [emb1_neg]; linarith
    set n : ℤ := ⌊Real.log (emb1 v) / Real.log etaR⌋
    set w : Q21 := v * etaZpow (-n)
    have hw_unit : IsUnit w := hv_unit.mul (isUnit_etaZpow (-n))
    have hw_emb1 : emb1 w = emb1 v * etaR ^ (-n) := by
      rw [emb1_mul, emb1_etaZpow]
    have hfloor_le : (n : ℝ) ≤ Real.log (emb1 v) / Real.log etaR := Int.floor_le _
    have hlt_floor : Real.log (emb1 v) / Real.log etaR < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hlog_ge : (n : ℝ) * Real.log etaR ≤ Real.log (emb1 v) :=
      (le_div_iff₀ log_etaR_pos).mp hfloor_le
    have hlog_lt : Real.log (emb1 v) < ((n : ℝ) + 1) * Real.log etaR :=
      (div_lt_iff₀ log_etaR_pos).mp hlt_floor
    have hw_ge1 : 1 ≤ emb1 w := by
      rw [hw_emb1, zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos etaR_pos n)]
      have h1 : Real.exp ((n : ℝ) * Real.log etaR) ≤ Real.exp (Real.log (emb1 v)) :=
        Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log hv_pos] at h1
      have h2 : etaR ^ n = Real.exp ((n : ℝ) * Real.log etaR) := by
        rw [← Real.rpow_intCast etaR n, Real.rpow_def_of_pos etaR_pos, mul_comm]
      linarith
    have hw_lt : emb1 w < etaR := by
      rw [hw_emb1, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (zpow_pos etaR_pos n)]
      have h1 : Real.exp (Real.log (emb1 v)) < Real.exp (((n : ℝ) + 1) * Real.log etaR) :=
        Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log hv_pos] at h1
      have h2 : etaR * etaR ^ n = Real.exp (((n : ℝ) + 1) * Real.log etaR) := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log etaR_pos,
          ← Real.rpow_intCast etaR n, Real.rpow_def_of_pos etaR_pos, mul_comm (n : ℝ), mul_comm]
      linarith
    have hw_eq1 : emb1 w = 1 := by
      by_contra hne1
      have hgt1 : 1 < emb1 w := lt_of_le_of_ne hw_ge1 (Ne.symm hne1)
      linarith [unit_gap_lemma hw_unit hgt1]
    have hw1 : w = 1 := emb1_inj (by rw [hw_eq1, emb1_one])
    refine ⟨s, n, ?_⟩
    have hv_eq : v = etaZpow n := by
      calc v = v * (etaZpow (-n) * etaZpow n) := by
              rw [← etaZpow_add, neg_add_cancel, etaZpow_zero, mul_one]
        _ = w * etaZpow n := by ring
        _ = etaZpow n := by rw [hw1, one_mul]
    dsimp [v] at hv_eq
    split_ifs at hv_eq ⊢
    · simpa using hv_eq
    · calc u = -(-1 * u) := by ring
        _ = -etaZpow n := by rw [hv_eq]
        _ = -1 * etaZpow n := by ring
  · rintro ⟨s, n, rfl⟩
    split_ifs
    · simpa using isUnit_etaZpow n
    · exact (isUnit_one.neg).mul (isUnit_etaZpow n)

lemma norm_eq_of_associated {a b : Q21} (h : Associated a b) : a.norm = b.norm := by
  rcases h with ⟨u, rfl⟩
  rw [map_mul, norm_eq_one_of_isUnit u.isUnit, mul_one]

lemma norm_unit_mul {u : Q21} (hu : IsUnit u) (z : Q21) : (u * z).norm = z.norm := by
  rw [map_mul, norm_eq_one_of_isUnit hu, one_mul]

lemma norm_etaZpow_mul (k : ℤ) (z : Q21) : (etaZpow k * z).norm = z.norm :=
  norm_unit_mul (isUnit_etaZpow k) z

lemma qnorm_etaZpow_mul (k : ℤ) (z : Q21) : qnorm (etaZpow k * z) = qnorm z := by
  rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_etaZpow k), one_mul]

lemma emb1_pos_unit_iff_exists_etaZpow (u : Q21) :
    (0 < emb1 u ∧ IsUnit u) ↔ ∃ k : ℤ, u = etaZpow k := by
  constructor
  · rintro ⟨hpos, hu⟩
    rcases (isUnit_iff_signed_etaZpow u).mp hu with ⟨s, n, rfl⟩
    cases s
    · exfalso
      simp only [Bool.false_eq_true, ↓reduceIte, emb1_mul, emb1_neg, emb1_one,
        emb1_etaZpow] at hpos
      have := zpow_pos etaR_pos n
      linarith
    · exact ⟨n, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(isTP_etaZpow k).emb1_pos, isUnit_etaZpow k⟩

lemma isTP_unit_iff_exists_etaZpow (u : Q21) :
    (IsTP u ∧ IsUnit u) ↔ ∃ k : ℤ, u = etaZpow k := by
  constructor
  · rintro ⟨htp, hu⟩
    exact (emb1_pos_unit_iff_exists_etaZpow u).mp ⟨htp.emb1_pos, hu⟩
  · rintro ⟨k, rfl⟩
    exact ⟨isTP_etaZpow k, isUnit_etaZpow k⟩

def IsRep (z : Q21) : Prop :=
  0 < emb1 z ∧ |emb2 z| ≤ emb1 z ∧ emb1 z < etaR ^ 2 * |emb2 z|

def IsPrimary (z : Q21) : Prop := IsRep z ∧ 0 < z.norm

lemma IsRep.emb1_pos {z : Q21} (h : IsRep z) : 0 < emb1 z := h.1

lemma IsRep.ne_zero {z : Q21} (h : IsRep z) : z ≠ 0 := by
  intro hz; subst hz; simpa using h.1

lemma IsRep.emb2_ne_zero {z : Q21} (h : IsRep z) : emb2 z ≠ 0 :=
  Q21Mitsui.emb2_ne_zero h.ne_zero

lemma IsRep.abs_emb2_pos {z : Q21} (h : IsRep z) : 0 < |emb2 z| := abs_pos.mpr h.emb2_ne_zero

lemma IsRep.norm_ne_zero {z : Q21} (h : IsRep z) : z.norm ≠ 0 := q21_norm_ne_zero h.ne_zero

lemma IsRep.norm_pos_iff_emb2_pos {z : Q21} (h : IsRep z) : 0 < z.norm ↔ 0 < emb2 z := by
  have h1 := h.1
  have he : (z.norm : ℝ) = emb1 z * emb2 z := (emb1_mul_emb2 z).symm
  constructor
  · intro hn
    have h0 : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast hn
    rw [he] at h0
    by_contra hc
    push_neg at hc
    nlinarith
  · intro h2
    have h0 : (0 : ℝ) < (z.norm : ℝ) := by rw [he]; exact mul_pos h1 h2
    exact_mod_cast h0

lemma IsRep.isPrimary_iff {z : Q21} (h : IsRep z) : IsPrimary z ↔ 0 < z.norm :=
  ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

lemma IsRep.isPrimary_iff_emb2_pos {z : Q21} (h : IsRep z) : IsPrimary z ↔ 0 < emb2 z :=
  h.isPrimary_iff.trans h.norm_pos_iff_emb2_pos

lemma IsRep.isPrimary_or_norm_neg {z : Q21} (h : IsRep z) : IsPrimary z ∨ z.norm < 0 := by
  rcases lt_or_gt_of_ne h.norm_ne_zero with hn | hn
  · exact Or.inr hn
  · exact Or.inl ⟨h, hn⟩

lemma IsPrimary.isRep {z : Q21} (h : IsPrimary z) : IsRep z := h.1
lemma IsPrimary.norm_pos {z : Q21} (h : IsPrimary z) : 0 < z.norm := h.2
lemma IsPrimary.ne_zero {z : Q21} (h : IsPrimary z) : z ≠ 0 := h.1.ne_zero
lemma IsPrimary.emb1_pos {z : Q21} (h : IsPrimary z) : 0 < emb1 z := h.1.1
lemma IsPrimary.emb2_pos {z : Q21} (h : IsPrimary z) : 0 < emb2 z :=
  h.1.norm_pos_iff_emb2_pos.mp h.2
lemma IsPrimary.isTP {z : Q21} (h : IsPrimary z) : IsTP z :=
  (isTP_iff_emb z).mpr ⟨h.emb1_pos, h.emb2_pos⟩

lemma isPrimary_iff_tp (z : Q21) :
    IsPrimary z ↔ IsTP z ∧ emb2 z ≤ emb1 z ∧ emb1 z < etaR ^ 2 * emb2 z := by
  constructor
  · intro h
    have h2 := h.1.2
    rw [abs_of_pos h.emb2_pos] at h2
    exact ⟨h.isTP, h2⟩
  · rintro ⟨htp, h1, h2⟩
    refine ⟨⟨htp.emb1_pos, ?_⟩, htp.2⟩
    rw [abs_of_pos htp.emb2_pos]
    exact ⟨h1, h2⟩

private lemma exists_unique_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! k : ℤ, etaR ^ (-k) * b ≤ etaR ^ k * a ∧
      etaR ^ k * a < etaR ^ 2 * (etaR ^ (-k) * b) := by
  have h2log : 0 < 2 * Real.log etaR := by linarith [log_etaR_pos]
  let r : ℝ := Real.log (a / b) / (2 * Real.log etaR)
  let k0 : ℤ := -⌊r⌋
  have hchar : ∀ k : ℤ, (etaR ^ (-k) * b ≤ etaR ^ k * a ∧
      etaR ^ k * a < etaR ^ 2 * (etaR ^ (-k) * b)) ↔ k = k0 := by
    intro k
    have hA : 0 < etaR ^ k * a := mul_pos (zpow_pos etaR_pos _) ha
    have hB : 0 < etaR ^ (-k) * b := mul_pos (zpow_pos etaR_pos _) hb
    have hratio : etaR ^ k * a / (etaR ^ (-k) * b) = etaR ^ (2 * k) * (a / b) := by
      rw [mul_div_mul_comm, ← zpow_sub₀ etaR_pos.ne']
      congr 2; ring
    have hlog_ratio : Real.log (etaR ^ k * a / (etaR ^ (-k) * b)) =
        (2 * (k : ℝ)) * Real.log etaR + Real.log (a / b) := by
      rw [hratio, Real.log_mul (zpow_pos etaR_pos _).ne' (div_pos ha hb).ne',
        ← Real.rpow_intCast etaR (2 * k), Real.log_rpow etaR_pos]
      push_cast; ring
    constructor
    · rintro ⟨hle, hlt⟩
      have hr1 : 1 ≤ etaR ^ k * a / (etaR ^ (-k) * b) := (one_le_div hB).mpr hle
      have hr2 : etaR ^ k * a / (etaR ^ (-k) * b) < etaR ^ 2 := (div_lt_iff₀ hB).mpr hlt
      have hl1 : 0 ≤ Real.log (etaR ^ k * a / (etaR ^ (-k) * b)) := Real.log_nonneg hr1
      have hl2 : Real.log (etaR ^ k * a / (etaR ^ (-k) * b)) < 2 * Real.log etaR := by
        have := Real.log_lt_log (div_pos hA hB) hr2
        rwa [Real.log_pow] at this
      rw [hlog_ratio] at hl1 hl2
      have hfl1 : (-k : ℤ) ≤ ⌊r⌋ := by
        rw [Int.le_floor]
        dsimp [r]
        rw [le_div_iff₀ h2log]
        push_cast; linarith
      have hfl2 : ⌊r⌋ < (-k : ℤ) + 1 := by
        have : r < ((-k : ℤ) : ℝ) + 1 := by
          dsimp [r]
          rw [div_lt_iff₀ h2log]
          push_cast; linarith
        exact Int.floor_lt.mpr (by exact_mod_cast this)
      dsimp [k0]; omega
    · intro hk
      subst hk
      constructor
      · have hle : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
        have hl1 : 0 ≤ Real.log (etaR ^ k0 * a / (etaR ^ (-k0) * b)) := by
          rw [hlog_ratio]
          dsimp [k0, r] at hle ⊢
          have := (le_div_iff₀ h2log).mp hle
          push_cast; linarith
        have hr1 : 1 ≤ etaR ^ k0 * a / (etaR ^ (-k0) * b) := by
          have := Real.exp_le_exp.mpr hl1
          rwa [Real.exp_zero, Real.exp_log (div_pos hA hB)] at this
        exact (one_le_div hB).mp hr1
      · have hlt : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
        have hl2 : Real.log (etaR ^ k0 * a / (etaR ^ (-k0) * b)) < 2 * Real.log etaR := by
          rw [hlog_ratio]
          dsimp [k0, r] at hlt ⊢
          have := (div_lt_iff₀ h2log).mp hlt
          push_cast; linarith
        have hr2 : etaR ^ k0 * a / (etaR ^ (-k0) * b) < etaR ^ 2 := by
          have := Real.exp_lt_exp.mpr hl2
          rw [Real.exp_log (div_pos hA hB)] at this
          have hp2 : Real.exp (2 * Real.log etaR) = etaR ^ 2 := by
            have h2 : (2 : ℝ) * Real.log etaR = Real.log (etaR ^ 2) := by
              rw [Real.log_pow]; norm_num
            rw [h2, Real.exp_log (pow_pos etaR_pos 2)]
          linarith
        exact (div_lt_iff₀ hB).mp hr2
  exact ⟨k0, (hchar k0).mpr rfl, fun k hk => (hchar k).mp hk⟩

lemma isRep_etaZpow_mul_iff (k : ℤ) (z : Q21) :
    IsRep (etaZpow k * z) ↔ 0 < emb1 z ∧ etaR ^ (-k) * |emb2 z| ≤ etaR ^ k * emb1 z ∧
      etaR ^ k * emb1 z < etaR ^ 2 * (etaR ^ (-k) * |emb2 z|) := by
  have hk : 0 < etaR ^ k := zpow_pos etaR_pos k
  unfold IsRep
  rw [emb1_mul, emb2_mul, emb1_etaZpow, emb2_etaZpow, abs_mul,
    abs_of_pos (zpow_pos etaR_pos (-k))]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hc
    push_neg at hc
    nlinarith
  · rintro ⟨h1, h2⟩
    exact ⟨mul_pos hk h1, h2⟩

lemma exists_unique_etaZpow_isRep {z : Q21} (hz : z ≠ 0) (hpos : 0 < emb1 z) :
    ∃! k : ℤ, IsRep (etaZpow k * z) := by
  obtain ⟨k, hk, huniq⟩ := exists_unique_scale hpos (abs_pos.mpr (emb2_ne_zero hz))
  exact ⟨k, (isRep_etaZpow_mul_iff k z).mpr ⟨hpos, hk⟩,
    fun m hm => huniq m ((isRep_etaZpow_mul_iff m z).mp hm).2⟩

lemma exists_unique_etaZpow_isPrimary {z : Q21} (hz : IsTP z) :
    ∃! k : ℤ, IsPrimary (etaZpow k * z) := by
  obtain ⟨k, hk, huniq⟩ := exists_unique_etaZpow_isRep hz.ne_zero hz.emb1_pos
  exact ⟨k, ⟨hk, by rw [norm_etaZpow_mul]; exact hz.2⟩, fun m hm => huniq m hm.1⟩

lemma exists_unique_rep_associate {z : Q21} (hz : z ≠ 0) :
    ∃! w : Q21, IsRep w ∧ Associated w z := by
  have h1ne : emb1 z ≠ 0 := emb1_ne_zero hz
  have hex : ∃ u : Q21, IsUnit u ∧ 0 < emb1 (u * z) := by
    rcases lt_or_gt_of_ne h1ne with h1 | h1
    · refine ⟨-1, isUnit_one.neg, ?_⟩
      rw [emb1_mul, emb1_neg, emb1_one]; linarith
    · exact ⟨1, isUnit_one, by rwa [one_mul]⟩
  rcases hex with ⟨u, hu, hpos⟩
  have hne : u * z ≠ 0 := mul_ne_zero hu.ne_zero hz
  rcases exists_unique_etaZpow_isRep hne hpos with ⟨k, hk, _⟩
  have hu' : IsUnit (etaZpow k * u) := (isUnit_etaZpow k).mul hu
  have hass_z : Associated (etaZpow k * (u * z)) z := by
    rw [← mul_assoc]
    exact associated_unit_mul_left z _ hu'
  refine ⟨etaZpow k * (u * z), ⟨hk, hass_z⟩, ?_⟩
  rintro w ⟨hw, hw_assoc⟩
  have hassoc : Associated w (etaZpow k * (u * z)) := hw_assoc.trans hass_z.symm
  rcases hassoc with ⟨v, hv⟩
  have hv_pos : 0 < emb1 (v : Q21) := by
    have he1 : emb1 w * emb1 (v : Q21) = emb1 (etaZpow k * (u * z)) := by
      rw [← emb1_mul, hv]
    have h3 := hk.1
    rw [← he1] at h3
    have h4 := hw.1
    by_contra hc
    push_neg at hc
    nlinarith
  rcases (emb1_pos_unit_iff_exists_etaZpow (v : Q21)).mp ⟨hv_pos, v.isUnit⟩ with ⟨m, hm⟩
  have hrep_m : IsRep (etaZpow m * w) := by
    rw [mul_comm, ← hm, hv]; exact hk
  have hrep_0 : IsRep (etaZpow 0 * w) := by
    rw [etaZpow_zero, one_mul]; exact hw
  have hm0 : m = 0 := (exists_unique_etaZpow_isRep hw.ne_zero hw.1).unique hrep_m hrep_0
  subst hm0
  rw [etaZpow_zero] at hm
  rw [← hv, hm, mul_one]

noncomputable def toRep (z : Q21) : Q21 :=
  if hz : z = 0 then 0 else Classical.choose (exists_unique_rep_associate hz)

@[simp] lemma toRep_zero : toRep 0 = 0 := by simp [toRep]

lemma toRep_isRep {z : Q21} (hz : z ≠ 0) : IsRep (toRep z) := by
  simp only [toRep, dif_neg hz]
  exact (Classical.choose_spec (exists_unique_rep_associate hz)).1.1

lemma toRep_associated (z : Q21) : Associated (toRep z) z := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [toRep, dif_neg hz]
    exact (Classical.choose_spec (exists_unique_rep_associate hz)).1.2

lemma toRep_eq_of_isRep {z : Q21} (hz : IsRep z) : toRep z = z := by
  have hne : z ≠ 0 := hz.ne_zero
  exact (exists_unique_rep_associate hne).unique
    ⟨toRep_isRep hne, toRep_associated z⟩ ⟨hz, Associated.refl z⟩

lemma toRep_of_isRep {z : Q21} (hz : IsRep z) : toRep z = z := toRep_eq_of_isRep hz

lemma toRep_eq_of_isPrimary {z : Q21} (hz : IsPrimary z) : toRep z = z :=
  toRep_eq_of_isRep hz.1

lemma toRep_eq_iff_associated {x y : Q21} :
    toRep x = toRep y ↔ Associated x y := by
  constructor
  · intro h
    exact (toRep_associated x).symm.trans (h ▸ toRep_associated y)
  · intro h
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        rcases h with ⟨u, hu⟩; simpa using hu.symm
      subst hy; rfl
    · have hy : y ≠ 0 := fun h0 => hx (by
        rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
      exact (exists_unique_rep_associate hx).unique
        ⟨toRep_isRep hx, toRep_associated x⟩
        ⟨toRep_isRep hy, (toRep_associated y).trans h.symm⟩

lemma toRep_eq_zero_iff (z : Q21) : toRep z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have := toRep_associated z
    rw [h] at this
    rcases this with ⟨u, hu⟩
    simpa using hu.symm
  · rintro rfl; exact toRep_zero

lemma toRep_ne_zero {z : Q21} (hz : z ≠ 0) : toRep z ≠ 0 := (toRep_isRep hz).ne_zero

lemma qnorm_toRep (z : Q21) : qnorm (toRep z) = qnorm z :=
  qnorm_eq_of_associated (toRep_associated z)

lemma norm_toRep (z : Q21) : (toRep z).norm = z.norm :=
  norm_eq_of_associated (toRep_associated z)

lemma isRep_one : IsRep 1 := by
  refine ⟨by rw [emb1_one]; exact zero_lt_one, by rw [emb1_one, emb2_one, abs_one], ?_⟩
  rw [emb1_one, emb2_one, abs_one, mul_one]
  exact one_lt_pow₀ one_lt_etaR (by norm_num)

lemma isPrimary_one : IsPrimary 1 := ⟨isRep_one, by simp⟩

@[simp] lemma toRep_one : toRep 1 = 1 := toRep_eq_of_isRep isRep_one

@[simp] lemma toRep_toRep (z : Q21) : toRep (toRep z) = toRep z :=
  toRep_eq_iff_associated.mpr (toRep_associated z)

lemma toRep_mul (x y : Q21) : toRep (x * y) = toRep (toRep x * toRep y) := by
  rw [toRep_eq_iff_associated]
  exact ((toRep_associated x).mul_mul (toRep_associated y)).symm

lemma toRep_unit_mul {u : Q21} (hu : IsUnit u) (z : Q21) : toRep (u * z) = toRep z :=
  toRep_eq_iff_associated.mpr (associated_unit_mul_left z u hu)

lemma toRep_mul_unit {u : Q21} (hu : IsUnit u) (z : Q21) : toRep (z * u) = toRep z := by
  rw [mul_comm]; exact toRep_unit_mul hu z

lemma toRep_etaZpow_mul (k : ℤ) (z : Q21) : toRep (etaZpow k * z) = toRep z :=
  toRep_unit_mul (isUnit_etaZpow k) z

@[simp] lemma toRep_neg (z : Q21) : toRep (-z) = toRep z := by
  rw [← neg_one_mul]; exact toRep_unit_mul isUnit_one.neg z

lemma toRep_of_isUnit {u : Q21} (hu : IsUnit u) : toRep u = 1 := by
  have := toRep_mul_unit hu 1
  rwa [one_mul, toRep_one] at this

lemma toRep_isPrimary_iff {z : Q21} (hz : z ≠ 0) : IsPrimary (toRep z) ↔ 0 < z.norm := by
  rw [(toRep_isRep hz).isPrimary_iff, norm_toRep]

lemma toRep_isPrimary_of_norm_pos {z : Q21} (h : 0 < z.norm) : IsPrimary (toRep z) := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  exact (toRep_isPrimary_iff hz).mpr h

lemma toRep_isPrimary_of_isTP {z : Q21} (h : IsTP z) : IsPrimary (toRep z) :=
  toRep_isPrimary_of_norm_pos h.2

lemma toRep_isTP_of_norm_pos {z : Q21} (h : 0 < z.norm) : IsTP (toRep z) :=
  (toRep_isPrimary_of_norm_pos h).isTP

def sgnN (z : Q21) : ℤ := Int.sign z.norm

@[simp] lemma sgnN_zero : sgnN 0 = 0 := by simp [sgnN]
@[simp] lemma sgnN_one : sgnN 1 = 1 := by simp [sgnN]

lemma sgnN_mul (x y : Q21) : sgnN (x * y) = sgnN x * sgnN y := by
  simp [sgnN, map_mul, Int.sign_mul]

@[simp] lemma sgnN_neg (z : Q21) : sgnN (-z) = sgnN z := by
  simp [sgnN, QuadraticAlgebra.norm_neg]

lemma sgnN_pow (z : Q21) (k : ℕ) : sgnN (z ^ k) = sgnN z ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, sgnN_mul, ih, pow_succ]

lemma sgnN_of_isUnit {u : Q21} (hu : IsUnit u) : sgnN u = 1 := by
  simp [sgnN, norm_eq_one_of_isUnit hu]

lemma sgnN_etaZpow (k : ℤ) : sgnN (etaZpow k) = 1 := sgnN_of_isUnit (isUnit_etaZpow k)

lemma sgnN_of_associated {x y : Q21} (h : Associated x y) : sgnN x = sgnN y := by
  unfold sgnN; rw [norm_eq_of_associated h]

lemma sgnN_unit_mul {u : Q21} (hu : IsUnit u) (z : Q21) : sgnN (u * z) = sgnN z := by
  rw [sgnN_mul, sgnN_of_isUnit hu, one_mul]

@[simp] lemma sgnN_toRep (z : Q21) : sgnN (toRep z) = sgnN z :=
  sgnN_of_associated (toRep_associated z)

lemma sgnN_eq_one_iff (z : Q21) : sgnN z = 1 ↔ 0 < z.norm := Int.sign_eq_one_iff_pos

lemma sgnN_eq_neg_one_iff (z : Q21) : sgnN z = -1 ↔ z.norm < 0 := Int.sign_eq_neg_one_iff_neg

lemma sgnN_eq_zero_iff (z : Q21) : sgnN z = 0 ↔ z = 0 := by
  unfold sgnN
  rw [Int.sign_eq_zero_iff_zero, q21_norm_eq_zero_iff]

lemma sgnN_eq_one_or_neg_one {z : Q21} (hz : z ≠ 0) : sgnN z = 1 ∨ sgnN z = -1 := by
  rcases lt_or_gt_of_ne (q21_norm_ne_zero hz) with h | h
  · exact Or.inr ((sgnN_eq_neg_one_iff z).mpr h)
  · exact Or.inl ((sgnN_eq_one_iff z).mpr h)

lemma sgnN_mul_self {z : Q21} (hz : z ≠ 0) : sgnN z * sgnN z = 1 := by
  rcases sgnN_eq_one_or_neg_one hz with h | h <;> rw [h] <;> norm_num

lemma sgnN_of_isTP {z : Q21} (h : IsTP z) : sgnN z = 1 := (sgnN_eq_one_iff z).mpr h.2

lemma sgnN_abs_le_one (z : Q21) : |sgnN z| ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rcases sgnN_eq_one_or_neg_one hz with h | h <;> rw [h] <;> norm_num

lemma sgnN_mul_qnorm (z : Q21) : sgnN z * (qnorm z : ℤ) = z.norm :=
  Int.sign_mul_natAbs z.norm

lemma sgnN_cast_mul_qnorm (z : Q21) : ((sgnN z : ℤ) : ℝ) * (qnorm z : ℝ) = (z.norm : ℝ) := by
  exact_mod_cast sgnN_mul_qnorm z

lemma sgnN_cast_mul (x y : Q21) :
    ((sgnN (x * y) : ℤ) : ℝ) = ((sgnN x : ℤ) : ℝ) * ((sgnN y : ℤ) : ℝ) := by
  rw [sgnN_mul]; push_cast; ring

lemma sgnN_ccast_mul (x y : Q21) :
    ((sgnN (x * y) : ℤ) : ℂ) = ((sgnN x : ℤ) : ℂ) * ((sgnN y : ℤ) : ℂ) := by
  rw [sgnN_mul]; push_cast; ring

lemma sgnN_cast_sq {z : Q21} (hz : z ≠ 0) : ((sgnN z : ℤ) : ℝ) ^ 2 = 1 := by
  rw [sq]; exact_mod_cast sgnN_mul_self hz

lemma sgnN_cast_abs_le_one (z : Q21) : |((sgnN z : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast sgnN_abs_le_one z

lemma sgnN_ccast_norm_le_one (z : Q21) : ‖((sgnN z : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast sgnN_abs_le_one z

lemma IsRep.isPrimary_iff_sgnN {z : Q21} (h : IsRep z) : IsPrimary z ↔ sgnN z = 1 := by
  rw [h.isPrimary_iff, sgnN_eq_one_iff]

lemma IsPrimary.sgnN_eq_one {z : Q21} (h : IsPrimary z) : sgnN z = 1 :=
  (sgnN_eq_one_iff z).mpr h.2

lemma IsRep.emb2_eq_sgnN_mul_abs {z : Q21} (h : IsRep z) :
    emb2 z = ((sgnN z : ℤ) : ℝ) * |emb2 z| := by
  rcases h.isPrimary_or_norm_neg with hp | hn
  · rw [hp.sgnN_eq_one, abs_of_pos hp.emb2_pos]; simp
  · have h2 : emb2 z < 0 := by
      rcases lt_or_gt_of_ne h.emb2_ne_zero with h2 | h2
      · exact h2
      · exact absurd (h.norm_pos_iff_emb2_pos.mpr h2) (by omega)
    rw [(sgnN_eq_neg_one_iff z).mpr hn, abs_of_neg h2]; simp

private lemma fund_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : b ≤ a)
    (h2 : a < etaR ^ 2 * b) :
    Real.sqrt (a * b) / etaR < b ∧ b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ a ∧
      a < etaR * Real.sqrt (a * b) ∧ a + b ≤ 5 * Real.sqrt (a * b) := by
  have hE := etaR_pos
  have hab : 0 < a * b := mul_pos ha hb
  have hs0 : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  have i1 : Real.sqrt (a * b) / etaR < b := by
    rw [div_lt_iff₀ hE, Real.sqrt_lt' (mul_pos hb hE)]
    nlinarith [mul_lt_mul_of_pos_right h2 hb]
  have i2 : b ≤ Real.sqrt (a * b) := by
    rw [Real.le_sqrt' hb]
    nlinarith [mul_le_mul_of_nonneg_right h1 hb.le]
  have i3 : Real.sqrt (a * b) ≤ a := by
    rw [Real.sqrt_le_iff]
    exact ⟨ha.le, by nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]⟩
  have i4 : a < etaR * Real.sqrt (a * b) := by
    have h : a / etaR < Real.sqrt (a * b) := by
      rw [Real.lt_sqrt (by positivity), div_pow, div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left h2 ha]
    have := (div_lt_iff₀ hE).mp h
    linarith
  refine ⟨i1, i2, i3, i4, ?_⟩

  set s := Real.sqrt (a * b) with hs
  have hb' : etaR⁻¹ * s ≤ a :=
    (mul_le_of_le_one_left hs0 (inv_le_one_of_one_le₀ one_lt_etaR.le)).trans i3
  have hf := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr i4.le) (sub_nonneg.mpr hb')
  have hq : etaR * etaR⁻¹ = 1 := mul_inv_cancel₀ etaR_pos.ne'
  apply le_of_mul_le_mul_left _ ha
  calc
    a * (a+b) = a^2 + s^2 := by rw [hsq]; ring
    _ ≤ a * (5*s) := by
      linear_combination hf + (a*s) * etaR_add_inv - (s^2) * hq

lemma IsRep.qnorm_eq {z : Q21} (h : IsRep z) : (qnorm z : ℝ) = emb1 z * |emb2 z| := by
  rw [qnorm_eq_abs_emb, abs_of_pos h.1]

lemma IsRep.emb_bounds {z : Q21} (hz : IsRep z) :
    Real.sqrt (qnorm z : ℝ) / etaR < |emb2 z| ∧
    |emb2 z| ≤ Real.sqrt (qnorm z : ℝ) ∧
    Real.sqrt (qnorm z : ℝ) ≤ emb1 z ∧
    emb1 z < etaR * Real.sqrt (qnorm z : ℝ) := by
  have h := fund_bounds hz.1 hz.abs_emb2_pos hz.2.1 hz.2.2
  rw [← hz.qnorm_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma IsRep.emb_sum_le {z : Q21} (hz : IsRep z) :
    emb1 z + |emb2 z| ≤ 5 * Real.sqrt (qnorm z : ℝ) := by
  have h := fund_bounds hz.1 hz.abs_emb2_pos hz.2.1 hz.2.2
  rw [← hz.qnorm_eq] at h
  exact h.2.2.2.2

lemma IsRep.im_bound {z : Q21} (hz : IsRep z) :
    |(z.im : ℝ)| * Real.sqrt 21 ≤ 5 * Real.sqrt (qnorm z : ℝ) := by
  have hsum := hz.emb_sum_le
  have h1 := hz.1
  have hd := emb1_sub_emb2 z
  have h : |(z.im : ℝ) * Real.sqrt 21| ≤ 5 * Real.sqrt (qnorm z : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (emb2 z), le_abs_self (emb2 z)]
  rwa [abs_mul, abs_of_pos sqrt21_pos] at h

private lemma re_cone_bound {a b s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hne : s ≤ a) (hlt : a ≤ etaR*s) (hab : s^2 = a*b) :
    -phiBar*a + phi*b ≤ 2*s*Real.sqrt 21 := by
  have hx : 0 ≤ (-phiBar)*a - (Real.sqrt 21 - 4)*s := by
    have h₁ := mul_le_mul_of_nonneg_left hne (neg_nonneg.mpr phiBar_neg.le)
    have h₂ := mul_le_mul_of_nonneg_right
      (show Real.sqrt 21 - 4 ≤ -phiBar by unfold phiBar; linarith [sqrt21_lt]) hs
    exact sub_nonneg.mpr (h₂.trans h₁)
  have hfac := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt) hx
  have he : (a-etaR*s)*(-phiBar*a - (Real.sqrt 21 - 4)*s) =
      a*(-phiBar*a + phi*b) - a*(2*s*Real.sqrt 21) := by
    unfold phi phiBar etaR
    linear_combination ((1 + Real.sqrt 21)/2) * hab +
      (s^2/2 - a*s/4) * sqrt21_sq
  exact le_of_mul_le_mul_left (sub_nonpos.mp (he ▸ hfac)) ha

lemma IsRep.coord_bounds {z : Q21} (hz : IsRep z) :
    |(z.re : ℝ)| ≤ 2 * Real.sqrt (qnorm z : ℝ) ∧
    |(z.im : ℝ)| ≤ 2 * Real.sqrt (qnorm z : ℝ) := by
  constructor
  · obtain ⟨_,_,ha,hb⟩ := hz.emb_bounds
    have hab : (Real.sqrt (qnorm z : ℝ))^2 = emb1 z * |emb2 z| := by
      rw [Real.sq_sqrt (by positivity), hz.qnorm_eq]
    have h := re_cone_bound hz.1 (Real.sqrt_nonneg _) ha hb.le hab
    rw [re_eq_emb_comb, abs_div, abs_of_pos sqrt21_pos, div_le_iff₀ sqrt21_pos]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos phi_pos, abs_of_neg phiBar_neg, abs_of_pos hz.1]
    rwa [add_comm]
  · have h := hz.im_bound
    nlinarith [abs_nonneg (z.im : ℝ), sqrt21_gt, Real.sqrt_nonneg (qnorm z : ℝ)]

lemma IsPrimary.emb_bounds {z : Q21} (hz : IsPrimary z) :
    Real.sqrt (qnorm z : ℝ) / etaR < emb2 z ∧
    emb2 z ≤ Real.sqrt (qnorm z : ℝ) ∧
    Real.sqrt (qnorm z : ℝ) ≤ emb1 z ∧
    emb1 z < etaR * Real.sqrt (qnorm z : ℝ) := by
  have h := hz.1.emb_bounds
  rwa [abs_of_pos hz.emb2_pos] at h

lemma IsPrimary.coord_bounds {z : Q21} (hz : IsPrimary z) :
    |(z.re : ℝ)| ≤ 2 * Real.sqrt (qnorm z : ℝ) ∧
    |(z.im : ℝ)| ≤ 2 * Real.sqrt (qnorm z : ℝ) := hz.1.coord_bounds

noncomputable def qRepBox (X : ℕ) : Finset Q21 :=
  let B : ℤ := 2 * (Nat.sqrt X + 1)
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).image (fun p => (⟨p.1, p.2⟩ : Q21))

noncomputable def qPrimaryBox (X : ℕ) : Finset Q21 := qRepBox X

noncomputable def qRepBall (X : ℕ) : Finset Q21 :=
  (qRepBox X).filter (fun z => IsRep z ∧ qnorm z ≤ X)

lemma mem_qRepBall {X : ℕ} {z : Q21} :
    z ∈ qRepBall X ↔ IsRep z ∧ qnorm z ≤ X := by
  simp only [qRepBall, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hrep, hle⟩
  obtain ⟨hre, him⟩ := hrep.coord_bounds
  have hsr_le : Real.sqrt (qnorm z : ℝ) ≤ (Nat.sqrt X + 1 : ℝ) := by
    have h1 : (qnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
    have h2 : (X : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' X
    have h3 : Real.sqrt (qnorm z : ℝ) ≤ Real.sqrt (((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (h1.trans h2.le)
    rw [Real.sqrt_sq (by positivity)] at h3
    simpa using h3
  set B : ℤ := 2 * (Nat.sqrt X + 1)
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
  simp only [qRepBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨z.re, z.im, ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩, by cases z; rfl⟩

noncomputable def qPrimaryBall (X : ℕ) : Finset Q21 :=
  (qRepBall X).filter (fun z => IsPrimary z)

lemma mem_qPrimaryBall {X : ℕ} {z : Q21} :
    z ∈ qPrimaryBall X ↔ IsPrimary z ∧ qnorm z ≤ X := by
  simp only [qPrimaryBall, Finset.mem_filter, mem_qRepBall]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hp, hle⟩
  · rintro ⟨hp, hle⟩; exact ⟨⟨hp.1, hle⟩, hp⟩

lemma qPrimaryBall_subset_qRepBall (X : ℕ) : qPrimaryBall X ⊆ qRepBall X :=
  Finset.filter_subset _ _

noncomputable def qRepPrimes (X : ℕ) : Finset Q21 :=
  (qRepBall X).filter (fun p => Prime p)

lemma mem_qRepPrimes {X : ℕ} {p : Q21} :
    p ∈ qRepPrimes X ↔ IsRep p ∧ Prime p ∧ qnorm p ≤ X := by
  simp only [qRepPrimes, Finset.mem_filter, mem_qRepBall]
  tauto

noncomputable def qPrimaryPrimes (X : ℕ) : Finset Q21 :=
  (qPrimaryBall X).filter (fun p => Prime p)

lemma mem_qPrimaryPrimes {X : ℕ} {p : Q21} :
    p ∈ qPrimaryPrimes X ↔ IsPrimary p ∧ Prime p ∧ qnorm p ≤ X := by
  simp only [qPrimaryPrimes, Finset.mem_filter, mem_qPrimaryBall]
  tauto

lemma qPrimaryPrimes_subset_qRepPrimes (X : ℕ) : qPrimaryPrimes X ⊆ qRepPrimes X := by
  intro p hp
  rw [mem_qPrimaryPrimes] at hp
  exact mem_qRepPrimes.mpr ⟨hp.1.1, hp.2.1, hp.2.2⟩

noncomputable def qDivisors (z : Q21) : Finset Q21 :=
  (qRepBall (qnorm z)).filter (fun d => d ∣ z)

lemma mem_qDivisors {z d : Q21} (hz : z ≠ 0) :
    d ∈ qDivisors z ↔ IsRep d ∧ d ∣ z := by
  simp only [qDivisors, Finset.mem_filter, mem_qRepBall]
  constructor
  · rintro ⟨⟨hp, _⟩, hd⟩; exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩
    refine ⟨⟨hp, ?_⟩, hd⟩
    exact Nat.le_of_dvd ((qnorm_pos_iff z).mpr hz) (qnorm_dvd_of_dvd hd)

noncomputable def qPrimeDivisors (z : Q21) : Finset Q21 :=
  (qDivisors z).filter (fun p => Prime p)

lemma mem_qPrimeDivisors {z p : Q21} (hz : z ≠ 0) :
    p ∈ qPrimeDivisors z ↔ IsRep p ∧ Prime p ∧ p ∣ z := by
  simp only [qPrimeDivisors, Finset.mem_filter, mem_qDivisors hz]
  tauto

noncomputable def qMu (z : Q21) : ℤ :=
  if z = 0 then 0
  else if Squarefree z then (-1 : ℤ) ^ (qPrimeDivisors z).card
  else 0

noncomputable def qLambda (z : Q21) : ℝ :=
  if h : ∃ (p : Q21) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) z then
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

lemma qPrimeDivisors_of_associated {x y : Q21} (h : Associated x y) :
    qPrimeDivisors x = qPrimeDivisors y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by rcases h with ⟨u, hu⟩; simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun h0 => hx (by
      rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
    ext p
    simp only [mem_qPrimeDivisors hx, mem_qPrimeDivisors hy, h.dvd_iff_dvd_right]

lemma qMu_of_associated {x y : Q21} (h : Associated x y) : qMu x = qMu y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by rcases h with ⟨u, hu⟩; simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun h0 => hx (by
      rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
    simp only [qMu, ite_eq_right_iff, h.squarefree_iff, qPrimeDivisors_of_associated h]
    split_ifs <;> simp [hx, hy]

lemma qMu_toRep (z : Q21) : qMu (toRep z) = qMu z := qMu_of_associated (toRep_associated z)

lemma qMu_abs_le_one (z : Q21) : |qMu z| ≤ 1 := by
  unfold qMu
  split_ifs <;> simp

lemma associated_of_prime_dvd_prime {p q : Q21} (hp : Prime p) (hq : Prime q) (h : p ∣ q) :
    Associated p q := by
  rcases h with ⟨c, rfl⟩
  have hc : IsUnit c := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
  exact ⟨hc.unit, rfl⟩

lemma associated_pow_of_associated {a b : Q21} (h : Associated a b) (k : ℕ) :
    Associated (a ^ k) (b ^ k) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u ^ k, by rw [mul_pow]; rfl⟩

lemma qLambda_nonneg (z : Q21) : 0 ≤ qLambda z := by
  unfold qLambda
  split_ifs with h
  · rcases Classical.choose_spec h with ⟨k, _, hp, _, _⟩
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ qnorm _ by
      have := two_le_qnorm_of_prime hp; omega))
  · exact le_rfl

lemma qLambda_of_associated {x y : Q21} (h : Associated x y) : qLambda x = qLambda y := by
  unfold qLambda
  have hiff : (∃ (p : Q21) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) x) ↔
      (∃ (p : Q21) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) y) := by
    constructor
    · rintro ⟨p, k, hp1, hp2, hk, ha⟩; exact ⟨p, k, hp1, hp2, hk, ha.trans h⟩
    · rintro ⟨p, k, hp1, hp2, hk, ha⟩; exact ⟨p, k, hp1, hp2, hk, ha.trans h.symm⟩
  by_cases hx : ∃ (p : Q21) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) x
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

lemma qLambda_toRep (z : Q21) : qLambda (toRep z) = qLambda z :=
  qLambda_of_associated (toRep_associated z)

lemma qLambda_prime {p : Q21} (hp : Prime p) : qLambda p = Real.log (qnorm p : ℝ) := by
  have hne : p ≠ 0 := hp.ne_zero
  have h1 : qLambda p = qLambda (toRep p) := qLambda_of_associated (toRep_associated p).symm
  rw [h1]
  set q := toRep p
  have hqp : Prime q := (toRep_associated p).prime_iff.mpr hp
  have hqprim : IsRep q := toRep_isRep hne
  have hex : ∃ (r : Q21) (k : ℕ), IsRep r ∧ Prime r ∧ 1 ≤ k ∧ Associated (r ^ k) q :=
    ⟨q, 1, hqprim, hqp, le_rfl, by simp⟩
  unfold qLambda
  rw [dite_cond_eq_true (eq_true hex)]
  set r := Classical.choose hex
  rcases Classical.choose_spec hex with ⟨k, _, hrp, hk, ha⟩
  have hdvd : r ∣ q := (dvd_pow_self r (by omega)).trans ha.dvd
  have hass : Associated r q := associated_of_prime_dvd_prime hrp hqp hdvd
  rw [qnorm_eq_of_associated hass, qnorm_toRep]

lemma qLambda_prime_pow {p : Q21} (hp : Prime p) {k : ℕ} (hk : 1 ≤ k) :
    qLambda (p ^ k) = Real.log (qnorm p : ℝ) := by
  have hne : p ≠ 0 := hp.ne_zero
  set q := toRep p
  have hqp : Prime q := (toRep_associated p).prime_iff.mpr hp
  have hqprim : IsRep q := toRep_isRep hne
  have haq : Associated (q ^ k) (p ^ k) := associated_pow_of_associated (toRep_associated p) k
  have hex : ∃ (r : Q21) (j : ℕ), IsRep r ∧ Prime r ∧ 1 ≤ j ∧ Associated (r ^ j) (p ^ k) :=
    ⟨q, k, hqprim, hqp, hk, haq⟩
  unfold qLambda
  rw [dite_cond_eq_true (eq_true hex)]
  set r := Classical.choose hex
  rcases Classical.choose_spec hex with ⟨j, _, hrp, hj, ha⟩
  have hdvd : r ∣ p ^ k := (dvd_pow_self r (by omega)).trans ha.dvd
  have hrp_dvd : r ∣ p := hrp.dvd_of_dvd_pow hdvd
  have hass : Associated r p := associated_of_prime_dvd_prime hrp hp hrp_dvd
  rw [qnorm_eq_of_associated hass]

lemma qLambda_le_log_qnorm {z : Q21} (hz : z ≠ 0) :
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

lemma main_of_primary_targets
    (hmain : ∃ N : ℕ, ∀ z : Q21, IsPrimary z → N ≤ qnorm z →
      ∃ p q r : Q21, Prime p ∧ Prime q ∧ Prime r ∧
        IsTP p ∧ IsTP q ∧ IsTP r ∧ p + q + r = z) :
    ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 5 1, 0 < 2 * z.re + z.im → 0 < z.norm →
      (N : ℤ) ≤ z.norm →
      ∃ p q r : QuadraticAlgebra ℤ 5 1, Prime p ∧ Prime q ∧ Prime r ∧
        0 < 2 * p.re + p.im ∧ 0 < p.norm ∧ 0 < 2 * q.re + q.im ∧ 0 < q.norm ∧ 0 < 2 * r.re + r.im ∧ 0 < r.norm ∧
        p + q + r = z := by
  rcases hmain with ⟨N, hN⟩
  refine ⟨N, fun z htr hnm hge => ?_⟩
  have htp : IsTP z := ⟨htr, hnm⟩
  rcases exists_unique_etaZpow_isPrimary htp with ⟨k, hk, _⟩
  set w : Q21 := etaZpow k * z with hw_def
  have hw_norm : qnorm w = qnorm z := qnorm_etaZpow_mul k z
  have hNle : N ≤ qnorm w := by
    rw [hw_norm, qnorm]
    have : (N : ℤ) ≤ (z.norm.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg hnm.le]; exact hge
    exact_mod_cast this
  rcases hN w hk hNle with ⟨p, q, r, hp, hq, hr, hptp, hqtp, hrtp, hsum⟩
  set u : Q21 := etaZpow (-k) with hu_def
  have hu : IsUnit u := isUnit_etaZpow (-k)
  have hutp : IsTP u := isTP_etaZpow (-k)
  refine ⟨u * p, u * q, u * r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (associated_unit_mul_left p u hu).prime_iff.mpr hp
  · exact (associated_unit_mul_left q u hu).prime_iff.mpr hq
  · exact (associated_unit_mul_left r u hu).prime_iff.mpr hr
  · exact (hutp.mul hptp).1
  · exact (hutp.mul hptp).2
  · exact (hutp.mul hqtp).1
  · exact (hutp.mul hqtp).2
  · exact (hutp.mul hrtp).1
  · exact (hutp.mul hrtp).2
  · calc u * p + u * q + u * r = u * (p + q + r) := by ring
      _ = etaZpow (-k) * (etaZpow k * z) := by rw [hsum]
      _ = (etaZpow (-k) * etaZpow k) * z := by ring
      _ = z := by rw [etaZpow_neg_mul, one_mul]

end Q21Mitsui
