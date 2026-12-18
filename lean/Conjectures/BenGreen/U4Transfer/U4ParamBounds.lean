import Mathlib
import Conjectures.BenGreen.U4Transfer.U4Transfer

/-!
# Section 9 Logarithmic Parameter Bounds

Proves all explicit base-`p` logarithmic inequalities from Section 9 of the blueprint:
- `R_param_le_500_X`: `R_param p A c delta <= 500 * X_param p A c delta`,
- `theta_param_ge_target`: `p ^ (-(4 * CD + 58000) * Y) <= theta_param p A c delta`,
- `eta_mode_param_ge_target`: `p ^ (-(34 + 4 * CD) * X) <= eta_mode_param p A c delta`,
together with positivity and unit-interval bounds for all intermediate parameters.
-/

open scoped BigOperators

namespace Conjectures.BenGreen.U4Transfer.U4ParamBounds

noncomputable section

open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.MatrixExact

/-! ## Section 1: Basic `ellp` Algebra for `5 <= p` -/

lemma log_p_pos {p : ℕ} (hp : 2 ≤ p) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < p))

lemma ellp_mul {p : ℕ} (hp : 2 ≤ p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ellp p (x * y) = ellp p x + ellp p y := by
  unfold ellp
  have h1 : 1 / (x * y) = (1 / x) * (1 / y) := by field_simp
  rw [h1, Real.log_mul (by positivity) (by positivity), add_div]

lemma ellp_div {p : ℕ} (hp : 2 ≤ p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ellp p (x / y) = ellp p x - ellp p y := by
  unfold ellp
  have h1 : 1 / (x / y) = (1 / x) / (1 / y) := by field_simp
  rw [h1, Real.log_div (by positivity) (by positivity), sub_div]

lemma ellp_pow {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ellp p (x ^ k) = (k : ℝ) * ellp p x := by
  unfold ellp
  have h1 : 1 / (x ^ k) = (1 / x) ^ k := by rw [one_div_pow]
  rw [h1, Real.log_pow, mul_div_assoc]

lemma ellp_rpow {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x) (r : ℝ) :
    ellp p (x ^ r) = r * ellp p x := by
  unfold ellp
  have h1 : 1 / (x ^ r) = (1 / x) ^ r := by
    rw [one_div, one_div, Real.inv_rpow (le_of_lt hx)]
  rw [h1, Real.log_rpow (by positivity), mul_div_assoc]

lemma ellp_inv_nat {p : ℕ} (hp : 2 ≤ p) {m : ℕ} (hm : 0 < m) :
    ellp p (1 / (m : ℝ)) = Real.log (m : ℝ) / Real.log (p : ℝ) := by
  unfold ellp
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [one_div_one_div]

lemma ellp_div_nat {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    ellp p (x / (m : ℝ)) = ellp p x + Real.log (m : ℝ) / Real.log (p : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [div_eq_mul_one_div, ellp_mul hp hx (by positivity), ellp_inv_nat hp hm]

lemma ellp_p_rpow {p : ℕ} (hp : 2 ≤ p) (r : ℝ) :
    ellp p ((p : ℝ) ^ (-r)) = r := by
  unfold ellp
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog : Real.log (p : ℝ) ≠ 0 := ne_of_gt (log_p_pos hp)
  have h1 : 1 / ((p : ℝ) ^ (-r)) = (p : ℝ) ^ r := by
    rw [one_div, ← Real.rpow_neg (le_of_lt hp0), neg_neg]
  rw [h1, Real.log_rpow hp0]
  field_simp [hlog]

lemma ellp_le_of_ge {p : ℕ} (hp : 2 ≤ p) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ellp p y ≤ ellp p x := by
  unfold ellp
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hlog : 0 < Real.log (p : ℝ) := log_p_pos hp
  have hinv : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx hxy
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hinv) (le_of_lt hlog)

lemma rpow_neg_le_of_ellp_le {p : ℕ} (hp : 2 ≤ p) {x B : ℝ} (hx : 0 < x) (hB : ellp p x ≤ B) :
    (p : ℝ) ^ (-B) ≤ x := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  rw [← rpow_neg_ellp hp hx]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

lemma log_nat_div_log_p_le {p m k : ℕ} (hp : 2 ≤ p) (hm : 0 < m) (hle : m ≤ p ^ k) :
    Real.log (m : ℝ) / Real.log (p : ℝ) ≤ (k : ℝ) := by
  have hlogp : 0 < Real.log (p : ℝ) := log_p_pos hp
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcast : (m : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hle
  have hlogm : Real.log (m : ℝ) ≤ (k : ℝ) * Real.log (p : ℝ) := by
    calc
      Real.log (m : ℝ) ≤ Real.log ((p : ℝ) ^ k) := Real.log_le_log hm0 hcast
      _ = (k : ℝ) * Real.log (p : ℝ) := Real.log_pow (p : ℝ) k
  exact (div_le_iff₀ hlogp).mpr hlogm

lemma log2_le_one {p : ℕ} (hp : 5 ≤ p) : Real.log (2 : ℝ) / Real.log (p : ℝ) ≤ 1 := by
  simpa using log_nat_div_log_p_le (p := p) (m := 2) (k := 1) (by omega) (by norm_num) (by rw [pow_one]; omega)

lemma log4_le_one {p : ℕ} (hp : 5 ≤ p) : Real.log (4 : ℝ) / Real.log (p : ℝ) ≤ 1 := by
  simpa using log_nat_div_log_p_le (p := p) (m := 4) (k := 1) (by omega) (by norm_num) (by rw [pow_one]; omega)

lemma log8_le_two {p : ℕ} (hp : 5 ≤ p) : Real.log (8 : ℝ) / Real.log (p : ℝ) ≤ 2 := by
  have h8 : 8 ≤ p ^ 2 := by nlinarith
  simpa using log_nat_div_log_p_le (p := p) (m := 8) (k := 2) (by omega) (by norm_num) h8

lemma log10_le_two {p : ℕ} (hp : 5 ≤ p) : Real.log (10 : ℝ) / Real.log (p : ℝ) ≤ 2 := by
  have h10 : 10 ≤ p ^ 2 := by nlinarith
  simpa using log_nat_div_log_p_le (p := p) (m := 10) (k := 2) (by omega) (by norm_num) h10

lemma log16_le_two {p : ℕ} (hp : 5 ≤ p) : Real.log (16 : ℝ) / Real.log (p : ℝ) ≤ 2 := by
  have h16 : 16 ≤ p ^ 2 := by nlinarith
  simpa using log_nat_div_log_p_le (p := p) (m := 16) (k := 2) (by omega) (by norm_num) h16

lemma log64_le_three {p : ℕ} (hp : 5 ≤ p) : Real.log (64 : ℝ) / Real.log (p : ℝ) ≤ 3 := by
  have h64 : 64 ≤ p ^ 3 := by
    have : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
    omega
  simpa using log_nat_div_log_p_le (p := p) (m := 64) (k := 3) (by omega) (by norm_num) h64

lemma log100_le_three {p : ℕ} (hp : 5 ≤ p) : Real.log (100 : ℝ) / Real.log (p : ℝ) ≤ 3 := by
  have h100 : 100 ≤ p ^ 3 := by
    have : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
    omega
  simpa using log_nat_div_log_p_le (p := p) (m := 100) (k := 3) (by omega) (by norm_num) h100

/-! ## Section 2: Positivity and Unit Bounds for All Blueprint Parameters -/

lemma q1_pos {δ : ℝ} (hδ0 : 0 < δ) : 0 < q1_param δ := by
  unfold q1_param; positivity

lemma q1_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : q1_param δ ≤ 1 := by
  unfold q1_param
  have : δ ^ (16 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
  linarith

lemma t1_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < t1_param A c δ := by
  unfold t1_param
  exact mul_pos hc0 (Real.rpow_pos_of_pos (q1_pos hδ0) _)

lemma t1_le_one {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    t1_param A c δ ≤ 1 := by
  unfold t1_param
  have hq : (q1_param δ) ^ (A / 8) ≤ 1 :=
    Real.rpow_le_one (le_of_lt (q1_pos hδ0)) (q1_le_one hδ0 hδ1) (by linarith)
  nlinarith

lemma b_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < b_param A c δ := by
  unfold b_param; have := t1_pos (A := A) hc0 hδ0; positivity

lemma b_le_one {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    b_param A c δ ≤ 1 := by
  unfold b_param
  have h1 : (t1_param A c δ) ^ (8 : ℕ) ≤ 1 :=
    pow_le_one₀ (le_of_lt (t1_pos hc0 hδ0)) (t1_le_one hA hc0 hc1 hδ0 hδ1)
  linarith

lemma rho_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < rho_param A c δ := by
  unfold rho_param; have := t1_pos (A := A) hc0 hδ0; positivity

lemma u_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < u_param A c δ := by
  unfold u_param; have := b_pos (A := A) hc0 hδ0; positivity

lemma u_le_one {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    u_param A c δ ≤ 1 := by
  unfold u_param; linarith [b_le_one hA hc0 hc1 hδ0 hδ1]

lemma beta_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < beta_param A c δ := by
  unfold beta_param
  have h1 := rho_pos (A := A) hc0 hδ0
  have h2 := u_pos (A := A) hc0 hδ0
  positivity

lemma beta_le_one {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    beta_param A c δ ≤ 1 := by
  unfold beta_param rho_param
  have ht1 := t1_le_one hA hc0 hc1 hδ0 hδ1
  have ht0 := t1_pos (A := A) hc0 hδ0
  have hr : (t1_param A c δ) ^ (16 : ℕ) / 4 ≤ 1 := by
    have : (t1_param A c δ) ^ (16 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt ht0) ht1
    linarith
  have hu : (u_param A c δ) ^ (9 : ℕ) ≤ 1 :=
    pow_le_one₀ (le_of_lt (u_pos hc0 hδ0)) (u_le_one hA hc0 hc1 hδ0 hδ1)
  have hr0 : 0 ≤ (t1_param A c δ) ^ (16 : ℕ) / 4 := by positivity
  have hu0 : 0 ≤ (u_param A c δ) ^ (9 : ℕ) := pow_nonneg (u_pos hc0 hδ0).le 9
  nlinarith

lemma gamma_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < gamma_param A c δ := by
  unfold gamma_param; have := beta_pos (A := A) hc0 hδ0; positivity

lemma gamma_le_one {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    gamma_param A c δ ≤ 1 := by
  unfold gamma_param
  have h1 : δ ^ (16 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
  have h2 := beta_le_one hA hc0 hc1 hδ0 hδ1
  have h0 := beta_pos (A := A) hc0 hδ0
  nlinarith

lemma alpha_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < alpha_param A c δ := by
  unfold alpha_param
  have h1 : 0 < gamma_param A c δ * (u_param A c δ) ^ (3 : ℕ) := by
    have := gamma_pos (A := A) hc0 hδ0
    have := u_pos (A := A) hc0 hδ0
    positivity
  have h2 : 0 < (64 : ℝ) ^ (-(A / 4)) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : 0 < (gamma_param A c δ * (u_param A c δ) ^ (3 : ℕ)) ^ (4 * A) :=
    Real.rpow_pos_of_pos h1 _
  positivity

lemma alpha_le_one {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    alpha_param A c δ ≤ 1 := by
  unfold alpha_param
  have hc2 : c ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hc0) hc1
  have h64 : (64 : ℝ) ^ (-(A / 4)) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num)]
    have hge : (1 : ℝ) ≤ (64 : ℝ) ^ (A / 4) := Real.one_le_rpow (by norm_num) (by linarith)
    exact inv_le_one_of_one_le₀ hge
  have hgu0 : 0 < gamma_param A c δ * (u_param A c δ) ^ (3 : ℕ) := by
    have := gamma_pos (A := A) hc0 hδ0
    have := u_pos (A := A) hc0 hδ0
    positivity
  have hgu1 : gamma_param A c δ * (u_param A c δ) ^ (3 : ℕ) ≤ 1 := by
    have h1 := gamma_le_one hA hc0 hc1 hδ0 hδ1
    have h2 : (u_param A c δ) ^ (3 : ℕ) ≤ 1 :=
      pow_le_one₀ (le_of_lt (u_pos hc0 hδ0)) (u_le_one hA hc0 hc1 hδ0 hδ1)
    have h0 := gamma_pos (A := A) hc0 hδ0
    have hu0 : 0 ≤ (u_param A c δ) ^ (3 : ℕ) := pow_nonneg (u_pos hc0 hδ0).le 3
    nlinarith
  have hguA : (gamma_param A c δ * (u_param A c δ) ^ (3 : ℕ)) ^ (4 * A) ≤ 1 :=
    Real.rpow_le_one (le_of_lt hgu0) hgu1 (by linarith)
  have h64pos : 0 ≤ (64 : ℝ) ^ (-(A / 4)) := Real.rpow_nonneg (by norm_num) _
  have hguApos : 0 ≤ (gamma_param A c δ * (u_param A c δ) ^ (3 : ℕ)) ^ (4 * A) :=
    Real.rpow_nonneg (le_of_lt hgu0) _
  have hprod1 : c ^ (2 : ℕ) * (64 : ℝ) ^ (-(A / 4)) ≤ 1 := by nlinarith
  nlinarith

lemma J_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 1 ≤ J_param A c δ := by
  unfold J_param
  have hu : 0 < u_param A c δ := u_pos hc0 hδ0
  have ha : 0 < alpha_param A c δ := alpha_pos hc0 hδ0
  have hpos : 0 < (u_param A c δ) ^ (-10 : ℤ) * (alpha_param A c δ) ^ (-9 : ℤ) := by
    rw [zpow_neg, zpow_neg]
    positivity
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))

lemma kappa_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < kappa_param A c δ := by
  unfold kappa_param; have := t1_pos (A := A) hc0 hδ0; positivity

lemma eps0_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < eps0_param A c δ := by
  unfold eps0_param
  have := u_pos (A := A) hc0 hδ0
  have := kappa_pos (A := A) hc0 hδ0
  positivity

lemma eta0_pos {A c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) : 0 < eta0_param A c δ := by
  unfold eta0_param; have := eps0_pos (A := A) hc0 hδ0; positivity

lemma R_param_ge_one {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ R_param p A c δ := by
  unfold R_param
  have hη0 := eta0_pos (A := A) hc0 hδ0
  have hη1 : eta0_param A c δ ≤ 1 := by
    unfold eta0_param eps0_param kappa_param
    have ht1 := t1_le_one hA hc0 hc1 hδ0 hδ1
    have ht0 := t1_pos (A := A) hc0 hδ0
    have hδ16 : δ ^ (16 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
    have ht2 : (t1_param A c δ) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt ht0) ht1
    have hk : δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10 ≤ 1 := by nlinarith
    have hu := u_le_one hA hc0 hc1 hδ0 hδ1
    have hu0 := u_pos (A := A) hc0 hδ0
    have hk0 : 0 ≤ δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10 := by positivity
    have huk : u_param A c δ * (δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10) ≤ 1 := by nlinarith
    have h4 : (u_param A c δ * (δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10)) ^ (4 : ℕ) ≤ 1 :=
      pow_le_one₀ (by positivity) huk
    linarith
  have hell : 0 ≤ ellp p (eta0_param A c δ) := ellp_nonneg (by omega) hη0 hη1
  have hr0 : (0 : ℝ) ≤ (r0_param p A c δ : ℝ) := Nat.cast_nonneg _
  linarith

/-! ## Section 3: Blueprint Section 9 Logarithmic Table -/

lemma X_ge_one {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ X_param p A c δ := by
  unfold X_param
  have hL := L_param_ge_one (p := p) (by omega) hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_c_le_X {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p c ≤ X_param p A c δ := by
  unfold X_param L_param
  have hA0 : A ≠ 0 := by linarith
  have hδ : 0 ≤ ellp p δ := ellp_nonneg (by omega) hδ0 hδ1
  have h1 : A * (1 + ellp p c / A + ellp p δ) = A + ellp p c + A * ellp p δ := by
    field_simp [hA0]
  rw [h1]
  nlinarith

lemma A_mul_ellp_delta_le_X {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    A * ellp p δ ≤ X_param p A c δ := by
  unfold X_param L_param
  have hc : 0 ≤ ellp p c / A := div_nonneg (ellp_nonneg (by omega) hc0 hc1) (by linarith)
  nlinarith

lemma A_le_X {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    A ≤ X_param p A c δ := by
  unfold X_param
  have hL := L_param_ge_one (p := p) (by omega) hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma A_mul_X_eq_Y {p : ℕ} (A c δ : ℝ) :
    A * X_param p A c δ = Y_param p A c δ := by
  unfold X_param Y_param; ring

lemma ellp_t1_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (t1_param A c δ) ≤ 4 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold t1_param q1_param
  rw [ellp_mul hp2 hc0 (Real.rpow_pos_of_pos (by positivity) _),
      ellp_rpow hp2 (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ellp_div_nat hp2 (by positivity) (m := 2) (by norm_num),
      ellp_pow hp2 hδ0 16]
  norm_num only [Nat.cast_ofNat]
  have hlog2 := log2_le_one hp
  have hcX := ellp_c_le_X hp hA hc0 hc1 hδ0 hδ1
  have hAd := A_mul_ellp_delta_le_X hp hA hc0 hc1 hδ0 hδ1
  have hAX := A_le_X hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_b_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (b_param A c δ) ≤ 34 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold b_param
  have ht0 := t1_pos (A := A) hc0 hδ0
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ellp_div_nat hp2 (by positivity) (m := 8) (by norm_num), ellp_pow hp2 ht0 8]
  norm_num only [Nat.cast_ofNat]
  have ht1 := ellp_t1_le hp hA hc0 hc1 hδ0 hδ1
  have hlog8 := log8_le_two hp
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_u_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (u_param A c δ) ≤ 34 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold u_param b_param
  have ht0 := t1_pos (A := A) hc0 hδ0
  have heq : (t1_param A c δ) ^ (8 : ℕ) / 8 / 2 = (t1_param A c δ) ^ (8 : ℕ) / (16 : ℕ) := by
    push_cast; ring
  rw [heq, ellp_div_nat hp2 (by positivity) (m := 16) (by norm_num), ellp_pow hp2 ht0 8]
  norm_num only [Nat.cast_ofNat]
  have ht1 := ellp_t1_le hp hA hc0 hc1 hδ0 hδ1
  have hlog16 := log16_le_two hp
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_rho_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (rho_param A c δ) ≤ 65 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold rho_param
  have ht0 := t1_pos (A := A) hc0 hδ0
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ellp_div_nat hp2 (by positivity) (m := 4) (by norm_num), ellp_pow hp2 ht0 16]
  norm_num only [Nat.cast_ofNat]
  have ht1 := ellp_t1_le hp hA hc0 hc1 hδ0 hδ1
  have hlog4 := log4_le_one hp
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_beta_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (beta_param A c δ) ≤ 371 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold beta_param
  have hr0 := rho_pos (A := A) hc0 hδ0
  have hu0 := u_pos (A := A) hc0 hδ0
  rw [ellp_mul hp2 hr0 (by positivity), ellp_pow hp2 hu0 9]
  norm_num only [Nat.cast_ofNat]
  have hr := ellp_rho_le hp hA hc0 hc1 hδ0 hδ1
  have hu := ellp_u_le hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_gamma_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (gamma_param A c δ) ≤ 390 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold gamma_param
  have hb0 := beta_pos (A := A) hc0 hδ0
  rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, ellp_div_nat hp2 (by positivity) (m := 100) (by norm_num),
      ellp_mul hp2 (by positivity) hb0,
      ellp_pow hp2 hδ0 16]
  norm_num only [Nat.cast_ofNat]
  have hb := ellp_beta_le hp hA hc0 hc1 hδ0 hδ1
  have hlog100 := log100_le_three hp
  have hAd := A_mul_ellp_delta_le_X hp hA hc0 hc1 hδ0 hδ1
  have hd : ellp p δ ≤ X_param p A c δ := by
    have hd0 := ellp_nonneg hp2 hδ0 hδ1
    nlinarith
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_alpha_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (alpha_param A c δ) ≤ 2000 * Y_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold alpha_param
  have hg0 := gamma_pos (A := A) hc0 hδ0
  have hu0 := u_pos (A := A) hc0 hδ0
  have h64pos : 0 < (64 : ℝ) ^ (-(A / 4)) := Real.rpow_pos_of_pos (by norm_num) _
  have hgu0 : 0 < gamma_param A c δ * (u_param A c δ) ^ (3 : ℕ) := by positivity
  rw [ellp_mul hp2 (by positivity) (Real.rpow_pos_of_pos hgu0 _),
      ellp_mul hp2 (by positivity) h64pos,
      ellp_pow hp2 hc0 2,
      ellp_rpow hp2 (by norm_num),
      ellp_rpow hp2 hgu0,
      ellp_mul hp2 hg0 (by positivity),
      ellp_pow hp2 hu0 3]
  norm_num only [Nat.cast_ofNat]
  have h64 : ellp p (64 : ℝ) = -(Real.log (64 : ℝ) / Real.log (p : ℝ)) := by
    unfold ellp
    rw [one_div, Real.log_inv, neg_div]
  rw [h64]
  have hlog64 := log64_le_three hp
  have hcX := ellp_c_le_X hp hA hc0 hc1 hδ0 hδ1
  have hg := ellp_gamma_le hp hA hc0 hc1 hδ0 hδ1
  have hu := ellp_u_le hp hA hc0 hc1 hδ0 hδ1
  have hAX := A_le_X hp hA hc0 hc1 hδ0 hδ1
  have hXY := X_param_le_Y_param hp2 hA hc0 hc1 hδ0 hδ1
  have hAXY : A * X_param p A c δ = Y_param p A c δ := A_mul_X_eq_Y A c δ
  nlinarith

lemma log_J_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (J_param A c δ : ℝ) / Real.log (p : ℝ) ≤ 19000 * Y_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  have hlogp : 0 < Real.log (p : ℝ) := log_p_pos hp2
  have hu0 := u_pos (A := A) hc0 hδ0
  have hu1 := u_le_one hA hc0 hc1 hδ0 hδ1
  have ha0 := alpha_pos (A := A) hc0 hδ0
  have ha1 := alpha_le_one hA hc0 hc1 hδ0 hδ1
  set Z : ℝ := (u_param A c δ) ^ (-10 : ℤ) * (alpha_param A c δ) ^ (-9 : ℤ)
  have hZ1 : 1 ≤ Z := by
    have h1 : 1 ≤ (u_param A c δ) ^ (-10 : ℤ) := by
      rw [zpow_neg]
      rw [zpow_ofNat]
      exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ (le_of_lt hu0) hu1)
    have h2 : 1 ≤ (alpha_param A c δ) ^ (-9 : ℤ) := by
      rw [zpow_neg]
      rw [zpow_ofNat]
      exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ (le_of_lt ha0) ha1)
    nlinarith
  have hJle : (J_param A c δ : ℝ) ≤ 2 * Z := by
    unfold J_param
    have hlt : (Nat.ceil Z : ℝ) < Z + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hJpos : (0 : ℝ) < (J_param A c δ : ℝ) := by exact_mod_cast J_pos (A := A) hc0 hδ0
  have hlogJ : Real.log (J_param A c δ : ℝ) / Real.log (p : ℝ) ≤
      Real.log (2 : ℝ) / Real.log (p : ℝ) + Real.log Z / Real.log (p : ℝ) := by
    have h1 : Real.log (J_param A c δ : ℝ) ≤ Real.log (2 * Z) := Real.log_le_log hJpos hJle
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hlogp)
    linarith [add_div (Real.log (2 : ℝ)) (Real.log Z) (Real.log (p : ℝ))]
  have hlogZ : Real.log Z / Real.log (p : ℝ) =
      10 * ellp p (u_param A c δ) + 9 * ellp p (alpha_param A c δ) := by
    have hZeq : Z = (1 / u_param A c δ) ^ (10 : ℕ) * (1 / alpha_param A c δ) ^ (9 : ℕ) := by
      simp only [Z, zpow_neg, one_div, inv_pow]
      rfl
    rw [hZeq, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_pow, add_div, mul_div_assoc, mul_div_assoc]
    rfl
  rw [hlogZ] at hlogJ
  have hlog2 := log2_le_one hp
  have hu := ellp_u_le hp hA hc0 hc1 hδ0 hδ1
  have ha := ellp_alpha_le hp hA hc0 hc1 hδ0 hδ1
  have hXY := X_param_le_Y_param hp2 hA hc0 hc1 hδ0 hδ1
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_kappa_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (kappa_param A c δ) ≤ 26 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold kappa_param
  have ht0 := t1_pos (A := A) hc0 hδ0
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, ellp_div_nat hp2 (by positivity) (m := 10) (by norm_num),
      ellp_mul hp2 (by positivity) (by positivity),
      ellp_pow hp2 hδ0 16, ellp_pow hp2 ht0 2]
  norm_num only [Nat.cast_ofNat]
  have ht1 := ellp_t1_le hp hA hc0 hc1 hδ0 hδ1
  have hlog10 := log10_le_two hp
  have hAd := A_mul_ellp_delta_le_X hp hA hc0 hc1 hδ0 hδ1
  have hd : ellp p δ ≤ X_param p A c δ := by
    have hd0 := ellp_nonneg hp2 hδ0 hδ1
    nlinarith
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_eps0_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (eps0_param A c δ) ≤ 240 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold eps0_param
  have hu0 := u_pos (A := A) hc0 hδ0
  have hk0 := kappa_pos (A := A) hc0 hδ0
  rw [ellp_pow hp2 (by positivity) 4, ellp_mul hp2 hu0 hk0]
  norm_num only [Nat.cast_ofNat]
  have hu := ellp_u_le hp hA hc0 hc1 hδ0 hδ1
  have hk := ellp_kappa_le hp hA hc0 hc1 hδ0 hδ1
  nlinarith

lemma ellp_eta0_le {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ellp p (eta0_param A c δ) ≤ 241 * X_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  unfold eta0_param
  have he0 := eps0_pos (A := A) hc0 hδ0
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ellp_div_nat hp2 he0 (m := 2) (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  have he := ellp_eps0_le hp hA hc0 hc1 hδ0 hδ1
  have hlog2 := log2_le_one hp
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  nlinarith

/-- Master Section 9 rank-budget bound: `R_param <= 500 * X_param`. -/
theorem R_param_le_500_X {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    R_param p A c δ ≤ 500 * X_param p A c δ := by
  unfold R_param r0_param
  have hη := ellp_eta0_le hp hA hc0 hc1 hδ0 hδ1
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  have hη0 := eta0_pos (A := A) hc0 hδ0
  have hη1 : eta0_param A c δ ≤ 1 := by
    unfold eta0_param eps0_param kappa_param
    have ht1 := t1_le_one hA hc0 hc1 hδ0 hδ1
    have ht0 := t1_pos (A := A) hc0 hδ0
    have hδ16 : δ ^ (16 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
    have ht2 : (t1_param A c δ) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt ht0) ht1
    have hk : δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10 ≤ 1 := by nlinarith
    have hu := u_le_one hA hc0 hc1 hδ0 hδ1
    have hu0 := u_pos (A := A) hc0 hδ0
    have hk0 : 0 ≤ δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10 := by positivity
    have huk : u_param A c δ * (δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10) ≤ 1 := by nlinarith
    have h4 : (u_param A c δ * (δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10)) ^ (4 : ℕ) ≤ 1 :=
      pow_le_one₀ (by positivity) huk
    linarith
  have hnonneg : 0 ≤ ellp p (eta0_param A c δ) := ellp_nonneg (by omega) hη0 hη1
  have hceil : (Nat.ceil (ellp p (eta0_param A c δ)) : ℝ) < ellp p (eta0_param A c δ) + 1 :=
    Nat.ceil_lt_add_one hnonneg
  linarith

set_option maxRecDepth 4096 in
/-- Master Section 9 `theta_param` lower bound: `p ^ (-(4*CD + 58000)*Y) <= theta_param`. -/
theorem theta_param_ge_target {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (p : ℝ) ^ (-((4 * CD + 58000) * Y_param p A c δ)) ≤ theta_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ4pos : 0 < theta4_param p A c δ := by
    unfold theta4_param
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hp0 _)
  have hβpos := beta_pos (A := A) hc0 hδ0
  have hJpos : (0 : ℝ) < (J_param A c δ : ℝ) := by exact_mod_cast J_pos (A := A) hc0 hδ0
  have hθpos : 0 < theta_param p A c δ := by
    unfold theta_param; positivity
  apply rpow_neg_le_of_ellp_le hp2 hθpos
  unfold theta_param theta4_param
  have hmul : c ^ (2 : ℕ) * (p : ℝ) ^ (-4 * A * Dstar (R_param p A c δ)) * beta_param A c δ /
      (2 * (J_param A c δ : ℝ) ^ (3 : ℕ)) =
      (c ^ (2 : ℕ) * (p : ℝ) ^ (-(4 * A * Dstar (R_param p A c δ))) * beta_param A c δ) /
      ((2 * (J_param A c δ) ^ 3 : ℕ) : ℝ) := by
    push_cast
    simp only [neg_mul]
  rw [hmul]
  have hnum_pos :
      0 < c ^ (2 : ℕ) * (p : ℝ) ^ (-(4 * A * Dstar (R_param p A c δ))) * beta_param A c δ := by
    have := Real.rpow_pos_of_pos hp0 (-(4 * A * Dstar (R_param p A c δ)))
    positivity
  have hden_pos : 0 < 2 * (J_param A c δ) ^ 3 := by
    have := J_pos (A := A) hc0 hδ0
    positivity
  rw [ellp_div_nat hp2 hnum_pos hden_pos,
      ellp_mul hp2 (by have := Real.rpow_pos_of_pos hp0 (-(4 * A * Dstar (R_param p A c δ))); positivity) hβpos,
      ellp_mul hp2 (by positivity) (Real.rpow_pos_of_pos hp0 _),
      ellp_pow hp2 hc0 2,
      ellp_p_rpow hp2 (4 * A * Dstar (R_param p A c δ))]
  have hlogden :
      Real.log ((2 * (J_param A c δ) ^ 3 : ℕ) : ℝ) / Real.log (p : ℝ) =
      Real.log (2 : ℝ) / Real.log (p : ℝ) + 3 * (Real.log (J_param A c δ : ℝ) / Real.log (p : ℝ)) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, mul_div_assoc]
    norm_num only [Nat.cast_ofNat]
  rw [hlogden]
  norm_num only [Nat.cast_ofNat]
  have hD : Dstar (R_param p A c δ) ≤ CD * X_param p A c δ :=
    Dstar_le_CD_mul_X (R_param_le_500_X hp hA hc0 hc1 hδ0 hδ1)
  have hAD : 4 * A * Dstar (R_param p A c δ) ≤ 4 * CD * Y_param p A c δ := by
    rw [← A_mul_X_eq_Y]
    exact (mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 4 * A)).trans_eq (by ring)
  have hcX := ellp_c_le_X hp hA hc0 hc1 hδ0 hδ1
  have hβ := ellp_beta_le hp hA hc0 hc1 hδ0 hδ1
  have hlog2 := log2_le_one hp
  have hlogJ := log_J_le hp hA hc0 hc1 hδ0 hδ1
  have hXY := X_param_le_Y_param hp2 hA hc0 hc1 hδ0 hδ1
  have hX1 := X_ge_one hp hA hc0 hc1 hδ0 hδ1
  nlinarith

set_option maxRecDepth 4096 in
/-- Master Section 9 `eta_mode_param` lower bound: `p ^ (-(34 + 4*CD)*X) <= eta_mode_param`. -/
theorem eta_mode_param_ge_target {p : ℕ} (hp : 5 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (p : ℝ) ^ (-((34 + 4 * CD) * X_param p A c δ)) ≤ eta_mode_param p A c δ := by
  have hp2 : 2 ≤ p := by omega
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hb0 := b_pos (A := A) hc0 hδ0
  have hηpos : 0 < eta_mode_param p A c δ := by
    unfold eta_mode_param
    exact mul_pos hb0 (Real.rpow_pos_of_pos hp0 _)
  apply rpow_neg_le_of_ellp_le hp2 hηpos
  unfold eta_mode_param
  have heq : b_param A c δ * (p : ℝ) ^ (-4 * Dstar (R_param p A c δ)) =
      b_param A c δ * (p : ℝ) ^ (-(4 * Dstar (R_param p A c δ))) := by
    simp only [neg_mul]
  rw [heq, ellp_mul hp2 hb0 (Real.rpow_pos_of_pos hp0 _),
      ellp_p_rpow hp2 (4 * Dstar (R_param p A c δ))]
  have hb := ellp_b_le hp hA hc0 hc1 hδ0 hδ1
  have hD : Dstar (R_param p A c δ) ≤ CD * X_param p A c δ :=
    Dstar_le_CD_mul_X (R_param_le_500_X hp hA hc0 hc1 hδ0 hδ1)
  nlinarith

end

end Conjectures.BenGreen.U4Transfer.U4ParamBounds
