import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime.Basics

namespace LebesgueNagellOddPrime

namespace Farey

open Zsqrtd

/-- The Thue binary form F_{2,p,r}(a, b) = Im((1 + sqrt(2))^r * (a + b*sqrt(2))^p). -/
def thueEval (p r : ℕ) (a b : ℤ) : ℤ :=
  (fundUnit ^ r * (⟨a, b⟩ : ℤ√2) ^ p).im

lemma thueEval_neg (p r : ℕ) (hodd : Odd p) (a b : ℤ) :
    thueEval p r (-a) (-b) = -thueEval p r a b := by
  unfold thueEval
  have h1 : (⟨-a, -b⟩ : ℤ√2) = -⟨a, b⟩ := by ext <;> simp
  rw [h1, hodd.neg_pow, mul_neg, Zsqrtd.im_neg]

lemma thueEval_smul (p r : ℕ) (t a b : ℤ) :
    thueEval p r (t * a) (t * b) = t ^ p * thueEval p r a b := by
  unfold thueEval
  have h1 : (⟨t * a, t * b⟩ : ℤ√2) = (t : ℤ√2) * ⟨a, b⟩ := by ext <;> simp
  rw [h1, mul_pow, mul_left_comm, ← Int.cast_pow]
  simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

lemma thueEval_zero_b (p r : ℕ) (a : ℤ) :
    thueEval p r a 0 = (fundUnit ^ r).im * a ^ p := by
  unfold thueEval
  have h1 : (⟨a, 0⟩ : ℤ√2) = (a : ℤ√2) := by ext <;> simp
  rw [h1, ← Int.cast_pow, mul_comm, Zsqrtd.im_mul]
  simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

noncomputable def alpha (p r : ℕ) : ℝ :=
  (1 + Real.sqrt 2) ^ ((2 * r : ℝ) / (p : ℝ))

noncomputable def theta (p r : ℕ) : ℝ :=
  -Real.sqrt 2 * (alpha p r + (-1 : ℝ) ^ r) / (alpha p r - (-1 : ℝ) ^ r)

lemma alpha_gt_one {p r : ℕ} (hp : 0 < p) (hr : 1 ≤ r) : 1 < alpha p r := by
  unfold alpha
  have h1 : (1 : ℝ) < 1 + Real.sqrt 2 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hexp : (0 : ℝ) < (2 * r : ℝ) / (p : ℝ) := by positivity
  exact Real.one_lt_rpow h1 hexp

lemma alpha_sub_sgn_pos {p r : ℕ} (hp : 0 < p) (hr : 1 ≤ r) :
    0 < alpha p r - (-1 : ℝ) ^ r := by
  have h1 := alpha_gt_one hp hr
  have h2 : (-1 : ℝ) ^ r ≤ 1 := by
    rcases Nat.even_or_odd r with he | ho
    · rw [he.neg_one_pow]
    · rw [ho.neg_one_pow]; norm_num
  linarith

lemma alpha_pow_p {p r : ℕ} (hp : 0 < p) :
    (alpha p r) ^ p = (1 + Real.sqrt 2) ^ (2 * r) := by
  unfold alpha
  have hpos : (0 : ℝ) ≤ 1 + Real.sqrt 2 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [div_mul_cancel₀ _ hpne]
  have hcast : (2 * r : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, Real.rpow_natCast]

lemma thueEval_real_identity {p r : ℕ} (hp : 0 < p) (hodd : Odd p) (a b : ℤ) :
    2 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r * (thueEval p r a b : ℝ) =
      (alpha p r * ((a : ℝ) + (b : ℝ) * Real.sqrt 2)) ^ p -
      ((-1 : ℝ) ^ r * ((a : ℝ) - (b : ℝ) * Real.sqrt 2)) ^ p := by
  have h1 : 2 * Real.sqrt 2 * (thueEval p r a b : ℝ) =
      z2Real (fundUnit ^ r * (⟨a, b⟩ : ℤ√2) ^ p) -
      z2Real (star (fundUnit ^ r * (⟨a, b⟩ : ℤ√2) ^ p)) := by
    unfold thueEval
    rw [z2Real_apply, z2Real_apply, Zsqrtd.re_star, Zsqrtd.im_star]
    push_cast
    ring
  rw [map_mul, map_pow, map_pow, star_mul, star_pow, star_pow, map_mul, map_pow, map_pow] at h1
  have hfu : z2Real fundUnit = 1 + Real.sqrt 2 := z2Real_fundUnit
  have hfu_star : z2Real (star fundUnit) = 1 - Real.sqrt 2 := by
    simp [z2Real_apply, fundUnit]; ring
  have hab : z2Real ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := z2Real_apply _
  have hab_star : z2Real (star ⟨a, b⟩) = (a : ℝ) - (b : ℝ) * Real.sqrt 2 := by
    simp [z2Real_apply]; ring
  rw [hfu, hfu_star, hab, hab_star] at h1
  have hprod_unit : (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hmul_r : (1 + Real.sqrt 2) ^ r * (1 - Real.sqrt 2) ^ r = (-1 : ℝ) ^ r := by
    rw [← mul_pow, hprod_unit]
  have h2 := congrArg (fun z => (1 + Real.sqrt 2) ^ r * z) h1
  have hL : (1 + Real.sqrt 2) ^ r * (2 * Real.sqrt 2 * (thueEval p r a b : ℝ)) =
      2 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r * (thueEval p r a b : ℝ) := by ring
  rw [hL, mul_sub] at h2
  rw [h2, mul_pow, mul_pow, alpha_pow_p hp]
  have hpow2 : (1 + Real.sqrt 2) ^ (2 * r) = (1 + Real.sqrt 2) ^ r * (1 + Real.sqrt 2) ^ r := by
    rw [two_mul, pow_add]
  have hneg_p : ((-1 : ℝ) ^ r) ^ p = (-1 : ℝ) ^ r := by
    rw [← pow_mul, mul_comm, pow_mul, hodd.neg_one_pow]
  rw [hpow2, hneg_p]
  linear_combination -(((a : ℝ) - (b : ℝ) * Real.sqrt 2) ^ p) * hmul_r

lemma linear_diff_eq {p r : ℕ} (hp : 0 < p) (hr : 1 ≤ r) (a b : ℤ) :
    alpha p r * ((a : ℝ) + (b : ℝ) * Real.sqrt 2) - (-1 : ℝ) ^ r * ((a : ℝ) - (b : ℝ) * Real.sqrt 2) =
      (alpha p r - (-1 : ℝ) ^ r) * ((a : ℝ) - theta p r * (b : ℝ)) := by
  have hpos := (alpha_sub_sgn_pos hp hr).ne'
  unfold theta
  field_simp [hpos]
  ring

lemma thueEval_lt_zero_iff {p r : ℕ} (hp : 0 < p) (hodd : Odd p) (hr : 1 ≤ r) (a b : ℤ) :
    thueEval p r a b < 0 ↔ (a : ℝ) < theta p r * (b : ℝ) := by
  have hpos_coeff : 0 < 2 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r := by positivity
  have hpos_a := alpha_sub_sgn_pos hp hr
  have hid := thueEval_real_identity (r := r) hp hodd a b
  have hlin := linear_diff_eq hp hr a b
  have h1 : thueEval p r a b < 0 ↔ (thueEval p r a b : ℝ) < 0 := by exact_mod_cast Iff.rfl
  rw [h1]
  have h2 : (thueEval p r a b : ℝ) < 0 ↔
      2 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r * (thueEval p r a b : ℝ) < 0 := by
    constructor <;> intro h <;> nlinarith
  rw [h2, hid, sub_neg]
  rw [hodd.strictMono_pow.lt_iff_lt, ← sub_neg, hlin]
  constructor <;> intro h <;> nlinarith

lemma thueEval_gt_zero_iff {p r : ℕ} (hp : 0 < p) (hodd : Odd p) (hr : 1 ≤ r) (a b : ℤ) :
    0 < thueEval p r a b ↔ theta p r * (b : ℝ) < (a : ℝ) := by
  have hpos_coeff : 0 < 2 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r := by positivity
  have hpos_a := alpha_sub_sgn_pos hp hr
  have hid := thueEval_real_identity (r := r) hp hodd a b
  have hlin := linear_diff_eq hp hr a b
  have h1 : 0 < thueEval p r a b ↔ (0 : ℝ) < (thueEval p r a b : ℝ) := by exact_mod_cast Iff.rfl
  rw [h1]
  have h2 : (0 : ℝ) < (thueEval p r a b : ℝ) ↔
      0 < 2 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r * (thueEval p r a b : ℝ) :=
    (mul_pos_iff_of_pos_left hpos_coeff).symm
  rw [h2, hid, sub_pos]
  rw [hodd.strictMono_pow.lt_iff_lt, ← sub_pos, hlin, mul_pos_iff_of_pos_left hpos_a, sub_pos]

/-! ### Sum-of-squares bounds for p = 5 and p = 7 -/

private lemma diff_pow5_ge (X Y : ℝ) :
    |X - Y| * (X ^ 4 + Y ^ 4) ≤ 2 * |X ^ 5 - Y ^ 5| := by
  have hfac : X ^ 5 - Y ^ 5 = (X - Y) * (X ^ 4 + X ^ 3 * Y + X ^ 2 * Y ^ 2 + X * Y ^ 3 + Y ^ 4) := by
    ring
  have hge : X ^ 4 + Y ^ 4 ≤ 2 * (X ^ 4 + X ^ 3 * Y + X ^ 2 * Y ^ 2 + X * Y ^ 3 + Y ^ 4) := by
    nlinarith [sq_nonneg (X ^ 2 + X * Y), sq_nonneg (X * Y + Y ^ 2)]
  have hnn : 0 ≤ X ^ 4 + X ^ 3 * Y + X ^ 2 * Y ^ 2 + X * Y ^ 3 + Y ^ 4 := by
    nlinarith [sq_nonneg (X ^ 2), sq_nonneg (Y ^ 2)]
  rw [hfac, abs_mul, abs_of_nonneg hnn]
  nlinarith [abs_nonneg (X - Y)]

private lemma diff_pow7_ge (X Y : ℝ) :
    |X - Y| * (X ^ 6 + Y ^ 6) ≤ 2 * |X ^ 7 - Y ^ 7| := by
  have hfac : X ^ 7 - Y ^ 7 =
      (X - Y) * (X ^ 6 + X ^ 5 * Y + X ^ 4 * Y ^ 2 + X ^ 3 * Y ^ 3 + X ^ 2 * Y ^ 4 + X * Y ^ 5 + Y ^ 6) := by
    ring
  have hge : X ^ 6 + Y ^ 6 ≤
      2 * (X ^ 6 + X ^ 5 * Y + X ^ 4 * Y ^ 2 + X ^ 3 * Y ^ 3 + X ^ 2 * Y ^ 4 + X * Y ^ 5 + Y ^ 6) := by
    nlinarith [sq_nonneg (X ^ 3 + X ^ 2 * Y), sq_nonneg (X ^ 2 * Y + X * Y ^ 2),
      sq_nonneg (X * Y ^ 2 + Y ^ 3)]
  have hnn : 0 ≤ X ^ 6 + X ^ 5 * Y + X ^ 4 * Y ^ 2 + X ^ 3 * Y ^ 3 + X ^ 2 * Y ^ 4 + X * Y ^ 5 + Y ^ 6 := by
    nlinarith [sq_nonneg (X ^ 3), sq_nonneg (Y ^ 3)]
  rw [hfac, abs_mul, abs_of_nonneg hnn]
  nlinarith [abs_nonneg (X - Y)]

private lemma xy_sum_ge {p r : ℕ} (hp : 0 < p) (hr : 1 ≤ r) {a b : ℤ} (hb : 0 ≤ b) :
    2 * Real.sqrt 2 * (b : ℝ) ≤
      |alpha p r * ((a : ℝ) + (b : ℝ) * Real.sqrt 2)| +
      |(-1 : ℝ) ^ r * ((a : ℝ) - (b : ℝ) * Real.sqrt 2)| := by
  have ha1 : 1 ≤ alpha p r := (alpha_gt_one hp hr).le
  have h1 : |(a : ℝ) + (b : ℝ) * Real.sqrt 2| ≤ |alpha p r * ((a : ℝ) + (b : ℝ) * Real.sqrt 2)| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ alpha p r)]
    nlinarith [abs_nonneg ((a : ℝ) + (b : ℝ) * Real.sqrt 2)]
  have h2 : |(a : ℝ) - (b : ℝ) * Real.sqrt 2| = |(-1 : ℝ) ^ r * ((a : ℝ) - (b : ℝ) * Real.sqrt 2)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have htri : |((a : ℝ) + (b : ℝ) * Real.sqrt 2) - ((a : ℝ) - (b : ℝ) * Real.sqrt 2)| ≤
      |(a : ℝ) + (b : ℝ) * Real.sqrt 2| + |(a : ℝ) - (b : ℝ) * Real.sqrt 2| := abs_sub _ _
  have hsimp : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) - ((a : ℝ) - (b : ℝ) * Real.sqrt 2) =
      2 * Real.sqrt 2 * (b : ℝ) := by ring
  rw [hsimp, abs_of_nonneg (by positivity)] at htri
  linarith

private lemma even_pow_ge {X Y t : ℝ} (ht : 0 ≤ t) (hsum : 2 * t ≤ |X| + |Y|) (m : ℕ) :
    t ^ (2 * m) ≤ X ^ (2 * m) + Y ^ (2 * m) := by
  have h1 : t ≤ |X| ∨ t ≤ |Y| := by
    by_contra h
    push Not at h
    linarith
  have hpowX : |X| ^ (2 * m) = X ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
  have hpowY : |Y| ^ (2 * m) = Y ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
  have hXnn : 0 ≤ X ^ (2 * m) := by rw [← hpowX]; positivity
  have hYnn : 0 ≤ Y ^ (2 * m) := by rw [← hpowY]; positivity
  rcases h1 with hX | hY
  · have := pow_le_pow_left₀ ht hX (2 * m)
    rw [hpowX] at this
    linarith
  · have := pow_le_pow_left₀ ht hY (2 * m)
    rw [hpowY] at this
    linarith

private lemma dist_bound_p5 {r : ℕ} (hr : 1 ≤ r) {a b : ℤ} (hb : 1 ≤ b)
    (hth : |thueEval 5 r a b| = 1) :
    (alpha 5 r - (-1 : ℝ) ^ r) * |(a : ℝ) - theta 5 r * (b : ℝ)| * (4 * (b : ℝ) ^ 4) ≤
      4 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r := by
  let X := alpha 5 r * ((a : ℝ) + (b : ℝ) * Real.sqrt 2)
  let Y := (-1 : ℝ) ^ r * ((a : ℝ) - (b : ℝ) * Real.sqrt 2)
  have hdiff := diff_pow5_ge X Y
  have hid := thueEval_real_identity (r := r) (by decide : 0 < 5) (by decide : Odd 5) a b
  have habs_th : |(thueEval 5 r a b : ℝ)| = 1 := by exact_mod_cast hth
  have habs_XY : |X ^ 5 - Y ^ 5| = 2 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r := by
    rw [← hid, abs_mul, habs_th, mul_one, abs_of_pos (by positivity)]
  have hlin : |X - Y| = (alpha 5 r - (-1 : ℝ) ^ r) * |(a : ℝ) - theta 5 r * (b : ℝ)| := by
    dsimp only [X, Y]
    rw [linear_diff_eq (by decide) hr a b, abs_mul, abs_of_pos (alpha_sub_sgn_pos (by decide) hr)]
  have hb_nn : 0 ≤ b := by omega
  have h4 : 4 * (b : ℝ) ^ 4 ≤ X ^ 4 + Y ^ 4 := by
    have hsum : 2 * (Real.sqrt 2 * (b : ℝ)) ≤ |X| + |Y| := by
      have hxy := xy_sum_ge (p := 5) (r := r) (by decide) hr hb_nn (a := a)
      dsimp only [X, Y]
      linarith
    have h := even_pow_ge (t := Real.sqrt 2 * (b : ℝ)) (by positivity) hsum 2
    have hsq2 : (Real.sqrt 2 * (b : ℝ)) ^ 4 = 4 * (b : ℝ) ^ 4 := by
      rw [mul_pow]
      have : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
      rw [this]
    simpa [hsq2] using h
  rw [habs_XY, hlin] at hdiff
  have hnn : 0 ≤ (alpha 5 r - (-1 : ℝ) ^ r) * |(a : ℝ) - theta 5 r * (b : ℝ)| := by
    exact mul_nonneg (alpha_sub_sgn_pos (by decide) hr).le (abs_nonneg _)
  nlinarith

private lemma dist_bound_p7 {r : ℕ} (hr : 1 ≤ r) {a b : ℤ} (hb : 1 ≤ b)
    (hth : |thueEval 7 r a b| = 1) :
    (alpha 7 r - (-1 : ℝ) ^ r) * |(a : ℝ) - theta 7 r * (b : ℝ)| * (8 * (b : ℝ) ^ 6) ≤
      4 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r := by
  let X := alpha 7 r * ((a : ℝ) + (b : ℝ) * Real.sqrt 2)
  let Y := (-1 : ℝ) ^ r * ((a : ℝ) - (b : ℝ) * Real.sqrt 2)
  have hdiff := diff_pow7_ge X Y
  have hid := thueEval_real_identity (r := r) (by decide : 0 < 7) (by decide : Odd 7) a b
  have habs_th : |(thueEval 7 r a b : ℝ)| = 1 := by exact_mod_cast hth
  have habs_XY : |X ^ 7 - Y ^ 7| = 2 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ r := by
    rw [← hid, abs_mul, habs_th, mul_one, abs_of_pos (by positivity)]
  have hlin : |X - Y| = (alpha 7 r - (-1 : ℝ) ^ r) * |(a : ℝ) - theta 7 r * (b : ℝ)| := by
    dsimp only [X, Y]
    rw [linear_diff_eq (by decide) hr a b, abs_mul, abs_of_pos (alpha_sub_sgn_pos (by decide) hr)]
  have hb_nn : 0 ≤ b := by omega
  have h6 : 8 * (b : ℝ) ^ 6 ≤ X ^ 6 + Y ^ 6 := by
    have hsum : 2 * (Real.sqrt 2 * (b : ℝ)) ≤ |X| + |Y| := by
      have hxy := xy_sum_ge (p := 7) (r := r) (by decide) hr hb_nn (a := a)
      dsimp only [X, Y]
      linarith
    have h := even_pow_ge (t := Real.sqrt 2 * (b : ℝ)) (by positivity) hsum 3
    have hsq2 : (Real.sqrt 2 * (b : ℝ)) ^ 6 = 8 * (b : ℝ) ^ 6 := by
      rw [mul_pow]
      have : Real.sqrt 2 ^ 6 = 8 := by
        calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
          _ = 2 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 8 := by norm_num
      rw [this]
    simpa [hsq2] using h
  rw [habs_XY, hlin] at hdiff
  have hnn : 0 ≤ (alpha 7 r - (-1 : ℝ) ^ r) * |(a : ℝ) - theta 7 r * (b : ℝ)| := by
    exact mul_nonneg (alpha_sub_sgn_pos (by decide) hr).le (abs_nonneg _)
  nlinarith

/-! ### Accelerated Stern-Brocot / Farey Unimodular Elimination -/

inductive FStep
  | L (c : ℕ)
  | R (c : ℕ)

def checkFarey (p r : ℕ) (p1 q1 p2 q2 bmax : ℤ) : List FStep → Bool
  | [] => decide (bmax < q1 + q2)
  | FStep.L c :: rest =>
    let pm := p1 + (c : ℤ) * p2
    let qm := q1 + (c : ℤ) * q2
    decide (1 ≤ c) && decide (thueEval p r pm qm < 0) &&
      decide (|thueEval p r pm qm| ≠ 1) && checkFarey p r pm qm p2 q2 bmax rest
  | FStep.R c :: rest =>
    let pm := p2 + (c : ℤ) * p1
    let qm := q2 + (c : ℤ) * q1
    decide (1 ≤ c) && decide (0 < thueEval p r pm qm) &&
      decide (|thueEval p r pm qm| ≠ 1) && checkFarey p r p1 q1 pm qm bmax rest

private lemma eq_ratio_impossible {p r : ℕ} (_hp : 0 < p) {pm qm a b : ℤ}
    (hqm : 1 ≤ qm) (hb : 1 ≤ b) (hcop : Int.gcd pm qm = 1)
    (heq : a * qm = pm * b) (hab : |thueEval p r a b| = 1)
    (hpm : |thueEval p r pm qm| ≠ 1) : False := by
  have hdvd_nat : qm.natAbs ∣ b.natAbs := by
    have h1 : qm.natAbs ∣ (pm * b).natAbs := by
      rw [← heq, Int.natAbs_mul]
      exact dvd_mul_left _ _
    rw [Int.natAbs_mul] at h1
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hcop) h1)
  have hdvd : qm ∣ b := Int.natAbs_dvd_natAbs.mp hdvd_nat
  obtain ⟨t, ht⟩ := hdvd
  have ha_eq : a = pm * t := by
    have : a * qm = pm * (qm * t) := by rw [heq, ht]
    have hqm_ne : qm ≠ 0 := by omega
    nlinarith
  have hb_eq : b = qm * t := ht
  rw [mul_comm pm t] at ha_eq
  rw [mul_comm qm t] at hb_eq
  rw [ha_eq, hb_eq, thueEval_smul, abs_mul, abs_pow] at hab
  have hge1 : 1 ≤ |thueEval p r pm qm| := by
    have hne : |thueEval p r pm qm| ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hab; omega
    have hnn := abs_nonneg (thueEval p r pm qm)
    omega
  have ht_pos : 1 ≤ |t| ^ p := by
    have ht_ne : t ≠ 0 := by intro h0; rw [h0, zero_mul] at hb_eq; omega
    have h1 : 1 ≤ |t| := by have := abs_pos.mpr ht_ne; omega
    exact one_le_pow₀ h1
  have : |thueEval p r pm qm| = 1 := by nlinarith
  exact hpm this

private lemma gcd_one_of_det {p1 q1 p2 q2 : ℤ} (hdet : p2 * q1 - p1 * q2 = 1) :
    Int.gcd p1 q1 = 1 ∧ Int.gcd p2 q2 = 1 := by
  constructor
  · have h1 : ((Int.gcd p1 q1 : ℕ) : ℤ) ∣ p1 := Int.gcd_dvd_left p1 q1
    have h2 : ((Int.gcd p1 q1 : ℕ) : ℤ) ∣ q1 := Int.gcd_dvd_right p1 q1
    have hd : ((Int.gcd p1 q1 : ℕ) : ℤ) ∣ 1 := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_right h2 p2) (dvd_mul_of_dvd_left h1 q2)
    have hnat : Int.gcd p1 q1 ∣ 1 := Int.natCast_dvd_natCast.mp hd
    exact Nat.dvd_one.mp hnat
  · have h1 : ((Int.gcd p2 q2 : ℕ) : ℤ) ∣ p2 := Int.gcd_dvd_left p2 q2
    have h2 : ((Int.gcd p2 q2 : ℕ) : ℤ) ∣ q2 := Int.gcd_dvd_right p2 q2
    have hd : ((Int.gcd p2 q2 : ℕ) : ℤ) ∣ 1 := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_left h1 q1) (dvd_mul_of_dvd_right h2 p1)
    have hnat : Int.gcd p2 q2 ∣ 1 := Int.natCast_dvd_natCast.mp hd
    exact Nat.dvd_one.mp hnat

private lemma quad_2kd {c m k d : ℤ} (hc : 1 ≤ c) (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hsum : k + d = c * m) : c ≤ 2 * k * d := by
  have h1 : k + d - 1 ≤ k * d := by nlinarith
  by_cases hc1 : c = 1
  · subst hc1
    have hm2 : 2 ≤ m := by omega
    nlinarith
  · have hc2 : 2 ≤ c := by omega
    nlinarith

theorem checkFarey_sound {p r : ℕ} (hp : 0 < p) (hodd : Odd p) (hr : 1 ≤ r)
    {a b bmax : ℤ} (hb : 1 ≤ b) (hbmax : b ≤ bmax) (hab : |thueEval p r a b| = 1)
    (hdist : |(a : ℝ) - theta p r * (b : ℝ)| < 1 / (2 * (b : ℝ)))
    (steps : List FStep) :
    ∀ {p1 q1 p2 q2 : ℤ},
      1 ≤ q1 → 1 ≤ q2 → p2 * q1 - p1 * q2 = 1 →
      (p1 : ℝ) < theta p r * (q1 : ℝ) → theta p r * (q2 : ℝ) < (p2 : ℝ) →
      p1 * b < a * q1 → a * q2 < p2 * b →
      checkFarey p r p1 q1 p2 q2 bmax steps = true → False := by
  induction steps with
  | nil =>
    intro p1 q1 p2 q2 hq1 hq2 hdet _ _ hL hR hchk
    simp only [checkFarey, decide_eq_true_eq] at hchk
    have hk : 1 ≤ a * q1 - p1 * b := by omega
    have hm : 1 ≤ p2 * b - a * q2 := by omega
    have hb_eq : b = q1 * (p2 * b - a * q2) + q2 * (a * q1 - p1 * b) := by
      linear_combination b * hdet.symm
    nlinarith
  | cons st rest ih =>
    intro p1 q1 p2 q2 hq1 hq2 hdet hL_th hR_th hL hR hchk
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show (0 : ℤ) < b by omega)
    cases st with
    | L c =>
      simp only [checkFarey, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hc1, hth_neg⟩, hne1⟩, hrest⟩ := hchk
      let pm := p1 + (c : ℤ) * p2
      let qm := q1 + (c : ℤ) * q2
      have hqm_pos : 1 ≤ qm := by dsimp [qm]; nlinarith
      have hdet' : p2 * qm - pm * q2 = 1 := by dsimp [pm, qm]; linear_combination hdet
      have hpm_th : (pm : ℝ) < theta p r * (qm : ℝ) :=
        (thueEval_lt_zero_iff hp hodd hr pm qm).mp hth_neg
      rcases lt_trichotomy (pm * b) (a * qm) with hlt | heq | hgt
      · exact ih hqm_pos hq2 hdet' hpm_th hR_th hlt hR hrest
      · exact eq_ratio_impossible hp hqm_pos hb (gcd_one_of_det hdet').1 heq.symm hab hne1
      · -- a * qm < pm * b contradicts |a - theta*b| < 1/(2*b)
        let k := a * q1 - p1 * b
        let m := p2 * b - a * q2
        let d := pm * b - a * qm
        have hk : 1 ≤ k := by omega
        have hm : 1 ≤ m := by omega
        have hd : 1 ≤ d := by omega
        have hb_eq : b = q1 * m + q2 * k := by dsimp [k, m]; linear_combination b * hdet.symm
        have hsum : k + d = (c : ℤ) * m := by dsimp [k, m, d, pm, qm]; ring
        have h2kd : (c : ℤ) ≤ 2 * k * d := quad_2kd (by omega) hm hk hd hsum
        have hge_int : qm < 2 * b * d := by
          dsimp [qm]
          rw [hb_eq]
          nlinarith
        have hge_r : (qm : ℝ) < 2 * (b : ℝ) * (d : ℝ) := by exact_mod_cast hge_int
        have hqm_rpos : (0 : ℝ) < (qm : ℝ) := by exact_mod_cast (show (0 : ℤ) < qm by omega)
        have hdiff_r : (d : ℝ) < (theta p r * (b : ℝ) - (a : ℝ)) * (qm : ℝ) := by
          have hd_eq : (d : ℝ) = (pm : ℝ) * (b : ℝ) - (a : ℝ) * (qm : ℝ) := by
            dsimp [d]; push_cast; ring
          rw [hd_eq]
          nlinarith
        have habs_lt : theta p r * (b : ℝ) - (a : ℝ) < 1 / (2 * (b : ℝ)) := by
          have := neg_le_abs ((a : ℝ) - theta p r * (b : ℝ))
          linarith
        have hlt_r : (d : ℝ) < (1 / (2 * (b : ℝ))) * (qm : ℝ) := by
          nlinarith
        have hlt_r2 : 2 * (b : ℝ) * (d : ℝ) < (qm : ℝ) := by
          have := mul_lt_mul_of_pos_left hlt_r (by positivity : (0 : ℝ) < 2 * (b : ℝ))
          field_simp [hb_pos.ne'] at this
          linarith
        linarith
    | R c =>
      simp only [checkFarey, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hc1, hth_pos⟩, hne1⟩, hrest⟩ := hchk
      let pm := p2 + (c : ℤ) * p1
      let qm := q2 + (c : ℤ) * q1
      have hqm_pos : 1 ≤ qm := by dsimp [qm]; nlinarith
      have hdet' : pm * q1 - p1 * qm = 1 := by dsimp [pm, qm]; linear_combination hdet
      have hpm_th : theta p r * (qm : ℝ) < (pm : ℝ) :=
        (thueEval_gt_zero_iff hp hodd hr pm qm).mp hth_pos
      rcases lt_trichotomy (a * qm) (pm * b) with hlt | heq | hgt
      · exact ih hq1 hqm_pos hdet' hL_th hpm_th hL hlt hrest
      · exact eq_ratio_impossible hp hqm_pos hb (gcd_one_of_det hdet').2 heq hab hne1
      · -- pm * b < a * qm contradicts |a - theta*b| < 1/(2*b)
        let k := a * q1 - p1 * b
        let m := p2 * b - a * q2
        let d := a * qm - pm * b
        have hk : 1 ≤ k := by omega
        have hm : 1 ≤ m := by omega
        have hd : 1 ≤ d := by omega
        have hb_eq : b = q1 * m + q2 * k := by dsimp [k, m]; linear_combination b * hdet.symm
        have hsum : m + d = (c : ℤ) * k := by dsimp [k, m, d, pm, qm]; ring
        have h2md : (c : ℤ) ≤ 2 * m * d := quad_2kd (by omega) hk hm hd hsum
        have hge_int : qm < 2 * b * d := by
          dsimp [qm]
          rw [hb_eq]
          nlinarith
        have hge_r : (qm : ℝ) < 2 * (b : ℝ) * (d : ℝ) := by exact_mod_cast hge_int
        have hqm_rpos : (0 : ℝ) < (qm : ℝ) := by exact_mod_cast (show (0 : ℤ) < qm by omega)
        have hdiff_r : (d : ℝ) < ((a : ℝ) - theta p r * (b : ℝ)) * (qm : ℝ) := by
          have hd_eq : (d : ℝ) = (a : ℝ) * (qm : ℝ) - (pm : ℝ) * (b : ℝ) := by
            dsimp [d]; push_cast; ring
          rw [hd_eq]
          nlinarith
        have habs_lt : (a : ℝ) - theta p r * (b : ℝ) < 1 / (2 * (b : ℝ)) := by
          have := le_abs_self ((a : ℝ) - theta p r * (b : ℝ))
          linarith
        have hlt_r : (d : ℝ) < (1 / (2 * (b : ℝ))) * (qm : ℝ) := by
          nlinarith
        have hlt_r2 : 2 * (b : ℝ) * (d : ℝ) < (qm : ℝ) := by
          have := mul_lt_mul_of_pos_left hlt_r (by positivity : (0 : ℝ) < 2 * (b : ℝ))
          field_simp [hb_pos.ne'] at this
          linarith
        linarith

/-! ### Instantiation for (p=5, r=1,2) and (p=7, r=1,2,3) -/

private lemma sqrt2_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private def small_b_check (p r : ℕ) : Bool :=
  ([1, 2] : List ℤ).all fun b =>
    (List.range 61).all fun i =>
      let a : ℤ := (i : ℤ) - 30
      decide (|thueEval p r a b| ≠ 1)

private lemma small_b_sound {p r : ℕ} (hchk : small_b_check p r = true)
    {a b : ℤ} (hb : b = 1 ∨ b = 2) (ha1 : -30 ≤ a) (ha2 : a ≤ 30)
    (hth : |thueEval p r a b| = 1) : False := by
  have hb_mem : b ∈ ([1, 2] : List ℤ) := by rcases hb with rfl | rfl <;> simp
  have h1 := List.all_eq_true.mp hchk b hb_mem
  let i : ℕ := (a + 30).toNat
  have hi_mem : i ∈ List.range 61 := List.mem_range.mpr (by dsimp [i]; omega)
  have h2 := List.all_eq_true.mp h1 i hi_mem
  have ha_eq : (i : ℤ) - 30 = a := by dsimp [i]; omega
  rw [ha_eq] at h2
  exact of_decide_eq_true h2 hth

private lemma small_b_5_1 : small_b_check 5 1 = true := by decide
private lemma small_b_5_2 : small_b_check 5 2 = true := by decide
private lemma small_b_7_1 : small_b_check 7 1 = true := by decide
private lemma small_b_7_2 : small_b_check 7 2 = true := by decide
private lemma small_b_7_3 : small_b_check 7 3 = true := by decide

private def steps_5_1 : List FStep :=
  [.L 3, .R 18, .L 1, .R 11, .L 1, .R 1, .L 5, .R 4, .L 1, .R 1, .L 2]
private def steps_5_2 : List FStep :=
  [.L 4, .R 1, .L 2, .R 13, .L 1, .R 1, .L 1, .R 2, .L 1, .R 5, .L 66]
private def steps_7_1 : List FStep :=
  [.L 4, .R 1, .L 1, .R 1, .L 4, .R 1, .L 1, .R 1, .L 1, .R 6]
private def steps_7_2 : List FStep :=
  [.R 2, .L 1, .R 3, .L 5, .R 8, .L 11]
private def steps_7_3 : List FStep :=
  [.R 1, .L 24, .R 8, .L 1, .R 8]

private lemma farey_5_1 : checkFarey 5 1 (-1) 1 0 1 250000 steps_5_1 = true := by decide
private lemma farey_5_2 : checkFarey 5 2 (-5) 1 (-4) 1 250000 steps_5_2 = true := by decide
private lemma farey_7_1 : checkFarey 7 1 (-1) 1 0 1 1500 steps_7_1 = true := by decide
private lemma farey_7_2 : checkFarey 7 2 (-6) 1 (-5) 1 1500 steps_7_2 = true := by decide
private lemma farey_7_3 : checkFarey 7 3 (-1) 1 0 1 1500 steps_7_3 = true := by decide

private lemma solve_thue_case {p r : ℕ} (hp : 0 < p) (hodd : Odd p) (hr : 1 ≤ r)
    {a0 bmax : ℤ} {steps : List FStep}
    (hsmall_chk : small_b_check p r = true)
    (hfarey_chk : checkFarey p r a0 1 (a0 + 1) 1 bmax steps = true)
    (hL0 : thueEval p r a0 1 < 0) (hR0 : 0 < thueEval p r (a0 + 1) 1)
    (hL_in : thueEval p r (10 * a0 + 1) 10 < 0) (hR_in : 0 < thueEval p r (10 * a0 + 9) 10)
    (ha0_bd : -6 ≤ a0 ∧ a0 ≤ -1)
    {a b : ℤ} (hb_pos : 1 ≤ b) (hth : |thueEval p r a b| = 1)
    (hdist_small : b = 1 ∨ b = 2 → |(a : ℝ) - theta p r * (b : ℝ)| < 15)
    (hdist_big : 3 ≤ b → |(a : ℝ) - theta p r * (b : ℝ)| < 1 / (2 * (b : ℝ)))
    (hb_le : 3 ≤ b → |(a : ℝ) - theta p r * (b : ℝ)| < 1 / (2 * (b : ℝ)) → b ≤ bmax) :
    False := by
  have hth_L0 : (a0 : ℝ) < theta p r := by
    have := (thueEval_lt_zero_iff hp hodd hr a0 1).mp hL0
    simpa using this
  have hth_R0 : theta p r < (a0 : ℝ) + 1 := by
    have := (thueEval_gt_zero_iff hp hodd hr (a0 + 1) 1).mp hR0
    simpa [Int.cast_add] using this
  have hth_Lin : (a0 : ℝ) + 1 / 10 < theta p r := by
    have := (thueEval_lt_zero_iff hp hodd hr (10 * a0 + 1) 10).mp hL_in
    push_cast at this
    linarith
  have hth_Rin : theta p r < (a0 : ℝ) + 9 / 10 := by
    have := (thueEval_gt_zero_iff hp hodd hr (10 * a0 + 9) 10).mp hR_in
    push_cast at this
    linarith
  by_cases hb3 : 3 ≤ b
  · have hd := hdist_big hb3
    have hbm := hb_le hb3 hd
    have hbr : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
    have hbr_pos : (0 : ℝ) < (b : ℝ) := by linarith
    have h1 : 1 / (2 * (b : ℝ)) < (b : ℝ) / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have habs1 : -((b : ℝ) / 10) < (a : ℝ) - theta p r * (b : ℝ) := by
      have := neg_le_abs ((a : ℝ) - theta p r * (b : ℝ)); linarith
    have habs2 : (a : ℝ) - theta p r * (b : ℝ) < (b : ℝ) / 10 := by
      have := le_abs_self ((a : ℝ) - theta p r * (b : ℝ)); linarith
    have hL_ab : a0 * b < a * 1 := by
      have : (a0 : ℝ) * (b : ℝ) < (a : ℝ) := by nlinarith
      have : (a0 * b : ℤ) < a := by exact_mod_cast this
      omega
    have hR_ab : a * 1 < (a0 + 1) * b := by
      have : (a : ℝ) < ((a0 : ℝ) + 1) * (b : ℝ) := by nlinarith
      have : a < (a0 + 1) * b := by exact_mod_cast (show (a : ℝ) < ((a0 + 1) * b : ℤ) by push_cast; linarith)
      omega
    exact checkFarey_sound hp hodd hr hb_pos hbm hth hd steps
      (by omega) (by omega) (by ring) (by simpa using hth_L0) (by simpa [Int.cast_add] using hth_R0)
      hL_ab hR_ab hfarey_chk
  · have hb12 : b = 1 ∨ b = 2 := by omega
    have hd := hdist_small hb12
    have hth_lo : (-6 : ℝ) < theta p r := by
      have : (-6 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha0_bd.1
      linarith
    have hth_hi : theta p r < 0 := by
      have : (a0 : ℝ) ≤ -1 := by exact_mod_cast ha0_bd.2
      linarith
    have hb_r_hi : (b : ℝ) ≤ 2 := by rcases hb12 with rfl | rfl <;> norm_num
    have hb_r_lo : (1 : ℝ) ≤ (b : ℝ) := by rcases hb12 with rfl | rfl <;> norm_num
    have ha_lo : (-30 : ℤ) ≤ a := by
      have : (-30 : ℝ) < (a : ℝ) := by
        have := neg_le_abs ((a : ℝ) - theta p r * (b : ℝ))
        nlinarith
      have : (-30 : ℤ) < a := by exact_mod_cast this
      omega
    have ha_hi : a ≤ 30 := by
      have : (a : ℝ) < 30 := by
        have := le_abs_self ((a : ℝ) - theta p r * (b : ℝ))
        nlinarith
      have : a < 30 := by exact_mod_cast this
      omega
    exact small_b_sound hsmall_chk hb12 ha_lo ha_hi hth

private lemma b_le_of_theta_neg4 {p r : ℕ} (hp : 0 < p) (hodd : Odd p) (hr : 1 ≤ r)
    {a b y bmax : ℤ} (hb3 : 3 ≤ b) (hbmax_nn : 0 ≤ bmax) (hnorm : |a ^ 2 - 2 * b ^ 2| = y)
    (hy : y ≤ bmax ^ 2) (hR : 0 < thueEval p r (-4) 1)
    (hd : |(a : ℝ) - theta p r * (b : ℝ)| < 1 / (2 * (b : ℝ))) :
    b ≤ bmax := by
  have h2 := (thueEval_gt_zero_iff hp hodd hr (-4) 1).mp hR
  push_cast at h2
  have hbr : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have hd_le : |(a : ℝ) - theta p r * (b : ℝ)| < 1 / 6 := by
    have : 1 / (2 * (b : ℝ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have ha_hi : (a : ℝ) < -3 * (b : ℝ) := by
    have := le_abs_self ((a : ℝ) - theta p r * (b : ℝ)); nlinarith
  have ha_sq : 9 * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 := by nlinarith
  have hdiff : (b : ℝ) ^ 2 < (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 := by nlinarith
  have hdiff_z : b ^ 2 ≤ a ^ 2 - 2 * b ^ 2 := by
    have : (b : ℤ) ^ 2 < a ^ 2 - 2 * b ^ 2 := by exact_mod_cast hdiff
    omega
  have hy_ge : b ^ 2 ≤ y := by
    rw [← hnorm]
    have := le_abs_self (a ^ 2 - 2 * b ^ 2)
    omega
  nlinarith

private lemma b_le_of_theta_mid {p r : ℕ} (hp : 0 < p) (hodd : Odd p) (hr : 1 ≤ r)
    {a b y bmax : ℤ} (hb3 : 3 ≤ b) (hbmax_nn : 0 ≤ bmax) (hnorm : |a ^ 2 - 2 * b ^ 2| = y)
    (hy : y ≤ bmax ^ 2) (hL : thueEval p r (-3) 4 < 0) (hR : 0 < thueEval p r 0 1)
    (hd : |(a : ℝ) - theta p r * (b : ℝ)| < 1 / (2 * (b : ℝ))) :
    b ≤ bmax := by
  have h1 := (thueEval_lt_zero_iff hp hodd hr (-3) 4).mp hL
  have h2 := (thueEval_gt_zero_iff hp hodd hr 0 1).mp hR
  push_cast at h1 h2
  have hbr : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have hd_le : |(a : ℝ) - theta p r * (b : ℝ)| < 1 / 6 := by
    have : 1 / (2 * (b : ℝ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have ha_lo : -(b : ℝ) < (a : ℝ) := by
    have := neg_le_abs ((a : ℝ) - theta p r * (b : ℝ)); nlinarith
  have ha_hi : (a : ℝ) < (b : ℝ) := by
    have := le_abs_self ((a : ℝ) - theta p r * (b : ℝ)); nlinarith
  have hdiff_z : b ^ 2 ≤ 2 * b ^ 2 - a ^ 2 := by
    have : (b : ℤ) ^ 2 < 2 * b ^ 2 - a ^ 2 := by
      exact_mod_cast (show (b : ℝ) ^ 2 < 2 * (b : ℝ) ^ 2 - (a : ℝ) ^ 2 by nlinarith)
    omega
  have hy_ge : b ^ 2 ≤ y := by
    rw [← hnorm]; have := neg_le_abs (a ^ 2 - 2 * b ^ 2); omega
  nlinarith

private lemma reduce_b_pos {p r : ℕ} (hodd : Odd p) {x y a b : ℤ}
    (hy : 7 ≤ y)
    (hfact : (⟨x, 1⟩ : ℤ√2) = fundUnit ^ r * ⟨a, b⟩ ^ p ∨ (⟨-x, 1⟩ : ℤ√2) = fundUnit ^ r * ⟨a, b⟩ ^ p)
    (hnorm : a ^ 2 - 2 * b ^ 2 = (-1 : ℤ) ^ r * y)
    (_hfv : (fundUnit ^ r).im ≠ 0) :
    ∃ a' b' : ℤ, 1 ≤ b' ∧ |thueEval p r a' b'| = 1 ∧ |a' ^ 2 - 2 * b' ^ 2| = y := by
  have hth1 : thueEval p r a b = 1 := by
    rcases hfact with h | h <;> {
      have hi := congrArg Zsqrtd.im h
      simpa [thueEval] using hi.symm
    }
  have hnorm_abs : |a ^ 2 - 2 * b ^ 2| = y := by
    rw [hnorm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by omega)]
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, thueEval_zero_b] at hth1
    have ha_pm : a ^ p = 1 ∨ a ^ p = -1 := by
      have hd : a ^ p ∣ 1 := ⟨(fundUnit ^ r).im, by linarith⟩
      exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
    have ha_sq : a ^ 2 = 1 := by
      have ha1 : |a| ^ p = 1 := by
        rw [← abs_pow]; rcases ha_pm with h | h <;> rw [h] <;> decide
      have ha_abs1 : |a| = 1 := by
        by_contra hne
        have hnn := abs_nonneg a
        have hp_pos : 0 < p := by obtain ⟨k, rfl⟩ := hodd; omega
        by_cases h0 : |a| = 0
        · rw [h0, zero_pow hp_pos.ne'] at ha1; omega
        · have hge2 : 2 ≤ |a| := by omega
          have : 2 ≤ |a| ^ p := by
            calc (2 : ℤ) = 2 ^ 1 := by norm_num
              _ ≤ |a| ^ 1 := by simp [hge2]
              _ ≤ |a| ^ p := pow_le_pow_right₀ (by omega) hp_pos
          omega
      rw [← sq_abs, ha_abs1]; norm_num
    rw [hb0] at hnorm_abs
    simp [ha_sq] at hnorm_abs
    omega
  rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
  · refine ⟨-a, -b, by omega, ?_, ?_⟩
    · rw [thueEval_neg p r hodd, hth1]; decide
    · simpa using hnorm_abs
  · refine ⟨a, b, by omega, ?_, hnorm_abs⟩
    rw [hth1]; decide

theorem no_sol_p5 {x y : ℤ} (heq : x ^ 2 - 2 = y ^ 5) (hy7 : 7 ≤ y) (hodd_y : Odd y)
    (hymax : y ≤ 60000000000) : False := by
  obtain ⟨r, hr1, hr2, a, b, hfact, hnorm⟩ :=
    zsqrt2_factorization (by decide : Nat.Prime 5) (by decide : Odd 5) heq hy7 hodd_y
  have hr_cases : r = 1 ∨ r = 2 := by omega
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  rcases hr_cases with rfl | rfl
  · obtain ⟨a', b', hb', hth', hna'⟩ := reduce_b_pos (by decide : Odd 5) hy7 hfact hnorm (by decide)
    have hdb := dist_bound_p5 (r := 1) (by omega) hb' hth'
    have hden : (2 : ℝ) < alpha 5 1 - (-1 : ℝ) ^ 1 := by
      have := alpha_gt_one (p := 5) (r := 1) (by decide) (by omega)
      norm_num; linarith
    have hrhs : 4 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ 1 < 14 := by nlinarith
    have hbd : |(a' : ℝ) - theta 5 1 * (b' : ℝ)| * (8 * (b' : ℝ) ^ 4) < 14 := by
      have hpos : 0 ≤ |(a' : ℝ) - theta 5 1 * (b' : ℝ)| := abs_nonneg _
      have hb4 : 0 < (b' : ℝ) ^ 4 := by positivity
      nlinarith
    exact solve_thue_case (p := 5) (r := 1) (by decide) (by decide) (by omega)
      (a0 := -1) (bmax := 250000) (steps := steps_5_1)
      small_b_5_1 farey_5_1 (by decide) (by decide) (by decide) (by decide) (by omega)
      hb' hth'
      (fun hb12 => by
        have h1 : (1 : ℝ) ≤ (b' : ℝ) ^ 4 := by rcases hb12 with rfl | rfl <;> norm_num
        nlinarith [abs_nonneg ((a' : ℝ) - theta 5 1 * (b' : ℝ))])
      (fun hb3 => by
        have hbr : (3 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb3
        have hbr_pos : (0 : ℝ) < (b' : ℝ) := by linarith
        rw [lt_div_iff₀ (by positivity)]
        have hb3p : (27 : ℝ) ≤ (b' : ℝ) ^ 3 := by
          calc (27 : ℝ) = 3 ^ 3 := by norm_num
            _ ≤ (b' : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hbr 3
        have hb4_eq : (b' : ℝ) ^ 4 = (b' : ℝ) ^ 3 * (b' : ℝ) := by ring
        have hmul := mul_le_mul_of_nonneg_left
          (show (28 : ℝ) * (b' : ℝ) ≤ 8 * (b' : ℝ) ^ 4 by nlinarith)
          (abs_nonneg ((a' : ℝ) - theta 5 1 * (b' : ℝ)))
        linarith)
      (fun hb3 hd => b_le_of_theta_mid (p := 5) (r := 1) (by decide) (by decide) (by omega)
        hb3 (by norm_num) hna' (by omega) (by decide) (by decide) hd)
  · obtain ⟨a', b', hb', hth', hna'⟩ := reduce_b_pos (by decide : Odd 5) hy7 hfact hnorm (by decide)
    have hdb := dist_bound_p5 (r := 2) (by omega) hb' hth'
    have hα_gt2 : (2 : ℝ) < alpha 5 2 := by
      by_contra hle
      push Not at hle
      have hpow : (alpha 5 2) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith [alpha_gt_one (p := 5) (r := 2) (by decide) (by omega)]) hle 5
      rw [alpha_pow_p (by decide)] at hpow
      have hsq : (582 / 100 : ℝ) < (1 + Real.sqrt 2) ^ 2 := by nlinarith
      have hpow4 : (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
      have h33 : (33 : ℝ) < (1 + Real.sqrt 2) ^ 4 := by nlinarith
      norm_num at hpow
      linarith
    have hden : (1 : ℝ) < alpha 5 2 - (-1 : ℝ) ^ 2 := by norm_num; linarith
    have hrhs : 4 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ 2 < 34 := by nlinarith
    have hbd : |(a' : ℝ) - theta 5 2 * (b' : ℝ)| * (4 * (b' : ℝ) ^ 4) < 34 := by
      have hpos : 0 ≤ |(a' : ℝ) - theta 5 2 * (b' : ℝ)| := abs_nonneg _
      have hb4 : 0 < (b' : ℝ) ^ 4 := by positivity
      nlinarith
    exact solve_thue_case (p := 5) (r := 2) (by decide) (by decide) (by omega)
      (a0 := -5) (bmax := 250000) (steps := steps_5_2)
      small_b_5_2 farey_5_2 (by decide) (by decide) (by decide) (by decide) (by omega)
      hb' hth'
      (fun hb12 => by
        have h1 : (1 : ℝ) ≤ (b' : ℝ) ^ 4 := by rcases hb12 with rfl | rfl <;> norm_num
        nlinarith [abs_nonneg ((a' : ℝ) - theta 5 2 * (b' : ℝ))])
      (fun hb3 => by
        have hbr : (3 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb3
        have hbr_pos : (0 : ℝ) < (b' : ℝ) := by linarith
        rw [lt_div_iff₀ (by positivity)]
        have hb3p : (27 : ℝ) ≤ (b' : ℝ) ^ 3 := by
          calc (27 : ℝ) = 3 ^ 3 := by norm_num
            _ ≤ (b' : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hbr 3
        have hb4_eq : (b' : ℝ) ^ 4 = (b' : ℝ) ^ 3 * (b' : ℝ) := by ring
        have hmul := mul_le_mul_of_nonneg_left
          (show (68 : ℝ) * (b' : ℝ) ≤ 4 * (b' : ℝ) ^ 4 by nlinarith)
          (abs_nonneg ((a' : ℝ) - theta 5 2 * (b' : ℝ)))
        linarith)
      (fun hb3 hd => b_le_of_theta_neg4 (p := 5) (r := 2) (by decide) (by decide) (by omega)
        hb3 (by norm_num) hna' (by omega) (by decide) hd)

private lemma no_sol_p7_r1 {y a' b' : ℤ} (hymax : y ≤ 1200000)
    (hb' : 1 ≤ b') (hth' : |thueEval 7 1 a' b'| = 1) (hna' : |a' ^ 2 - 2 * b' ^ 2| = y) : False := by
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hdb := dist_bound_p7 (r := 1) (by omega) hb' hth'
  have hden : (2 : ℝ) < alpha 7 1 - (-1 : ℝ) ^ 1 := by
    have := alpha_gt_one (p := 7) (r := 1) (by decide) (by omega)
    norm_num; linarith
  have hrhs : 4 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ 1 < 14 := by nlinarith
  have hbd : |(a' : ℝ) - theta 7 1 * (b' : ℝ)| * (16 * (b' : ℝ) ^ 6) < 14 := by
    have hpos : 0 ≤ |(a' : ℝ) - theta 7 1 * (b' : ℝ)| := abs_nonneg _
    have hb6 : 0 < (b' : ℝ) ^ 6 := by positivity
    nlinarith
  exact solve_thue_case (p := 7) (r := 1) (by decide) (by decide) (by omega)
    (a0 := -1) (bmax := 1500) (steps := steps_7_1)
    small_b_7_1 farey_7_1 (by decide) (by decide) (by decide) (by decide) (by omega)
    hb' hth'
    (fun hb12 => by
      have h1 : (1 : ℝ) ≤ (b' : ℝ) ^ 6 := by rcases hb12 with rfl | rfl <;> norm_num
      nlinarith [abs_nonneg ((a' : ℝ) - theta 7 1 * (b' : ℝ))])
    (fun hb3 => by
      have hbr : (3 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb3
      have hbr_pos : (0 : ℝ) < (b' : ℝ) := by linarith
      rw [lt_div_iff₀ (by positivity)]
      have hb5 : (243 : ℝ) ≤ (b' : ℝ) ^ 5 := by
        calc (243 : ℝ) = 3 ^ 5 := by norm_num
          _ ≤ (b' : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hbr 5
      have hb6 : (b' : ℝ) ^ 6 = (b' : ℝ) ^ 5 * (b' : ℝ) := by ring
      have hmul := mul_le_mul_of_nonneg_left
        (show (28 : ℝ) * (b' : ℝ) ≤ 16 * (b' : ℝ) ^ 6 by nlinarith)
        (abs_nonneg ((a' : ℝ) - theta 7 1 * (b' : ℝ)))
      linarith)
    (fun hb3 hd => b_le_of_theta_mid (p := 7) (r := 1) (by decide) (by decide) (by omega)
      hb3 (by norm_num) hna' (by omega) (by decide) (by decide) hd)

private lemma no_sol_p7_r2 {y a' b' : ℤ} (hymax : y ≤ 1200000)
    (hb' : 1 ≤ b') (hth' : |thueEval 7 2 a' b'| = 1) (hna' : |a' ^ 2 - 2 * b' ^ 2| = y) : False := by
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hdb := dist_bound_p7 (r := 2) (by omega) hb' hth'
  have hα_gt : (16 / 10 : ℝ) < alpha 7 2 := by
    by_contra hle
    push Not at hle
    have hpow : (alpha 7 2) ^ 7 ≤ (16 / 10 : ℝ) ^ 7 :=
      pow_le_pow_left₀ (by linarith [alpha_gt_one (p := 7) (r := 2) (by decide) (by omega)]) hle 7
    rw [alpha_pow_p (by decide)] at hpow
    have hsq : (582 / 100 : ℝ) < (1 + Real.sqrt 2) ^ 2 := by nlinarith
    have hpow4 : (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
    have h33 : (33 : ℝ) < (1 + Real.sqrt 2) ^ 4 := by nlinarith
    norm_num at hpow
    linarith
  have hden : (6 / 10 : ℝ) < alpha 7 2 - (-1 : ℝ) ^ 2 := by norm_num; linarith
  have hrhs : 4 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ 2 < 34 := by nlinarith
  have hbd : |(a' : ℝ) - theta 7 2 * (b' : ℝ)| * ((48 / 10 : ℝ) * (b' : ℝ) ^ 6) < 34 := by
    have hpos : 0 ≤ |(a' : ℝ) - theta 7 2 * (b' : ℝ)| := abs_nonneg _
    have hb6 : 0 < (b' : ℝ) ^ 6 := by positivity
    nlinarith
  exact solve_thue_case (p := 7) (r := 2) (by decide) (by decide) (by omega)
    (a0 := -6) (bmax := 1500) (steps := steps_7_2)
    small_b_7_2 farey_7_2 (by decide) (by decide) (by decide) (by decide) (by omega)
    hb' hth'
    (fun hb12 => by
      have h1 : (1 : ℝ) ≤ (b' : ℝ) ^ 6 := by rcases hb12 with rfl | rfl <;> norm_num
      nlinarith [abs_nonneg ((a' : ℝ) - theta 7 2 * (b' : ℝ))])
    (fun hb3 => by
      have hbr : (3 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb3
      have hbr_pos : (0 : ℝ) < (b' : ℝ) := by linarith
      rw [lt_div_iff₀ (by positivity)]
      have hb5 : (243 : ℝ) ≤ (b' : ℝ) ^ 5 := by
        calc (243 : ℝ) = 3 ^ 5 := by norm_num
          _ ≤ (b' : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hbr 5
      have hb6 : (b' : ℝ) ^ 6 = (b' : ℝ) ^ 5 * (b' : ℝ) := by ring
      have hmul := mul_le_mul_of_nonneg_left
        (show (68 : ℝ) * (b' : ℝ) ≤ (48 / 10 : ℝ) * (b' : ℝ) ^ 6 by nlinarith)
        (abs_nonneg ((a' : ℝ) - theta 7 2 * (b' : ℝ)))
      linarith)
    (fun hb3 hd => b_le_of_theta_neg4 (p := 7) (r := 2) (by decide) (by decide) (by omega)
      hb3 (by norm_num) hna' (by omega) (by decide) hd)

private lemma no_sol_p7_r3 {y a' b' : ℤ} (hymax : y ≤ 1200000)
    (hb' : 1 ≤ b') (hth' : |thueEval 7 3 a' b'| = 1) (hna' : |a' ^ 2 - 2 * b' ^ 2| = y) : False := by
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hdb := dist_bound_p7 (r := 3) (by omega) hb' hth'
  have hden : (2 : ℝ) < alpha 7 3 - (-1 : ℝ) ^ 3 := by
    have := alpha_gt_one (p := 7) (r := 3) (by decide) (by omega)
    norm_num; linarith
  have hsq : (1 + Real.sqrt 2) ^ 2 < 584 / 100 := by nlinarith
  have hcu : (1 + Real.sqrt 2) ^ 3 < 1411 / 100 := by
    have : (1 + Real.sqrt 2) ^ 3 = (1 + Real.sqrt 2) ^ 2 * (1 + Real.sqrt 2) := by ring
    nlinarith
  have hrhs : 4 * Real.sqrt 2 * (1 + Real.sqrt 2) ^ 3 < 81 := by nlinarith
  have hbd : |(a' : ℝ) - theta 7 3 * (b' : ℝ)| * (16 * (b' : ℝ) ^ 6) < 81 := by
    have hpos : 0 ≤ |(a' : ℝ) - theta 7 3 * (b' : ℝ)| := abs_nonneg _
    have hb6 : 0 < (b' : ℝ) ^ 6 := by positivity
    nlinarith
  exact solve_thue_case (p := 7) (r := 3) (by decide) (by decide) (by omega)
    (a0 := -1) (bmax := 1500) (steps := steps_7_3)
    small_b_7_3 farey_7_3 (by decide) (by decide) (by decide) (by decide) (by omega)
    hb' hth'
    (fun hb12 => by
      have h1 : (1 : ℝ) ≤ (b' : ℝ) ^ 6 := by rcases hb12 with rfl | rfl <;> norm_num
      nlinarith [abs_nonneg ((a' : ℝ) - theta 7 3 * (b' : ℝ))])
    (fun hb3 => by
      have hbr : (3 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb3
      have hbr_pos : (0 : ℝ) < (b' : ℝ) := by linarith
      rw [lt_div_iff₀ (by positivity)]
      have hb5 : (243 : ℝ) ≤ (b' : ℝ) ^ 5 := by
        calc (243 : ℝ) = 3 ^ 5 := by norm_num
          _ ≤ (b' : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hbr 5
      have hb6 : (b' : ℝ) ^ 6 = (b' : ℝ) ^ 5 * (b' : ℝ) := by ring
      have hmul := mul_le_mul_of_nonneg_left
        (show (162 : ℝ) * (b' : ℝ) ≤ 16 * (b' : ℝ) ^ 6 by nlinarith)
        (abs_nonneg ((a' : ℝ) - theta 7 3 * (b' : ℝ)))
      linarith)
    (fun hb3 hd => b_le_of_theta_mid (p := 7) (r := 3) (by decide) (by decide) (by omega)
      hb3 (by norm_num) hna' (by omega) (by decide) (by decide) hd)

theorem no_sol_p7 {x y : ℤ} (heq : x ^ 2 - 2 = y ^ 7) (hy7 : 7 ≤ y) (hodd_y : Odd y)
    (hymax : y ≤ 1200000) : False := by
  obtain ⟨r, hr1, hr2, a, b, hfact, hnorm⟩ :=
    zsqrt2_factorization (by decide : Nat.Prime 7) (by decide : Odd 7) heq hy7 hodd_y
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · obtain ⟨a', b', hb', hth', hna'⟩ := reduce_b_pos (by decide : Odd 7) hy7 hfact hnorm (by decide)
    exact no_sol_p7_r1 hymax hb' hth' hna'
  · obtain ⟨a', b', hb', hth', hna'⟩ := reduce_b_pos (by decide : Odd 7) hy7 hfact hnorm (by decide)
    exact no_sol_p7_r2 hymax hb' hth' hna'
  · obtain ⟨a', b', hb', hth', hna'⟩ := reduce_b_pos (by decide : Odd 7) hy7 hfact hnorm (by decide)
    exact no_sol_p7_r3 hymax hb' hth' hna'

end Farey

end LebesgueNagellOddPrime
