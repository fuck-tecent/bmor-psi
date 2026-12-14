import Conjectures.Erdos.P1017.Part077

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CuspFourSourcePeakPayment
section
noncomputable section
namespace Erdos1017.CuspFourSourcePeakPayment
theorem max3_mul_le {a b d c v : ℝ}
    (ha : a * c ≤ v) (hb : b * c ≤ v) (hd : d * c ≤ v) : max a (max b d) * c ≤ v := by
  rcases le_total b d with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total a d with h2 | h2
    · rw [max_eq_right h2]; exact hd
    · rw [max_eq_left h2]; exact ha
  · rw [max_eq_left h1]
    rcases le_total a b with h2 | h2
    · rw [max_eq_right h2]; exact hb
    · rw [max_eq_left h2]; exact ha
set_option maxHeartbeats 800000 in
theorem chart_payment {t r s : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hr : 0 < r)
    (hlow : t + t ^ 2 ≤ r ^ 2) (hhigh : r ^ 2 ≤ 2 * t - t ^ 2)
    (hs : s ≤ r ^ 2) (hs35 : s ≤ 3 / 5) :
    4 * s * (r ^ 2 + 2 * r * t + 3 * t ^ 2 - t) ≤ 9 * t * r * (r + t) := by
  have hN : 0 ≤ r ^ 2 + 2 * r * t + 3 * t ^ 2 - t := by
    nlinarith [mul_nonneg hr.le ht.le, sq_nonneg t]
  rcases le_total t (3 / 8) with ht38 | ht38
  · obtain ⟨R, hRdef⟩ : ∃ R, R = Real.sqrt (2 * t - t ^ 2) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by rw [hRdef]; exact Real.sqrt_nonneg _
    have hR2 : R ^ 2 = 2 * t - t ^ 2 := by
      rw [hRdef]; exact Real.sq_sqrt ((sq_nonneg r).trans hhigh)
    have hrR : r ≤ R := (sq_le_sq₀ hr.le hR0).1 (by rw [hR2]; exact hhigh)
    have h0 : (0 : ℝ) ≤ 3 / 8 - t := by linarith
    have hcubic : 0 ≤ 25 - 117 * t + 160 * t ^ 2 - 64 * t ^ 3 := by
      nlinarith [pow_nonneg h0 3, mul_nonneg ht.le (sq_nonneg (3 / 8 - t)),
        mul_nonneg (sq_nonneg t) h0, pow_nonneg ht.le 3]
    have hRsq : (t * (7 - 8 * t)) ^ 2 ≤ (R * (5 - 8 * t)) ^ 2 := by
      have he : (R * (5 - 8 * t)) ^ 2 = (2 * t - t ^ 2) * (5 - 8 * t) ^ 2 := by
        rw [mul_pow, hR2]
      rw [he]
      nlinarith [mul_nonneg ht.le hcubic]
    have hlhs : 0 ≤ t * (7 - 8 * t) := mul_nonneg ht.le (by linarith)
    have hrhs : 0 ≤ R * (5 - 8 * t) := mul_nonneg hR0 (by linarith)
    have hRF : t * (7 - 8 * t) ≤ R * (5 - 8 * t) := (sq_le_sq₀ hlhs hrhs).1 hRsq
    have hR3 : R ^ 3 = R * (2 * t - t ^ 2) := by rw [← hR2]; ring
    have hR2t : R ^ 2 * t = (2 * t - t ^ 2) * t := by rw [hR2]
    have hFR : 4 * R ^ 3 + 8 * R ^ 2 * t + 12 * R * t ^ 2 - 13 * R * t - 9 * t ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hRF)]
    have hW : 0 ≤ 4 * r * R * (r + R) + 4 * t * (r ^ 2 + 3 * r * R + R ^ 2) +
        8 * t ^ 2 * (r + R) + 12 * t ^ 3 - 4 * t ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hr.le hR0) (add_nonneg hr.le hR0),
        mul_nonneg ht.le (sq_nonneg r), mul_nonneg (mul_nonneg ht.le hr.le) hR0,
        mul_nonneg (sq_nonneg t) (add_nonneg hr.le hR0), pow_nonneg ht.le 3,
        mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 - t)]
    have hF : 4 * r ^ 3 + 8 * r ^ 2 * t + 12 * r * t ^ 2 - 13 * r * t - 9 * t ^ 2 ≤ 0 := by
      have hmono := mul_nonneg (sub_nonneg.mpr hrR) hW
      have hFRt := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ r + t) hFR
      have hpos : 0 < R + t := by linarith
      by_contra! hcon
      have hprod := mul_pos hcon hpos
      linarith [hmono, hFRt, hprod]
    have hsN := mul_le_mul_of_nonneg_right hs hN
    have hrF := mul_nonpos_of_nonneg_of_nonpos hr.le hF
    linarith [hsN, hrF]
  · rcases le_total (r ^ 2) (3 / 5) with hr35 | hr35
    · have hr45 : r ≤ 4 / 5 := by nlinarith [sq_nonneg (r - 4 / 5)]
      have ha : 0 ≤ 13 * t - 12 * t ^ 2 - 4 * r ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht38) (sub_nonneg.mpr ht2)]
      have hc : 0 ≤ 3 + 15 * t ^ 2 - 33 / 4 * t := by nlinarith [sq_nonneg (t - 11 / 40)]
      have hF : 4 * r ^ 3 + 8 * r ^ 2 * t + 12 * r * t ^ 2 - 13 * r * t - 9 * t ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hr45)) ha,
          mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr35), mul_nonneg (sub_nonneg.mpr hr35) hc]
      have hsN := mul_le_mul_of_nonneg_right hs hN
      have hrF := mul_nonpos_of_nonneg_of_nonpos hr.le hF
      linarith [hsN, hrF]
    · have hsN := mul_le_mul_of_nonneg_right hs35 hN
      have hc2 : 0 ≤ 225 / 8 * t ^ 2 + 30 * t - 12 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht38) ht.le]
      have hG : 0 ≤ (45 * t - 12) * r ^ 2 + (45 * t ^ 2 - 24 * t) * r + 12 * t - 36 * t ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg ht.le (by linarith : (0 : ℝ) ≤ 24 - 45 * t))
            (sq_nonneg (r - 4 / 5)),
          mul_nonneg hc2 (sub_nonneg.mpr hr35),
          mul_nonneg (sub_nonneg.mpr ht38) (sub_nonneg.mpr ht2)]
      linarith [hsN, hG]
set_option maxHeartbeats 800000 in
theorem correlated_le {X t y r LC LD : ℝ} (hX : 0 < X) (ht : 0 < t) (hsum : X + t < 1)
    (hhead : (1 - t) / 2 < X) (hy : 2 / 5 < y) (hy1 : y < 1)
    (hsquare : 1 - t ^ 2 - 2 * X * t ≤ y) (hr : 0 < r) (hr2 : r ^ 2 = t ^ 2 + 2 * X * t)
    (hLC : LC * (X * t) = max (-(1 / 2 - X) * (1 / 2 - t)) 0)
    (hLD : LD * r = LC * (r - t) + 1 - t) :
    LD * (1 - y) ≤ y + 1 / 8 := by
  have hrt : t ≤ r := (sq_le_sq₀ ht.le hr.le).1 (by nlinarith [mul_pos hX ht])
  rcases le_total X (1 / 2) with hX12 | hX12
  · rcases le_total t (1 / 2) with ht12 | ht12
    · have hprod : -(1 / 2 - X) * (1 / 2 - t) ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hX12) (sub_nonneg.mpr ht12)]
      rw [max_eq_right hprod] at hLC
      have hLC0 : LC = 0 := (mul_eq_zero.mp hLC).resolve_right (mul_pos hX ht).ne'
      rw [hLC0, zero_mul, zero_add] at hLD
      have hgap : 0 ≤ 1 - r ^ 2 - (1 - t) ^ 2 := by
        nlinarith [mul_pos ht (by linarith : (0 : ℝ) < 1 - t - X)]
      have hc1 := mul_nonneg hgap (sq_nonneg (1 - y))
      have hc2 := mul_nonneg (by linarith : (0 : ℝ) ≤ r ^ 2 - (1 - y))
        (add_nonneg (sq_nonneg (1 - y)) (sq_nonneg (y + 1 / 8)))
      have hc3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - y)
        (by nlinarith [sq_nonneg (y - 2 / 5)] : (0 : ℝ) ≤ 2 * y ^ 2 - 3 / 4 * y + 1 / 64)
      have hlhs : 0 ≤ (1 - t) * (1 - y) := mul_nonneg (by linarith) (by linarith)
      have hrhs : 0 ≤ r * (y + 1 / 8) := mul_nonneg hr.le (by linarith)
      have hkey : (1 - t) * (1 - y) ≤ r * (y + 1 / 8) :=
        (sq_le_sq₀ hlhs hrhs).1 (by nlinarith [hc1, hc2, hc3])
      have he : LD * (1 - y) * r = (1 - t) * (1 - y) := by rw [← hLD]; ring
      by_contra! hcon
      have hm := mul_lt_mul_of_pos_right hcon hr
      linarith [hm, he, hkey]
    · have hprod : 0 ≤ -(1 / 2 - X) * (1 / 2 - t) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hX12) (sub_nonneg.mpr ht12)]
      rw [max_eq_left hprod] at hLC
      have hrX : r ≤ t + X := (sq_le_sq₀ hr.le (by linarith)).1 (by nlinarith [sq_nonneg X])
      have he : LD * (r * (r + t)) =
          2 * (-(1 / 2 - X) * (1 / 2 - t)) + (1 - t) * (r + t) := by
        linear_combination (r + t) * hLD + LC * hr2 + 2 * hLC
      have hb : 8 * (2 * (-(1 / 2 - X) * (1 / 2 - t)) + (1 - t) * (r + t)) ≤
          7 * (r * (r + t)) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 15 * t - 15 / 2) (sub_nonneg.mpr hrt),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 30 * t - 17 / 2)
            (by linarith : (0 : ℝ) ≤ X - (1 - t) / 2),
          mul_nonneg (sub_nonneg.mpr ht12) (by linarith : (0 : ℝ) ≤ 15 * t + 11 / 4)]
      have hP : 0 < r * (r + t) := by positivity
      have hLD78 : LD ≤ 7 / 8 := by
        by_contra! hcon
        linarith [mul_lt_mul_of_pos_right hcon hP]
      nlinarith [mul_le_mul_of_nonneg_right hLD78 (by linarith : (0 : ℝ) ≤ 1 - y)]
  · have ht12 : t < 1 / 2 := by linarith
    have hprod : 0 ≤ -(1 / 2 - X) * (1 / 2 - t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hX12) (by linarith : (0 : ℝ) ≤ 1 / 2 - t)]
    rw [max_eq_left hprod] at hLC
    have hN : (LD + 1) * (2 * t * r * (r + t)) = r ^ 2 + 2 * r * t + 3 * t ^ 2 - t := by
      linear_combination (2 * t * (r + t)) * hLD + (4 * t) * hLC +
        (2 * t * LC + 2 * t - 1) * hr2
    have hchart := chart_payment (s := 1 - y) ht ht12.le hr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hX12) ht.le])
      (by nlinarith [mul_pos ht (by linarith : (0 : ℝ) < 1 - t - X)])
      (by linarith) (by linarith)
    have hP : 0 < 2 * t * r * (r + t) := by positivity
    have he : (LD + 1) * (1 - y) * (2 * t * r * (r + t)) =
        (1 - y) * (r ^ 2 + 2 * r * t + 3 * t ^ 2 - t) := by rw [← hN]; ring
    by_contra! hcon
    have hm := mul_lt_mul_of_pos_right (show 9 / 8 < (LD + 1) * (1 - y) by linarith) hP
    linarith [hm, he, hchart]
set_option maxHeartbeats 800000 in
theorem payment_nonneg {X t y rho q r LI LJ LC LD L : ℝ}
    (hX : 0 < X) (ht : 0 < t) (hsum : X + t < 1) (hhead : (1 - t) / 2 < X)
    (hy : 2 / 5 < y) (hy1 : y < 1) (hrho : 0 < rho) (hrho4 : rho < 4)
    (hq : 0 ≤ q) (hqmax : q ≤ rho * (1 - y)) (hqH : q ≤ 5 / 2 * y - 1)
    (hreserve : rho * y < (1 + 2 * rho) * X ^ 2) (hsquare : 1 - t ^ 2 - 2 * X * t ≤ y)
    (hr : 0 < r) (hr2 : r ^ 2 = t ^ 2 + 2 * X * t)
    (hLI : LI = max (1 / 2 - X) 0 / X) (hLJ : LJ = max (1 / 2 - t) 0 / t)
    (hLC : LC = max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t))
    (hLD : LD = (LC * (r - t) + 1 - t) / r) (hL : L = max LI (max LJ LD)) :
    0 ≤ rho * y + 1 / 2 + (3 + 2 * rho) * q - 4 * (1 + rho) * max (q - 1 / 4) 0 -
      L * (rho * (1 - y) - q) := by
  have hXt : 0 < X * t := mul_pos hX ht
  have hLIX : LI * X = max (1 / 2 - X) 0 := by rw [hLI]; exact div_mul_cancel₀ _ hX.ne'
  have hLJt : LJ * t = max (1 / 2 - t) 0 := by rw [hLJ]; exact div_mul_cancel₀ _ ht.ne'
  have hLCXt : LC * (X * t) = max (-(1 / 2 - X) * (1 / 2 - t)) 0 := by
    rw [hLC]; exact div_mul_cancel₀ _ hXt.ne'
  have hLDr : LD * r = LC * (r - t) + 1 - t := by rw [hLD]; exact div_mul_cancel₀ _ hr.ne'
  have h6 := correlated_le hX ht hsum hhead hy hy1 hsquare hr hr2 hLCXt hLDr
  have hLI0 : 0 ≤ LI := by rw [hLI]; exact div_nonneg (le_max_right _ _) hX.le
  have hL0 : 0 ≤ L := by rw [hL]; exact hLI0.trans (le_max_left _ _)
  have hXlow : rho * (1 - y) ≤ X * (1 + 2 * rho) := by
    by_contra! hcon
    have h0 : 0 ≤ X * (1 + 2 * rho) := by positivity
    have h1 := mul_le_mul hcon.le hcon.le h0 (h0.trans hcon.le)
    have h2 := mul_lt_mul_of_pos_left hreserve (by linarith : (0 : ℝ) < 1 + 2 * rho)
    have hq4 : 0 < 4 * y - 1 - y ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hy) (sub_pos.mpr hy1)]
    have h3 := mul_pos hrho (add_pos (by linarith : (0 : ℝ) < y) (mul_pos hrho hq4))
    nlinarith [h1, h2, h3]
  have hAI : LI * (rho * (1 - y)) ≤ rho * y + 1 / 2 := by
    rcases le_total (1 / 2 - X) 0 with hneg | hpos
    · rw [max_eq_right hneg] at hLIX
      rw [(mul_eq_zero.mp hLIX).resolve_right hX.ne']
      nlinarith [mul_pos hrho (by linarith : (0 : ℝ) < y)]
    · rw [max_eq_left hpos] at hLIX
      have he : LI * (rho * (1 - y)) * X = (1 / 2 - X) * (rho * (1 - y)) := by
        rw [← hLIX]; ring
      by_contra! hcon
      nlinarith [mul_lt_mul_of_pos_right hcon hX, he, hXlow]
  have hJ1 : LJ * (1 - y) ≤ y := by
    rcases le_total (1 / 2 - t) 0 with hneg | hpos
    · rw [max_eq_right hneg] at hLJt
      rw [(mul_eq_zero.mp hLJt).resolve_right ht.ne']
      linarith
    · rw [max_eq_left hpos] at hLJt
      have he : LJ * (1 - y) * t = (1 / 2 - t) * (1 - y) := by rw [← hLJt]; ring
      by_contra! hcon
      nlinarith [mul_lt_mul_of_pos_right hcon ht, he,
        mul_nonneg ht.le (by linarith : (0 : ℝ) ≤ 2 - t - 2 * X)]
  have hAJ : LJ * (rho * (1 - y)) ≤ rho * y + 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hJ1 hrho.le]
  have hAD : LD * (rho * (1 - y)) ≤ rho * y + 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h6 hrho.le]
  have hB0 : 0 ≤ rho * (1 - y) - q := by linarith
  rcases le_total q (1 / 4) with hq4 | hq4
  · rw [max_eq_right (by linarith : q - 1 / 4 ≤ 0)]
    have hA : L * (rho * (1 - y)) ≤ rho * y + 1 / 2 := by
      rw [hL]; exact max3_mul_le hAI hAJ hAD
    nlinarith [mul_nonneg hL0 hq, mul_nonneg (by linarith : (0 : ℝ) ≤ 3 + 2 * rho) hq]
  · rw [max_eq_left (by linarith : 0 ≤ q - 1 / 4)]
    have hBI : LI * (1 - y) ≤ y + 1 / 8 := by
      rcases le_total (1 / 2 - X) 0 with hneg | hpos
      · rw [max_eq_right hneg] at hLIX
        rw [(mul_eq_zero.mp hLIX).resolve_right hX.ne']
        linarith
      · rw [max_eq_left hpos] at hLIX
        have he : LI * (1 - y) * X = (1 / 2 - X) * (1 - y) := by rw [← hLIX]; ring
        by_contra! hcon
        nlinarith [mul_lt_mul_of_pos_right hcon hX, he]
    have hB : L * (1 - y) ≤ y + 1 / 8 := by
      rw [hL]; exact max3_mul_le hBI (by linarith) h6
    have hLB := mul_le_mul_of_nonneg_right hB hB0
    have hW : 0 ≤ 3 / 2 * (1 - y) + q * (2 * y - 7 / 8) + rho * (1 - y) * (7 / 8 - 2 * q) := by
      rcases le_total q (7 / 16) with hq716 | hq716
      · linarith [mul_nonneg (mul_nonneg hrho.le (by linarith : (0 : ℝ) ≤ 1 - y))
            (by linarith : (0 : ℝ) ≤ 7 / 8 - 2 * q),
          mul_nonneg hq (by linarith : (0 : ℝ) ≤ 2 * y - 7 / 8)]
      · have h4 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - rho)
          (by linarith : (0 : ℝ) ≤ 1 - y)) (by linarith : (0 : ℝ) ≤ 2 * q - 7 / 8)
        rcases le_total (71 / 8) (10 * y) with hy71 | hy71
        · linarith [h4, mul_nonneg hq (by linarith : (0 : ℝ) ≤ 10 * y - 71 / 8)]
        · linarith [h4, sq_nonneg (y - 119 / 160),
            mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 2 * y - 1 - q)
              (by linarith : (0 : ℝ) ≤ 71 / 8 - 10 * y)]
    by_contra! hcon
    have hm := mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < 1 - y) hcon
    linarith [hm, hLB, hW]
theorem payment_nonneg_sqrt {X t y rho q : ℝ}
    (hX : 0 < X) (ht : 0 < t) (hsum : X + t < 1) (hhead : (1 - t) / 2 < X)
    (hy : 2 / 5 < y) (hy1 : y < 1) (hrho : 0 < rho) (hrho4 : rho < 4)
    (hq : 0 ≤ q) (hqmax : q ≤ rho * (1 - y)) (hqH : q ≤ 5 / 2 * y - 1)
    (hreserve : rho * y < (1 + 2 * rho) * X ^ 2) (hsquare : 1 - t ^ 2 - 2 * X * t ≤ y) :
    0 ≤ rho * y + 1 / 2 + (3 + 2 * rho) * q - 4 * (1 + rho) * max (q - 1 / 4) 0 -
      max (max (1 / 2 - X) 0 / X) (max (max (1 / 2 - t) 0 / t)
          ((max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t) *
              (Real.sqrt (t ^ 2 + 2 * X * t) - t) + 1 - t) /
            Real.sqrt (t ^ 2 + 2 * X * t))) *
        (rho * (1 - y) - q) := by
  have hpos : 0 < t ^ 2 + 2 * X * t := by positivity
  exact payment_nonneg (r := Real.sqrt (t ^ 2 + 2 * X * t)) hX ht hsum hhead hy hy1 hrho
    hrho4 hq hqmax hqH hreserve hsquare (Real.sqrt_pos.2 hpos) (Real.sq_sqrt hpos.le)
    rfl rfl rfl rfl rfl
end Erdos1017.CuspFourSourcePeakPayment
end
end
-- SelectedCuspFourSourcePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem no_cusp_four_source_peak (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 15 / 32) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) : False := by
  let T := R.height
  let X := S.originalAtomMass i / T
  let t := μ.real (R.cuspSourceRemainder i) / T
  let y := (1 / 16 : ℝ) / T ^ 2
  let ρ := (3 / 2 + m) / (-m - 1)
  let q := R.cuspOutsideSquares r i / T ^ 2
  let e := (c - 3 / 64) / T ^ 2
  let V := kernelEnergy (μ := μ) (shiftedKernel W m)
    (MissingFlow.direction μ R.cuspPartialFlow) / T ^ 2
  let cI := R.cuspPeakCredit r i / T
  let CJ := R.cuspRemainderCredit r i / T ^ 2
  let Phi := R.cuspCrossEnergy i / T
  let FJ := R.cuspRemainderEnergy i / T ^ 2
  let root := Real.sqrt (t ^ 2 + 2 * X * t)
  let L := max (max (1 / 2 - X) 0 / X) (max (max (1 / 2 - t) 0 / t)
    ((max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t) * (root - t) + 1 - t) / root))
  have hdk' : d = (1 - 1 / (4 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hell : -m ∈ Ioo (11 / 10 : ℝ) (3 / 2) := by
    have h := (hW.cusp_contact_parameters 4 (by norm_num) hdk' hgap hglobal).2.1
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have hden : 0 < -m - 1 := by linarith only [hell.1]
  obtain ⟨hX, ht, hsum, hhead, hy, hρ, hq, hqmax, hqH, hreserve, hhole⟩ :=
    R.cusp_four_source_normalized_guards r i hdk hW hgap hglobal hr hinside hpeak
  change 0 < X at hX
  change 0 < t at ht
  change X + t < 1 at hsum
  change (1 - t) / 2 < X at hhead
  change y ∈ Ioo (2 / 5 : ℝ) 1 at hy
  change ρ ∈ Ioo (0 : ℝ) 4 at hρ
  change 0 ≤ q at hq
  change q < ρ * (1 - y) at hqmax
  change q < 5 / 2 * y - 1 at hqH
  change ρ * y < (1 + 2 * ρ) * X ^ 2 at hreserve
  change 1 - t ^ 2 - 2 * X * t ≤ y at hhole
  obtain ⟨he, hV, hcI, hCJ, hPhi, hFJ, htrace, hbudget, C, hcost, hscore⟩ :=
    R.exists_cusp_four_normalized_child r i hdk hW hgap hglobal hr hinside hpeak
  change 0 < e at he
  change 0 ≤ V at hV
  change 0 ≤ cI at hcI
  change 0 ≤ CJ at hCJ
  change 0 ≤ Phi at hPhi
  change 0 ≤ FJ at hFJ
  change FJ / 2 ≤ (t + root) / 2 * Phi at htrace
  change e + V / 2 + (X * cI + CJ + X * Phi + FJ / 2) ≤
    (-m - 1) / 2 * (ρ * (1 - y) - q) at hbudget
  change C ≤ max (1 / 4) q at hcost
  change C - 1 / 4 = e + V / 2 + (-m - 1) / 2 * (ρ * y + 1 / 2 + (3 + 2 * ρ) * q) -
    ((1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
      ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t)) at hscore
  have hpayment := CuspFourSourcePeakPayment.payment_nonneg_sqrt hX ht hsum hhead hy.1 hy.2
    hρ.1 hρ.2 hq hqmax.le hqH.le hreserve hhole
  change 0 ≤ ρ * y + 1 / 2 + (3 + 2 * ρ) * q - 4 * (1 + ρ) * max (q - 1 / 4) 0 -
    L * (ρ * (1 - y) - q) at hpayment
  have hloss := CorrelatedSourceLoss.source_loss_le_sqrt hX ht hcI hCJ hPhi hFJ htrace
  change (1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
      ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t) ≤
    L * (X * cI + CJ + X * Phi + FJ / 2) at hloss
  have hL : 0 ≤ L :=
    (div_nonneg (le_max_right _ _) hX.le).trans (le_max_left _ _)
  have hslope : (-m - 1) / 2 * (4 * (1 + ρ)) = 1 := by
    dsimp only [ρ]
    field_simp
    ring
  have hpaid := mul_le_mul_of_nonneg_left hbudget hL
  have hprice := mul_nonneg (by linarith only [hden] : (0 : ℝ) ≤ (-m - 1) / 2) hpayment
  have hstrict : 0 < (1 + L) * (e + V / 2) :=
    mul_pos (by linarith only [hL]) (by linarith only [he, hV])
  have hmax : max (q - 1 / 4) 0 = max (1 / 4) q - 1 / 4 := by
    by_cases hqsmall : q ≤ 1 / 4
    · rw [max_eq_right (by linarith), max_eq_left hqsmall]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (le_of_not_ge hqsmall)]
  have hoverflow : (-m - 1) / 2 * (4 * (1 + ρ)) * max (q - 1 / 4) 0 =
      max (q - 1 / 4) 0 := by
    rw [hslope, one_mul]
  nlinarith only [hpaid, hprice, hloss, hscore, hcost, hstrict, hmax, hoverflow]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CuspFourOutsidePeakScalar
section
namespace Erdos1017.CuspFourOutsidePeakScalar
private theorem low_exit {delta R : ℝ} (hd : 0 < delta) (hdc : delta ≤ 1 / 3)
    (hR : 0 < R) (hRc : R < 2 * delta)
    (hf : delta < (1 / 2 + delta) * R ^ 2 - (19 / 40) * R ^ 3) : False := by
  have hR2 : R ≤ 2 / 3 := by linarith only [hRc, hdc]
  have hbracket : 0 ≤ (1 / 2 + delta) * (2 * delta + R) -
      (19 / 40) * ((2 * delta) ^ 2 + 2 * delta * R + R ^ 2) := by
    have hp := mul_nonneg hR.le (show 0 ≤ 2 / 3 - R by linarith only [hR2])
    have hm := mul_nonneg hd.le hR.le
    nlinarith [sq_nonneg delta]
  have hmono := mul_nonneg (show 0 ≤ 2 * delta - R by linarith only [hRc]) hbracket
  have hd2 := mul_nonneg hd.le (show 0 ≤ 1 / 3 - delta by linarith only [hdc])
  have hd3 := mul_nonneg (sq_nonneg delta) (show 0 ≤ 1 / 3 - delta by linarith only [hdc])
  nlinarith only [hf, hmono, hd2, hd3, hd]
private theorem above_fifth {delta R : ℝ} (hd : 1 / 3 ≤ delta) (hR : 0 < R)
    (hf : delta < (1 / 2 + delta) * R ^ 2 - (19 / 40) * R ^ 3) : 4 / 5 < R := by
  by_contra hn
  have hRc : R ≤ 4 / 5 := le_of_not_gt hn
  have hbracket : 0 ≤ (1 / 2 + delta) * (4 / 5 + R) -
      (19 / 40) * ((4 / 5 : ℝ) ^ 2 + (4 / 5) * R + R ^ 2) := by
    have hp := mul_nonneg hR.le (show 0 ≤ 4 / 5 - R by linarith only [hRc])
    have hm := mul_nonneg (show 0 ≤ delta - 1 / 3 by linarith only [hd]) hR.le
    nlinarith only [hp, hm, hd]
  have hmono := mul_nonneg (show 0 ≤ 4 / 5 - R by linarith only [hRc]) hbracket
  nlinarith only [hf, hmono, hd]
set_option maxHeartbeats 800000 in
theorem outside_contradiction {delta R H T Q : ℝ}
    (hd : delta ∈ Set.Ioo (0 : ℝ) (2 / 5)) (hR : 0 < R)
    (hH : H = T ^ 2 + Q) (hT : 1 / 4 < T) (hHcap : H < 5 / 32)
    (hAQ : (R / 4) ^ 2 ≤ Q)
    (hvariance : (1 / 2 - delta) * Q < delta * (T ^ 2 - 1 / 16))
    (hproduct : delta / 16 < (1 / 2 + delta) * H - 2 * Q)
    (hreverse : 0 < Benchmark.splitValue (Real.sqrt H) - 3 / 64 -
      (3 / 2 - delta) * (H - 1 / 16) / 2)
    (hforward : delta < 16 * (2 * Benchmark.splitValue (R / 4) -
      (3 / 2 - delta) * (R / 4) ^ 2)) : False := by
  have hdelta0 : 0 < delta := hd.1
  have hQ : 0 ≤ Q := (sq_nonneg (R / 4)).trans hAQ
  have hH0 : 0 ≤ H := by nlinarith only [hH, hQ]
  have hs : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH0
  have hr0 := Real.sqrt_nonneg H
  have hrlo : 1 / 4 < Real.sqrt H := by nlinarith only [hs, hH, hQ, hT, hr0]
  have hp := mul_lt_mul_of_pos_left hHcap (show 0 < 1 / 2 + delta by linarith only [hd.1])
  have hRcap : R ^ 2 < 5 / 8 + 3 * delta / 4 := by nlinarith only [hp, hproduct, hAQ]
  have hRone : R < 1 := by nlinarith only [hRcap, hd.2, hR]
  have hcurve := Benchmark.splitValue_le_nineteen_twentieths (r := R / 4)
    ⟨by positivity, by linarith only [hRone]⟩
  have hf : delta < (1 / 2 + delta) * R ^ 2 - (19 / 40) * R ^ 3 := by
    nlinarith only [hforward, hcurve]
  by_cases hdlo : delta ≤ 1 / 3
  · have hthird : Real.sqrt H < 1 / 3 := by
      by_contra hn
      have hc : Real.sqrt H ∈ Set.Icc (1 / (((1 : ℕ) : ℝ) + 2))
          (1 / (((1 : ℕ) : ℝ) + 1)) := by
        constructor
        · norm_num; exact le_of_not_gt hn
        · norm_num; nlinarith only [hs, hHcap, hr0]
      have hg := hreverse
      rw [Benchmark.splitValue_on_cell 1 hc] at hg
      norm_num [Benchmark.splitPolynomial] at hg
      have hm := mul_nonneg (show 0 ≤ 1 / 3 - delta by linarith only [hdlo])
        (show 0 ≤ H - 1 / 16 by nlinarith only [hH, hQ, hT])
      nlinarith [sq_nonneg (17 * Real.sqrt H - 6)]
    have hc : Real.sqrt H ∈ Set.Icc (1 / (((2 : ℕ) : ℝ) + 2))
        (1 / (((2 : ℕ) : ℝ) + 1)) := by
      constructor <;> norm_num
      · exact hrlo.le
      · exact hthird.le
    have hg := hreverse
    rw [Benchmark.splitValue_on_cell 2 hc] at hg
    norm_num [Benchmark.splitPolynomial] at hg
    let x := 4 * Real.sqrt H
    have hx : 1 < x := by dsimp [x]; linarith only [hrlo]
    have hxs : x ^ 2 = 16 * H := by dsimp [x]; rw [mul_pow, hs]; norm_num
    have hm := congrArg (fun z : ℝ => delta * z) hs
    have hprod : 0 < (x - 1) * ((8 + 3 * delta) - (8 - 3 * delta) * x) := by
      dsimp [x]
      nlinarith only [hg, hs, hm]
    have hb := (mul_pos_iff_of_pos_left (sub_pos.mpr hx)).mp hprod
    have hden : 7 ≤ 8 - 3 * delta := by linarith only [hdlo]
    have hsq : (8 - 3 * delta) ^ 2 * x ^ 2 < (8 + 3 * delta) ^ 2 := by
      have hpos : 0 ≤ (8 - 3 * delta) * x := by positivity
      have h := (sq_lt_sq₀ hpos (by positivity : 0 ≤ 8 + 3 * delta)).mpr
        (show (8 - 3 * delta) * x < 8 + 3 * delta by linarith only [hb])
      nlinarith only [h]
    have hsmall : R ^ 2 < 2 * delta * (x ^ 2 - 1) := by
      rw [hxs, hH]
      nlinarith only [hvariance, hAQ]
    have hscale := mul_lt_mul_of_pos_left hsmall
      (sq_pos_of_pos (show 0 < 8 - 3 * delta by linarith only [hden]))
    have hxscale := mul_lt_mul_of_pos_left hsq (mul_pos (by norm_num : (0 : ℝ) < 2) hd.1)
    have hfinal : (8 - 3 * delta) ^ 2 * R ^ 2 < 192 * delta ^ 2 := by
      nlinarith only [hscale, hxscale]
    have hdR := mul_nonneg (sq_nonneg R)
      (show 0 ≤ (8 - 3 * delta) ^ 2 - 49 by nlinarith only [hden])
    have hRc : R < 2 * delta := by nlinarith only [hfinal, hdR, hR, hd.1]
    exact low_exit hd.1 hdlo hR hRc hf
  · have hdhi : 1 / 3 ≤ delta := (lt_of_not_ge hdlo).le
    have hRlo := above_fifth hdhi hR hf
    have hc : R / 4 ∈ Set.Icc (1 / (((3 : ℕ) : ℝ) + 2))
        (1 / (((3 : ℕ) : ℝ) + 1)) := by
      constructor <;> norm_num <;> linarith only [hRlo, hRone]
    have hg := hforward
    rw [Benchmark.splitValue_on_cell 3 hc] at hg
    norm_num [Benchmark.splitPolynomial] at hg
    have hprod : 0 < (1 - R) * ((12 - 5 * delta) * R - (8 + 5 * delta)) := by
      nlinarith only [hg]
    have hb := (mul_pos_iff_of_pos_left (sub_pos.mpr hRone)).mp hprod
    have hden : 0 < 12 - 5 * delta := by linarith only [hd.2]
    have hsquare : (8 + 5 * delta) ^ 2 < (12 - 5 * delta) ^ 2 * R ^ 2 := by
      have hp0 : 0 ≤ 8 + 5 * delta := by positivity
      have hp1 : 0 ≤ (12 - 5 * delta) * R := mul_nonneg hden.le hR.le
      have h := (sq_lt_sq₀ hp0 hp1).mpr
        (show 8 + 5 * delta < (12 - 5 * delta) * R by linarith only [hb])
      nlinarith only [h]
    let u := delta - 1 / 3
    have hu : 0 ≤ u := sub_nonneg.mpr hdhi
    have huc : u ≤ 1 / 15 := by dsimp [u]; linarith only [hd.2]
    have hpoly : 0 < -208 + 376 * delta + 795 * delta ^ 2 - 150 * delta ^ 3 := by
      have hp := mul_nonneg (sq_nonneg u) (show 0 ≤ 645 - 150 * u by linarith only [huc])
      dsimp [u] at hp hu
      nlinarith only [hp, hu]
    have hscaled := mul_lt_mul_of_pos_left hRcap (sq_pos_of_pos hden)
    nlinarith only [hsquare, hscaled, hpoly]
end Erdos1017.CuspFourOutsidePeakScalar
end
-- SelectedCuspFourOutsidePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
set_option maxHeartbeats 800000 in
private theorem four_outside_missing_blocks (R : S.ReverseRecovery) (r i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource) :
    let b := S.originalAtomMass r
    let A := S.originalAtomMass i
    let s := μ.real R.cuspSource
    let qS := ∫ p in R.cuspSource ×ˢ R.cuspSource, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    b ^ 2 + 2 * b * s + qS + A ^ 2 ≤ 1 - 2 * d ∧
      b ^ 2 + qS + A ^ 2 ≤ ∑' j, (S.originalAtomMass j) ^ 2 := by
  classical
  let : Countable S.I := S.hI.to_subtype
  let P := {x | S.ρ x = r.val}
  let I := {x | S.ρ x = i.val}
  let C := R.cuspSource
  let Z := MultipartiteClassMasses.independentPairs S.collapsedPartLabel
  let K := fun p : Ω × Ω => 1 - adjacencyKernel W p.1 p.2
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hC : MeasurableSet C := R.measurableSet_cuspSource
  have hZ : MeasurableSet Z :=
    MultipartiteClassMasses.independentPairs_measurable _ S.measurable_collapsedPartLabel
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hK : Integrable K (μ.prod μ) := (integrable_const 1).sub hG
  have hPP := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hP.prod hP)
  have hII := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hI.prod hI)
  have hPC := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hP.prod hC)
  have hCP := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hC.prod hP)
  have hCC := hK.indicator (hC.prod hC)
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : C = S.reverseCompulsorySource {r} := by dsimp [C, cuspSource]; rw [hr]
  rw [← hSource] at hg
  have hout' : ∀ᵐ x ∂μ, x ∈ I → x ∉ P ∪ C := (ae_restrict_iff' hI).mp hout
  have hhalf := S.ae_collapsed_half_support hW hd hgap true
  rw [Measure.prod_restrict] at hhalf
  have hhalf' := (ae_restrict_iff' ((S.measurableSet_half true).prod
    (S.measurableSet_half true))).mp hhalf
  have hevents := (Measure.quasiMeasurePreserving_fst.ae hout').and
    (Measure.quasiMeasurePreserving_snd.ae hout')
  have hle : (∫ p, ((P ×ˢ P).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ C).indicator K p + (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p) +
      (P ×ˢ C).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ P).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤ ∫ p, K p ∂μ.prod μ := by
    apply integral_mono_ae ((((hPP.add hCC).add hII).add hPC).add hCP) hK
    filter_upwards [hevents, hg.zero_II, hg.zero_IC,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
      singleton_zero_II (S := S) i, adjacencyKernel_symm W] with p ho hpp hpc hcp hii hsym
    change (p.2 ∈ P → p.1 ∈ C → adjacencyKernel W p.2 p.1 = 0) at hcp
    have hdis : ∀ ⦃x⦄, x ∈ P → x ∉ C := Set.disjoint_left.mp hg.disjoint_IC
    have hnonneg : 0 ≤ K p := sub_nonneg.mpr (adjacency_moment_mem W p).2
    simp only [Pi.add_apply]
    repeat' rw [Set.indicator_apply]
    by_cases hxp : p.1 ∈ P <;> by_cases hyp : p.2 ∈ P <;>
      by_cases hxc : p.1 ∈ C <;> by_cases hyc : p.2 ∈ C <;>
      by_cases hxi : p.1 ∈ I <;> by_cases hyi : p.2 ∈ I
    all_goals first
      | exact False.elim (hdis hxp hxc)
      | exact False.elim (hdis hyp hyc)
      | exact False.elim (ho.1 hxi (Or.inl hxp))
      | exact False.elim (ho.1 hxi (Or.inr hxc))
      | exact False.elim (ho.2 hyi (Or.inl hyp))
      | exact False.elim (ho.2 hyi (Or.inr hyc))
      | skip
    all_goals try simp only [Set.mem_prod, hxp, hyp, hxc, hyc, hxi, hyi,
      and_self, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    all_goals first
      | exact le_rfl
      | exact hnonneg
      | dsimp [K]; rw [hpp hxp hyp]; norm_num
      | dsimp [K]; rw [hpc hxp hyc]; norm_num
      | have hz := hsym.trans (hcp hyp hxc); dsimp [K]; rw [hz]; norm_num
      | dsimp [K]; rw [hii hxi hyi]; norm_num
  have hleZ : (∫ p, (P ×ˢ P).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ C).indicator K p + (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤
      ∫ p, Z.indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ := by
    apply integral_mono_ae ((hPP.add hCC).add hII) ((integrable_const 1).indicator hZ)
    filter_upwards [hevents, hhalf'] with p ho hh
    have hdis : ∀ ⦃x⦄, x ∈ P → x ∉ C := Set.disjoint_left.mp hg.disjoint_IC
    have hpZ : p.1 ∈ P → p.2 ∈ P → p ∈ Z := by
      intro hx hy
      apply mem_iUnion.mpr
      exact ⟨r, by simpa only [S.collapsedPartLabel_fiber] using (show p ∈ P ×ˢ P from ⟨hx, hy⟩)⟩
    have hiZ : p.1 ∈ I → p.2 ∈ I → p ∈ Z := by
      intro hx hy
      apply mem_iUnion.mpr
      exact ⟨i, by simpa only [S.collapsedPartLabel_fiber] using (show p ∈ I ×ˢ I from ⟨hx, hy⟩)⟩
    have hcK : p.1 ∈ C → p.2 ∈ C →
        K p = if p ∈ Z then 1 else 0 := by
      intro hx hy
      have he := hh ⟨Or.inl hx.1, Or.inl hy.1⟩
      change adjacencyKernel W p.1 p.2 = _ at he
      dsimp [K]
      rw [he]
      have hz := MultipartiteClassMasses.mem_independentPairs_iff S.collapsedPartLabel p
      change (p ∈ Z ↔ _) at hz
      split_ifs <;> simp_all
    simp only [Pi.add_apply]
    repeat' rw [Set.indicator_apply]
    by_cases hxp : p.1 ∈ P <;> by_cases hyp : p.2 ∈ P <;>
      by_cases hxc : p.1 ∈ C <;> by_cases hyc : p.2 ∈ C <;>
      by_cases hxi : p.1 ∈ I <;> by_cases hyi : p.2 ∈ I
    all_goals first
      | exact False.elim (hdis hxp hxc)
      | exact False.elim (hdis hyp hyc)
      | exact False.elim (ho.1 hxi (Or.inl hxp))
      | exact False.elim (ho.1 hxi (Or.inr hxc))
      | exact False.elim (ho.2 hyi (Or.inl hyp))
      | exact False.elim (ho.2 hyi (Or.inr hyc))
      | skip
    all_goals try simp only [Set.mem_prod, hxp, hyp, hxc, hyc, hxi, hyi,
      and_self, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    all_goals first
      | rw [ite_eq_left (hpZ hxp hyp)]
      | rw [ite_eq_left (hiZ hxi hyi)]
      | rw [hcK hxc hyc]
      | skip
    all_goals try split_ifs
    all_goals norm_num
  have hrect (D E : Set Ω) (hD : MeasurableSet D) (hE : MeasurableSet E) :
      (∫ p, (D ×ˢ E).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) = μ.real D * μ.real E := by
    rw [integral_indicator (hD.prod hE), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_prod_prod]
  have hadd {f g : Ω × Ω → ℝ} (hf : Integrable f (μ.prod μ))
      (hg : Integrable g (μ.prod μ)) :
      (∫ p, (f + g) p ∂μ.prod μ) = (∫ p, f p ∂μ.prod μ) + ∫ p, g p ∂μ.prod μ :=
    integral_add' hf hg
  have hsum := hadd (((hPP.add hCC).add hII).add hPC) hCP
  rw [hadd ((hPP.add hCC).add hII) hPC, hadd (hPP.add hCC) hII,
    hadd hPP hCC] at hsum
  simp only [Pi.add_apply] at hsum
  rw [hsum, hrect P P hP hP, hrect I I hI hI, hrect P C hP hC, hrect C P hC hP,
    integral_indicator (hC.prod hC), integral_sub (integrable_const 1) hG] at hle
  have hsumZ := hadd (hPP.add hCC) hII
  rw [hadd hPP hCC] at hsumZ
  simp only [Pi.add_apply] at hsumZ
  rw [hsumZ, hrect P P hP hP, hrect I I hI hI, integral_indicator (hC.prod hC),
    integral_indicator hZ, setIntegral_const, smul_eq_mul, mul_one,
    MultipartiteClassMasses.independentPairs_mass _ S.measurable_collapsedPartLabel] at hleZ
  have heq : (∑' j, MultipartiteClassMasses.classMass μ S.collapsedPartLabel j ^ 2) =
      ∑' j, (S.originalAtomMass j) ^ 2 := by
    apply tsum_congr
    intro j
    rw [MultipartiteClassMasses.classMass, S.collapsedPartLabel_fiber]
    rfl
  rw [heq] at hleZ
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hd' : (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 2 * d := by
    have hd' := hW.density_eq
    change (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at hd'
    linarith
  rw [hd'] at hle
  constructor <;> dsimp [originalAtomMass, P, I, C] at * <;> nlinarith
private theorem four_avoiding_forward_split (i : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 < -m) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L) :
    2 * (c - m * d) + m ≤ 2 * Benchmark.splitValue (S.originalAtomMass i) -
      (-m) * (S.originalAtomMass i) ^ 2 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  change S.forwardClassMass q i = S.originalAtomMass i at hret
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmax (j : S.I) : S.forwardClassMass q j ≤ S.forwardClassMass q i := by
    by_cases hji : j = i
    · rw [hji]
    · have hsep := (hpeak q hq).2.2 j hji
      have hDelta := (S.exists_original_atomic_square_reserve hW hd hgap).1
      linarith
  have hcost := MultipartiteClassMasses.objective_le_split_add_tail hq.endpoint
    (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp) i (hpeak q hq).1 hmax
  change objective hq.endpoint ≤ Benchmark.splitValue (S.forwardClassMass q i) +
    (1 - 2 * density hq.endpoint - (S.forwardClassMass q i) ^ 2) / 2 at hcost
  have hp := hq.classMass_properties
  have hs : Summable (fun j => (S.forwardClassMass q j) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith [(hp.1 j).1, (hp.1 j).2])
  have hsingle := hs.le_tsum i (fun _ _ => sq_nonneg _)
  rw [← hq.missing_density_eq_classMass_sq hW hd hgap] at hsingle
  have htail := mul_nonneg (show 0 ≤ -m - 1 by linarith) (sub_nonneg.mpr hsingle)
  have hbudget := hq.endpoint_budget hW
  have hE := hq.energy_nonnegative hW hd hgap
  rw [hret] at hcost htail
  nlinarith only [hcost, htail, hbudget, hE]
set_option maxHeartbeats 800000 in
theorem no_cusp_four_outside_original_peak (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 15 / 32) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r}) (hpeak : S.IsCommonForwardPeak d c i)
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource) : False := by
  have hdk' : d = (1 - 1 / (4 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨hd, hslope, _, _, hmargin⟩ :=
    hW.cusp_contact_parameters 4 (by norm_num) hdk' hgap hglobal
  norm_num only [Nat.cast_ofNat] at hslope hmargin
  have hell : -m ∈ Ioo (11 / 10 : ℝ) (3 / 2) := by norm_num at hslope; exact hslope
  obtain ⟨hDelta, j, hA, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  let b := S.originalAtomMass r
  let A := S.originalAtomMass i
  let s := μ.real R.cuspSource
  let qS := ∫ p in R.cuspSource ×ˢ R.cuspSource,
    1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let QO := R.cuspWholeOutsideSquares r
  let H := 1 - 2 * density R.isFullReverseFlow.endpoint
  let delta := 3 / 2 + m
  have hdelta : delta ∈ Ioo (0 : ℝ) (2 / 5) := by
    dsimp [delta]
    constructor <;> linarith only [hell.1, hell.2]
  have hH := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  change H = R.height ^ 2 + QO at hH
  obtain ⟨hHcap, hheight, _⟩ := R.cusp_four_endpoint_bounds hdk hW hgap hglobal
  change H < 5 / 32 at hHcap
  have hcost := R.cusp_four_endpoint_split hdk hW hgap hglobal
  have hc : 3 / 64 < c := by rw [hdk] at hmargin; norm_num at hmargin; linarith
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hreverse : 0 < Benchmark.splitValue (Real.sqrt H) - 3 / 64 -
      (3 / 2 - delta) * (H - 1 / 16) / 2 := by
    change objective R.isFullReverseFlow.endpoint ≤ Benchmark.splitValue (Real.sqrt H) at hcost
    rw [hdk] at hbudget
    dsimp [H, delta]
    nlinarith only [hc, hcost, hbudget, hE]
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hqS : qS = s ^ 2 - ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    dsimp [qS, s]
    rw [integral_sub (integrable_const 1) hG.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod]
    ring
  have hheightEq : R.height = b + s := by
    simpa only [b, s, cuspSource, hr, originalAtomMass] using R.singleton_height_eq_mass_add_source r hr
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  rw [← hSource] at hg
  have hf : MissingFlow.sourceSlice R.cuspSource R.flow =ᵐ[μ.prod μ]
      MissingFlow.OneCenter.sourceDensity μ {x | S.ρ x = r.val} R.cuspSource := by
    filter_upwards [R.sourceSlice_singleton hW r hr] with p hp
    change MissingFlow.sourceSlice R.cuspSource R.flow p =
      MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} p.1 *
        R.cuspSource.indicator (fun _ => 1) p.2
    simpa only [hSource] using hp
  have hdrop : density R.cuspPartialModel - density R.isFullReverseFlow.endpoint =
      (∫ p in R.cuspSource ×ˢ R.cuspSource, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 := by
    have he := R.isFullReverseFlow.endpoint_density_eq_retained_sub (C := R.cuspSource) hg hf
    change density R.isFullReverseFlow.endpoint = density R.cuspPartialModel - _ at he
    linarith
  have hdrop' := R.cuspDensityDrop_nonnegative hW hd hgap
  obtain ⟨hblocks, _⟩ := R.four_outside_missing_blocks r i hW hd hgap hr hout
  change b ^ 2 + 2 * b * s + qS + A ^ 2 ≤ 1 - 2 * d at hblocks
  have hpartial : 1 - 2 * density R.cuspPartialModel =
      b ^ 2 + 2 * b * s + qS + QO := by
    dsimp [H] at hH
    rw [hheightEq] at hH
    nlinarith only [hdrop, hH, hqS]
  have hAQ : A ^ 2 ≤ QO := by
    change 0 ≤ d - density R.cuspPartialModel at hdrop'
    linarith only [hblocks, hpartial, hdrop']
  have hvariance := R.cusp_endpoint_source_budget_whole r 4 (by norm_num)
    hdk' hW hgap hglobal hr
  norm_num only [Nat.cast_ofNat] at hvariance
  have hrawVariance : (1 / 2 - delta) * QO < delta * (R.height ^ 2 - 1 / 16) := by
    change c - 3 / 64 +
      kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) / 2 +
      (-m - 1) * QO / 2 ≤ (3 / 2 + m) * (R.height ^ 2 - 1 / 16) / 2 at hvariance
    dsimp [delta]
    linarith only [hvariance, hE, hc]
  have hproduct : delta / 16 < (1 / 2 + delta) * H - 2 * QO := by
    have hcostMax := R.isFullReverseFlow.objective_le_mass_bound_sq hW hd hgap R.height
      (R.classMass_le hW)
    rw [hdk] at hbudget hmargin
    dsimp [H, delta]
    dsimp [H] at hH
    nlinarith only [hmargin, hbudget, hcostMax, hH, hE]
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  have hforward := four_avoiding_forward_split i hW hd hgap
    (by linarith only [hell.1]) hpeak hnonlow
  have hrawForward : delta < 16 * (2 * Benchmark.splitValue ((4 * A) / 4) -
      (3 / 2 - delta) * ((4 * A) / 4) ^ 2) := by
    have hnorm : (4 * A) / 4 = A := by ring
    rw [hnorm]
    dsimp [delta]
    change 2 * (c - m * d) + m ≤ 2 * Benchmark.splitValue A - (-m) * A ^ 2 at hforward
    nlinarith only [hmargin, hforward]
  exact CuspFourOutsidePeakScalar.outside_contradiction hdelta (by positivity : 0 < 4 * A)
    hH hheight hHcap (by convert hAQ using 1; ring)
    hrawVariance hproduct hreverse hrawForward
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspFourExclusion
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_four_contact (S : SelectedHighLowStructure W m)
    (hdk : d = 15 / 32) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  have hdk' : d = (1 - 1 / (4 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hd := (hW.cusp_contact_parameters 4 (by norm_num) hdk' hgap hglobal).1
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  obtain ⟨r, hr⟩ := R.cusp_plateau_singleton 4 (by norm_num) hdk' hW hgap hglobal
  obtain ⟨_, i, _, _, hpeak, _, _, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  change S.IsCommonForwardPeak d c i at hpeak
  have hir : i ≠ r := by
    intro heq
    subst i
    have hmass := R.common_peak_head_mass r (by rw [hr]; simp) hW hpeak
    change S.originalAtomMass r = R.height at hmass
    obtain ⟨_, _, _, _, _, hcap, _, _⟩ :=
      S.cusp_atom_contact_guards r hW 4 (by norm_num) hdk' hgap hglobal
    have hheight := R.cusp_height_gt_reciprocal 4 (by norm_num) hdk' hW hgap hglobal
    linarith only [hmass, hcap, hheight]
  have hlocation := S.ae_compulsorySource_iff_fiberPredicate i R.plateau hW
  change ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
    x ∈ R.cuspSource ↔ S.fiberCompulsoryPredicate i R.plateau at hlocation
  by_cases hsource : S.fiberCompulsoryPredicate i R.plateau
  · exact R.no_cusp_four_source_peak r i hdk hW hgap hglobal hr
      (hlocation.mono (fun _ hx => hx.mpr hsource)) hpeak
  · apply R.no_cusp_four_outside_original_peak r i hdk hW hgap hglobal hr hpeak
    filter_upwards [hlocation, ae_restrict_mem (S.hfibers i.val i.property).1] with x hx hi
    intro hmem
    rcases hmem with hhead | hinside
    · exact hir (Subtype.ext (hi.symm.trans hhead))
    · exact hsource (hx.mp hinside)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspSourceHeadBound
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_source_head_sq_bound (R : S.ReverseRecovery) (r i : S.I)
    (k : ℕ) (hk : 4 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) :
    ((k : ℝ) - 1) * (S.originalAtomMass r) ^ 2 < (S.originalAtomMass i) ^ 2 := by
  obtain ⟨hd, hslope, hell, _, hmargin⟩ :=
    hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  obtain ⟨hhead, hsquare, _⟩ :=
    R.cusp_source_peak_guards r i k hk hdk hW hgap hglobal hr hinside hpeak
  have hri : r ≠ i := by intro heq; subst i; exact lt_irrefl _ hhead
  obtain ⟨hDelta, j, _, _, hj, _, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  have htwo : (S.originalAtomMass r) ^ 2 + (S.originalAtomMass i) ^ 2 ≤
      ∑' j, (S.originalAtomMass j) ^ 2 := by
    simpa only [Finset.sum_pair hri] using Summable.sum_le_tsum (s := {r, i})
      (fun j _ => sq_nonneg (S.originalAtomMass j)) S.originalAtomMass_sq_summable
  have hweighted := mul_le_mul_of_nonneg_left htwo (show 0 ≤ -m by linarith [hell.1])
  have hdelta : 0 < 2 - 2 / (k : ℝ) + m := by linarith [hslope.2]
  have hblock := mul_le_mul_of_nonneg_left hsquare hdelta.le
  rw [mul_one_div] at hblock
  have hcombined : (2 - 2 / (k : ℝ) + m) *
      (S.originalAtomMass r + S.originalAtomMass i) ^ 2 +
      (-m) * ((S.originalAtomMass r) ^ 2 + (S.originalAtomMass i) ^ 2) <
      2 * (S.originalAtomMass i) ^ 2 := by
    linarith only [hblock, hweighted, hmargin, hreserve]
  have hcross := mul_nonneg hdelta.le
    (mul_nonneg (measureReal_nonneg : 0 ≤ S.originalAtomMass r)
      (measureReal_nonneg : 0 ≤ S.originalAtomMass i))
  change 0 ≤ (2 - 2 / (k : ℝ) + m) *
    (S.originalAtomMass r * S.originalAtomMass i) at hcross
  have hscalar : (2 - 2 / (k : ℝ)) * (S.originalAtomMass r) ^ 2 <
      (2 / (k : ℝ)) * (S.originalAtomMass i) ^ 2 := by
    nlinarith only [hcombined, hcross]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hscaled := mul_lt_mul_of_pos_left hscalar (by positivity : 0 < (k : ℝ) / 2)
  have hleft : (k : ℝ) / 2 * (2 - 2 / (k : ℝ)) = (k : ℝ) - 1 := by
    field_simp
  have hright : (k : ℝ) / 2 * (2 / (k : ℝ)) = 1 := by field_simp
  simpa only [← mul_assoc, hleft, hright, one_mul] using hscaled
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspFiveBounds
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_five_endpoint_bounds (R : S.ReverseRecovery) (hdk : d = 12 / 25)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    1 - 2 * density R.isFullReverseFlow.endpoint < 5 / 32 ∧
      1 / 5 < R.height ∧ R.height < 2 / 5 := by
  have hdk' : d = (1 - 1 / (5 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨hd, hslope, _, hgamma, _⟩ :=
    hW.cusp_contact_parameters 5 (by norm_num) hdk' hgap hglobal
  have hell : 19 / 15 < -m := by norm_num at hslope; exact hslope.1
  let := R.isFullReverseFlow.endpoint_probability
  have hmem := density_mem R.isFullReverseFlow.endpoint
  have hcost := fullFeasible_objective_le_densityLimit R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full)
  have hsupport := FractionalGraph.densityLimit_add_density_le hmem
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hproduct := mul_nonneg (show 0 ≤ -m - 19 / 15 by linarith only [hell])
    (show 0 ≤ 1 - 2 * density R.isFullReverseFlow.endpoint by linarith only [hmem.2])
  have hH : 1 - 2 * density R.isFullReverseFlow.endpoint < 5 / 32 := by
    nlinarith only [hcost, hsupport, hbudget, hE, hgamma, hproduct]
  obtain ⟨r, hr⟩ := R.cusp_plateau_singleton 5 (by norm_num) hdk' hW hgap hglobal
  have hinventory := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  have hQO : 0 ≤ R.cuspWholeOutsideSquares r := tsum_nonneg (fun _ => sq_nonneg _)
  have hlo := R.cusp_height_gt_reciprocal 5 (by norm_num) hdk' hW hgap hglobal
  norm_num only [Nat.cast_ofNat] at hlo
  exact ⟨hH, hlo, by nlinarith only [hH, hinventory, hQO, R.height_pos]⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CuspSourcePeakPayment
section
namespace Erdos1017.CuspSourcePeakPayment
theorem child_payment {δ ell a T r z QO e V BUD LZ child N D X : ℝ}
    (hz : 0 < z) (hD : 0 < D) (hN : 0 ≤ N) (hell : 1 < ell)
    (he : 0 < e) (hV : 0 ≤ V) (hBUD : 0 ≤ BUD) (hQO : 0 ≤ QO) (hT : T = 2 * r)
    (hscore : z * (child - r ^ 2) =
      z * (e + V / 2 + δ * a ^ 2 / 2 + ell * QO / 2 + (ell - 1) * T ^ 2 / 4) - LZ)
    (hbudget : e + V / 2 + BUD + (ell - 1) * QO / 2 ≤ δ * (T ^ 2 - a ^ 2) / 2)
    (hloss : D * LZ ≤ N * BUD + D * X)
    (hzero : N * (δ * (T ^ 2 - a ^ 2) / 2) + D * X ≤
      D * z * (δ * a ^ 2 / 2 + (ell - 1) * T ^ 2 / 4))
    (hfull : (2 - ell) * (δ * (T ^ 2 - a ^ 2) / 2) * z + (ell - 1) * X ≤
      (ell - 1) * z * (δ * a ^ 2 / 2 + ell * T ^ 2 / 4)) :
    max (r ^ 2) QO < child := by
  have hDz : 0 < D * z := mul_pos hD hz
  have hgain : 0 < (D * z + N) * (e + V / 2) := mul_pos (by linarith) (by linarith)
  have hB : 0 ≤ δ * (T ^ 2 - a ^ 2) / 2 - (ell - 1) * QO / 2 := by linarith
  have hspent : N * BUD ≤ N * (δ * (T ^ 2 - a ^ 2) / 2 - (ell - 1) * QO / 2 - e - V / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hN
  have hvalue : D * (z * (child - r ^ 2)) = D * (z * (e + V / 2 + δ * a ^ 2 / 2 +
      ell * QO / 2 + (ell - 1) * T ^ 2 / 4) - LZ) := by
    rw [hscore]
  have hhalf : D * z * r ^ 2 = D * z * T ^ 2 / 4 := by
    rw [hT]
    ring
  have hrise : 0 ≤ D * z * ell * QO := mul_nonneg (mul_nonneg hDz.le (by linarith)) hQO
  have hrest : 0 ≤ N * (ell - 1) * QO := mul_nonneg (mul_nonneg hN (by linarith)) hQO
  have hlow : r ^ 2 < child := by
    have hpos : 0 < D * z * (child - r ^ 2) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_right hpos hDz.le)
  have hgap : 0 ≤ D * z * (δ * a ^ 2 / 2 + ell * QO / 2 + (ell - 1) * T ^ 2 / 4 +
      T ^ 2 / 4 - QO) - N * (δ * (T ^ 2 - a ^ 2) / 2 - (ell - 1) * QO / 2) - D * X := by
    rcases le_total ((2 - ell) * (D * z)) (N * (ell - 1)) with hslope | hslope
    · have hup := mul_nonneg hQO (sub_nonneg.mpr hslope)
      have hT2 := mul_nonneg hDz.le (sq_nonneg T)
      linarith
    · have hweight := mul_nonneg hB (sub_nonneg.mpr hslope)
      have hcheck := mul_nonneg hD.le (sub_nonneg.mpr hfull)
      refine le_of_not_gt fun hneg => ?_
      have hscaled := mul_neg_of_pos_of_neg (sub_pos.mpr hell) hneg
      linarith
  have hhigh : QO < child := by
    have hpos : 0 < D * z * (child - QO) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_right hpos hDz.le)
  exact max_lt hlow hhigh
set_option maxHeartbeats 600000 in
theorem source_peak_false {a ell e V E b A z r cI CJ Phi FJ QO child : ℝ}
    (ha : a ≤ 1 / 6) (hell : 29 / 21 ≤ ell) (hdelta : 0 ≤ 2 - 2 * a - ell)
    (hrho : 4 * (2 - 2 * a - ell) ≤ 3 * (ell - 1))
    (he : 0 < e) (hV : 0 ≤ V) (hb : 0 ≤ b) (hA : 0 < A) (hz : 0 < z)
    (hcI : 0 ≤ cI) (hCJ : 0 ≤ CJ) (hPhi : 0 ≤ Phi) (hFJ : 0 ≤ FJ) (hQO : 0 ≤ QO)
    (hr : r = (b + A + z) / 2) (htwo : b + A + z ≤ 2 * a)
    (hsquare : (A + b) ^ 2 ≤ a ^ 2) (hhead : b ≤ A)
    (hreserve : (2 - 2 * a - ell) * a ^ 2 ≤ (2 - ell) * A ^ 2)
    (htrace : FJ ≤ (ell + 1 / 50) * z ^ 2)
    (hE : E = 2 * (A * Phi) + FJ + V + 2 * (A * cI + CJ))
    (hbudget : e + E / 2 + (ell - 1) * QO / 2 ≤
      (2 - 2 * a - ell) * ((b + A + z) ^ 2 - a ^ 2) / 2)
    (hcost : child ≤ max (r ^ 2) QO)
    (hscore : child - r ^ 2 =
      e + (2 - 2 * a - ell) * a ^ 2 / 2 + ell * QO / 2 + V / 2 +
        (ell - 1) * (b + A + z) ^ 2 / 4 - (r - A) * cI - ((r - z) / z) * CJ +
        ((r - A) * (r - z) / z) * Phi - (A + b) * FJ / (2 * z)) :
    False := by
  subst hr
  have hT : 0 < b + A + z := by linarith
  have hell1 : 1 < ell := by linarith
  have hT2 : (b + A + z) ^ 2 ≤ 4 * a ^ 2 := by
    nlinarith [mul_le_mul htwo htwo hT.le (by linarith : (0 : ℝ) ≤ 2 * a)]
  have hBUD : 0 ≤ A * cI + CJ + A * Phi + FJ / 2 := by
    have hI := mul_nonneg hA.le hcI
    have hP := mul_nonneg hA.le hPhi
    linarith
  have hspent : e + V / 2 + (A * cI + CJ + A * Phi + FJ / 2) + (ell - 1) * QO / 2 ≤
      (2 - 2 * a - ell) * ((b + A + z) ^ 2 - a ^ 2) / 2 := by
    rw [hE] at hbudget
    linarith
  have hz0 : z ≠ 0 := hz.ne'
  have hzscore : z * (child - ((b + A + z) / 2) ^ 2) =
      z * (e + V / 2 + (2 - 2 * a - ell) * a ^ 2 / 2 + ell * QO / 2 +
        (ell - 1) * (b + A + z) ^ 2 / 4) -
      (z * ((b + A + z) / 2 - A) * cI + ((b + A + z) / 2 - z) * CJ -
        ((b + A + z) / 2 - A) * ((b + A + z) / 2 - z) * Phi + (A + b) * FJ / 2) := by
    rw [hscore]
    field_simp
    ring
  have hfull : (2 - ell) * ((2 - 2 * a - ell) * ((b + A + z) ^ 2 - a ^ 2) / 2) * z +
      (ell - 1) * 0 ≤
      (ell - 1) * z * ((2 - 2 * a - ell) * a ^ 2 / 2 + ell * (b + A + z) ^ 2 / 4) := by
    have q1 := mul_nonneg hz.le
      (mul_nonneg hdelta (by linarith : (0 : ℝ) ≤ 4 * a ^ 2 - (b + A + z) ^ 2))
    have q2 := mul_nonneg (mul_nonneg hz.le (sq_nonneg (b + A + z)))
      (mul_nonneg (by linarith : (0 : ℝ) ≤ ell)
        (by linarith : (0 : ℝ) ≤ 3 * (ell - 1) - 4 * (2 - 2 * a - ell)))
    have q3 := mul_nonneg (mul_nonneg hz.le (sq_nonneg (b + A + z)))
      (mul_nonneg hdelta (by linarith : (0 : ℝ) ≤ 20 * ell - 21))
    linarith only [q1, q2, q3]
  rcases le_total (3 * z) (b + A + z) with hsmall | hlarge
  · have hzA : z ≤ A := by linarith
    have hhalf : 0 ≤ (b + A + z) / 2 := by linarith
    have hloss : 1 * (z * ((b + A + z) / 2 - A) * cI + ((b + A + z) / 2 - z) * CJ -
        ((b + A + z) / 2 - A) * ((b + A + z) / 2 - z) * Phi + (A + b) * FJ / 2) ≤
        ((b + A + z) / 2 - z) * (A * cI + CJ + A * Phi + FJ / 2) +
          1 * ((b + A + z) / 2 * (ell + 1 / 50) * z ^ 2 / 2) := by
      have h1 := mul_nonneg (mul_nonneg hhalf (sub_nonneg.mpr hzA)) hcI
      have h2 := mul_nonneg
        (mul_nonneg hhalf (by linarith : (0 : ℝ) ≤ (b + A + z) / 2 - z)) hPhi
      have h3 := mul_le_mul_of_nonneg_left htrace hhalf
      linarith only [h1, h2, h3]
    have hzero : ((b + A + z) / 2 - z) *
          ((2 - 2 * a - ell) * ((b + A + z) ^ 2 - a ^ 2) / 2) +
        1 * ((b + A + z) / 2 * (ell + 1 / 50) * z ^ 2 / 2) ≤
        1 * z * ((2 - 2 * a - ell) * a ^ 2 / 2 + (ell - 1) * (b + A + z) ^ 2 / 4) := by
      have p1 := mul_nonneg hT.le (mul_nonneg hdelta (sub_nonneg.mpr hsquare))
      have p2 := mul_nonneg (mul_nonneg hT.le hz.le)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ ell - 1)
          (by linarith : (0 : ℝ) ≤ b + A + z - 3 * z))
      have p3 := mul_nonneg (mul_nonneg (mul_nonneg hT.le hz.le) hz.le)
        (by linarith : (0 : ℝ) ≤ ell - 1 - 2 * a - 1 / 50)
      linarith only [p1, p2, p3]
    have htraceFull :
        (2 - ell) * ((2 - 2 * a - ell) * ((b + A + z) ^ 2 - a ^ 2) / 2) * z +
          (ell - 1) * ((b + A + z) / 2 * (ell + 1 / 50) * z ^ 2 / 2) ≤
        (ell - 1) * z * ((2 - 2 * a - ell) * a ^ 2 / 2 + ell * (b + A + z) ^ 2 / 4) := by
      have q1 := mul_nonneg hz.le
        (mul_nonneg hdelta (by linarith : (0 : ℝ) ≤ 4 * a ^ 2 - (b + A + z) ^ 2))
      have q2 := mul_nonneg (mul_nonneg hz.le (sq_nonneg (b + A + z)))
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (ell - 1) - 4 * (2 - 2 * a - ell))
          (by linarith : (0 : ℝ) ≤ 100 * ell - 1))
      have q3 := mul_nonneg (mul_nonneg hz.le (sq_nonneg (b + A + z)))
        (mul_nonneg hdelta (by linarith : (0 : ℝ) ≤ 1300 * ell - 1579))
      have q4 := mul_nonneg
        (mul_nonneg (mul_nonneg hz.le (by linarith : (0 : ℝ) ≤ ell - 1))
          (by linarith : (0 : ℝ) ≤ ell + 1 / 50))
        (mul_nonneg hT.le (by linarith : (0 : ℝ) ≤ b + A + z - 3 * z))
      linarith only [q1, q2, q3, q4]
    exact not_le.mpr (child_payment (δ := 2 - 2 * a - ell) (T := b + A + z)
      (r := (b + A + z) / 2) (BUD := A * cI + CJ + A * Phi + FJ / 2)
      (N := (b + A + z) / 2 - z) (D := 1)
      (X := (b + A + z) / 2 * (ell + 1 / 50) * z ^ 2 / 2)
      hz one_pos (by linarith) hell1 he hV hBUD hQO (by ring) hzscore hspent
      hloss hzero htraceFull) hcost
  · rcases le_total (2 * A) z with hpeak | hpeak
    · have hhalf : 0 ≤ (b + A + z) / 2 := by linarith
      have hgapA : 0 ≤ (b + A + z) / 2 - A := by linarith
      have hloss : A * (z * ((b + A + z) / 2 - A) * cI + ((b + A + z) / 2 - z) * CJ -
          ((b + A + z) / 2 - A) * ((b + A + z) / 2 - z) * Phi + (A + b) * FJ / 2) ≤
          z * ((b + A + z) / 2 - A) * (A * cI + CJ + A * Phi + FJ / 2) + A * 0 := by
        have h1 := mul_nonneg (mul_nonneg hhalf (by linarith : (0 : ℝ) ≤ z - A)) hCJ
        have h2 := mul_nonneg (mul_nonneg (mul_nonneg hA.le hhalf) hgapA) hPhi
        have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hpeak) hT.le) hFJ
        linarith only [h1, h2, h3]
      have hlin : 3 / 4 * (2 - 2 * a - ell) * (b + A + z) ≤
          (ell - 1 + 2 * (2 - 2 * a - ell)) * A := by
        have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2 hdelta) hdelta
        have t2 := mul_le_mul_of_nonneg_left hreserve hdelta
        have t3 := mul_nonneg (add_nonneg (sq_nonneg (ell - 1 - 2 * (2 - 2 * a - ell)))
          (mul_nonneg hdelta (by linarith : (0 : ℝ) ≤ 41 / 4 * ell - 25 / 2))) (sq_nonneg A)
        have hR : 0 ≤ (ell - 1 + 2 * (2 - 2 * a - ell)) * A := mul_nonneg (by linarith) hA.le
        refine le_of_not_gt fun hlt => ?_
        have hgap := sub_pos.mpr hlt
        have hsq := mul_pos hgap hgap
        have hmix := mul_nonneg hgap.le hR
        linarith only [t1, t2, t3, hsq, hmix]
      have hzero : z * ((b + A + z) / 2 - A) *
            ((2 - 2 * a - ell) * ((b + A + z) ^ 2 - a ^ 2) / 2) + A * 0 ≤
          A * z * ((2 - 2 * a - ell) * a ^ 2 / 2 + (ell - 1) * (b + A + z) ^ 2 / 4) := by
        have p1 := mul_nonneg (mul_nonneg hz.le hT.le)
          (mul_nonneg hdelta (by linarith : (0 : ℝ) ≤ 4 * a ^ 2 - (b + A + z) ^ 2))
        have p2 := mul_nonneg (mul_nonneg (mul_nonneg hz.le hT.le) hT.le) (sub_nonneg.mpr hlin)
        linarith only [p1, p2]
      exact not_le.mpr (child_payment (δ := 2 - 2 * a - ell) (T := b + A + z)
        (r := (b + A + z) / 2) (BUD := A * cI + CJ + A * Phi + FJ / 2)
        (N := z * ((b + A + z) / 2 - A)) (D := A) (X := 0)
        hz hA (mul_nonneg hz.le hgapA) hell1 he hV hBUD hQO (by ring) hzscore hspent
        hloss hzero hfull) hcost
    · have hrate : z * ((b + A + z) / 2 - A) ≤ A * (A + b) := by
        have hw := mul_nonneg (sub_nonneg.mpr hpeak) hT.le
        linarith only [hw]
      have hcoef : 0 ≤ A * (A + b) + ((b + A + z) / 2 - A) * ((b + A + z) / 2 - z) := by
        have h1 := mul_nonneg hA.le hb
        have h2 := mul_nonneg (sub_nonneg.mpr hpeak) hz.le
        nlinarith only [h1, h2, sq_nonneg A, sq_nonneg b]
      have hloss : 1 * (z * ((b + A + z) / 2 - A) * cI + ((b + A + z) / 2 - z) * CJ -
          ((b + A + z) / 2 - A) * ((b + A + z) / 2 - z) * Phi + (A + b) * FJ / 2) ≤
          (A + b) * (A * cI + CJ + A * Phi + FJ / 2) + 1 * 0 := by
        have h1 := mul_nonneg (sub_nonneg.mpr hrate) hcI
        have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ (b + A + z) / 2) hCJ
        have h3 := mul_nonneg hcoef hPhi
        linarith only [h1, h2, h3]
      have hzero : (A + b) * ((2 - 2 * a - ell) * ((b + A + z) ^ 2 - a ^ 2) / 2) + 1 * 0 ≤
          1 * z * ((2 - 2 * a - ell) * a ^ 2 / 2 + (ell - 1) * (b + A + z) ^ 2 / 4) := by
        have p1 := mul_nonneg hT.le (mul_nonneg hdelta (sub_nonneg.mpr hsquare))
        have p2 := mul_nonneg (mul_nonneg (mul_nonneg hz.le hT.le) hT.le)
          (by linarith : (0 : ℝ) ≤ 3 * (ell - 1) - 4 * (2 - 2 * a - ell))
        have p3 := mul_nonneg (mul_nonneg hz.le hT.le)
          (mul_nonneg hdelta (by linarith : (0 : ℝ) ≤ 3 * z - (b + A + z)))
        linarith only [p1, p2, p3]
      exact not_le.mpr (child_payment (δ := 2 - 2 * a - ell) (T := b + A + z)
        (r := (b + A + z) / 2) (BUD := A * cI + CJ + A * Phi + FJ / 2)
        (N := A + b) (D := 1) (X := 0)
        hz one_pos (by linarith) hell1 he hV hBUD hQO (by ring) hzscore hspent
        hloss hzero hfull) hcost
theorem slope_constants {k : ℕ} (hk : 6 ≤ k) {ell : ℝ}
    (hell : ell ∈ Set.Ioo (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) (2 - 2 / (k : ℝ))) :
    1 / (k : ℝ) ≤ 1 / 6 ∧ 29 / 21 ≤ ell ∧ 0 ≤ 2 - 2 * (1 / (k : ℝ)) - ell ∧
      4 * (2 - 2 * (1 / (k : ℝ)) - ell) ≤ 3 * (ell - 1) := by
  have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : 1 / (k : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hk6
  have hv : 1 / ((k : ℝ) + 1) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2u : 2 / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
  have h2v : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
  rw [h2u, h2v] at hell
  exact ⟨hu, by linarith [hell.1], by linarith [hell.2], by linarith [hell.1]⟩
end Erdos1017.CuspSourcePeakPayment
end
-- CuspFiveSourcePeakPayment
section
namespace Erdos1017.CuspFiveSourcePeakPayment
theorem correlated_coefficient {X t y : ℝ}
    (hX : 0 < X) (ht : 0 < t) (hsum : X + t ≤ 1)
    (hhead : 2 * (1 - t) / 3 ≤ X) (hy : 1 / 4 ≤ y) (hy1 : y < 1)
    (hsquare : (1 - t) ^ 2 ≤ y) :
    (X * (3 / 2 - 2 * t) + 3 * t / 2 - t ^ 2 - 1 / 4) * (1 - y) ≤
      t * (2 * X + t) * (y + 2 / 5) := by
  have ht1 : t < 1 := by linarith
  have hweight : 0 < t * (2 * X + t) := mul_pos ht (by linarith)
  let N := X * (3 / 2 - 2 * t) + 3 * t / 2 - t ^ 2 - 1 / 4
  rcases le_total t (1 / 2) with hsmall | hlarge
  · have hN : 0 ≤ N := by
      dsimp [N]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 2 - 2 * t)
        (by linarith : (0 : ℝ) ≤ X - 2 * (1 - t) / 3)]
    have hD : 0 ≤ 2 * X * (15 * t - 2) + 30 * t ^ 2 - 37 * t + 10 := by
      rcases le_total t (2 / 15) with hlow | hhigh
      · have hsub := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t - X)
          (by linarith : (0 : ℝ) ≤ 2 - 15 * t)
        nlinarith
      · have hsub := mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2 * (1 - t) / 3)
          (by linarith : (0 : ℝ) ≤ 15 * t - 2)
        nlinarith [sq_nonneg (t - 43 / 60)]
    have hbase : N * (1 - (1 - t) ^ 2) ≤
        t * (2 * X + t) * ((1 - t) ^ 2 + 2 / 5) := by
      dsimp [N]
      nlinarith [mul_nonneg ht.le hD]
    have hchange := mul_nonneg (add_nonneg hN hweight.le) (sub_nonneg.mpr hsquare)
    dsimp [N] at *
    nlinarith only [hbase, hchange]
  · have hsub := mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2 * (1 - t) / 3)
      (by linarith : (0 : ℝ) ≤ 56 * t / 15 - 3 / 2)
    have hpoly : 0 ≤ -112 * t ^ 2 + 358 * t - 135 := by
      have hp := mul_nonneg (by linarith : (0 : ℝ) ≤ t - 1 / 2)
        (by linarith : (0 : ℝ) ≤ 1 - t)
      nlinarith
    have hN : N ≤ 13 / 15 * (t * (2 * X + t)) := by
      dsimp [N]
      nlinarith only [hsub, hpoly]
    have hrest := mul_nonneg hweight.le (by linarith : (0 : ℝ) ≤ 28 * y - 7)
    have hscale := mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ 1 - y)
    dsimp [N] at *
    nlinarith only [hscale, hrest]
theorem coefficient_bounds {rho X t y : ℝ}
    (hrho : 0 < rho) (hrho5 : rho ≤ 5 / 4) (hX : 0 < X) (ht : 0 < t)
    (hsum : X + t ≤ 1) (hhead : 2 * (1 - t) / 3 ≤ X)
    (hy : 1 / 4 ≤ y) (hy1 : y < 1) (hsquare : (1 - t) ^ 2 ≤ y)
    (hreserve : rho * y ≤ 11 / 4 * X ^ 2) :
    rho * (1 - y) * (1 / 2 - X) ≤ X * (rho * y + 1 / 2) ∧
    rho * (1 - y) * (1 / 2 - t) ≤ t * (rho * y + 1 / 2) ∧
    rho * (1 - y) *
        (X * (3 / 2 - 2 * t) + 3 * t / 2 - t ^ 2 - 1 / 4) ≤
      t * (2 * X + t) * (rho * y + 1 / 2) := by
  have hI : rho * (1 - y) * (1 / 2 - X) ≤ X * (rho * y + 1 / 2) := by
    rcases le_total (1 - y - 2 * X) 0 with hneg | hpos
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hrho.le hneg]
    · have hreserve' : rho ≤ 11 * X ^ 2 := by nlinarith
      have hscaled := mul_le_mul_of_nonneg_right hreserve' hpos
      have hpoly : 11 * X * (3 / 4 - 2 * X) ≤ 1 := by
        nlinarith [sq_nonneg (X - 3 / 16)]
      have hchange := mul_nonneg (sq_nonneg X) (by linarith : (0 : ℝ) ≤ y - 1 / 4)
      have hcheck := mul_le_mul_of_nonneg_left hpoly hX.le
      nlinarith only [hscaled, hchange, hcheck]
  have hJ : rho * (1 - y) * (1 / 2 - t) ≤ t * (rho * y + 1 / 2) := by
    have hbase : (1 - y) * (1 / 2 - t) ≤ t * (y + 2 / 5) := by
      nlinarith [sq_nonneg t]
    have hscaled := mul_le_mul_of_nonneg_left hbase hrho.le
    have hrest := mul_nonneg ht.le (by linarith : (0 : ℝ) ≤ 1 / 2 - 2 / 5 * rho)
    nlinarith only [hscaled, hrest]
  refine ⟨hI, hJ, ?_⟩
  have hbase := mul_le_mul_of_nonneg_left
    (correlated_coefficient hX ht hsum hhead hy hy1 hsquare) hrho.le
  have hrest := mul_nonneg (mul_nonneg ht.le (by linarith : (0 : ℝ) ≤ 2 * X + t))
    (by linarith : (0 : ℝ) ≤ 1 / 2 - 2 / 5 * rho)
  nlinarith only [hbase, hrest]
set_option maxHeartbeats 800000 in
theorem source_peak_false {ell e V E b A z r cI CJ Phi FJ QO child : ℝ}
    (hell : ell ∈ Set.Ioo (19 / 15) (8 / 5))
    (he : 0 < e) (hV : 0 ≤ V) (hb : 0 ≤ b) (hA : 0 < A) (hz : 0 < z)
    (hcI : 0 ≤ cI) (hCJ : 0 ≤ CJ) (hPhi : 0 ≤ Phi) (hFJ : 0 ≤ FJ) (hQO : 0 ≤ QO)
    (hr : r = (b + A + z) / 2)
    (hone : 1 / 5 < b + A + z) (htwo : b + A + z < 2 / 5)
    (hsquare : (A + b) ^ 2 ≤ (1 / 5 : ℝ) ^ 2) (hhead : b < A / 2)
    (hreserve : (8 / 5 - ell) * (1 / 5 : ℝ) ^ 2 < (2 - ell) * A ^ 2)
    (htrace : FJ / 2 ≤ (A + z) * Phi)
    (hE : E = 2 * (A * Phi) + FJ + V + 2 * (A * cI + CJ))
    (hbudget : e + E / 2 + (ell - 1) * QO / 2 ≤
      (8 / 5 - ell) * ((b + A + z) ^ 2 - (1 / 5 : ℝ) ^ 2) / 2)
    (hcost : child ≤ max (r ^ 2) QO)
    (hscore : child - r ^ 2 =
      e + (8 / 5 - ell) * (1 / 5 : ℝ) ^ 2 / 2 + ell * QO / 2 + V / 2 +
        (ell - 1) * (b + A + z) ^ 2 / 4 - (r - A) * cI - ((r - z) / z) * CJ +
        ((r - A) * (r - z) / z) * Phi - (A + b) * FJ / (2 * z)) :
    False := by
  let T := b + A + z
  let rho := (8 / 5 - ell) / (ell - 1)
  let X := A / T
  let t := z / T
  let y := (1 / 5 : ℝ) ^ 2 / T ^ 2
  let B := (8 / 5 - ell) * (T ^ 2 - (1 / 5 : ℝ) ^ 2) / 2
  let P := (8 / 5 - ell) * (1 / 5 : ℝ) ^ 2 / 2 + (ell - 1) * T ^ 2 / 4
  have hell1 : 0 < ell - 1 := by linarith [hell.1]
  have hdelta : 0 < 8 / 5 - ell := by linarith [hell.2]
  have hT : 0 < T := by dsimp [T]; linarith
  have hTlo : 1 / 5 < T := hone
  have hThi : T < 2 / 5 := htwo
  have hT0 : T ≠ 0 := hT.ne'
  have hell0 : ell - 1 ≠ 0 := hell1.ne'
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
  have hrT : r = T / 2 := hr
  have hrho : 0 < rho := div_pos hdelta hell1
  have hrho5 : rho ≤ 5 / 4 := by
    dsimp [rho]
    apply (div_le_iff₀ hell1).mpr
    linarith [hell.1]
  have hX : 0 < X := div_pos hA hT
  have ht : 0 < t := div_pos hz hT
  have hsum : X + t ≤ 1 := by
    dsimp [X, t]
    rw [← add_div, div_le_iff₀ hT]
    dsimp [T]
    linarith
  have hhead' : 2 * (1 - t) / 3 ≤ X := by
    dsimp [X, t]
    apply (le_div_iff₀ hT).mpr
    field_simp
    dsimp [T]
    linarith
  have hy : 1 / 4 ≤ y := by
    dsimp [y]
    apply (le_div_iff₀ hT2).mpr
    nlinarith only [hTlo, hThi]
  have hy1 : y < 1 := by
    dsimp [y]
    apply (div_lt_iff₀ hT2).mpr
    nlinarith only [hTlo]
  have hsquare' : (1 - t) ^ 2 ≤ y := by
    have heq : (1 - t) ^ 2 = (A + b) ^ 2 / T ^ 2 := by
      dsimp [t, T]
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hsquare hT2.le
  have hreserve' : rho * y ≤ 11 / 4 * X ^ 2 := by
    have hp := mul_nonneg (sq_nonneg A)
      (by linarith [hell.1] : (0 : ℝ) ≤ 11 / 4 * (ell - 1) - (2 - ell))
    have hres : (8 / 5 - ell) * (1 / 5 : ℝ) ^ 2 ≤
        11 / 4 * (ell - 1) * A ^ 2 := by linarith
    have hscale := mul_le_mul_of_nonneg_right hres
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg hell1.le hT2.le))
    convert hscale using 1 <;> dsimp [rho, y, X] <;> field_simp
  obtain ⟨hI, hJ, hstar⟩ := coefficient_bounds hrho hrho5 hX ht hsum hhead' hy hy1 hsquare' hreserve'
  have hI' : B * (r - A) ≤ A * P := by
    rw [hrT]
    have hs := mul_le_mul_of_nonneg_left hI
      (mul_nonneg hell1.le (div_nonneg (pow_nonneg hT.le 3) (by norm_num : (0 : ℝ) ≤ 2)))
    convert hs using 1 <;> dsimp [B, P, rho, y, X] <;> field_simp
    ring
  have hJ' : B * (r - z) ≤ z * P := by
    rw [hrT]
    have hs := mul_le_mul_of_nonneg_left hJ
      (mul_nonneg hell1.le (div_nonneg (pow_nonneg hT.le 3) (by norm_num : (0 : ℝ) ≤ 2)))
    convert hs using 1 <;> dsimp [B, P, rho, y, t] <;> field_simp
    ring
  have hstar' : B * (-(r - A) * (r - z) + (A + b) * (A + z)) ≤
      z * P * (2 * A + z) := by
    rw [hrT]
    have hs := mul_le_mul_of_nonneg_left hstar
      (mul_nonneg hell1.le (div_nonneg (pow_nonneg hT.le 4) (by norm_num : (0 : ℝ) ≤ 2)))
    convert hs using 1 <;> dsimp [B, P, rho, y, X, t, T] <;> field_simp <;> ring
  have hB : 0 < B := by
    dsimp [B]
    have hs : (1 / 5 : ℝ) ^ 2 < T ^ 2 := by nlinarith only [hTlo]
    exact div_pos (mul_pos hdelta (sub_pos.mpr hs)) (by norm_num)
  have hP : 0 ≤ P := by
    dsimp [P]
    positivity
  have hr0 : 0 ≤ r := by rw [hr]; dsimp [T] at hT; linarith
  have hC : B * (-(r - A) * (r - z)) ≤ z * P * A := by
    rcases le_total r z with hrz | hzr
    · have hi := mul_le_mul_of_nonneg_right hI' (sub_nonneg.mpr hrz)
      have hp := mul_nonneg (mul_nonneg hA.le hP) hr0
      nlinarith only [hi, hp]
    · rcases le_total A r with hAr | hrA
      · have hn := mul_nonneg (mul_nonneg hB.le (sub_nonneg.mpr hAr)) (sub_nonneg.mpr hzr)
        have hp := mul_nonneg (mul_nonneg hz.le hP) hA.le
        nlinarith only [hn, hp]
      · have hj := mul_le_mul_of_nonneg_right hJ' (sub_nonneg.mpr hrA)
        have hp := mul_nonneg (mul_nonneg hz.le hP) hr0
        nlinarith only [hj, hp]
  have hpair : B * (-(r - A) * (r - z) * Phi + (A + b) * FJ / 2) ≤
      z * P * (A * Phi + FJ / 2) := by
    rcases le_total (B * (A + b)) (z * P) with hrate | hrate
    · have hp := mul_le_mul_of_nonneg_right hC hPhi
      have hf := mul_le_mul_of_nonneg_right hrate (by linarith : (0 : ℝ) ≤ FJ / 2)
      nlinarith only [hp, hf]
    · have hp := mul_le_mul_of_nonneg_right hstar' hPhi
      have hf := mul_le_mul_of_nonneg_left htrace (sub_nonneg.mpr hrate)
      nlinarith only [hp, hf]
  have hloss : B * (z * (r - A) * cI + (r - z) * CJ -
        (r - A) * (r - z) * Phi + (A + b) * FJ / 2) ≤
      (z * P) * (A * cI + CJ + A * Phi + FJ / 2) + B * 0 := by
    have hi := mul_le_mul_of_nonneg_right hI' (mul_nonneg hz.le hcI)
    have hj := mul_le_mul_of_nonneg_right hJ' hCJ
    nlinarith only [hi, hj, hpair]
  have hfullNorm : (2 - ell) * rho * (1 - y) ≤ (8 / 5 - ell) * y + ell / 2 := by
    have hprod := mul_le_mul_of_nonneg_right hrho5
      (by linarith [hell.2] : (0 : ℝ) ≤ 7 / 4 - ell)
    have hyprod := mul_le_mul_of_nonneg_left hy hrho.le
    have heq : rho * (ell - 1) = 8 / 5 - ell := by
      dsimp [rho]
      field_simp
    have heqy := congrArg (fun u : ℝ => u * y) heq
    nlinarith only [hprod, hyprod, heqy, hell.1]
  have hfull : (2 - ell) * ((8 / 5 - ell) * (T ^ 2 - (1 / 5 : ℝ) ^ 2) / 2) * z +
      (ell - 1) * 0 ≤
      (ell - 1) * z * ((8 / 5 - ell) * (1 / 5 : ℝ) ^ 2 / 2 + ell * T ^ 2 / 4) := by
    have hs := mul_le_mul_of_nonneg_left hfullNorm
      (div_nonneg (mul_nonneg (mul_nonneg hell1.le hT2.le) hz.le) (by norm_num : (0 : ℝ) ≤ 2))
    convert hs using 1 <;> dsimp [rho, y] <;> field_simp <;> ring
  have hzscore : z * (child - r ^ 2) =
      z * (e + V / 2 + (8 / 5 - ell) * (1 / 5 : ℝ) ^ 2 / 2 + ell * QO / 2 +
        (ell - 1) * T ^ 2 / 4) -
      (z * (r - A) * cI + (r - z) * CJ - (r - A) * (r - z) * Phi + (A + b) * FJ / 2) := by
    rw [hscore]
    dsimp [T]
    field_simp
    ring
  have hBUD : 0 ≤ A * cI + CJ + A * Phi + FJ / 2 := by
    positivity
  have hspent : e + V / 2 + (A * cI + CJ + A * Phi + FJ / 2) + (ell - 1) * QO / 2 ≤
      (8 / 5 - ell) * (T ^ 2 - (1 / 5 : ℝ) ^ 2) / 2 := by
    rw [hE] at hbudget
    dsimp [T]
    linarith
  have hzero : (z * P) * ((8 / 5 - ell) * (T ^ 2 - (1 / 5 : ℝ) ^ 2) / 2) + B * 0 ≤
      B * z * ((8 / 5 - ell) * (1 / 5 : ℝ) ^ 2 / 2 + (ell - 1) * T ^ 2 / 4) := by
    dsimp [B, P]
    ring_nf
    exact le_rfl
  exact not_le.mpr (CuspSourcePeakPayment.child_payment
    (δ := 8 / 5 - ell) (a := 1 / 5) (T := T) (N := z * P) (D := B) (X := 0)
    hz hB (mul_nonneg hz.le hP) (by linarith [hell.1]) he hV hBUD hQO
    (by dsimp [T]; rw [hr]; ring) hzscore hspent hloss hzero hfull) hcost
end Erdos1017.CuspFiveSourcePeakPayment
end
-- SelectedCuspFiveSourcePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem no_cusp_five_source_peak (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 12 / 25) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) : False := by
  let e := c - (1 - 1 / 5 : ℝ) * (1 / 5 : ℝ) ^ 2
  let b := S.originalAtomMass r
  let A := S.originalAtomMass i
  let z := μ.real (R.cuspSourceRemainder i)
  have hdk' : d = (1 - 1 / (5 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hparameters := hW.cusp_contact_parameters 5 (by norm_num) hdk' hgap hglobal
  have hd := hparameters.1
  have hell : -m ∈ Ioo (19 / 15 : ℝ) (8 / 5) := by
    norm_num at hparameters
    exact hparameters.2.1
  have hmissing : 1 - 2 * d = (1 / 5 : ℝ) ^ 2 := by norm_num [hdk]
  have hvalue : c = (1 - 1 / 5 : ℝ) * (1 / 5 : ℝ) ^ 2 + e := by dsimp [e]; ring
  have hmargin := hparameters.2.2.2.2
  have he : 0 < e := by
    dsimp [e]
    norm_num at hmargin
    rw [hdk] at hmargin
    linarith only [hmargin]
  have hsourceEdge := R.cusp_source_edge_integral_pos 5 (by norm_num) hdk' hW hgap hglobal
  change 0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
    adjacencyKernel W p.1 p.2 ∂μ.prod μ at hsourceEdge
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne'
    (measure_ne_top μ _)
  have hz : 0 < z := R.cuspSourceRemainder_mass_pos i hsourceEdge
  have hs : A + z = μ.real R.cuspSource := by
    have h := R.cuspSource_mass_decomposition i
    rw [R.cuspSourcePeak_mass_original i hinside] at h
    exact h
  have hheight : b + A + z = R.height := by
    have h := R.singleton_height_eq_mass_add_source r hr
    have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
    rw [← hc] at h
    change R.height = b + μ.real R.cuspSource at h
    linarith only [h, hs]
  obtain ⟨_, hone, htwo⟩ := R.cusp_five_endpoint_bounds hdk hW hgap hglobal
  obtain ⟨_, hsquare, hreserve⟩ :=
    R.cusp_source_peak_guards r i 5 (by norm_num) hdk' hW hgap hglobal hr hinside hpeak
  have hsquare' : (A + b) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
    simpa only [A, b, add_comm, Nat.cast_ofNat, one_div_pow] using hsquare
  have hreserve' : (8 / 5 - (-m)) * (1 / 5 : ℝ) ^ 2 < (2 - (-m)) * A ^ 2 := by
    convert hreserve using 1 <;> dsimp [A] <;> norm_num
    ring
  have hheadSq :=
    R.cusp_source_head_sq_bound r i 5 (by norm_num) hdk' hW hgap hglobal hr hinside hpeak
  have hhead : b < A / 2 := by
    change ((5 : ℝ) - 1) * b ^ 2 < A ^ 2 at hheadSq
    nlinarith only [hheadSq, hA, sq_nonneg (b - A / 2)]
  have htrace := R.cusp_source_tangent_energy_le r i hW hd hgap hr hinside hsourceEdge
  rw [← hs] at htrace
  have hV := R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap
    R.measurableSet_source.compl
  change 0 ≤ kernelEnergy (μ := μ) (shiftedKernel W m)
    (MissingFlow.direction μ R.cuspPartialFlow) at hV
  have hQO : 0 ≤ R.cuspOutsideSquares r i := tsum_nonneg (fun _ => sq_nonneg _)
  have hE := R.cusp_full_flow_energy hW hd hgap r i hr hinside
  have hbudget :=
    R.cusp_endpoint_source_budget r i 5 (by norm_num) hdk' hW hgap hglobal hr hinside
  rw [← hheight] at hbudget
  obtain ⟨child, _, hcost, hscore⟩ :=
    R.exists_cusp_source_child_score r i hW hd hgap hr hmissing hvalue hinside hsourceEdge
  apply CuspFiveSourcePeakPayment.source_peak_false
    (ell := -m) (e := e) (b := b) (A := A) (z := z)
    (E := kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow))
    (V := kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow))
    (cI := R.cuspPeakCredit r i) (CJ := R.cuspRemainderCredit r i)
    (Phi := R.cuspCrossEnergy i) (FJ := R.cuspRemainderEnergy i)
    (QO := R.cuspOutsideSquares r i) (child := objective child)
    (r := R.height / 2)
    hell he hV measureReal_nonneg hA hz
    (R.cuspPeakCredit_nonnegative hW hd hgap r i hr hinside)
    (R.cuspRemainderCredit_nonnegative hW hd hgap r i hr)
    (R.cuspCrossEnergy_nonnegative hW i) (R.cuspRemainderEnergy_nonnegative hW i)
    hQO (by rw [hheight]) (by rwa [hheight]) (by rwa [hheight])
    hsquare' hhead hreserve' htrace
    (by dsimp [A]; linear_combination hE)
    (by convert hbudget using 1 <;> dsimp [e] <;> norm_num)
    (by simpa only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hcost)
  convert hscore using 1 <;>
    simp only [hheight, b, A, z, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  ring
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CuspFiveOutsidePeakScalar
section
namespace Erdos1017.CuspFiveOutsidePeakScalar
theorem missing_lt_tenth {ell r : ℝ} (hell : 19 / 15 < ell)
    (hr : 1 / 5 < r) (hrange : r ^ 2 < 5 / 32)
    (hgap : 0 < Benchmark.splitValue r - 4 / 125 - ell * (r ^ 2 - 1 / 25) / 2) :
    r ^ 2 < 1 / 10 := by
  have hbase : 0 < Benchmark.splitValue r - 4 / 125 -
      (19 / 15) * (r ^ 2 - 1 / 25) / 2 := by
    have hp := mul_pos (sub_pos.mpr hell) (show 0 < r ^ 2 - 1 / 25 by nlinarith)
    nlinarith only [hgap, hp]
  have hthird : r < 1 / 3 := by
    by_contra hn
    have hcell : r ∈ Set.Icc (1 / (((1 : ℕ) : ℝ) + 2)) (1 / (((1 : ℕ) : ℝ) + 1)) :=
      ⟨by linarith, by nlinarith⟩
    rw [Benchmark.splitValue_on_cell 1 hcell] at hbase
    norm_num [Benchmark.splitPolynomial] at hbase
    nlinarith [sq_nonneg (44 * r - 15)]
  by_contra hn
  have hsq : 1 / 10 ≤ r ^ 2 := le_of_not_gt hn
  have hcell : r ∈ Set.Icc (1 / (((2 : ℕ) : ℝ) + 2)) (1 / (((2 : ℕ) : ℝ) + 1)) :=
    ⟨by nlinarith, by linarith⟩
  rw [Benchmark.splitValue_on_cell 2 hcell] at hbase
  norm_num [Benchmark.splitPolynomial] at hbase
  have hlower : 127 / 400 < r := by nlinarith only [hbase, hsq]
  nlinarith [sq_nonneg (r - 19 / 60)]
theorem outside_contradiction {delta R : ℝ} (_hdelta : 0 < delta)
    (hdeltaCap : delta ≤ 1 / 3) (hR : 0 < R)
    (hsq : R ^ 2 < (5 / 2) * delta)
    (hforward : delta < (2 / 5 + delta) * R ^ 2 - (19 / 50) * R ^ 3) : False := by
  have hR2 : R ^ 2 < 5 / 6 := by nlinarith only [hsq, hdeltaCap]
  have hRcap : R < 19 / 20 := by nlinarith only [hR2, hR]
  have hscaled := mul_lt_mul_of_pos_right
    (show (2 / 5) * R ^ 2 < delta by nlinarith only [hsq])
    (show 0 < 1 - R ^ 2 by linarith only [hR2])
  have hsign := mul_nonneg (show 0 ≤ 19 / 20 - R by linarith only [hRcap])
    (pow_nonneg hR.le 3)
  nlinarith only [hforward, hscaled, hsign]
end Erdos1017.CuspFiveOutsidePeakScalar
end
-- SelectedCuspFiveOutsidePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
set_option maxHeartbeats 800000 in
private theorem five_outside_missing_blocks (R : S.ReverseRecovery) (r i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource) :
    let b := S.originalAtomMass r
    let A := S.originalAtomMass i
    let s := μ.real R.cuspSource
    let qS := ∫ p in R.cuspSource ×ˢ R.cuspSource, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    b ^ 2 + 2 * b * s + qS + A ^ 2 ≤ 1 - 2 * d ∧
      b ^ 2 + qS + A ^ 2 ≤ ∑' j, (S.originalAtomMass j) ^ 2 := by
  classical
  let : Countable S.I := S.hI.to_subtype
  let P := {x | S.ρ x = r.val}
  let I := {x | S.ρ x = i.val}
  let C := R.cuspSource
  let Z := MultipartiteClassMasses.independentPairs S.collapsedPartLabel
  let K := fun p : Ω × Ω => 1 - adjacencyKernel W p.1 p.2
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hC : MeasurableSet C := R.measurableSet_cuspSource
  have hZ : MeasurableSet Z :=
    MultipartiteClassMasses.independentPairs_measurable _ S.measurable_collapsedPartLabel
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hK : Integrable K (μ.prod μ) := (integrable_const 1).sub hG
  have hPP := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hP.prod hP)
  have hII := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hI.prod hI)
  have hPC := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hP.prod hC)
  have hCP := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hC.prod hP)
  have hCC := hK.indicator (hC.prod hC)
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : C = S.reverseCompulsorySource {r} := by dsimp [C, cuspSource]; rw [hr]
  rw [← hSource] at hg
  have hout' : ∀ᵐ x ∂μ, x ∈ I → x ∉ P ∪ C := (ae_restrict_iff' hI).mp hout
  have hhalf := S.ae_collapsed_half_support hW hd hgap true
  rw [Measure.prod_restrict] at hhalf
  have hhalf' := (ae_restrict_iff' ((S.measurableSet_half true).prod
    (S.measurableSet_half true))).mp hhalf
  have hevents := (Measure.quasiMeasurePreserving_fst.ae hout').and
    (Measure.quasiMeasurePreserving_snd.ae hout')
  have hle : (∫ p, ((P ×ˢ P).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ C).indicator K p + (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p) +
      (P ×ˢ C).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ P).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤ ∫ p, K p ∂μ.prod μ := by
    apply integral_mono_ae ((((hPP.add hCC).add hII).add hPC).add hCP) hK
    filter_upwards [hevents, hg.zero_II, hg.zero_IC,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
      singleton_zero_II (S := S) i, adjacencyKernel_symm W] with p ho hpp hpc hcp hii hsym
    change (p.2 ∈ P → p.1 ∈ C → adjacencyKernel W p.2 p.1 = 0) at hcp
    have hdis : ∀ ⦃x⦄, x ∈ P → x ∉ C := Set.disjoint_left.mp hg.disjoint_IC
    have hnonneg : 0 ≤ K p := sub_nonneg.mpr (adjacency_moment_mem W p).2
    simp only [Pi.add_apply]
    repeat' rw [Set.indicator_apply]
    by_cases hxp : p.1 ∈ P <;> by_cases hyp : p.2 ∈ P <;>
      by_cases hxc : p.1 ∈ C <;> by_cases hyc : p.2 ∈ C <;>
      by_cases hxi : p.1 ∈ I <;> by_cases hyi : p.2 ∈ I
    all_goals first
      | exact False.elim (hdis hxp hxc)
      | exact False.elim (hdis hyp hyc)
      | exact False.elim (ho.1 hxi (Or.inl hxp))
      | exact False.elim (ho.1 hxi (Or.inr hxc))
      | exact False.elim (ho.2 hyi (Or.inl hyp))
      | exact False.elim (ho.2 hyi (Or.inr hyc))
      | skip
    all_goals try simp only [Set.mem_prod, hxp, hyp, hxc, hyc, hxi, hyi,
      and_self, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    all_goals first
      | exact le_rfl
      | exact hnonneg
      | dsimp [K]; rw [hpp hxp hyp]; norm_num
      | dsimp [K]; rw [hpc hxp hyc]; norm_num
      | have hz := hsym.trans (hcp hyp hxc); dsimp [K]; rw [hz]; norm_num
      | dsimp [K]; rw [hii hxi hyi]; norm_num
  have hleZ : (∫ p, (P ×ˢ P).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ C).indicator K p + (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤
      ∫ p, Z.indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ := by
    apply integral_mono_ae ((hPP.add hCC).add hII) ((integrable_const 1).indicator hZ)
    filter_upwards [hevents, hhalf'] with p ho hh
    have hdis : ∀ ⦃x⦄, x ∈ P → x ∉ C := Set.disjoint_left.mp hg.disjoint_IC
    have hpZ : p.1 ∈ P → p.2 ∈ P → p ∈ Z := by
      intro hx hy
      apply mem_iUnion.mpr
      exact ⟨r, by simpa only [S.collapsedPartLabel_fiber] using (show p ∈ P ×ˢ P from ⟨hx, hy⟩)⟩
    have hiZ : p.1 ∈ I → p.2 ∈ I → p ∈ Z := by
      intro hx hy
      apply mem_iUnion.mpr
      exact ⟨i, by simpa only [S.collapsedPartLabel_fiber] using (show p ∈ I ×ˢ I from ⟨hx, hy⟩)⟩
    have hcK : p.1 ∈ C → p.2 ∈ C →
        K p = if p ∈ Z then 1 else 0 := by
      intro hx hy
      have he := hh ⟨Or.inl hx.1, Or.inl hy.1⟩
      change adjacencyKernel W p.1 p.2 = _ at he
      dsimp [K]
      rw [he]
      have hz := MultipartiteClassMasses.mem_independentPairs_iff S.collapsedPartLabel p
      change (p ∈ Z ↔ _) at hz
      split_ifs <;> simp_all
    simp only [Pi.add_apply]
    repeat' rw [Set.indicator_apply]
    by_cases hxp : p.1 ∈ P <;> by_cases hyp : p.2 ∈ P <;>
      by_cases hxc : p.1 ∈ C <;> by_cases hyc : p.2 ∈ C <;>
      by_cases hxi : p.1 ∈ I <;> by_cases hyi : p.2 ∈ I
    all_goals first
      | exact False.elim (hdis hxp hxc)
      | exact False.elim (hdis hyp hyc)
      | exact False.elim (ho.1 hxi (Or.inl hxp))
      | exact False.elim (ho.1 hxi (Or.inr hxc))
      | exact False.elim (ho.2 hyi (Or.inl hyp))
      | exact False.elim (ho.2 hyi (Or.inr hyc))
      | skip
    all_goals try simp only [Set.mem_prod, hxp, hyp, hxc, hyc, hxi, hyi,
      and_self, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    all_goals first
      | rw [ite_eq_left (hpZ hxp hyp)]
      | rw [ite_eq_left (hiZ hxi hyi)]
      | rw [hcK hxc hyc]
      | skip
    all_goals try split_ifs
    all_goals norm_num
  have hrect (D E : Set Ω) (hD : MeasurableSet D) (hE : MeasurableSet E) :
      (∫ p, (D ×ˢ E).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) = μ.real D * μ.real E := by
    rw [integral_indicator (hD.prod hE), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_prod_prod]
  have hadd {f g : Ω × Ω → ℝ} (hf : Integrable f (μ.prod μ))
      (hg : Integrable g (μ.prod μ)) :
      (∫ p, (f + g) p ∂μ.prod μ) = (∫ p, f p ∂μ.prod μ) + ∫ p, g p ∂μ.prod μ :=
    integral_add' hf hg
  have hsum := hadd (((hPP.add hCC).add hII).add hPC) hCP
  rw [hadd ((hPP.add hCC).add hII) hPC, hadd (hPP.add hCC) hII,
    hadd hPP hCC] at hsum
  simp only [Pi.add_apply] at hsum
  rw [hsum, hrect P P hP hP, hrect I I hI hI, hrect P C hP hC, hrect C P hC hP,
    integral_indicator (hC.prod hC), integral_sub (integrable_const 1) hG] at hle
  have hsumZ := hadd (hPP.add hCC) hII
  rw [hadd hPP hCC] at hsumZ
  simp only [Pi.add_apply] at hsumZ
  rw [hsumZ, hrect P P hP hP, hrect I I hI hI, integral_indicator (hC.prod hC),
    integral_indicator hZ, setIntegral_const, smul_eq_mul, mul_one,
    MultipartiteClassMasses.independentPairs_mass _ S.measurable_collapsedPartLabel] at hleZ
  have heq : (∑' j, MultipartiteClassMasses.classMass μ S.collapsedPartLabel j ^ 2) =
      ∑' j, (S.originalAtomMass j) ^ 2 := by
    apply tsum_congr
    intro j
    rw [MultipartiteClassMasses.classMass, S.collapsedPartLabel_fiber]
    rfl
  rw [heq] at hleZ
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hd' : (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 2 * d := by
    have hd' := hW.density_eq
    change (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at hd'
    linarith
  rw [hd'] at hle
  constructor <;> dsimp [originalAtomMass, P, I, C] at * <;> nlinarith
private theorem avoiding_forward_split (i : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 < -m) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L) :
    2 * (c - m * d) + m ≤ 2 * Benchmark.splitValue (S.originalAtomMass i) -
      (-m) * (S.originalAtomMass i) ^ 2 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  change S.forwardClassMass q i = S.originalAtomMass i at hret
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmax (j : S.I) : S.forwardClassMass q j ≤ S.forwardClassMass q i := by
    by_cases hji : j = i
    · rw [hji]
    · have hsep := (hpeak q hq).2.2 j hji
      have hDelta := (S.exists_original_atomic_square_reserve hW hd hgap).1
      linarith
  have hcost := MultipartiteClassMasses.objective_le_split_add_tail hq.endpoint
    (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp) i (hpeak q hq).1 hmax
  change objective hq.endpoint ≤ Benchmark.splitValue (S.forwardClassMass q i) +
    (1 - 2 * density hq.endpoint - (S.forwardClassMass q i) ^ 2) / 2 at hcost
  have hp := hq.classMass_properties
  have hs : Summable (fun j => (S.forwardClassMass q j) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith [(hp.1 j).1, (hp.1 j).2])
  have hsingle := hs.le_tsum i (fun _ _ => sq_nonneg _)
  rw [← hq.missing_density_eq_classMass_sq hW hd hgap] at hsingle
  have htail := mul_nonneg (show 0 ≤ -m - 1 by linarith) (sub_nonneg.mpr hsingle)
  have hbudget := hq.endpoint_budget hW
  have hE := hq.energy_nonnegative hW hd hgap
  rw [hret] at hcost htail
  nlinarith only [hcost, htail, hbudget, hE]
set_option maxHeartbeats 800000 in
theorem no_cusp_five_outside_original_peak (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 12 / 25) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r}) (hpeak : S.IsCommonForwardPeak d c i)
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource) : False := by
  have hdk' : d = (1 - 1 / (5 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨hd, hslope, _, _, hmargin⟩ :=
    hW.cusp_contact_parameters 5 (by norm_num) hdk' hgap hglobal
  norm_num only [Nat.cast_ofNat] at hslope hmargin
  have hell : -m ∈ Ioo (19 / 15 : ℝ) (8 / 5) := by norm_num at hslope; exact hslope
  obtain ⟨hDelta, j, hA, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  let b := S.originalAtomMass r
  let A := S.originalAtomMass i
  let s := μ.real R.cuspSource
  let qS := ∫ p in R.cuspSource ×ˢ R.cuspSource,
    1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let QO := R.cuspWholeOutsideSquares r
  let H := 1 - 2 * density R.isFullReverseFlow.endpoint
  have hH := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  change H = R.height ^ 2 + QO at hH
  have hQ0 : 0 ≤ QO := tsum_nonneg (fun _ => sq_nonneg _)
  let := R.isFullReverseFlow.endpoint_probability
  have hH0 : 0 ≤ H := by dsimp [H]; linarith [(density_mem R.isFullReverseFlow.endpoint).2]
  have hsqrt : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH0
  obtain ⟨hHcoarse, hheight, _⟩ := R.cusp_five_endpoint_bounds hdk hW hgap hglobal
  change H < 5 / 32 at hHcoarse
  have hsqrtLower : 1 / 5 < Real.sqrt H := by
    nlinarith only [hsqrt, hH, hQ0, hheight, Real.sqrt_nonneg H]
  have hdense : 21 / 50 < density R.isFullReverseFlow.endpoint := by
    dsimp [H] at hHcoarse
    linarith
  have hcost := objective_le_benchmark_of_partition_support R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.atomicDustPartLabel
    (R.isFullReverseFlow.endpoint_partition_support hW hd hgap)
  rw [Benchmark.benchmark_eq_split_of_dense
    ⟨hdense.le, (density_mem R.isFullReverseFlow.endpoint).2⟩] at hcost
  have hc : 4 / 125 < c := by rw [hdk] at hmargin; norm_num at hmargin; linarith
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hreverse : 0 < Benchmark.splitValue (Real.sqrt H) - 4 / 125 -
      (-m) * ((Real.sqrt H) ^ 2 - 1 / 25) / 2 := by
    rw [hsqrt]
    change objective R.isFullReverseFlow.endpoint ≤ Benchmark.splitValue (Real.sqrt H) at hcost
    rw [hdk] at hbudget
    dsimp [H]
    nlinarith only [hc, hcost, hbudget, hE]
  have hHtenth : H < 1 / 10 := by
    rw [← hsqrt]
    exact CuspFiveOutsidePeakScalar.missing_lt_tenth hell.1 hsqrtLower
      (by rwa [hsqrt]) hreverse
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hqS : qS = s ^ 2 - ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    dsimp [qS, s]
    rw [integral_sub (integrable_const 1) hG.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod]
    ring
  have hheightEq : R.height = b + s := by
    simpa only [b, s, cuspSource, hr, originalAtomMass] using R.singleton_height_eq_mass_add_source r hr
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  rw [← hSource] at hg
  have hf : MissingFlow.sourceSlice R.cuspSource R.flow =ᵐ[μ.prod μ]
      MissingFlow.OneCenter.sourceDensity μ {x | S.ρ x = r.val} R.cuspSource := by
    filter_upwards [R.sourceSlice_singleton hW r hr] with p hp
    change MissingFlow.sourceSlice R.cuspSource R.flow p =
      MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} p.1 *
        R.cuspSource.indicator (fun _ => 1) p.2
    simpa only [hSource] using hp
  have hdrop : density R.cuspPartialModel - density R.isFullReverseFlow.endpoint =
      (∫ p in R.cuspSource ×ˢ R.cuspSource, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 := by
    have he := R.isFullReverseFlow.endpoint_density_eq_retained_sub (C := R.cuspSource) hg hf
    change density R.isFullReverseFlow.endpoint = density R.cuspPartialModel - _ at he
    linarith
  have hdrop' := R.cuspDensityDrop_nonnegative hW hd hgap
  obtain ⟨hblocks, _⟩ := R.five_outside_missing_blocks r i hW hd hgap hr hout
  change b ^ 2 + 2 * b * s + qS + A ^ 2 ≤ 1 - 2 * d at hblocks
  have hpartial : 1 - 2 * density R.cuspPartialModel =
      b ^ 2 + 2 * b * s + qS + QO := by
    dsimp [H] at hH
    rw [hheightEq] at hH
    nlinarith only [hdrop, hH, hqS]
  have hAQ : A ^ 2 ≤ QO := by
    change 0 ≤ d - density R.cuspPartialModel at hdrop'
    linarith only [hblocks, hpartial, hdrop']
  have hvariance := R.cusp_endpoint_source_budget_whole r 5 (by norm_num)
    hdk' hW hgap hglobal hr
  norm_num only [Nat.cast_ofNat] at hvariance
  have hrawVariance : (-m - 1) * QO < (8 / 5 + m) * (R.height ^ 2 - 1 / 25) := by
    change c - 4 / 125 +
      kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) / 2 +
      (-m - 1) * QO / 2 ≤ (8 / 5 + m) * (R.height ^ 2 - 1 / 25) / 2 at hvariance
    linarith only [hvariance, hE, hc]
  have hdelta : 0 < 8 / 5 + m := by linarith only [hell.2]
  have hdeltaCap : 8 / 5 + m ≤ 1 / 3 := by linarith only [hell.1]
  have hsmall : (5 * A) ^ 2 < (5 / 2) * (8 / 5 + m) := by
    have hmul := mul_lt_mul_of_pos_left hHtenth hdelta
    nlinarith only [hrawVariance, hH, hmul, hAQ]
  have hAlow : 0 < A := hA
  have hAcap : A < 1 / 5 := by nlinarith only [hsmall, hdeltaCap, hAlow]
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  have hforward := avoiding_forward_split i hW hd hgap (by linarith only [hell.1]) hpeak hnonlow
  have hcurve := Benchmark.splitValue_le_nineteen_twentieths
    (r := A) ⟨hAlow.le, by linarith only [hAcap]⟩
  have hraw : (8 / 5 + m) / 25 < (2 + m) * A ^ 2 - (19 / 10) * A ^ 3 := by
    change 2 * (c - m * d) + m ≤ 2 * Benchmark.splitValue A - (-m) * A ^ 2 at hforward
    nlinarith only [hmargin, hforward, hcurve]
  have hnormalized : 8 / 5 + m < (2 / 5 + (8 / 5 + m)) * (5 * A) ^ 2 -
      (19 / 50) * (5 * A) ^ 3 := by nlinarith only [hraw]
  exact CuspFiveOutsidePeakScalar.outside_contradiction hdelta hdeltaCap
    (by positivity : 0 < 5 * A) hsmall hnormalized
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspFiveExclusion
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_five_contact (S : SelectedHighLowStructure W m)
    (hdk : d = 12 / 25) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  have hdk' : d = (1 - 1 / (5 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hd := (hW.cusp_contact_parameters 5 (by norm_num) hdk' hgap hglobal).1
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  obtain ⟨r, hr⟩ := R.cusp_plateau_singleton 5 (by norm_num) hdk' hW hgap hglobal
  obtain ⟨_, i, _, _, hpeak, _, _, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  change S.IsCommonForwardPeak d c i at hpeak
  have hir : i ≠ r := by
    intro heq
    subst i
    have hmass := R.common_peak_head_mass r (by rw [hr]; simp) hW hpeak
    change S.originalAtomMass r = R.height at hmass
    obtain ⟨_, _, _, _, _, hcap, _, _⟩ :=
      S.cusp_atom_contact_guards r hW 5 (by norm_num) hdk' hgap hglobal
    have hheight := R.cusp_height_gt_reciprocal 5 (by norm_num) hdk' hW hgap hglobal
    linarith only [hmass, hcap, hheight]
  have hlocation := S.ae_compulsorySource_iff_fiberPredicate i R.plateau hW
  change ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
    x ∈ R.cuspSource ↔ S.fiberCompulsoryPredicate i R.plateau at hlocation
  by_cases hsource : S.fiberCompulsoryPredicate i R.plateau
  · exact R.no_cusp_five_source_peak r i hdk hW hgap hglobal hr
      (hlocation.mono (fun _ hx => hx.mpr hsource)) hpeak
  · apply R.no_cusp_five_outside_original_peak r i hdk hW hgap hglobal hr hpeak
    filter_upwards [hlocation, ae_restrict_mem (S.hfibers i.val i.property).1] with x hx hi
    intro hmem
    rcases hmem with hhead | hinside
    · exact hir (Subtype.ext (hi.symm.trans hhead))
    · exact hsource (hx.mp hinside)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MultipartiteShiftedCubicBound
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Erdos1017.MultipartiteClassMasses
open CappedModel
theorem shifted_cubic_le {ell x : ℝ} (hell : ell ≤ 2) (hx : 0 ≤ x) :
    (2 - ell) * x ^ 2 - 7 / 4 * x ^ 3 ≤ 64 * (2 - ell) ^ 3 / 1323 := by
  have h := mul_nonneg (sq_nonneg (21 * x - 8 * (2 - ell)))
    (show 0 ≤ 21 * x + 4 * (2 - ell) by linarith)
  nlinarith
theorem shifted_cubic_excess_lt {ell : ℝ} (hlo : 29 / 21 ≤ ell) (hhi : ell ≤ 2) :
    64 * (2 - ell) ^ 3 / 1323 < 1 / 50 := by
  have h := pow_le_pow_left₀ (show 0 ≤ 2 - ell by linarith)
    (show 2 - ell ≤ (13 / 21 : ℝ) by linarith) 3
  norm_num at h
  linarith
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
local instance shiftedBoundOptionMeasurable : MeasurableSpace (Option ι) := ⊤
theorem shifted_objective_le_cubic (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (ell : ℝ) (hlo : 1 ≤ ell) (hhi : ell ≤ 2) :
    2 * objective W - ell * (1 - 2 * density W) ≤ 64 * (2 - ell) ^ 3 / 1323 := by
  have hmissing := one_sub_two_density_eq_tsum_classMass_sq W q hq hsupport
  by_cases hpos : ∃ i, 0 < classMass μ q i
  · obtain ⟨i, hi, hmax⟩ := exists_largest_class q hq hpos
    have hcollision := objective_le_split_add_tail W hW q hq hsupport i hi hmax
    have hcurve := Benchmark.splitValue_le_seven_eighths
      ⟨hi.le, classMass_le_one (μ := μ) q i⟩
    have hsq := (classMass_sq_summable (μ := μ) q hq).le_tsum i (fun _ _ => sq_nonneg _)
    rw [← hmissing] at hsq
    have htail := mul_nonneg (show 0 ≤ ell - 1 by linarith)
      (show 0 ≤ 1 - 2 * density W - (classMass μ q i) ^ 2 by linarith)
    have hcubic := shifted_cubic_le hhi hi.le
    nlinarith
  · have hnull : ∀ i, classMass μ q i = 0 := fun i =>
      le_antisymm (le_of_not_gt (fun hi => hpos ⟨i, hi⟩)) (classMass_nonneg μ q i)
    have hcost := objective_le_zero_of_null_classMass W hW q hsupport hnull
    simp only [hnull, zero_pow (by decide : 2 ≠ 0), tsum_zero] at hmissing
    have hcubic : 0 ≤ 64 * (2 - ell) ^ 3 / 1323 := by positivity
    rw [hmissing]
    linarith
end Erdos1017.MultipartiteClassMasses
end
end
-- SelectedCuspRemainderEnergy
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
private theorem integral_cond_square (T : Set Ω) (f : Ω × Ω → ℝ) :
    (∫ p, f p ∂(cond μ T).prod (cond μ T)) =
      (∫ p in T ×ˢ T, f p ∂μ.prod μ) / (μ.real T) ^ 2 := by
  simp only [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
    integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, Measure.prod_restrict, Measure.real]
  ring
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ]
theorem cuspRemainderEnergy_div_sq_le (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (i : S.I)
    (hpos : 0 < μ.real (R.cuspSourceRemainder i)) (hlo : 1 ≤ -m) (hhi : -m ≤ 2) :
    R.cuspRemainderEnergy i / (μ.real (R.cuspSourceRemainder i)) ^ 2 ≤
      -m + 64 * (2 + m) ^ 3 / 1323 := by
  let : Countable S.I := S.hI.to_subtype
  let J := R.cuspSourceRemainder i
  let ν := cond μ J
  have hJ0 : μ J ≠ 0 := by
    intro hz
    change 0 < (μ J).toReal at hpos
    simp only [hz, ENNReal.toReal_zero, lt_self_iff_false] at hpos
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hJ0
  have hac : ν ≪ μ := cond_absolutelyContinuous
  let : NullSingletonClass ν := ⟨fun x => hac (measure_singleton x)⟩
  let V := W.changeMeasure hac
  have hfull : FullFeasible V := fun n => feasible_changeMeasure W hac (hW.full n)
  have hhalf := S.ae_collapsed_half_support hW hd hgap true
  rw [Measure.prod_restrict] at hhalf
  have hhalf' := (ae_restrict_iff' ((S.measurableSet_half true).prod
    (S.measurableSet_half true))).mp hhalf
  have hJ : ∀ᵐ x ∂ν, x ∈ J := ae_cond_mem (R.measurableSet_cuspSourceRemainder i)
  have hsupport : ∀ᵐ p ∂ν.prod ν, V.moment CappedColor.adjacency p =
      if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
      then 1 else 0 := by
    filter_upwards [(hac.prod hac).ae_le hhalf', Measure.quasiMeasurePreserving_fst.ae hJ,
      Measure.quasiMeasurePreserving_snd.ae hJ] with p hp hx hy
    exact hp ⟨Or.inl hx.1.1, Or.inl hy.1.1⟩
  have hb := MultipartiteClassMasses.shifted_objective_le_cubic V hfull
    S.collapsedPartLabel S.measurable_collapsedPartLabel (by
      filter_upwards [hsupport] with p hp
      split_ifs at hp ⊢ <;> exact hp) (-m) hlo hhi
  have he := integral_shiftedMoment V m
  have hnorm := integral_cond_square (μ := μ) J (fun p => shiftedKernel W m p.1 p.2)
  change (∫ p, shiftedMoment V m p ∂ν.prod ν) =
    R.cuspRemainderEnergy i / (μ.real (R.cuspSourceRemainder i)) ^ 2 at hnorm
  rw [hnorm] at he
  nlinarith
theorem cuspRemainderEnergy_div_sq_lt (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (i : S.I)
    (hpos : 0 < μ.real (R.cuspSourceRemainder i)) (hlo : 29 / 21 ≤ -m) (hhi : -m ≤ 2) :
    R.cuspRemainderEnergy i / (μ.real (R.cuspSourceRemainder i)) ^ 2 < -m + 1 / 50 := by
  have hb := R.cuspRemainderEnergy_div_sq_le hW hd hgap i hpos (by linarith) hhi
  have hc := MultipartiteClassMasses.shifted_cubic_excess_lt hlo hhi
  nlinarith
theorem cuspRemainderEnergy_bound_of_positive_source (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (i : S.I)
    (hsourceEdge : 0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ)
    (hlo : 29 / 21 ≤ -m) (hhi : -m ≤ 2) :
    0 < μ.real (R.cuspSourceRemainder i) ∧
      R.cuspRemainderEnergy i / (μ.real (R.cuspSourceRemainder i)) ^ 2 ≤
        -m + 64 * (2 + m) ^ 3 / 1323 ∧
      -m + 64 * (2 + m) ^ 3 / 1323 < -m + 1 / 50 := by
  have hz := R.cuspSourceRemainder_mass_pos i hsourceEdge
  refine ⟨hz, R.cuspRemainderEnergy_div_sq_le hW hd hgap i hz (by linarith) hhi, ?_⟩
  have h := MultipartiteClassMasses.shifted_cubic_excess_lt hlo hhi
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspEndpointRange
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_endpoint_dense_split (R : S.ReverseRecovery) (k : ℕ) (hk : 6 ≤ k)
    (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    density R.isFullReverseFlow.endpoint ∈ Ioc (21 / 50 : ℝ) (1 / 2) ∧
      objective R.isFullReverseFlow.endpoint ≤
        Benchmark.splitValue (Real.sqrt (1 - 2 * density R.isFullReverseFlow.endpoint)) := by
  obtain ⟨hd, hslope, _, hgamma, _⟩ := hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  let := R.isFullReverseFlow.endpoint_probability
  have hmem := density_mem R.isFullReverseFlow.endpoint
  have hcost := fullFeasible_objective_le_densityLimit R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full)
  have hsupport := FractionalGraph.densityLimit_add_density_le hmem
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hL := Benchmark.split_cusp_lower_slope_ge_eleven_tenths k (by omega)
  have hlo : 19 / 15 < -m := by
    have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have h₁ : 2 / (k : ℝ) ≤ 1 / 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h₂ : 2 / ((k : ℝ) + 1) ≤ 2 / 7 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith [hslope.1]
  have hprod := mul_nonneg (show 0 ≤ -m - 19 / 15 by linarith)
    (show 0 ≤ 1 - 2 * density R.isFullReverseFlow.endpoint by linarith [hmem.2])
  have hdense : 21 / 50 < density R.isFullReverseFlow.endpoint := by nlinarith
  have hpart := R.isFullReverseFlow.endpoint_partition_support hW hd hgap
  have hMP := objective_le_benchmark_of_partition_support R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.atomicDustPartLabel hpart
  rw [Benchmark.benchmark_eq_split_of_dense ⟨hdense.le, hmem.2⟩] at hMP
  exact ⟨⟨hdense, hmem.2⟩, hMP⟩
private theorem cubic_range {k ell x : ℝ} (hk : 6 ≤ k)
    (hell : 2 - 2 / k - 2 / (k + 1) < ell) (_hx : 0 ≤ x)
    (hr : x / k ∈ Icc (0 : ℝ) 1)
    (hgap : 0 < k ^ 2 * Benchmark.splitValue (x / k) - (1 - 1 / k) - ell * (x ^ 2 - 1) / 2) :
    x < 2 := by
  have hk0 : 0 < k := by linarith
  let D := k * (1 - ell / 2)
  have hD : D < 2 := by
    have hp := mul_lt_mul_of_pos_left hell hk0
    have he : k * (2 - 2 / k - 2 / (k + 1)) = 2 * k - 2 - 2 * k / (k + 1) := by
      field_simp
    rw [he] at hp
    have hr : k / (k + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    dsimp [D]
    simp only [div_eq_mul_inv] at hp hr ⊢
    linarith
  have hcurve := Benchmark.splitValue_le_seven_eighths hr
  have hs := mul_le_mul_of_nonneg_left hcurve (sq_nonneg k)
  have hp : 0 < k ^ 2 * ((x / k) ^ 2 * (1 - 7 / 8 * (x / k))) -
      (1 - 1 / k) - ell * (x ^ 2 - 1) / 2 := lt_of_lt_of_le hgap (by linarith)
  have he : k * (k ^ 2 * ((x / k) ^ 2 * (1 - 7 / 8 * (x / k))) -
      (1 - 1 / k) - ell * (x ^ 2 - 1) / 2) = D * (x ^ 2 - 1) + 1 - 7 / 8 * x ^ 3 := by
    dsimp [D]
    field_simp
    ring
  have hpos := mul_pos hk0 hp
  rw [he] at hpos
  by_contra hn
  have hx2 : 2 ≤ x := le_of_not_gt hn
  have hq : 0 ≤ 7 * x ^ 2 - 2 * x - 4 := by nlinarith [sq_nonneg (x - 2)]
  have hmul := mul_nonneg (sub_nonneg.mpr hx2) hq
  have hDmul := mul_pos (sub_pos.mpr hD) (show 0 < x ^ 2 - 1 by nlinarith)
  nlinarith
theorem cusp_endpoint_normalized_range (R : S.ReverseRecovery) (k : ℕ) (hk : 6 ≤ k)
    (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    let H := 1 - 2 * density R.isFullReverseFlow.endpoint
    let x := (k : ℝ) * Real.sqrt H
    0 ≤ x ∧ x < 2 ∧ H < 4 / (k : ℝ) ^ 2 ∧ R.height < 2 / (k : ℝ) ∧
      0 < (k : ℝ) ^ 2 * Benchmark.splitValue (x / k) - (1 - 1 / (k : ℝ)) -
        (-m) * (x ^ 2 - 1) / 2 := by
  obtain ⟨hd, hslope, _, _, _⟩ := hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  have hdense := R.cusp_endpoint_dense_split k hk hdk hW hgap hglobal
  let := R.isFullReverseFlow.endpoint_probability
  let H := 1 - 2 * density R.isFullReverseFlow.endpoint
  let x := (k : ℝ) * Real.sqrt H
  have hk0 : (0 : ℝ) < k := by positivity
  have hH : 0 ≤ H := by dsimp [H]; linarith [hdense.1.2]
  have hx0 : 0 ≤ x := by positivity
  have hxdiv : x / k = Real.sqrt H := by dsimp [x]; field_simp
  have hxsq : x ^ 2 = (k : ℝ) ^ 2 * H := by dsimp [x]; rw [mul_pow, Real.sq_sqrt hH]
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hvalue : benchmark d = ((k : ℝ) - 1) / (k : ℝ) ^ 3 := by
    have hband := Benchmark.split_cusp_mem_band k (by omega : 3 ≤ k)
    have hs : Real.sqrt (1 - 2 * d) = 1 / (k : ℝ) := by
      rw [hdk]
      have he : 1 - 2 * ((1 - 1 / (k : ℝ) ^ 2) / 2) = (1 / (k : ℝ)) ^ 2 := by ring
      rw [he, Real.sqrt_sq (by positivity)]
    rw [(Benchmark.benchmark_split_eventually (hdk ▸ hband)).eq_of_nhds, hs]
    exact Benchmark.splitValue_reciprocal k (by omega)
  have hscaled := mul_lt_mul_of_pos_left (show ((k : ℝ) - 1) / (k : ℝ) ^ 3 < c by
    rwa [← hvalue]) (sq_pos_of_pos hk0)
  have hbase : (k : ℝ) ^ 2 * (((k : ℝ) - 1) / (k : ℝ) ^ 3) = 1 - 1 / (k : ℝ) := by
    field_simp
  rw [hbase] at hscaled
  rw [hdk] at hbudget
  have hgap' : 0 < (k : ℝ) ^ 2 * Benchmark.splitValue (x / k) - (1 - 1 / (k : ℝ)) -
      (-m) * (x ^ 2 - 1) / 2 := by
    rw [hxdiv, hxsq]
    have hp := mul_nonneg (sq_nonneg (k : ℝ))
      (show 0 ≤ Benchmark.splitValue (Real.sqrt H) - c - (-m) * (H - 1 / (k : ℝ) ^ 2) / 2 by
        dsimp [H] at *
        nlinarith [hdense.2])
    field_simp at hp
    nlinarith
  have hr : x / k ∈ Icc (0 : ℝ) 1 := by
    rw [hxdiv]
    refine ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr ?_⟩
    dsimp [H]
    linarith [(density_mem R.isFullReverseFlow.endpoint).1]
  have hx2 := cubic_range (by exact_mod_cast hk) hslope.1 hx0 hr hgap'
  have hHlt : H < 4 / (k : ℝ) ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hk0)).mpr (by nlinarith)
  have hheight : R.height < 2 / (k : ℝ) := by
    have hb := R.isFullReverseFlow.plateau_mass_bounds hW hd hgap R.plateau R.height
      (fun r hr => (R.classMass_eq_iff hW r).mpr hr)
    obtain ⟨r, hr⟩ := R.cusp_plateau_singleton k (by omega) hdk hW hgap hglobal
    simp only [hr, Finset.card_singleton, Nat.cast_one, one_mul] at hb
    have hsq : R.height ^ 2 < (2 / (k : ℝ)) ^ 2 := by
      rw [div_pow]
      norm_num
      exact hb.2.trans_lt hHlt
    exact (sq_lt_sq₀ R.height_pos.le (by positivity)).mp hsq
  exact ⟨hx0, hx2, hHlt, hheight, hgap'⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspSourcePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem no_cusp_source_peak (R : S.ReverseRecovery) (r i : S.I)
    (k : ℕ) (hk : 6 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) : False := by
  let a : ℝ := 1 / (k : ℝ)
  let e := c - (1 - a) * a ^ 2
  let b := S.originalAtomMass r
  let A := S.originalAtomMass i
  let z := μ.real (R.cuspSourceRemainder i)
  have hparameters := hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  have hd := hparameters.1
  obtain ⟨ha, hell, hdelta, hrho⟩ := CuspSourcePeakPayment.slope_constants hk hparameters.2.1
  have hmissing : 1 - 2 * d = a ^ 2 := by dsimp [a]; rw [hdk]; ring
  have hvalue : c = (1 - a) * a ^ 2 + e := by dsimp [e]; ring
  have hmargin : (2 - 2 * a + m) * a ^ 2 < 2 * (c - m * d) + m := by
    convert hparameters.2.2.2.2 using 1
    dsimp [a]
    ring
  have he : 0 < e := by
    have hid : 2 * (c - m * d) + m - (2 - 2 * a + m) * a ^ 2 = 2 * e := by
      dsimp [e]
      linear_combination m * hmissing
    linarith only [hmargin, hid]
  have hsourceEdge := R.cusp_source_edge_integral_pos k (by omega) hdk hW hgap hglobal
  change 0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
    adjacencyKernel W p.1 p.2 ∂μ.prod μ at hsourceEdge
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne'
    (measure_ne_top μ _)
  obtain ⟨hz, htrace, htraceStrict⟩ :=
    R.cuspRemainderEnergy_bound_of_positive_source hW hd hgap i hsourceEdge hell hparameters.2.2.1.2.le
  change 0 < z at hz
  have htraceCap : R.cuspRemainderEnergy i ≤ (-m + 1 / 50) * z ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hz)).mp (htrace.trans htraceStrict.le)
  have hheight : b + A + z = R.height := by
    have h := R.singleton_height_eq_mass_add_source r hr
    have hs := R.cuspSource_mass_decomposition i
    rw [R.cuspSourcePeak_mass_original i hinside] at hs
    have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
    rw [← hc] at h
    change R.height = b + μ.real R.cuspSource at h
    change A + z = μ.real R.cuspSource at hs
    linarith only [h, hs]
  have hrange := R.cusp_endpoint_normalized_range k hk hdk hW hgap hglobal
  have htwo : b + A + z ≤ 2 * a := by
    rw [hheight]
    simpa only [a, div_eq_mul_inv, one_mul] using hrange.2.2.2.1.le
  obtain ⟨hhead, hsquare, hreserve⟩ :=
    R.cusp_source_peak_guards r i k (by omega) hdk hW hgap hglobal hr hinside hpeak
  have hsquare' : (A + b) ^ 2 ≤ a ^ 2 := by
    simpa only [A, b, a, add_comm, one_div_pow] using hsquare
  have hreserve' : (2 - 2 * a - (-m)) * a ^ 2 ≤ (2 - (-m)) * A ^ 2 := by
    convert hreserve.le using 1 <;> dsimp [a, A] <;> ring
  have hV := R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap
    R.measurableSet_source.compl
  change 0 ≤ kernelEnergy (μ := μ) (shiftedKernel W m)
    (MissingFlow.direction μ R.cuspPartialFlow) at hV
  have hQO : 0 ≤ R.cuspOutsideSquares r i := by
    exact tsum_nonneg (fun _ => sq_nonneg _)
  have hE := R.cusp_full_flow_energy hW hd hgap r i hr hinside
  have hbudget := R.cusp_endpoint_source_budget r i k (by omega) hdk hW hgap hglobal hr hinside
  have hcusp : ((k : ℝ) - 1) / (k : ℝ) ^ 3 = (1 - a) * a ^ 2 := by
    dsimp [a]
    field_simp
  rw [hcusp, ← hheight] at hbudget
  obtain ⟨child, _, hcost, hscore⟩ :=
    R.exists_cusp_source_child_score r i hW hd hgap hr hmissing hvalue hinside hsourceEdge
  apply CuspSourcePeakPayment.source_peak_false
    (a := a) (ell := -m) (e := e) (b := b) (A := A) (z := z)
    (E := kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow))
    (V := kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow))
    (cI := R.cuspPeakCredit r i) (CJ := R.cuspRemainderCredit r i)
    (Phi := R.cuspCrossEnergy i) (FJ := R.cuspRemainderEnergy i)
    (QO := R.cuspOutsideSquares r i) (child := objective child)
    (r := R.height / 2)
    ha hell hdelta hrho he hV measureReal_nonneg hA hz
    (R.cuspPeakCredit_nonnegative hW hd hgap r i hr hinside)
    (R.cuspRemainderCredit_nonnegative hW hd hgap r i hr)
    (R.cuspCrossEnergy_nonnegative hW i) (R.cuspRemainderEnergy_nonnegative hW i)
    hQO (by rw [hheight]) htwo hsquare' hhead.le hreserve' htraceCap
    (by dsimp [A]; linear_combination hE)
    (by convert hbudget using 1; dsimp [e, a]; ring)
    (by simpa only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hcost)
  simpa only [hheight, b, A, z, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hscore
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CuspOutsideLargeCertificates
section
noncomputable section
namespace Erdos1017.CuspOutsideLarge
private theorem gap_polynomial_pos {m : ℝ} (hm : 9 ≤ m) :
    0 < 361 * m * (m + 3) ^ 3 - 800 * (2 * m + 1) ^ 3 := by
  have hn : 0 ≤ m - 9 := sub_nonneg.mpr hm
  have hid : 361 * m * (m + 3) ^ 3 - 800 * (2 * m + 1) ^ 3 =
      127072 + 294576 * (m - 9) + 90516 * (m - 9) ^ 2 +
        9845 * (m - 9) ^ 3 + 361 * (m - 9) ^ 4 := by ring
  rw [hid]
  positivity
private theorem radical_gap {m : ℝ} (hm : 9 ≤ m) :
    m / 2 < (19 / 20 : ℝ) * (m * (m + 3) / (2 * (2 * m + 1))) *
      Real.sqrt (m * (m + 3) / (2 * (2 * m + 1))) := by
  let B := m * (m + 3) / (2 * (2 * m + 1))
  have hm0 : 0 < m := by linarith
  have hden : 0 < 2 * m + 1 := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hb2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  have hgap : 0 < m ^ 2 * (361 * m * (m + 3) ^ 3 - 800 * (2 * m + 1) ^ 3) /
      (3200 * (2 * m + 1) ^ 3) := by
    exact div_pos (mul_pos (sq_pos_of_pos hm0) (gap_polynomial_pos hm)) (by positivity)
  have hid : ((19 / 20 : ℝ) * B * Real.sqrt B) ^ 2 - (m / 2) ^ 2 =
      m ^ 2 * (361 * m * (m + 3) ^ 3 - 800 * (2 * m + 1) ^ 3) /
        (3200 * (2 * m + 1) ^ 3) := by
    rw [mul_pow, mul_pow, hb2]
    dsimp [B]
    field_simp [hden.ne']
    ring
  have hnonneg : 0 ≤ (19 / 20 : ℝ) * B * Real.sqrt B := by positivity
  change m / 2 < (19 / 20 : ℝ) * B * Real.sqrt B
  nlinarith
private theorem cubic_monotone {x b D : ℝ} (hb : 3 / 2 ≤ b)
    (hx : b ≤ x) (hD : D ≤ 2) :
    (19 / 20 : ℝ) * b ^ 3 - D * b ^ 2 ≤ (19 / 20) * x ^ 3 - D * x ^ 2 := by
  have hxb : 0 ≤ x + b := by linarith
  have hcore : 0 ≤ (19 / 20 : ℝ) * (x ^ 2 + x * b + b ^ 2) - D * (x + b) := by
    have hfirst := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + b / 2 by linarith)
    have hsecond := mul_nonneg (show 0 ≤ 57 * b / 40 - D by linarith) hxb
    nlinarith
  have hproduct := mul_nonneg (sub_nonneg.mpr hx) hcore
  nlinarith
theorem outside_large_excess_neg {m D x : ℝ} (hm : 9 ≤ m)
    (hD : D ≤ (2 * m + 1) / (m + 1)) (hx : 0 ≤ x)
    (hB : m * (m + 3) / (2 * (2 * m + 1)) ≤ x ^ 2) :
    x ^ 2 * (D - 19 * x / 20) < D - 1 := by
  let B := m * (m + 3) / (2 * (2 * m + 1))
  have hm1 : 0 < m + 1 := by linarith
  have hden : 0 < 2 * m + 1 := by linarith
  have hbase : (54 / 19 : ℝ) ≤ B := by
    dsimp [B]
    apply (le_div_iff₀ (show 0 < 2 * (2 * m + 1) by positivity)).mpr
    have hproduct := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 19 * m + 12 by linarith)
    nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hb : (3 / 2 : ℝ) ≤ Real.sqrt B :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hbx : Real.sqrt B ≤ x := Real.sqrt_le_iff.mpr ⟨hx, hB⟩
  have hDup : (2 * m + 1) / (m + 1) ≤ 2 := by
    apply (div_le_iff₀ hm1).mpr
    linarith
  have hmono := cubic_monotone hb hbx (hD.trans hDup)
  have hb2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have hb3 : Real.sqrt B ^ 3 = B * Real.sqrt B := by rw [pow_succ, hb2]
  rw [hb3, hb2] at hmono
  have hid : (2 * m + 1) / (m + 1) * (B - 1) + 1 = m / 2 := by
    dsimp [B]
    field_simp [hm1.ne', hden.ne']
    ring
  have hupper : D * (B - 1) + 1 ≤ m / 2 := by
    have hproduct := mul_le_mul_of_nonneg_right hD (show 0 ≤ B - 1 by linarith)
    linarith
  have hrad : m / 2 < (19 / 20 : ℝ) * B * Real.sqrt B := radical_gap hm
  nlinarith
end Erdos1017.CuspOutsideLarge
end
end
