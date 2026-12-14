import Mathlib

theorem Conjectures.Goldbach.AgfRomanoffGaussianSpiralErdosCoveringWedge : (by
  classical
  exact ∀ w : GaussianInt,
    0 ≤ w.im → w.im ≤ w.re →
    let z : GaussianInt := ⟨3737, 2458⟩ + (2730 : GaussianInt) * w
    Odd (z.re + z.im) ∧
    ¬ ∃ (p : GaussianInt) (k : ℕ),
      Prime p ∧ p + (⟨1, 1⟩ : GaussianInt) ^ k = z) := by
  intro w hw1 hw2
  dsimp only
  have hzre : ((⟨3737, 2458⟩ : GaussianInt) + (2730 : GaussianInt) * w).re = 3737 + 2730 * w.re := by simp
  have hzim : ((⟨3737, 2458⟩ : GaussianInt) + (2730 : GaussianInt) * w).im = 2458 + 2730 * w.im := by simp
  refine ⟨?_, ?_⟩
  · rw [hzre, hzim]
    exact ⟨3097 + 1365 * (w.re + w.im), by ring⟩
  rintro ⟨p, k, hp, hpk⟩
  have h24 : (⟨1, 1⟩ : GaussianInt) ^ 24 = 4096 := by
    ext <;> simp [pow_succ]
  have hdiv : ∀ k : ℕ, ∃ π : GaussianInt, 1 < π.norm ∧ |π.re| ≤ 7 ∧ |π.im| ≤ 7 ∧
      π ∣ ((⟨3737, 2458⟩ : GaussianInt) + (2730 : GaussianInt) * w - (⟨1, 1⟩ : GaussianInt) ^ k) := by
    intro k
    have hA : 1 < (⟨2, 1⟩ : GaussianInt).norm ∧ |(⟨2, 1⟩ : GaussianInt).re| ≤ 7 ∧ |(⟨2, 1⟩ : GaussianInt).im| ≤ 7 ∧ (⟨2, 1⟩ : GaussianInt) ∣ 2730 ∧ (⟨2, 1⟩ : GaussianInt) ∣ 4095 := by
      refine ⟨by rw [Zsqrtd.norm_def]; norm_num, by norm_num, by norm_num, ⟨⟨1092, -546⟩, by ext <;> simp⟩, ⟨⟨1638, -819⟩, by ext <;> simp⟩⟩
    have hB : 1 < (⟨2, -1⟩ : GaussianInt).norm ∧ |(⟨2, -1⟩ : GaussianInt).re| ≤ 7 ∧ |(⟨2, -1⟩ : GaussianInt).im| ≤ 7 ∧ (⟨2, -1⟩ : GaussianInt) ∣ 2730 ∧ (⟨2, -1⟩ : GaussianInt) ∣ 4095 := by
      refine ⟨by rw [Zsqrtd.norm_def]; norm_num, by norm_num, by norm_num, ⟨⟨1092, 546⟩, by ext <;> simp⟩, ⟨⟨1638, 819⟩, by ext <;> simp⟩⟩
    have hC : 1 < (⟨3, -2⟩ : GaussianInt).norm ∧ |(⟨3, -2⟩ : GaussianInt).re| ≤ 7 ∧ |(⟨3, -2⟩ : GaussianInt).im| ≤ 7 ∧ (⟨3, -2⟩ : GaussianInt) ∣ 2730 ∧ (⟨3, -2⟩ : GaussianInt) ∣ 4095 := by
      refine ⟨by rw [Zsqrtd.norm_def]; norm_num, by norm_num, by norm_num, ⟨⟨630, 420⟩, by ext <;> simp⟩, ⟨⟨945, 630⟩, by ext <;> simp⟩⟩
    have hD : 1 < (⟨3, 0⟩ : GaussianInt).norm ∧ |(⟨3, 0⟩ : GaussianInt).re| ≤ 7 ∧ |(⟨3, 0⟩ : GaussianInt).im| ≤ 7 ∧ (⟨3, 0⟩ : GaussianInt) ∣ 2730 ∧ (⟨3, 0⟩ : GaussianInt) ∣ 4095 := by
      refine ⟨by rw [Zsqrtd.norm_def]; norm_num, by norm_num, by norm_num, ⟨⟨910, 0⟩, by ext <;> simp⟩, ⟨⟨1365, 0⟩, by ext <;> simp⟩⟩
    have hE : 1 < (⟨3, 2⟩ : GaussianInt).norm ∧ |(⟨3, 2⟩ : GaussianInt).re| ≤ 7 ∧ |(⟨3, 2⟩ : GaussianInt).im| ≤ 7 ∧ (⟨3, 2⟩ : GaussianInt) ∣ 2730 ∧ (⟨3, 2⟩ : GaussianInt) ∣ 4095 := by
      refine ⟨by rw [Zsqrtd.norm_def]; norm_num, by norm_num, by norm_num, ⟨⟨630, -420⟩, by ext <;> simp⟩, ⟨⟨945, -630⟩, by ext <;> simp⟩⟩
    have hF : 1 < (⟨7, 0⟩ : GaussianInt).norm ∧ |(⟨7, 0⟩ : GaussianInt).re| ≤ 7 ∧ |(⟨7, 0⟩ : GaussianInt).im| ≤ 7 ∧ (⟨7, 0⟩ : GaussianInt) ∣ 2730 ∧ (⟨7, 0⟩ : GaussianInt) ∣ 4095 := by
      refine ⟨by rw [Zsqrtd.norm_def]; norm_num, by norm_num, by norm_num, ⟨⟨390, 0⟩, by ext <;> simp⟩, ⟨⟨585, 0⟩, by ext <;> simp⟩⟩
    have cover : ∀ r : ℕ, r < 24 → ∃ π : GaussianInt, (1 < π.norm ∧ |π.re| ≤ 7 ∧ |π.im| ≤ 7 ∧ π ∣ 2730 ∧ π ∣ 4095) ∧
        π ∣ ((⟨3737, 2458⟩ : GaussianInt) - (⟨1, 1⟩ : GaussianInt) ^ r) := by
      intro r hr
      interval_cases r
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨1986, 236⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, -1⟩ : GaussianInt), hB, ⟨⟨1003, 1730⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨1986, 235⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨3, -2⟩ : GaussianInt), hC, ⟨⟨485, 1142⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨1988, 235⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, -1⟩ : GaussianInt), hB, ⟨⟨1004, 1733⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨1988, 239⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨3, 0⟩ : GaussianInt), hD, ⟨⟨1243, 822⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨1980, 239⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, -1⟩ : GaussianInt), hB, ⟨⟨1000, 1721⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨1980, 223⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨3, 2⟩ : GaussianInt), hE, ⟨⟨1243, -20⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨2012, 223⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, -1⟩ : GaussianInt), hB, ⟨⟨1016, 1769⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨2012, 287⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨3, -2⟩ : GaussianInt), hC, ⟨⟨435, 1152⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨1884, 287⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, -1⟩ : GaussianInt), hB, ⟨⟨952, 1577⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨1884, 31⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨7, 0⟩ : GaussianInt), hF, ⟨⟨607, 278⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨2396, 31⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, -1⟩ : GaussianInt), hB, ⟨⟨1208, 2345⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨2, 1⟩ : GaussianInt), hA, ⟨⟨2396, 1055⟩, by ext <;> simp [pow_succ]⟩⟩
      · exact ⟨(⟨3, 0⟩ : GaussianInt), hD, ⟨⟨563, 1502⟩, by ext <;> simp [pow_succ]⟩⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 24 ∧ k = 24 * q + r := ⟨k / 24, k - 24 * (k / 24), by omega, by omega⟩
    rw [pow_add, pow_mul, h24]
    obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (4096 : GaussianInt) 1 q
    rw [one_pow] at ht
    obtain ⟨π, ⟨hπ1, hπ2, hπ3, d2, d3⟩, d1⟩ := cover r hr
    refine ⟨π, hπ1, hπ2, hπ3, ?_⟩
    have e : (⟨3737, 2458⟩ : GaussianInt) + (2730 : GaussianInt) * w - 4096 ^ q * (⟨1, 1⟩ : GaussianInt) ^ r
        = ((⟨3737, 2458⟩ : GaussianInt) - (⟨1, 1⟩ : GaussianInt) ^ r) + 2730 * w
          - 4095 * t * (⟨1, 1⟩ : GaussianInt) ^ r := by
      linear_combination (-(⟨1, 1⟩ : GaussianInt) ^ r) * ht
    rw [e]
    exact dvd_sub (dvd_add d1 (dvd_mul_of_dvd_left d2 w)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d3 t) _)
  have four : ∀ n : ℕ, ((⟨1, 1⟩ : GaussianInt) ^ n).im = 0 ∨ ((⟨1, 1⟩ : GaussianInt) ^ n).re = 0 ∨
      ((⟨1, 1⟩ : GaussianInt) ^ n).re = ((⟨1, 1⟩ : GaussianInt) ^ n).im ∨
      ((⟨1, 1⟩ : GaussianInt) ^ n).re = -((⟨1, 1⟩ : GaussianInt) ^ n).im := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      simp
      omega
  have pb : ∀ a b : ℤ, |a| ≤ 7 → -1 ≤ b → b ≤ 1 → -7 ≤ a * b ∧ a * b ≤ 7 := by
    intro a b ha hb1 hb2
    rw [abs_le] at ha
    constructor <;> nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 7 - a) (by linarith : (0:ℤ) ≤ 1 - b),
      mul_nonneg (by linarith : (0:ℤ) ≤ 7 + a) (by linarith : (0:ℤ) ≤ 1 + b),
      mul_nonneg (by linarith : (0:ℤ) ≤ 7 - a) (by linarith : (0:ℤ) ≤ 1 + b),
      mul_nonneg (by linarith : (0:ℤ) ≤ 7 + a) (by linarith : (0:ℤ) ≤ 1 - b)]
  obtain ⟨π, hπ1, hπ2, hπ3, c, hc⟩ := hdiv k
  have hpe : p = π * c := by rw [← hc, ← hpk]; ring
  rcases hp.irreducible.isUnit_or_isUnit hpe with hu | hu
  · have := (Zsqrtd.norm_eq_one_iff' (by norm_num) π).mpr hu
    omega
  have hcn := (Zsqrtd.norm_eq_one_iff' (by norm_num) c).mpr hu
  rw [Zsqrtd.norm_def] at hcn
  have c1 : -1 ≤ c.re := by nlinarith [mul_self_nonneg c.im, mul_self_nonneg c.re]
  have c2 : c.re ≤ 1 := by nlinarith [mul_self_nonneg c.im, mul_self_nonneg c.re]
  have c3 : -1 ≤ c.im := by nlinarith [mul_self_nonneg c.im, mul_self_nonneg c.re]
  have c4 : c.im ≤ 1 := by nlinarith [mul_self_nonneg c.im, mul_self_nonneg c.re]
  have q1 := pb _ _ hπ2 c1 c2
  have q2 := pb _ _ hπ3 c3 c4
  have q3 := pb _ _ hπ2 c3 c4
  have q4 := pb _ _ hπ3 c1 c2
  have pre := congrArg Zsqrtd.re hpe
  have pim := congrArg Zsqrtd.im hpe
  rw [Zsqrtd.re_mul] at pre
  rw [Zsqrtd.im_mul] at pim
  have xre := congrArg Zsqrtd.re hpk
  have xim := congrArg Zsqrtd.im hpk
  rw [Zsqrtd.re_add, hzre] at xre
  rw [Zsqrtd.im_add, hzim] at xim
  rcases four k with h | h | h | h <;> nlinarith
