import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.AnalyticCore
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.ZetaAqGamma

open scoped BigOperators

namespace Conjectures.Goldbach.AlpogeQ13


def InBall (z c : ℂ) (r : ℝ) : Prop := ‖z - c‖ ≤ r

lemma InBall_mono {z c : ℂ} {r₁ r₂ : ℝ} (hz : InBall z c r₁) (h : r₁ ≤ r₂) :
    InBall z c r₂ :=
  hz.trans h

lemma InBall_round {z c₁ c₂ : ℂ} {r₁ r₂ d : ℝ}
    (hz : InBall z c₁ r₁) (hd0 : 0 ≤ d) (hd : Complex.normSq (c₁ - c₂) ≤ d ^ 2)
    (hr : r₁ + d ≤ r₂) : InBall z c₂ r₂ := by
  have hnorm : ‖c₁ - c₂‖ ≤ d := by
    rw [Complex.norm_def]
    exact Real.sqrt_le_iff.mpr ⟨hd0, hd⟩
  calc ‖z - c₂‖ = ‖(z - c₁) + (c₁ - c₂)‖ := by ring_nf
    _ ≤ ‖z - c₁‖ + ‖c₁ - c₂‖ := norm_add_le _ _
    _ ≤ r₁ + d := add_le_add hz hnorm
    _ ≤ r₂ := hr

lemma InBall_add {z₁ z₂ c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (h₁ : InBall z₁ c₁ r₁) (h₂ : InBall z₂ c₂ r₂) :
    InBall (z₁ + z₂) (c₁ + c₂) (r₁ + r₂) := by
  calc ‖z₁ + z₂ - (c₁ + c₂)‖ = ‖(z₁ - c₁) + (z₂ - c₂)‖ := by ring_nf
    _ ≤ ‖z₁ - c₁‖ + ‖z₂ - c₂‖ := norm_add_le _ _
    _ ≤ r₁ + r₂ := add_le_add h₁ h₂

lemma InBall_sub {z₁ z₂ c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (h₁ : InBall z₁ c₁ r₁) (h₂ : InBall z₂ c₂ r₂) :
    InBall (z₁ - z₂) (c₁ - c₂) (r₁ + r₂) := by
  calc ‖z₁ - z₂ - (c₁ - c₂)‖ = ‖(z₁ - c₁) - (z₂ - c₂)‖ := by ring_nf
    _ ≤ ‖z₁ - c₁‖ + ‖z₂ - c₂‖ := norm_sub_le _ _
    _ ≤ r₁ + r₂ := add_le_add h₁ h₂

lemma InBall_neg {z c : ℂ} {r : ℝ} (h : InBall z c r) :
    InBall (-z) (-c) r := by
  rw [InBall, show -z - -c = -(z - c) by ring, norm_neg]
  exact h

lemma InBall_star {z c : ℂ} {r : ℝ} (h : InBall z c r) :
    InBall (star z) (star c) r := by
  rw [InBall, ← star_sub, norm_star]
  exact h

lemma InBall_ofReal {x lo hi c r : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hc : c = (lo + hi) / 2) (hr : (hi - lo) / 2 ≤ r) :
    InBall (x : ℂ) (c : ℂ) r := by
  rw [InBall, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  subst hc
  constructor <;> linarith

lemma InBall_const_mul {z c : ℂ} {r : ℝ} (a : ℂ) (ha : ℝ) (ha0 : 0 ≤ ha)
    (han : Complex.normSq a ≤ ha ^ 2) (h : InBall z c r) {r' : ℝ} (hr' : ha * r ≤ r') :
    InBall (a * z) (a * c) r' := by
  have hna : ‖a‖ ≤ ha := by rw [Complex.norm_def]; exact Real.sqrt_le_iff.mpr ⟨ha0, han⟩
  calc ‖a * z - a * c‖ = ‖a‖ * ‖z - c‖ := by rw [← mul_sub, norm_mul]
    _ ≤ ha * r := mul_le_mul hna h (norm_nonneg _) ha0
    _ ≤ r' := hr'

lemma InBall_mul {z₁ z₂ c₁ c₂ : ℂ} {r₁ r₂ m₁ m₂ r : ℝ}
    (h₁ : InBall z₁ c₁ r₁) (h₂ : InBall z₂ c₂ r₂)
    (hm₁0 : 0 ≤ m₁) (hm₂0 : 0 ≤ m₂)
    (hm₁ : Complex.normSq c₁ ≤ m₁ ^ 2) (hm₂ : Complex.normSq c₂ ≤ m₂ ^ 2)
    (hr : m₁ * r₂ + m₂ * r₁ + r₁ * r₂ ≤ r) :
    InBall (z₁ * z₂) (c₁ * c₂) r := by
  have hc₁ : ‖c₁‖ ≤ m₁ := by rw [Complex.norm_def]; exact Real.sqrt_le_iff.mpr ⟨hm₁0, hm₁⟩
  have hc₂ : ‖c₂‖ ≤ m₂ := by rw [Complex.norm_def]; exact Real.sqrt_le_iff.mpr ⟨hm₂0, hm₂⟩
  have hr₁0 : 0 ≤ r₁ := (norm_nonneg _).trans h₁
  have hr₂0 : 0 ≤ r₂ := (norm_nonneg _).trans h₂
  have hz₂ : ‖z₂‖ ≤ m₂ + r₂ := by
    calc ‖z₂‖ = ‖c₂ + (z₂ - c₂)‖ := by ring_nf
      _ ≤ ‖c₂‖ + ‖z₂ - c₂‖ := norm_add_le _ _
      _ ≤ m₂ + r₂ := add_le_add hc₂ h₂
  calc ‖z₁ * z₂ - c₁ * c₂‖
      = ‖(z₁ - c₁) * z₂ + c₁ * (z₂ - c₂)‖ := by ring_nf
    _ ≤ ‖z₁ - c₁‖ * ‖z₂‖ + ‖c₁‖ * ‖z₂ - c₂‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ r₁ * (m₂ + r₂) + m₁ * r₂ :=
      (add_le_add (mul_le_mul h₁ hz₂ (norm_nonneg _) hr₁0) (mul_le_mul hc₁ h₂ (norm_nonneg _) hm₁0))
    _ = m₁ * r₂ + m₂ * r₁ + r₁ * r₂ := by ring
    _ ≤ r := hr

lemma InBall_inv {z c : ℂ} {r d r_inv : ℝ}
    (h : InBall z c r) (hd : 0 < d) (hcd : d ^ 2 ≤ Complex.normSq c) (hrd : r < d)
    (hr : r / (d * (d - r)) ≤ r_inv) :
    InBall z⁻¹ c⁻¹ r_inv := by
  dsimp [InBall] at h
  have hc_lo : d ≤ ‖c‖ := by
    rw [Complex.norm_def]
    exact Real.le_sqrt_of_sq_le hcd
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hd hc_lo).ne'
  have hz_lo : d - r ≤ ‖z‖ := by
    have hrev := norm_sub_norm_le c z
    rw [norm_sub_rev] at hrev
    linarith
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) hz_lo
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  rw [InBall, show z⁻¹ - c⁻¹ = (c - z) / (z * c) by field_simp [hz_ne, hc_ne], norm_div, norm_mul,
    norm_sub_rev]
  calc ‖z - c‖ / (‖z‖ * ‖c‖)
      ≤ r / ((d - r) * d) := by
        refine div_le_div₀ ((norm_nonneg _).trans h) h (mul_pos (by linarith) hd) ?_
        exact mul_le_mul hz_lo hc_lo (by linarith) (norm_nonneg _)
    _ = r / (d * (d - r)) := by ring
    _ ≤ r_inv := hr

lemma InBall_pow2_unit {z c : ℂ} {r : ℝ} (hz : ‖z‖ = 1) (h : InBall z c r) :
    InBall (z ^ 2) (c ^ 2) (r * (2 + r)) := by
  dsimp [InBall] at h
  have hc : ‖c‖ ≤ 1 + r := by
    calc ‖c‖ = ‖z - (z - c)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖z - c‖ := norm_sub_le _ _
      _ ≤ 1 + r := by linarith [hz]
  have hzc : ‖z + c‖ ≤ 2 + r := by
    calc ‖z + c‖ ≤ ‖z‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 1 + (1 + r) := add_le_add hz.le hc
      _ = 2 + r := by ring
  calc ‖z ^ 2 - c ^ 2‖ = ‖(z - c) * (z + c)‖ := by ring_nf
    _ = ‖z - c‖ * ‖z + c‖ := norm_mul _ _
    _ ≤ r * (2 + r) := mul_le_mul h hzc (norm_nonneg _) ((norm_nonneg _).trans h)

lemma norm_le_of_InBall {z c : ℂ} {r m M : ℝ}
    (h : InBall z c r) (hm0 : 0 ≤ m) (hm : Complex.normSq c ≤ m ^ 2) (hM : m + r ≤ M) :
    ‖z‖ ≤ M := by
  dsimp [InBall] at h
  have hc : ‖c‖ ≤ m := by rw [Complex.norm_def]; exact Real.sqrt_le_iff.mpr ⟨hm0, hm⟩
  calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
    _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
    _ ≤ m + r := add_le_add hc h
    _ ≤ M := hM

lemma le_norm_of_InBall {z c : ℂ} {r d M : ℝ}
    (h : InBall z c r) (_hd0 : 0 ≤ d) (hd : d ^ 2 ≤ Complex.normSq c) (hM : M ≤ d - r) :
    M ≤ ‖z‖ := by
  dsimp [InBall] at h
  have hc : d ≤ ‖c‖ := by rw [Complex.norm_def]; exact Real.le_sqrt_of_sq_le hd
  have hrev := norm_sub_norm_le c z
  rw [norm_sub_rev] at hrev
  linarith

noncomputable def expPoly9 (t : ℝ) : ℝ :=
  1 + t * (1 + t / 2 * (1 + t / 3 * (1 + t / 4 * (1 + t / 5 * (1 + t / 6 * (1 + t / 7 * (1 + t / 8)))))))

lemma expPoly9_eq (t : ℝ) :
    ∑ m ∈ Finset.range 9, t ^ m / m.factorial = expPoly9 t := by
  norm_num [Finset.sum_range_succ, Nat.factorial, expPoly9]
  ring

lemma exp_bound9 {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - expPoly9 t| ≤ |t| ^ 9 / 326592 := by
  have h := Real.exp_bound ht (n := 9) (by norm_num)
  rw [expPoly9_eq] at h
  convert h using 1
  norm_num [Nat.factorial]
  ring

lemma certify_log_box (x l u hl_t hu_t : ℝ)
    (hxpos : 0 < x) (hl8 : |l| ≤ 8) (hu8 : |u| ≤ 8)
    (hhl : expPoly9 (l / 8) + |l / 8| ^ 9 / 326592 ≤ hl_t) (hhl_pow : hl_t ^ 8 ≤ x)
    (hhu0 : 0 ≤ hu_t)
    (hhu : hu_t ≤ expPoly9 (u / 8) - |u / 8| ^ 9 / 326592) (hhu_pow : x ≤ hu_t ^ 8) :
    l ≤ Real.log x ∧ Real.log x ≤ u := by
  have hl1 : |l / 8| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hu1 : |u / 8| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hbl := (abs_sub_le_iff.mp (exp_bound9 hl1)).1
  have hbu := (abs_sub_le_iff.mp (exp_bound9 hu1)).2
  have hexp_l8 : Real.exp (l / 8) ≤ hl_t := by linarith
  have hexp_u8 : hu_t ≤ Real.exp (u / 8) := by linarith
  have hexp_l : Real.exp l ≤ x := by
    have hmul : (Real.exp (l / 8)) ^ 8 = Real.exp l := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hmul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_l8 8).trans hhl_pow
  have hexp_u : x ≤ Real.exp u := by
    have hmul : (Real.exp (u / 8)) ^ 8 = Real.exp u := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hmul]
    exact hhu_pow.trans (pow_le_pow_left₀ hhu0 hexp_u8 8)
  exact ⟨(Real.le_log_iff_exp_le hxpos).mpr hexp_l, (Real.log_le_iff_le_exp hxpos).mpr hexp_u⟩

lemma certify_rpow_neg_half {x lo hi : ℝ} (hx : 0 < x) (_hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 2 * x ≤ 1) (hhi : 1 ≤ hi ^ 2 * x) :
    lo ≤ x ^ (-(1 / 2 : ℝ)) ∧ x ^ (-(1 / 2 : ℝ)) ≤ hi := by
  have hr_pos : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
  have hsq : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num [Real.rpow_neg_one]
  have hmul : (x ^ (-(1 / 2 : ℝ))) ^ 2 * x = 1 := by rw [hsq, inv_mul_cancel₀ hx.ne']
  constructor
  · have h2 : lo ^ 2 ≤ (x ^ (-(1 / 2 : ℝ))) ^ 2 := by nlinarith
    exact le_of_sq_le_sq h2 hr_pos
  · have h2 : (x ^ (-(1 / 2 : ℝ))) ^ 2 ≤ hi ^ 2 := by nlinarith
    exact le_of_sq_le_sq h2 hhi0

lemma certify_rpow_neg_s {x l u lo_h hi_h lo hi : ℝ}
    (hx : 0 < x) (hlog : l ≤ Real.log x ∧ Real.log x ≤ u)
    (hl0 : 0 ≤ l) (hu8 : u ≤ 8)
    (hh : lo_h ≤ x ^ (-(1 / 2 : ℝ)) ∧ x ^ (-(1 / 2 : ℝ)) ≤ hi_h)
    (hlo0 : 0 ≤ lo_h)
    (hlo : lo ≤ lo_h * (1 - u / 1024 + (u / 1024) ^ 2 / 2 - (u / 1024) ^ 3 * (2 / 9)))
    (hhi : hi_h * (1 - l / 1024 + (l / 1024) ^ 2 / 2 + (l / 1024) ^ 3 * (2 / 9)) ≤ hi) :
    lo ≤ x ^ (-(513 / 1024 : ℝ)) ∧ x ^ (-(513 / 1024 : ℝ)) ≤ hi := by
  have heq : x ^ (-(513 / 1024 : ℝ)) = x ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.log x / 1024) := by
    rw [show -(513 / 1024 : ℝ) = -(1 / 2 : ℝ) + (-(1 / 1024 : ℝ)) by norm_num, Real.rpow_add hx,
      show x ^ (-(1 / 1024 : ℝ)) = Real.exp (-Real.log x / 1024) by rw [Real.rpow_def_of_pos hx]; ring_nf]
  have htu : |-u / 1024| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have htl : |-l / 1024| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg hl0, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hbu := Real.exp_bound htu (n := 3) (by norm_num)
  have hbl := Real.exp_bound htl (n := 3) (by norm_num)
  have hbu_val : (1 - u / 1024 + (u / 1024) ^ 2 / 2 - (u / 1024) ^ 3 * (2 / 9)) ≤ Real.exp (-u / 1024) := by
    have hpoly : ∑ m ∈ Finset.range 3, (-u / 1024) ^ m / m.factorial = 1 - u / 1024 + (u / 1024) ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    have herr : |-u / 1024| ^ 3 * ((3 + 1 : ℕ) / ((Nat.factorial 3 * 3 : ℕ) : ℝ)) = (u / 1024) ^ 3 * (2 / 9) := by
      rw [abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
      norm_num [Nat.factorial]
    rw [hpoly] at hbu
    have h2 := (abs_sub_le_iff.mp hbu).2
    linarith
  have hbl_val : Real.exp (-l / 1024) ≤ (1 - l / 1024 + (l / 1024) ^ 2 / 2 + (l / 1024) ^ 3 * (2 / 9)) := by
    have hpoly : ∑ m ∈ Finset.range 3, (-l / 1024) ^ m / m.factorial = 1 - l / 1024 + (l / 1024) ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    have herr : |-l / 1024| ^ 3 * ((3 + 1 : ℕ) / ((Nat.factorial 3 * 3 : ℕ) : ℝ)) = (l / 1024) ^ 3 * (2 / 9) := by
      rw [abs_div, abs_neg, abs_of_nonneg hl0, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
      norm_num [Nat.factorial]
    rw [hpoly] at hbl
    have h1 := (abs_sub_le_iff.mp hbl).1
    linarith
  have hexp_lo : Real.exp (-u / 1024) ≤ Real.exp (-Real.log x / 1024) :=
    Real.exp_le_exp.mpr (by linarith [hlog.2])
  have hexp_hi : Real.exp (-Real.log x / 1024) ≤ Real.exp (-l / 1024) :=
    Real.exp_le_exp.mpr (by linarith [hlog.1])
  rw [heq]
  constructor
  · have h1 : 0 ≤ Real.exp (-u / 1024) := (Real.exp_pos _).le
    have h2 : lo_h * Real.exp (-u / 1024) ≤ x ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.log x / 1024) :=
      mul_le_mul hh.1 hexp_lo h1 (hlo0.trans hh.1)
    have h3 : lo_h * (1 - u / 1024 + (u / 1024) ^ 2 / 2 - (u / 1024) ^ 3 * (2 / 9)) ≤ lo_h * Real.exp (-u / 1024) :=
      mul_le_mul_of_nonneg_left (hbu_val) hlo0
    linarith
  · have h1 : 0 ≤ Real.exp (-Real.log x / 1024) := (Real.exp_pos _).le
    have h2 : x ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.log x / 1024) ≤ hi_h * Real.exp (-l / 1024) :=
      mul_le_mul hh.2 hexp_hi h1 (hlo0.trans (hh.1.trans hh.2))
    have h3 : hi_h * Real.exp (-l / 1024) ≤ hi_h * (1 - l / 1024 + (l / 1024) ^ 2 / 2 + (l / 1024) ^ 3 * (2 / 9)) :=
      mul_le_mul_of_nonneg_left hbl_val (hlo0.trans (hh.1.trans hh.2))
    linarith

lemma certify_exp_neg_i_div4_round {x l u : ℝ} (c1 c2 c4 c8 c16 : ℂ)
    {d1 d2 d4 d8 d16 r2 r4 r8 r16 : ℝ}
    (hx : 0 < x) (hlog : l ≤ Real.log x ∧ Real.log x ≤ u) (h64 : |l + u| ≤ 128)
    (hd1 : 0 ≤ d1)
    (hc1 : Complex.normSq (((1 - ((l + u) / 128) ^ 2 / 2 : ℝ) : ℂ) -
        Complex.I * (((l + u) / 128 - ((l + u) / 128) ^ 3 / 6 : ℝ) : ℂ) - c1) ≤ d1 ^ 2)
    (hr1 : (u - l) / 128 + |((l + u) / 128)| ^ 4 * (5 / 96) + |((l + u) / 128)| ^ 5 / 100 + d1 ≤ r2)
    (hd2 : 0 ≤ d2) (hc2 : Complex.normSq (c1 ^ 2 - c2) ≤ d2 ^ 2) (hr2 : r2 * (2 + r2) + d2 ≤ r4)
    (hd4 : 0 ≤ d4) (hc4 : Complex.normSq (c2 ^ 2 - c4) ≤ d4 ^ 2) (hr4 : r4 * (2 + r4) + d4 ≤ r8)
    (hd8 : 0 ≤ d8) (hc8 : Complex.normSq (c4 ^ 2 - c8) ≤ d8 ^ 2) (hr8 : r8 * (2 + r8) + d8 ≤ r16)
    (hd16 : 0 ≤ d16) (hc16 : Complex.normSq (c8 ^ 2 - c16) ≤ d16 ^ 2) :
    InBall ((x : ℂ) ^ (-(Complex.I / 4))) c16 (r16 * (2 + r16) + d16) := by
  let r0 : ℝ := (l + u) / 128
  let c0 : ℂ := ((1 - r0 ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((r0 - r0 ^ 3 / 6 : ℝ) : ℂ)
  let th : ℝ := Real.log x / 64
  let z1 : ℂ := Complex.exp (-Complex.I * (th : ℂ))
  have hz1_norm : ‖z1‖ = 1 := by
    dsimp [z1]
    rw [show -Complex.I * (th : ℂ) = ((-th : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hz16 : (x : ℂ) ^ (-(Complex.I / 4)) = (((z1 ^ 2) ^ 2) ^ 2) ^ 2 := by
    have hp : (x : ℂ) ^ (-(Complex.I / 4)) = z1 ^ 16 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hx.le, ← Complex.exp_nat_mul]
      congr 1; dsimp [th]; push_cast; ring
    rw [hp]; ring
  have hr0_bd : |r0| ≤ 1 := by
    dsimp [r0]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]; linarith
  have hdiff_th : ‖z1 - Complex.exp (-Complex.I * (r0 : ℂ))‖ ≤ (u - l) / 128 := by
    have hfac : z1 - Complex.exp (-Complex.I * (r0 : ℂ)) =
        Complex.exp (-Complex.I * (r0 : ℂ)) * (Complex.exp (Complex.I * ((r0 - th : ℝ) : ℂ)) - 1) := by
      dsimp [z1]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have hexp_r0 : ‖Complex.exp (-Complex.I * (r0 : ℂ))‖ = 1 := by
      rw [show -Complex.I * (r0 : ℂ) = ((-r0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hfac, norm_mul, hexp_r0, one_mul]
    have h1 := norm_exp_I_sub_one_le (r0 - th)
    have h2 : |r0 - th| ≤ (u - l) / 128 := by
      dsimp [r0, th]; rw [abs_le]; constructor <;> linarith [hlog.1, hlog.2]
    exact h1.trans h2
  have htrig : ‖Complex.exp (-Complex.I * (r0 : ℂ)) - c0‖ ≤ |r0| ^ 4 * (5 / 96) + |r0| ^ 5 / 100 := by
    have hcos := Real.cos_bound hr0_bd
    have hsin := Real.sin_bound hr0_bd
    have heq : Complex.exp (-Complex.I * (r0 : ℂ)) - c0 =
        ((Real.cos r0 - (1 - r0 ^ 2 / 2) : ℝ) : ℂ) - Complex.I * ((Real.sin r0 - (r0 - r0 ^ 3 / 6) : ℝ) : ℂ) := by
      rw [show -Complex.I * (r0 : ℂ) = (-(r0 : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      dsimp [c0]; push_cast; ring
    rw [heq]
    calc ‖((Real.cos r0 - (1 - r0 ^ 2 / 2) : ℝ) : ℂ) - Complex.I * ((Real.sin r0 - (r0 - r0 ^ 3 / 6) : ℝ) : ℂ)‖
        ≤ ‖((Real.cos r0 - (1 - r0 ^ 2 / 2) : ℝ) : ℂ)‖ +
          ‖Complex.I * ((Real.sin r0 - (r0 - r0 ^ 3 / 6) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |Real.cos r0 - (1 - r0 ^ 2 / 2)| + |Real.sin r0 - (r0 - r0 ^ 3 / 6)| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |r0| ^ 4 * (5 / 96) + |r0| ^ 5 / 100 := add_le_add hcos hsin
  have h0 : InBall z1 c0 ((u - l) / 128 + |r0| ^ 4 * (5 / 96) + |r0| ^ 5 / 100) := by
    calc ‖z1 - c0‖ = ‖(z1 - Complex.exp (-Complex.I * (r0 : ℂ))) + (Complex.exp (-Complex.I * (r0 : ℂ)) - c0)‖ := by ring_nf
      _ ≤ ‖z1 - Complex.exp (-Complex.I * (r0 : ℂ))‖ + ‖Complex.exp (-Complex.I * (r0 : ℂ)) - c0‖ := norm_add_le _ _
      _ ≤ (u - l) / 128 + (|r0| ^ 4 * (5 / 96) + |r0| ^ 5 / 100) := add_le_add hdiff_th htrig
      _ = (u - l) / 128 + |r0| ^ 4 * (5 / 96) + |r0| ^ 5 / 100 := by ring
  have h1 : InBall z1 c1 r2 := InBall_round h0 hd1 hc1 hr1
  have h2 : InBall (z1 ^ 2) c2 r4 := InBall_round (InBall_pow2_unit hz1_norm h1) hd2 hc2 hr2
  have hz2_norm : ‖z1 ^ 2‖ = 1 := by rw [norm_pow, hz1_norm, one_pow]
  have h4 : InBall ((z1 ^ 2) ^ 2) c4 r8 := InBall_round (InBall_pow2_unit hz2_norm h2) hd4 hc4 hr4
  have hz4_norm : ‖(z1 ^ 2) ^ 2‖ = 1 := by rw [norm_pow, hz2_norm, one_pow]
  have h8 : InBall (((z1 ^ 2) ^ 2) ^ 2) c8 r16 := InBall_round (InBall_pow2_unit hz4_norm h4) hd8 hc8 hr8
  have hz8_norm : ‖((z1 ^ 2) ^ 2) ^ 2‖ = 1 := by rw [norm_pow, hz4_norm, one_pow]
  have h16 := InBall_round (InBall_pow2_unit hz8_norm h8) hd16 hc16 le_rfl
  rw [hz16]
  exact h16

lemma certify_cpow_neg_a {x lo_h hi_h : ℝ} {c_i c_fin : ℂ} {r_i d_fin r_fin : ℝ}
    (hx : 0 < x) (hlo_h : 0 ≤ lo_h) (hhi_h : lo_h ≤ hi_h)
    (hh : lo_h ≤ x ^ (-(1 / 2 : ℝ)) ∧ x ^ (-(1 / 2 : ℝ)) ≤ hi_h)
    (hi : InBall ((x : ℂ) ^ (-(Complex.I / 4))) c_i r_i)
    (hc_i_bd : Complex.normSq c_i ≤ (101 / 100 : ℝ) ^ 2)
    (hd : 0 ≤ d_fin)
    (hcd : Complex.normSq ((((lo_h + hi_h) / 2 : ℝ) : ℂ) * c_i - c_fin) ≤ d_fin ^ 2)
    (hr : r_i + (101 / 100 : ℝ) * ((hi_h - lo_h) / 2) + ((hi_h - lo_h) / 2) * r_i + d_fin ≤ r_fin)
    (hm_h : (lo_h + hi_h) / 2 ≤ 1) :
    InBall ((x : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) c_fin r_fin := by
  have heq : (x : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4)) =
      (((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (x : ℂ) ^ (-(Complex.I / 4)) := by
    rw [show -((1 / 2 : ℂ) + Complex.I / 4) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (-(Complex.I / 4)) by
      push_cast; ring, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_cpow hx.le]
  have hball_h : InBall (((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ((((lo_h + hi_h) / 2 : ℝ) : ℂ)) ((hi_h - lo_h) / 2) :=
    InBall_ofReal hh rfl le_rfl
  have hmc : Complex.normSq ((((lo_h + hi_h) / 2 : ℝ) : ℂ)) ≤ 1 ^ 2 := by
    rw [Complex.normSq_ofReal]
    have h0 : 0 ≤ (lo_h + hi_h) / 2 := by linarith
    nlinarith
  have hmul : InBall ((((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (x : ℂ) ^ (-(Complex.I / 4)))
      ((((lo_h + hi_h) / 2 : ℝ) : ℂ) * c_i)
      (r_i + (101 / 100 : ℝ) * ((hi_h - lo_h) / 2) + ((hi_h - lo_h) / 2) * r_i) :=
    InBall_mul hball_h hi zero_le_one (by norm_num) hmc hc_i_bd (by nlinarith)
  rw [heq]
  exact InBall_round hmul hd hcd hr

lemma mod13_T_periodic (χ : DirichletCharacter ℂ 13)
    (hχ_sum : ∑ r ∈ Finset.Icc (1 : ℕ) 13, χ (r : ZMod 13) = 0)
    (M_T : ℝ)
    (h13 : ∀ n ∈ Finset.Icc (1 : ℕ) 13,
      ‖∑ k ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) k, χ (j : ZMod 13) -
        ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ M_T)
    (hM0 : 0 ≤ M_T) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) k, χ (j : ZMod 13) -
      ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ M_T := by
  let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.Icc (1 : ℕ) k, χ (j : ZMod 13)
  let C : ℂ := (∑ r ∈ Finset.range 13, S r) / (13 : ℂ)
  have hS_per : ∀ k : ℕ, S (k + 13) = S k := fun k => by
    dsimp [S]
    rw [show Finset.Icc (1 : ℕ) (k + 13) = Finset.Icc (1 : ℕ) k ∪ Finset.Icc (k + 1) (k + 13) by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun m hm1 hm2 => by
      simp only [Finset.mem_Icc] at hm1 hm2; omega)]
    have hshift : ∑ j ∈ Finset.Icc (k + 1) (k + 13), χ (j : ZMod 13) =
        ∑ r ∈ Finset.Icc (1 : ℕ) 13, χ (r : ZMod 13) := by
      refine Finset.sum_bij (fun j _ => ((j - 1) % 13) + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        let m : ℕ := k + 1 + ((r + 12 - (k % 13)) % 13)
        refine ⟨m, ?_, ?_⟩
        · simp only [Finset.mem_Icc, m]; omega
        · dsimp only [m]; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hjeq : (j : ZMod 13) = (((((j - 1) % 13) + 1 : ℕ) : ZMod 13)) := by
          have h13 : j = 13 * ((j - 1) / 13) + ((j - 1) % 13 + 1) := by omega
          conv_lhs => rw [h13]
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [hjeq]
    rw [hshift, hχ_sum, add_zero]
  have hT_sum13 : ∑ k ∈ Finset.Icc (1 : ℕ) 13, (S k - C) = 0 := by
    have hS13 : S 13 = 0 := by dsimp [S]; exact hχ_sum
    have hS_sum : ∑ k ∈ Finset.Icc (1 : ℕ) 13, S k = ∑ r ∈ Finset.range 13, S r := by
      rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 13), hS13, add_zero,
        Finset.sum_range_succ', show S 0 = 0 by simp [S], add_zero]
      have hIcc12 : Finset.Icc (1 : ℕ) 12 = (Finset.range 12).image Nat.succ := by decide
      rw [hIcc12, Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
    rw [Finset.sum_sub_distrib, hS_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel, Nat.cast_ofNat, C]
    ring
  have hS_mod : ∀ i : ℕ, 1 ≤ i → S i = S (((i - 1) % 13) + 1) := by
    intro i hi
    have h13 : i = ((i - 1) % 13 + 1) + 13 * ((i - 1) / 13) := by omega
    have hper : ∀ q m : ℕ, S (m + 13 * q) = S m := fun q m => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hS_per, ih]
    conv_lhs => rw [h13]
    exact hper ((i - 1) / 13) (((i - 1) % 13) + 1)
  have hT_per : ∀ k : ℕ, (∑ i ∈ Finset.Icc (1 : ℕ) (k + 13), (S i - C)) =
      ∑ i ∈ Finset.Icc (1 : ℕ) k, (S i - C) := fun k => by
    rw [show Finset.Icc (1 : ℕ) (k + 13) = Finset.Icc (1 : ℕ) k ∪ Finset.Icc (k + 1) (k + 13) by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun m hm1 hm2 => by
      simp only [Finset.mem_Icc] at hm1 hm2; omega)]
    have hshift : ∑ i ∈ Finset.Icc (k + 1) (k + 13), (S i - C) = ∑ r ∈ Finset.Icc (1 : ℕ) 13, (S r - C) := by
      refine Finset.sum_bij (fun i _ => ((i - 1) % 13) + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        let m : ℕ := k + 1 + ((r + 12 - (k % 13)) % 13)
        refine ⟨m, ?_, ?_⟩
        · simp only [Finset.mem_Icc, m]; omega
        · dsimp only [m]; omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [hS_mod i (by omega)]
    rw [hshift, hT_sum13, add_zero]
  let T : ℕ → ℂ := fun m => ∑ k ∈ Finset.Icc (1 : ℕ) m, (S k - C)
  have hT_mod : ∀ q r : ℕ, T (r + 13 * q) = T r := fun q r => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hT_per (r + 13 * q)).trans ih
  change ‖T n‖ ≤ M_T
  have hn : n = n % 13 + 13 * (n / 13) := (Nat.mod_add_div n 13).symm
  rw [hn, hT_mod]
  by_cases hr0 : n % 13 = 0
  · simp [T, hr0, hM0]
  · exact h13 (n % 13) (Finset.mem_Icc.mpr ⟨by omega, (Nat.mod_lt n (by norm_num)).le⟩)

lemma star_mod13_T_bound (χ : DirichletCharacter ℂ 13) (M_T : ℝ)
    (hT : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) k, χ (j : ZMod 13) -
      ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ M_T)
    (n : ℕ) :
    ‖∑ k ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) k, (star χ) (j : ZMod 13) -
      ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, (star χ) (j : ZMod 13)) / (13 : ℂ)))‖ ≤ M_T := by
  have heq : ∑ k ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) k, (star χ) (j : ZMod 13) -
        ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, (star χ) (j : ZMod 13)) / (13 : ℂ))) =
      star (∑ k ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) k, χ (j : ZMod 13) -
        ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ (j : ZMod 13)) / (13 : ℂ)))) := by
    simp only [star_sum, star_sub, star_div₀, show star (13 : ℂ) = 13 by simp]
    rfl
  rw [heq, norm_star]
  exact hT n

lemma zetaq13_conj_eq (z : ℂ) (hzre : 0 < z.re) (hzim : 0 < z.im) :
    riemannZeta (star z) * (1 - (13 : ℂ) ^ (-(star z))) =
      star (riemannZeta z * (1 - (13 : ℂ) ^ (-z))) := by
  rw [riemannZeta_conj_quadrant hzre hzim, star_mul, star_sub, star_one,
    show (13 : ℂ) = ((13 : ℕ) : ℂ) by norm_cast, star_nat_cpow, star_neg]
  ring

noncomputable def aqTerm (a b c d : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p ∧ ¬ p ∣ 13 then
    ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) /
      ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c)))
  else 1

lemma aqTerm_multipliable_tail :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    Summable (fun n : ℕ => ‖aqTerm a a s s (n + 97) - 1‖) ∧
      (∑' n : ℕ, ‖aqTerm a a s s (n + 97) - 1‖) ≤ 1 / 47 := by
  intro a s
  let g : ℕ → ℝ := fun k => 1 / (((k + 48 : ℕ) : ℝ) ^ 2)
  have hg_pt : ∀ k : ℕ, g k ≤ (((k + 47 : ℕ) : ℝ)⁻¹ - ((k + 48 : ℕ) : ℝ)⁻¹) := fun k => by
    have h1 : (0 : ℝ) < (k + 47 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (k + 48 : ℕ) := by positivity
    rw [inv_sub_inv h1.ne' h2.ne']
    have hnum : ((k + 48 : ℕ) : ℝ) - ((k + 47 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hnum]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith)
  have hg_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k ≤ 1 / 47 := fun N => by
    calc ∑ k ∈ Finset.range N, g k
        ≤ ∑ k ∈ Finset.range N, (((k + 47 : ℕ) : ℝ)⁻¹ - ((k + 48 : ℕ) : ℝ)⁻¹) :=
          Finset.sum_le_sum fun k _ => hg_pt k
      _ = ((47 : ℕ) : ℝ)⁻¹ - ((N + 47 : ℕ) : ℝ)⁻¹ := by
          have htel : ∀ k : ℕ, (((k + 47 : ℕ) : ℝ)⁻¹ - ((k + 48 : ℕ) : ℝ)⁻¹) =
              (((k + 47 : ℕ) : ℝ)⁻¹ - (((k + 1) + 47 : ℕ) : ℝ)⁻¹) := fun k => by
            rw [show k + 1 + 47 = k + 48 by omega]
          simp_rw [htel]
          have hsub := Finset.sum_range_sub' (fun k : ℕ => ((k + 47 : ℕ) : ℝ)⁻¹) N
          simpa using hsub
      _ ≤ 1 / 47 := by
          have hpos : (0 : ℝ) ≤ ((N + 47 : ℕ) : ℝ)⁻¹ := by positivity
          norm_num; linarith
  let b : ℕ → ℝ := fun n => if Even n then g (n / 2) else 0
  have hb_nonneg : ∀ n : ℕ, 0 ≤ b n := fun n => by
    dsimp only [b]; split_ifs <;> positivity
  have hb_dom : ∀ n : ℕ, ‖aqTerm a a s s (n + 97) - 1‖ ≤ b n := fun n => by
    dsimp only [aqTerm, b]
    split_ifs with hp hev
    · have hbd := Aq_local_factor_bound hp.1
      have hcast : ((n + 97 : ℕ) : ℝ) - 1 = 2 * ((n / 2 + 48 : ℕ) : ℝ) := by
        rcases hev with ⟨m, hm⟩
        have hm2 : n / 2 = m := by omega
        rw [hm2, hm]; push_cast; ring
      refine hbd.trans ?_
      rw [hcast]
      dsimp only [g]
      have hnz : ((n / 2 + 48 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hnz]; norm_num
    · have hp_odd : (n + 97) % 2 = 1 := hp.1.eq_two_or_odd.resolve_left (by omega)
      exact False.elim (hev (Nat.even_iff.mpr (by omega)))
    · simp only [sub_self, norm_zero]; positivity
    · simp
  have hb_even_sum : ∀ N : ℕ, ∑ n ∈ Finset.range (2 * N), b n = ∑ k ∈ Finset.range N, g k := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ (n := 2 * N), ih, Finset.sum_range_succ]
      have hev1 : Even (2 * N) := ⟨N, by ring⟩
      have hev2 : ¬ Even (2 * N + 1) := Nat.not_even_iff_odd.mpr ⟨N, rfl⟩
      simp only [b, hev1, hev2, ↓reduceIte, show 2 * N / 2 = N by omega, add_zero]
  have hsum_range_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖aqTerm a a s s (n + 97) - 1‖ ≤ 1 / 47 := fun N => by
    calc ∑ n ∈ Finset.range N, ‖aqTerm a a s s (n + 97) - 1‖
        ≤ ∑ n ∈ Finset.range N, b n := Finset.sum_le_sum fun n _ => hb_dom n
      _ ≤ ∑ n ∈ Finset.range (2 * N), b n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => hb_nonneg i
      _ = ∑ k ∈ Finset.range N, g k := hb_even_sum N
      _ ≤ 1 / 47 := hg_sum N
  exact ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) hsum_range_le,
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hsum_range_le⟩

lemma aqTerm_multipliable_tail_prod :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    Multipliable (fun n : ℕ => aqTerm a a s s (n + 97)) := by
  intro a s
  have h := multipliable_one_add_of_summable aqTerm_multipliable_tail.1
  have heq : (fun n : ℕ => 1 + (aqTerm a a s s (n + 97) - 1)) = fun n => aqTerm a a s s (n + 97) := by
    ext n; ring
  rwa [heq] at h

lemma aqTerm_multipliable :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    Multipliable (aqTerm a a s s) := by
  intro a s
  exact ⟨_, aqTerm_multipliable_tail_prod.hasProd.prod_range_mul⟩

lemma aqTerm_split_tail :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ∏' p : ℕ, aqTerm a a s s p =
      (∏ p ∈ (Finset.range 97).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 13), aqTerm a a s s p) *
      (∏' n : ℕ, aqTerm a a s s (n + 97)) := by
  intro a s
  have hsplit := aqTerm_multipliable_tail_prod.prod_mul_tprod_nat_mul'
  have hprod : ∏ i ∈ Finset.range 97, aqTerm a a s s i =
      ∏ p ∈ (Finset.range 97).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 13), aqTerm a a s s p := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range 97) (fun p => Nat.Prime p ∧ ¬ p ∣ 13)]
    have hone : ∏ p ∈ (Finset.range 97).filter (fun p => ¬ (Nat.Prime p ∧ ¬ p ∣ 13)), aqTerm a a s s p = 1 :=
      Finset.prod_eq_one fun p hp => by
        simp only [Finset.mem_filter] at hp
        simp [aqTerm, hp.2]
    rw [hone, mul_one]
  rw [← hsplit, hprod]

lemma aqTerm_tail_ball :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (∏' n : ℕ, aqTerm a a s s (n + 97)) (1 : ℂ) (1 / 45) := by
  intro a s
  have h1 := tprod_one_add_sub_one_le (fun n : ℕ => aqTerm a a s s (n + 97) - 1)
    aqTerm_multipliable_tail.1
  have heq : (∏' n : ℕ, (1 + (aqTerm a a s s (n + 97) - 1))) = ∏' n : ℕ, aqTerm a a s s (n + 97) :=
    tprod_congr fun n => by ring
  rw [heq] at h1
  have hexp : Real.exp (∑' n : ℕ, ‖aqTerm a a s s (n + 97) - 1‖) - 1 ≤ 1 / 45 := by
    have h2 : Real.exp (∑' n : ℕ, ‖aqTerm a a s s (n + 97) - 1‖) ≤ Real.exp (1 / 47 : ℝ) :=
      Real.exp_le_exp.mpr aqTerm_multipliable_tail.2
    have h3 := Real.exp_bound (by norm_num : |(1 / 47 : ℝ)| ≤ 1) (n := 3) (by norm_num)
    have hpoly : ∑ m ∈ Finset.range 3, (1 / 47 : ℝ) ^ m / m.factorial = 1 + 1 / 47 + (1 / 47) ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hpoly] at h3
    have hup := (abs_sub_le_iff.mp h3).1
    norm_num [Nat.factorial] at hup
    linarith
  exact h1.trans hexp

lemma aqTerm_conj_eq :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ∏' p : ℕ, aqTerm (1 - a) (1 - a) s s p = star (∏' p : ℕ, aqTerm a a s s p) := by
  intro a s
  have hst_a : 1 - a = star a := by
    apply Complex.ext
    · simp [a]; norm_num
    · simp [a]; norm_num
  have hst_s : star s = s := by
    apply Complex.ext <;> simp [s]
  have hpt : ∀ p : ℕ, aqTerm (1 - a) (1 - a) s s p = star (aqTerm a a s s p) := fun p => by
    dsimp [aqTerm]
    split_ifs with h
    · simp only [hst_a, map_div₀, map_mul, map_sub, map_add, map_one,
        ← Complex.star_def, star_nat_cpow, star_sub, star_neg, hst_s]
    · simp
  have hm := aqTerm_multipliable
  have hmap := hm.hasProd.map (starRingEnd ℂ).toMonoidHom Complex.continuous_conj
  have hts : star (∏' p : ℕ, aqTerm a a s s p) = ∏' p : ℕ, star (aqTerm a a s s p) := by
    rw [Complex.star_def]
    exact hmap.tprod_eq.symm
  rw [hts]
  exact tprod_congr hpt

noncomputable def mkC (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

lemma normSq_mkC (x y : ℝ) : Complex.normSq (mkC x y) = x * x + y * y := by
  rw [mkC, Complex.normSq_apply]
  simp

lemma mkC_sub (x₁ y₁ x₂ y₂ : ℝ) : mkC x₁ y₁ - mkC x₂ y₂ = mkC (x₁ - x₂) (y₁ - y₂) := by
  simp only [mkC]; push_cast; ring

lemma mkC_add (x₁ y₁ x₂ y₂ : ℝ) : mkC x₁ y₁ + mkC x₂ y₂ = mkC (x₁ + x₂) (y₁ + y₂) := by
  simp only [mkC]; push_cast; ring

lemma mkC_neg (x y : ℝ) : -mkC x y = mkC (-x) (-y) := by
  simp only [mkC]; push_cast; ring

lemma mkC_star (x y : ℝ) : star (mkC x y) = mkC x (-y) := by
  apply Complex.ext <;> simp [mkC]

lemma mkC_mul (x₁ y₁ x₂ y₂ : ℝ) :
    mkC x₁ y₁ * mkC x₂ y₂ = mkC (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
  apply Complex.ext <;> simp [mkC]

lemma mkC_inv {x y : ℝ} (hxy : 0 < x * x + y * y) :
    (mkC x y)⁻¹ = mkC (x / (x * x + y * y)) (-y / (x * x + y * y)) := by
  have h1 : mkC x y * mkC (x / (x * x + y * y)) (-y / (x * x + y * y)) = 1 := by
    rw [mkC_mul]
    have hx : (x * (x / (x * x + y * y)) - y * (-y / (x * x + y * y))) = 1 := by
      calc x * (x / (x * x + y * y)) - y * (-y / (x * x + y * y))
          = (x * x + y * y) / (x * x + y * y) := by ring
        _ = 1 := div_self hxy.ne'
    have hy : (x * (-y / (x * x + y * y)) + y * (x / (x * x + y * y))) = 0 := by
      ring
    rw [hx, hy]
    simp [mkC]
  exact inv_eq_of_mul_eq_one_right h1

lemma mkC_round {z : ℂ} {x₁ y₁ r₁ x₂ y₂ r₂ d : ℝ}
    (hz : InBall z (mkC x₁ y₁) r₁) (hd0 : 0 ≤ d)
    (hd : (x₁ - x₂) * (x₁ - x₂) + (y₁ - y₂) * (y₁ - y₂) ≤ d ^ 2)
    (hr : r₁ + d ≤ r₂) : InBall z (mkC x₂ y₂) r₂ :=
  InBall_round hz hd0 (by rw [mkC_sub, normSq_mkC]; exact hd) hr

lemma mkC_add_round {z₁ z₂ : ℂ} {x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ d r₃ : ℝ}
    (h₁ : InBall z₁ (mkC x₁ y₁) r₁) (h₂ : InBall z₂ (mkC x₂ y₂) r₂)
    (hd0 : 0 ≤ d)
    (hd : (x₁ + x₂ - x₃) * (x₁ + x₂ - x₃) + (y₁ + y₂ - y₃) * (y₁ + y₂ - y₃) ≤ d ^ 2)
    (hr : r₁ + r₂ + d ≤ r₃) : InBall (z₁ + z₂) (mkC x₃ y₃) r₃ :=
  mkC_round (by rw [← mkC_add]; exact InBall_add h₁ h₂) hd0 hd hr

lemma mkC_sub_round {z₁ z₂ : ℂ} {x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ d r₃ : ℝ}
    (h₁ : InBall z₁ (mkC x₁ y₁) r₁) (h₂ : InBall z₂ (mkC x₂ y₂) r₂)
    (hd0 : 0 ≤ d)
    (hd : (x₁ - x₂ - x₃) * (x₁ - x₂ - x₃) + (y₁ - y₂ - y₃) * (y₁ - y₂ - y₃) ≤ d ^ 2)
    (hr : r₁ + r₂ + d ≤ r₃) : InBall (z₁ - z₂) (mkC x₃ y₃) r₃ :=
  mkC_round (by rw [← mkC_sub]; exact InBall_sub h₁ h₂) hd0 hd hr

lemma mkC_mul_round {z₁ z₂ : ℂ} {x₁ y₁ r₁ x₂ y₂ r₂ m₁ m₂ x₃ y₃ d r₃ : ℝ}
    (h₁ : InBall z₁ (mkC x₁ y₁) r₁) (h₂ : InBall z₂ (mkC x₂ y₂) r₂)
    (hm₁0 : 0 ≤ m₁) (hm₂0 : 0 ≤ m₂)
    (hm₁ : x₁ * x₁ + y₁ * y₁ ≤ m₁ ^ 2) (hm₂ : x₂ * x₂ + y₂ * y₂ ≤ m₂ ^ 2)
    (hd0 : 0 ≤ d)
    (hd : (x₁ * x₂ - y₁ * y₂ - x₃) * (x₁ * x₂ - y₁ * y₂ - x₃) +
      (x₁ * y₂ + y₁ * x₂ - y₃) * (x₁ * y₂ + y₁ * x₂ - y₃) ≤ d ^ 2)
    (hr : m₁ * r₂ + m₂ * r₁ + r₁ * r₂ + d ≤ r₃) :
    InBall (z₁ * z₂) (mkC x₃ y₃) r₃ :=
  mkC_round
    (by
      rw [← mkC_mul]
      exact InBall_mul h₁ h₂ hm₁0 hm₂0 (by rw [normSq_mkC]; exact hm₁)
        (by rw [normSq_mkC]; exact hm₂) le_rfl)
    hd0 hd hr

lemma mkC_inv_round {z : ℂ} {x y r d r_inv x₃ y₃ d₃ r₃ : ℝ}
    (h : InBall z (mkC x y) r) (hd : 0 < d) (hcd : d ^ 2 ≤ x * x + y * y) (hrd : r < d)
    (hr_inv : r / (d * (d - r)) ≤ r_inv) (hd₃ : 0 ≤ d₃)
    (hxy : (x / (x * x + y * y) - x₃) * (x / (x * x + y * y) - x₃) +
      (-y / (x * x + y * y) - y₃) * (-y / (x * x + y * y) - y₃) ≤ d₃ ^ 2)
    (hr₃ : r_inv + d₃ ≤ r₃) : InBall z⁻¹ (mkC x₃ y₃) r₃ := by
  have hpos : 0 < x * x + y * y := lt_of_lt_of_le (sq_pos_of_pos hd) hcd
  have hinv := InBall_inv h hd (by rw [normSq_mkC]; exact hcd) hrd hr_inv
  rw [mkC_inv hpos] at hinv
  exact mkC_round hinv hd₃ hxy hr₃

lemma mkC_norm_le {z : ℂ} {x y r m M : ℝ}
    (h : InBall z (mkC x y) r) (hm0 : 0 ≤ m) (hm : x * x + y * y ≤ m ^ 2) (hM : m + r ≤ M) :
    ‖z‖ ≤ M :=
  norm_le_of_InBall h hm0 (by rw [normSq_mkC]; exact hm) hM

lemma le_mkC_norm {z : ℂ} {x y r d M : ℝ}
    (h : InBall z (mkC x y) r) (hd0 : 0 ≤ d) (hd : d ^ 2 ≤ x * x + y * y) (hM : M ≤ d - r) :
    M ≤ ‖z‖ :=
  le_norm_of_InBall h hd0 (by rw [normSq_mkC]; exact hd) hM

lemma certify_exp_neg_i_div4_mkC {x l u x1 y1 d1 r2 x2 y2 d2 r4 x4 y4 d4 r8 x8 y8 d8 r16 x16 y16 d16 r_fin : ℝ}
    (hx : 0 < x) (hlog : l ≤ Real.log x ∧ Real.log x ≤ u) (h64 : |l + u| ≤ 128)
    (hd1 : 0 ≤ d1)
    (hc1 : (1 - ((l + u) / 128) ^ 2 / 2 - x1) ^ 2 + (-((l + u) / 128 - ((l + u) / 128) ^ 3 / 6) - y1) ^ 2 ≤ d1 ^ 2)
    (hr1 : (u - l) / 128 + |((l + u) / 128)| ^ 4 * (5 / 96) + |((l + u) / 128)| ^ 5 / 100 + d1 ≤ r2)
    (hd2 : 0 ≤ d2) (hc2 : (x1 * x1 - y1 * y1 - x2) ^ 2 + (2 * x1 * y1 - y2) ^ 2 ≤ d2 ^ 2) (hr2 : r2 * (2 + r2) + d2 ≤ r4)
    (hd4 : 0 ≤ d4) (hc4 : (x2 * x2 - y2 * y2 - x4) ^ 2 + (2 * x2 * y2 - y4) ^ 2 ≤ d4 ^ 2) (hr4 : r4 * (2 + r4) + d4 ≤ r8)
    (hd8 : 0 ≤ d8) (hc8 : (x4 * x4 - y4 * y4 - x8) ^ 2 + (2 * x4 * y4 - y8) ^ 2 ≤ d8 ^ 2) (hr8 : r8 * (2 + r8) + d8 ≤ r16)
    (hd16 : 0 ≤ d16) (hc16 : (x8 * x8 - y8 * y8 - x16) ^ 2 + (2 * x8 * y8 - y16) ^ 2 ≤ d16 ^ 2)
    (hrfin : r16 * (2 + r16) + d16 ≤ r_fin) :
    InBall ((x : ℂ) ^ (-(Complex.I / 4))) (mkC x16 y16) r_fin := by
  have h1 := certify_exp_neg_i_div4_round (mkC x1 y1) (mkC x2 y2) (mkC x4 y4) (mkC x8 y8) (mkC x16 y16)
    hx hlog h64 hd1
    (by
      have heq : (((1 - ((l + u) / 128) ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (((l + u) / 128 - ((l + u) / 128) ^ 3 / 6 : ℝ) : ℂ)) -
          mkC x1 y1 = mkC (1 - ((l + u) / 128) ^ 2 / 2 - x1) (-((l + u) / 128 - ((l + u) / 128) ^ 3 / 6) - y1) := by
        simp only [mkC]; push_cast; ring
      rw [heq, normSq_mkC]
      convert hc1 using 1; ring)
    hr1
    hd2 (by rw [show mkC x1 y1 ^ 2 = mkC x1 y1 * mkC x1 y1 by ring, mkC_mul, mkC_sub, normSq_mkC]; convert hc2 using 1; ring) hr2
    hd4 (by rw [show mkC x2 y2 ^ 2 = mkC x2 y2 * mkC x2 y2 by ring, mkC_mul, mkC_sub, normSq_mkC]; convert hc4 using 1; ring) hr4
    hd8 (by rw [show mkC x4 y4 ^ 2 = mkC x4 y4 * mkC x4 y4 by ring, mkC_mul, mkC_sub, normSq_mkC]; convert hc8 using 1; ring) hr8
    hd16 (by rw [show mkC x8 y8 ^ 2 = mkC x8 y8 * mkC x8 y8 by ring, mkC_mul, mkC_sub, normSq_mkC]; convert hc16 using 1; ring)
  exact InBall_mono h1 hrfin

lemma certify_cpow_neg_a_mkC {x lo_h hi_h x_i y_i r_i x_fin y_fin d_fin r_fin : ℝ}
    (hx : 0 < x) (hlo_h : 0 ≤ lo_h) (hhi_h : lo_h ≤ hi_h)
    (hh : lo_h ≤ x ^ (-(1 / 2 : ℝ)) ∧ x ^ (-(1 / 2 : ℝ)) ≤ hi_h)
    (hi : InBall ((x : ℂ) ^ (-(Complex.I / 4))) (mkC x_i y_i) r_i)
    (hci : x_i * x_i + y_i * y_i ≤ (101 / 100 : ℝ) ^ 2)
    (hd : 0 ≤ d_fin)
    (hcd : ((lo_h + hi_h) / 2 * x_i - x_fin) ^ 2 + ((lo_h + hi_h) / 2 * y_i - y_fin) ^ 2 ≤ d_fin ^ 2)
    (hr : r_i + (101 / 100 : ℝ) * ((hi_h - lo_h) / 2) + ((hi_h - lo_h) / 2) * r_i + d_fin ≤ r_fin)
    (hm_h : (lo_h + hi_h) / 2 ≤ 1) :
    InBall ((x : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC x_fin y_fin) r_fin := by
  refine certify_cpow_neg_a hx hlo_h hhi_h hh hi (by rw [normSq_mkC]; exact hci) hd ?_ hr hm_h
  have heq : ((((lo_h + hi_h) / 2 : ℝ) : ℂ) * mkC x_i y_i) - mkC x_fin y_fin =
      mkC ((lo_h + hi_h) / 2 * x_i - x_fin) ((lo_h + hi_h) / 2 * y_i - y_fin) := by
    simp only [mkC]; push_cast; ring
  rw [heq, normSq_mkC]
  convert hcd using 1; ring

lemma certify_rpow_neg_s_mkC {x l u lo_h hi_h lo hi : ℝ}
    (hx : 0 < x) (hlog : l ≤ Real.log x ∧ Real.log x ≤ u)
    (hl0 : 0 ≤ l) (hu8 : u ≤ 8)
    (hh : lo_h ≤ x ^ (-(1 / 2 : ℝ)) ∧ x ^ (-(1 / 2 : ℝ)) ≤ hi_h)
    (hlo0 : 0 ≤ lo_h)
    (hlo : lo ≤ lo_h * (1 - u / 1024 + (u / 1024) ^ 2 / 2 - (u / 1024) ^ 3 * (2 / 9)))
    (hhi : hi_h * (1 - l / 1024 + (l / 1024) ^ 2 / 2 + (l / 1024) ^ 3 * (2 / 9)) ≤ hi) :
    InBall ((x : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((lo + hi) / 2) 0) ((hi - lo) / 2) := by
  have hrs := certify_rpow_neg_s hx hlog hl0 hu8 hh hlo0 hlo hhi
  have heq : (x : ℂ) ^ (-(513 / 1024 : ℂ)) = (((x ^ (-(513 / 1024 : ℝ)) : ℝ) : ℂ)) := by
    rw [show -(513 / 1024 : ℂ) = ((-(513 / 1024 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx.le]
  rw [heq, show mkC ((lo + hi) / 2) 0 = (((lo + hi) / 2 : ℝ) : ℂ) by simp [mkC]]
  exact InBall_ofReal hrs rfl le_rfl

lemma mkC_scale_eq (c x y : ℝ) : ((c : ℝ) : ℂ) * mkC x y = mkC (c * x) (c * y) := by
  apply Complex.ext <;> simp [mkC]

lemma cpow_neg_2a_eq {n : ℕ} (hn : 0 < n) :
    (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4))) =
      ((n⁻¹ : ℝ) : ℂ) * ((n : ℂ) ^ (-(Complex.I / 4)) * (n : ℂ) ^ (-(Complex.I / 4))) := by
  have hnz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ hnz, Complex.cpow_add _ _ hnz, Complex.cpow_neg_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv]

lemma cpow_neg_as_eq {n : ℕ} (hn : 0 < n) :
    (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) =
      (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4)) * (n : ℂ) ^ (-(513 / 1024 : ℂ)) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]

lemma cpow_neg_2s_eq {n : ℕ} (hn : 0 < n) :
    (n : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ)) =
      (n : ℂ) ^ (-(513 / 1024 : ℂ)) * (n : ℂ) ^ (-(513 / 1024 : ℂ)) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]

lemma aqTerm_eq_sub_sq {p : ℕ} (hp : Nat.Prime p) (hp13 : ¬ p ∣ 13) :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    aqTerm a a s s p =
      1 - (((p : ℂ) ^ (-a - s) - (p : ℂ) ^ (-s - s)) * (1 - (p : ℂ) ^ (-a - s))⁻¹) ^ 2 := by
  intro a s
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hne : (p : ℂ) ^ (-a - s) ≠ 1 := fun h => by
    have hn : ‖(p : ℂ) ^ (-a - s)‖ = 1 := by rw [h, norm_one]
    rw [Complex.norm_natCast_cpow_of_pos hp.pos,
      show (-a - s).re = -(1 + 1 / 1024 : ℝ) by simp [a, s]; norm_num,
      Real.rpow_neg (by positivity)] at hn
    have hlt : ((p : ℝ) ^ (1 + 1 / 1024 : ℝ))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (calc (1 : ℝ) < (p : ℝ) := by linarith
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (1 + 1 / 1024 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    linarith
  dsimp only [aqTerm]
  split_ifs with h
  · rw [Aq_local_factor_eq _ _ hne, div_eq_mul_inv]
  · exact False.elim (h ⟨hp, hp13⟩)

lemma sqrt3_ball :
    InBall ((Real.sqrt 3 : ℝ) : ℂ) (mkC (346411 / 200000) 0) (1 / 200000) := by
  have hlo : (173205 / 100000 : ℝ) ≤ Real.sqrt 3 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : Real.sqrt 3 ≤ 173206 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [show mkC (346411 / 200000) 0 = (((173205 / 100000 + 173206 / 100000) / 2 : ℝ) : ℂ) by
    simp [mkC]; norm_num]
  exact InBall_ofReal ⟨hlo, hhi⟩ rfl (by norm_num)

def cωZ (m : Fin 12) : ℤ × ℤ :=
  match m.1 with
  | 0 => (400000, 0)
  | 1 => (346411, 200000)
  | 2 => (200000, 346411)
  | 3 => (0, 400000)
  | 4 => (-200000, 346411)
  | 5 => (-346411, 200000)
  | 6 => (-400000, 0)
  | 7 => (-346411, -200000)
  | 8 => (-200000, -346411)
  | 9 => (0, -400000)
  | 10 => (200000, -346411)
  | _ => (346411, -200000)

noncomputable def mkCZ (sc : ℝ) (p : ℤ × ℤ) : ℂ :=
  mkC ((p.1 : ℝ) / sc) ((p.2 : ℝ) / sc)

lemma ω12_ball (m : Fin 12) :
    InBall (ω12 ^ m.1) (mkCZ 400000 (cωZ m)) (1 / 200000) := by
  have hs3 : ‖((Real.sqrt 3 : ℝ) : ℂ) - ((346411 / 200000 : ℝ) : ℂ)‖ ≤ 1 / 200000 := by
    simpa [InBall, mkC] using sqrt3_ball
  have hω4 : ω12 ^ 4 = -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, ω12_cube]; unfold ω12; push_cast; ring_nf
    simp [Complex.I_sq]; ring
  have hω5 : ω12 ^ 5 = -((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, ω12_cube, ω12_sq]; push_cast; ring_nf
    simp [Complex.I_sq]; ring
  have hω6 : ω12 ^ 6 = -1 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, ω12_cube]; norm_num [Complex.I_sq]
  have hω7 : ω12 ^ 7 = -ω12 := by rw [show (7 : ℕ) = 6 + 1 by rfl, pow_add, hω6]; ring
  have hω8 : ω12 ^ 8 = -(ω12 ^ 2) := by rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, hω6]; ring
  have hω9 : ω12 ^ 9 = -Complex.I := by
    rw [show (9 : ℕ) = 6 + 3 by rfl, pow_add, hω6, ω12_cube]; ring
  have hω10 : ω12 ^ 10 = -(ω12 ^ 4) := by rw [show (10 : ℕ) = 6 + 4 by rfl, pow_add, hω6]; ring
  have hω11 : ω12 ^ 11 = -(ω12 ^ 5) := by rw [show (11 : ℕ) = 6 + 5 by rfl, pow_add, hω6]; ring
  have hhalf : ‖(((Real.sqrt 3 - 346411 / 200000 : ℝ) / 2 : ℝ) : ℂ)‖ ≤ 1 / 200000 := by
    have h1 : ‖((Real.sqrt 3 - 346411 / 200000 : ℝ) : ℂ)‖ ≤ 1 / 200000 := by
      simpa using hs3
    rw [Complex.norm_real, Real.norm_eq_abs] at h1 ⊢
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hhalfI : ‖(((Real.sqrt 3 - 346411 / 200000 : ℝ) / 2 : ℝ) : ℂ) * Complex.I‖ ≤ 1 / 200000 := by
    rw [norm_mul, Complex.norm_I, mul_one]; exact hhalf
  fin_cases m <;> simp only [cωZ, mkCZ, InBall, mkC]
  · norm_num
  · refine le_trans (le_of_eq (congrArg norm ?_)) hhalf
    unfold ω12; push_cast; ring
  · refine le_trans (le_of_eq (congrArg norm ?_)) hhalfI
    rw [ω12_sq]; push_cast; ring
  · rw [pow_three, ← pow_three ω12, ω12_cube]; norm_num
  · refine le_trans (le_of_eq (congrArg norm ?_)) hhalfI
    rw [hω4]; push_cast; ring
  · rw [← norm_neg]
    refine le_trans (le_of_eq (congrArg norm ?_)) hhalf
    rw [hω5]; push_cast; ring
  · rw [hω6]; norm_num
  · rw [← norm_neg]
    refine le_trans (le_of_eq (congrArg norm ?_)) hhalf
    rw [hω7]; unfold ω12; push_cast; ring
  · rw [← norm_neg]
    refine le_trans (le_of_eq (congrArg norm ?_)) hhalfI
    rw [hω8, ω12_sq]; push_cast; ring
  · rw [hω9]; norm_num
  · rw [← norm_neg]
    refine le_trans (le_of_eq (congrArg norm ?_)) hhalfI
    rw [hω10, hω4]; push_cast; ring
  · refine le_trans (le_of_eq (congrArg norm ?_)) hhalf
    rw [hω11, hω5]; push_cast; ring

def cχZ (k : Fin 12) (j : ℕ) : ℤ × ℤ :=
  if j % 13 = 0 then (0, 0) else cωZ ⟨(k.1 * dlog13 (j % 13)) % 12, Nat.mod_lt _ (by norm_num)⟩

def zAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def zSub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)
def zMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def zScale (c : ℤ) (a : ℤ × ℤ) : ℤ × ℤ := (c * a.1, c * a.2)

lemma mkCZ_add (sc : ℝ) (a b : ℤ × ℤ) :
    mkCZ sc (zAdd a b) = mkCZ sc a + mkCZ sc b := by
  dsimp [mkCZ, zAdd, mkC]; push_cast; ring

lemma mkCZ_sub (sc : ℝ) (a b : ℤ × ℤ) :
    mkCZ sc (zSub a b) = mkCZ sc a - mkCZ sc b := by
  dsimp [mkCZ, zSub, mkC]; push_cast; ring

lemma mkCZ_mul (s1 s2 : ℝ) (a b : ℤ × ℤ) :
    mkCZ (s1 * s2) (zMul a b) = mkCZ s1 a * mkCZ s2 b := by
  dsimp [mkCZ, zMul]
  push_cast
  rw [mkC_mul]
  congr 1 <;> ring

lemma mkCZ_scale13 (sc : ℝ) (a : ℤ × ℤ) :
    mkCZ (13 * sc) (zScale 13 a) = mkCZ sc a := by
  simp only [mkCZ, zScale, Int.cast_mul, Int.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (13 : ℝ) ≠ 0)]

lemma χ13_ball (k : Fin 12) (j : ℕ) :
    InBall (χ13 k (j : ZMod 13)) (mkCZ 400000 (cχZ k j)) (1 / 200000) := by
  have hj_mod : (j : ZMod 13) = ((j % 13 : ℕ) : ZMod 13) := by
    have h := (Nat.div_add_mod j 13).symm
    conv_lhs => rw [h]
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hval_mod : (j : ZMod 13).val = j % 13 := @ZMod.val_natCast 13 j
  by_cases hj : j % 13 = 0
  · have hz : (j : ZMod 13) = 0 := by rw [hj_mod, hj, Nat.cast_zero]
    simp [χ13, cχZ, mkCZ, hj, hz, InBall, mkC]
  · have hnz : (j : ZMod 13) ≠ 0 := by
      intro h; exact hj (by rw [← hval_mod, h, ZMod.val_zero])
    rw [χ13_apply_ne_zero k hnz, hval_mod, ω12_pow_mod]
    simp only [cχZ, hj, ↓reduceIte]
    exact ω12_ball ⟨(k.1 * dlog13 (j % 13)) % 12, Nat.mod_lt _ (by norm_num)⟩

lemma χ13_norm_le_one (k : Fin 12) (j : ℕ) : ‖χ13 k (j : ZMod 13)‖ ≤ 1 := by
  have hω : ‖ω12‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : ω12.re = Real.sqrt 3 / 2 := by simp [ω12]
    have him : ω12.im = 1 / 2 := by simp [ω12]
    rw [hre, him]
    have hsq : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) + 1 / 2 * (1 / 2) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hsq, Real.sqrt_one]
  by_cases hj : (j : ZMod 13) = 0
  · simp [χ13, hj]
  · rw [χ13_apply_ne_zero k hj, norm_pow, hω, one_pow]

def sumZ1 (f : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | m + 1 => zAdd (sumZ1 f m) (f (m + 1))

lemma sumZ1_eq (sc : ℝ) (f : ℕ → ℤ × ℤ) (m : ℕ) :
    mkCZ sc (sumZ1 f m) = ∑ j ∈ Finset.Icc (1 : ℕ) m, mkCZ sc (f j) := by
  induction m with
  | zero => simp [sumZ1, mkCZ, mkC]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), sumZ1, mkCZ_add, ih]

def sumZ0 (f : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | m + 1 => zAdd (sumZ0 f m) (f m)

lemma sumZ0_eq (sc : ℝ) (f : ℕ → ℤ × ℤ) (m : ℕ) :
    mkCZ sc (sumZ0 f m) = ∑ j ∈ Finset.range m, mkCZ sc (f j) := by
  induction m with
  | zero => simp [sumZ0, mkCZ, mkC]
  | succ m ih =>
    rw [Finset.sum_range_succ, sumZ0, mkCZ_add, ih]

def SχZ (k : Fin 12) (m : ℕ) : ℤ × ℤ := sumZ1 (cχZ k) m

lemma SχZ_eq (k : Fin 12) (m : ℕ) :
    mkCZ 400000 (SχZ k m) = ∑ j ∈ Finset.Icc (1 : ℕ) m, mkCZ 400000 (cχZ k j) :=
  sumZ1_eq 400000 _ m

def CχZ (k : Fin 12) : ℤ × ℤ := sumZ0 (SχZ k) 13

lemma CχZ_eq (k : Fin 12) :
    mkCZ 5200000 (CχZ k) = (∑ r ∈ Finset.range 13, mkCZ 400000 (SχZ k r)) / (13 : ℂ) := by
  dsimp [CχZ]
  rw [← sumZ0_eq 400000 (SχZ k) 13]
  dsimp only [mkCZ, mkC]
  push_cast
  ring

def TχZ (k : Fin 12) (n : ℕ) : ℤ × ℤ :=
  sumZ1 (fun m => zSub (zScale 13 (SχZ k m)) (CχZ k)) n

lemma TχZ_eq (k : Fin 12) (n : ℕ) :
    mkCZ 5200000 (TχZ k n) =
      ∑ m ∈ Finset.Icc (1 : ℕ) n, (mkCZ 400000 (SχZ k m) - mkCZ 5200000 (CχZ k)) := by
  rw [TχZ, sumZ1_eq 5200000]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mkCZ_sub, show (5200000 : ℝ) = 13 * 400000 by norm_num, mkCZ_scale13]

lemma MT_le_5_of_int (k : Fin 12)
    (hZ : ∀ n : Fin 14, (TχZ k n.1).1 ^ 2 + (TχZ k n.1).2 ^ 2 ≤ 25948000 ^ 2) :
    ∀ n ∈ Finset.Icc (1 : ℕ) 13,
      ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 k (j : ZMod 13) -
        ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 := by
  intro n hn
  have hn13 : n ≤ 13 := (Finset.mem_Icc.mp hn).2
  have hn14 : n < 14 := by omega
  have hS_err : ∀ m : ℕ, m ≤ 13 →
      ‖∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 k (j : ZMod 13) - mkCZ 400000 (SχZ k m)‖ ≤
        13 / 200000 := fun m hm => by
    rw [SχZ_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Icc (1 : ℕ) m, (χ13 k (j : ZMod 13) - mkCZ 400000 (cχZ k j))‖
        ≤ ∑ j ∈ Finset.Icc (1 : ℕ) m, ‖χ13 k (j : ZMod 13) - mkCZ 400000 (cχZ k j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Icc (1 : ℕ) m, (1 / 200000 : ℝ) := Finset.sum_le_sum fun j _ => χ13_ball k j
      _ = (m : ℝ) * (1 / 200000) := by simp [Nat.card_Icc]
      _ ≤ 13 / 200000 := by
          have hmR : (m : ℝ) ≤ 13 := by exact_mod_cast hm
          linarith
  have hC_err : ‖(∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)) / (13 : ℂ) -
      mkCZ 5200000 (CχZ k)‖ ≤ 13 / 200000 := by
    rw [CχZ_eq, ← sub_div, norm_div, show ‖(13 : ℂ)‖ = 13 by norm_num, ← Finset.sum_sub_distrib]
    have hnum : ‖∑ r ∈ Finset.range 13, (∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13) -
        mkCZ 400000 (SχZ k r))‖ ≤ 13 * (13 / 200000) := by
      calc ‖∑ r ∈ Finset.range 13, _‖ ≤ ∑ r ∈ Finset.range 13, ‖∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13) -
          mkCZ 400000 (SχZ k r)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range 13, (13 / 200000 : ℝ) := Finset.sum_le_sum fun r hr =>
            hS_err r (by have := Finset.mem_range.mp hr; omega)
        _ = 13 * (13 / 200000) := by simp
    linarith
  have hT_err : ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 k (j : ZMod 13) -
      ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)) / (13 : ℂ))) -
      mkCZ 5200000 (TχZ k n)‖ ≤ 1 / 500 := by
    rw [TχZ_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ m ∈ Finset.Icc (1 : ℕ) n, _‖
        ≤ ∑ m ∈ Finset.Icc (1 : ℕ) n, ‖(∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 k (j : ZMod 13) -
            mkCZ 400000 (SχZ k m)) -
            ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)) / (13 : ℂ) -
              mkCZ 5200000 (CχZ k))‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
          congr 1; ring
      _ ≤ ∑ _ ∈ Finset.Icc (1 : ℕ) n, ((13 / 200000 : ℝ) + 13 / 200000) := Finset.sum_le_sum fun m hm => by
          have hm13 : m ≤ 13 := (Finset.mem_Icc.mp hm).2.trans hn13
          exact (norm_sub_le _ _).trans (add_le_add (hS_err m hm13) hC_err)
      _ = (n : ℝ) * (26 / 200000) := by simp [Nat.card_Icc]; ring
      _ ≤ 13 * (26 / 200000) := by
          have hnR : (n : ℝ) ≤ 13 := by exact_mod_cast hn13
          linarith
      _ ≤ 1 / 500 := by norm_num
  have hZr : (((TχZ k n).1 : ℝ) / 5200000) * (((TχZ k n).1 : ℝ) / 5200000) +
      (((TχZ k n).2 : ℝ) / 5200000) * (((TχZ k n).2 : ℝ) / 5200000) ≤ (499 / 100 : ℝ) ^ 2 := by
    have hz1 : ((TχZ k n).1 : ℝ) ^ 2 + ((TχZ k n).2 : ℝ) ^ 2 ≤ (25948000 : ℝ) ^ 2 := by
      exact_mod_cast hZ ⟨n, hn14⟩
    nlinarith
  exact mkC_norm_le (by simpa [InBall, mkCZ] using hT_err) (by norm_num) hZr (by norm_num)

def χ6Z (j : ℕ) : ℤ :=
  if j % 13 = 0 then 0 else if dlog13 (j % 13) % 2 = 0 then 1 else -1

lemma χ13_6_eq (j : ℕ) : χ13 ⟨6, by norm_num⟩ (j : ZMod 13) = ((χ6Z j : ℝ) : ℂ) := by
  have hj_mod : (j : ZMod 13) = ((j % 13 : ℕ) : ZMod 13) := by
    have h := (Nat.div_add_mod j 13).symm
    conv_lhs => rw [h]
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hval_mod : (j : ZMod 13).val = j % 13 := @ZMod.val_natCast 13 j
  have hω6 : ω12 ^ 6 = -1 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, ω12_cube]; norm_num [Complex.I_sq]
  by_cases hj : j % 13 = 0
  · have hz : (j : ZMod 13) = 0 := by rw [hj_mod, hj, Nat.cast_zero]
    simp [χ13, χ6Z, hj, hz]
  · have hnz : (j : ZMod 13) ≠ 0 := fun h => hj (by rw [← hval_mod, h, ZMod.val_zero])
    rw [χ13_apply_ne_zero ⟨6, by norm_num⟩ hnz, hval_mod]
    dsimp [χ6Z]; simp only [hj, ↓reduceIte]
    rw [show 6 * dlog13 (j % 13) = 6 * dlog13 (j % 13) by rfl, pow_mul, hω6]
    rcases Nat.mod_two_eq_zero_or_one (dlog13 (j % 13)) with hev | hod
    · rw [show dlog13 (j % 13) = 2 * (dlog13 (j % 13) / 2) by omega, pow_mul]; simp
    · rw [show dlog13 (j % 13) = 2 * (dlog13 (j % 13) / 2) + 1 by omega, pow_add, pow_mul]; simp

def sum6Z1 : ℕ → ℤ
  | 0 => 0
  | m + 1 => sum6Z1 m + χ6Z (m + 1)

lemma sum6Z1_eq (m : ℕ) : ((sum6Z1 m : ℝ) : ℂ) = ∑ j ∈ Finset.Icc (1 : ℕ) m, ((χ6Z j : ℝ) : ℂ) := by
  induction m with
  | zero => simp [sum6Z1]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih, sum6Z1]
    push_cast; ring

def sum6Z0 : ℕ → ℤ
  | 0 => 0
  | m + 1 => sum6Z0 m + sum6Z1 m

lemma sum6Z0_eq (m : ℕ) : ((sum6Z0 m : ℝ) : ℂ) = ∑ r ∈ Finset.range m, ((sum6Z1 r : ℝ) : ℂ) := by
  induction m with
  | zero => simp [sum6Z0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, sum6Z0]
    push_cast; ring

def T6Z (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => T6Z c m + (13 * sum6Z1 (m + 1) - c)

lemma T6Z_eq (c : ℤ) (n : ℕ) :
    ((T6Z c n : ℝ) : ℂ) / 13 =
      ∑ m ∈ Finset.Icc (1 : ℕ) n, (((sum6Z1 m : ℝ) : ℂ) - ((c : ℝ) : ℂ) / 13) := by
  induction n with
  | zero => simp [T6Z]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih, T6Z]
    push_cast; ring

lemma MT_le_5_k6 :
    ∀ n ∈ Finset.Icc (1 : ℕ) 13,
      ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨6, by norm_num⟩ (j : ZMod 13) -
        ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨6, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 := by
  have hZ : ∀ k : Fin 14, -65 ≤ T6Z (sum6Z0 13) k.1 ∧ T6Z (sum6Z0 13) k.1 ≤ 65 := by decide
  intro n hn
  have hn14 : n < 14 := by have := (Finset.mem_Icc.mp hn).2; omega
  have heq : ∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨6, by norm_num⟩ (j : ZMod 13) -
      ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨6, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ))) =
      (((T6Z (sum6Z0 13) n : ℝ) / 13 : ℝ) : ℂ) := by
    simp only [χ13_6_eq, ← sum6Z1_eq, ← sum6Z0_eq, ← T6Z_eq]
    push_cast
    rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 13)]
  have h1 : |((T6Z (sum6Z0 13) n : ℝ))| ≤ 65 := by
    exact_mod_cast abs_le.mpr (hZ ⟨n, hn14⟩)
  linarith

def LχZ (k : Fin 12) (cz : ℕ → ℤ × ℤ) : ℤ × ℤ :=
  zAdd (zScale 13 (sumZ1 (fun n => zMul (cχZ k n) (cz n)) 13)) (zMul (CχZ k) (cz 14))

lemma LχZ_eq (k : Fin 12) (cz : ℕ → ℤ × ℤ) :
    mkCZ 52000000000 (LχZ k cz) =
      (∑ n ∈ Finset.Icc (1 : ℕ) 13, mkCZ 400000 (cχZ k n) * mkCZ 10000 (cz n)) +
        mkCZ 5200000 (CχZ k) * mkCZ 10000 (cz 14) := by
  dsimp [LχZ]
  rw [mkCZ_add]
  congr 1
  · rw [show (52000000000 : ℝ) = 13 * 4000000000 by norm_num, mkCZ_scale13, sumZ1_eq 4000000000]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (4000000000 : ℝ) = 400000 * 10000 by norm_num, mkCZ_mul]
  · rw [show (52000000000 : ℝ) = 5200000 * 10000 by norm_num, mkCZ_mul]

lemma mod13_LFunction_ball (k : Fin 12) (hk : k ≠ 0)
    (hT : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 k (j : ZMod 13) -
      ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5)
    (z : ℂ) (hz : 0 < z.re)
    (M_abel : ℝ) (hAbel : 5 * ‖z * (z + 1)‖ / (z.re + 1) * (14 : ℝ) ^ (-z.re - 1) ≤ M_abel)
    (cz : ℕ → ℤ × ℤ) (rz : ℝ)
    (hz_ball : ∀ n ∈ Finset.Icc (1 : ℕ) 14,
      InBall ((n : ℂ) ^ (-z)) (mkCZ 10000 (cz n)) rz)
    (hcz_bd : ∀ n : Fin 15, (cz n.1).1 ^ 2 + (cz n.1).2 ^ 2 ≤ 10000 ^ 2)
    (cL : ℤ × ℤ) (hcL : LχZ k cz = cL)
    (err_tot : ℝ) (herr : M_abel + 19 * rz + 19 / 200000 ≤ err_tot) :
    InBall ((χ13 k).LFunction z) (mkCZ 52000000000 cL) err_tot := by
  have hχ_ne1 : χ13 k ≠ 1 := by
    intro h
    have heq := congrArg (fun χ : DirichletCharacter ℂ 13 => χ) h
    rw [← χ13_zero_eq_one] at heq
    exact hk (χ13_inj heq)
  have hsum_zero : ∑ r ∈ Finset.Icc (1 : ℕ) 13, χ13 k (r : ZMod 13) = 0 := χ13_ortho_sum k hk
  have hAb := (mod13_LFunction_abel2 (χ13 k) hχ_ne1 5 (by norm_num) hT hsum_zero z hz).trans hAbel
  let C_exact : ℂ := (∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)) / (13 : ℂ)
  have hC_norm : ‖C_exact‖ ≤ 6 := by
    dsimp [C_exact]
    rw [norm_div, show ‖(13 : ℂ)‖ = 13 by norm_num]
    have hS_le : ∀ r : ℕ, ‖∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)‖ ≤ (r : ℝ) := fun r =>
      (norm_sum_le _ _).trans (by
        calc ∑ _ ∈ Finset.Icc (1 : ℕ) r, ‖χ13 k (_ : ZMod 13)‖
            ≤ ∑ _ ∈ Finset.Icc (1 : ℕ) r, (1 : ℝ) := Finset.sum_le_sum fun j _ => χ13_norm_le_one k j
          _ = (r : ℝ) := by simp [Nat.card_Icc])
    have hsum_le : ‖∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)‖ ≤ 78 := by
      calc ‖∑ r ∈ Finset.range 13, _‖
          ≤ ∑ r ∈ Finset.range 13, ‖∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13)‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range 13, (r : ℝ) := Finset.sum_le_sum fun r _ => hS_le r
        _ = 78 := by norm_num [Finset.sum_range_succ]
    linarith
  have hC_err : ‖C_exact - mkCZ 5200000 (CχZ k)‖ ≤ 6 / 200000 := by
    dsimp [C_exact]
    rw [CχZ_eq, ← sub_div, norm_div, show ‖(13 : ℂ)‖ = 13 by norm_num, ← Finset.sum_sub_distrib]
    have hS_err : ∀ r : ℕ, ‖∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13) -
        mkCZ 400000 (SχZ k r)‖ ≤ (r : ℝ) / 200000 := fun r => by
      rw [SχZ_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ j ∈ Finset.Icc (1 : ℕ) r, _‖
          ≤ ∑ j ∈ Finset.Icc (1 : ℕ) r, ‖χ13 k (j : ZMod 13) - mkCZ 400000 (cχZ k j)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.Icc (1 : ℕ) r, (1 / 200000 : ℝ) := Finset.sum_le_sum fun j _ => χ13_ball k j
        _ = (r : ℝ) / 200000 := by simp [Nat.card_Icc]; ring
    have hnum : ‖∑ r ∈ Finset.range 13, (∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13) -
        mkCZ 400000 (SχZ k r))‖ ≤ 78 / 200000 := by
      calc ‖∑ r ∈ Finset.range 13, _‖
          ≤ ∑ r ∈ Finset.range 13, ‖∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 k (j : ZMod 13) -
              mkCZ 400000 (SχZ k r)‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range 13, ((r : ℝ) / 200000) := Finset.sum_le_sum fun r _ => hS_err r
        _ = 78 / 200000 := by norm_num [Finset.sum_range_succ]
    linarith
  have hcz_norm : ∀ n ∈ Finset.Icc (1 : ℕ) 14, ‖mkCZ 10000 (cz n)‖ ≤ 1 := fun n hn => by
    have hn15 : n < 15 := by have := (Finset.mem_Icc.mp hn).2; omega
    have hq : ((cz n).1 : ℝ) ^ 2 + ((cz n).2 : ℝ) ^ 2 ≤ (10000 : ℝ) ^ 2 := by
      exact_mod_cast hcz_bd ⟨n, hn15⟩
    have hq2 : (((cz n).1 : ℝ) / 10000) * (((cz n).1 : ℝ) / 10000) +
        (((cz n).2 : ℝ) / 10000) * (((cz n).2 : ℝ) / 10000) ≤ 1 ^ 2 := by nlinarith
    rw [mkCZ, Complex.norm_def, normSq_mkC]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hq2⟩
  have hterm_err : ∀ n ∈ Finset.Icc (1 : ℕ) 13,
      ‖χ13 k (n : ZMod 13) / (n : ℂ) ^ z - mkCZ 400000 (cχZ k n) * mkCZ 10000 (cz n)‖ ≤
        rz + 1 / 200000 := fun n hn => by
    have hn14 : n ∈ Finset.Icc (1 : ℕ) 14 := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by
      have := (Finset.mem_Icc.mp hn).2; omega⟩
    have hdiv : χ13 k (n : ZMod 13) / (n : ℂ) ^ z = χ13 k (n : ZMod 13) * (n : ℂ) ^ (-z) := by
      rw [div_eq_mul_inv, Complex.cpow_neg]
    rw [hdiv]
    have hsplit : χ13 k (n : ZMod 13) * (n : ℂ) ^ (-z) -
          mkCZ 400000 (cχZ k n) * mkCZ 10000 (cz n) =
        χ13 k (n : ZMod 13) * ((n : ℂ) ^ (-z) - mkCZ 10000 (cz n)) +
          (χ13 k (n : ZMod 13) - mkCZ 400000 (cχZ k n)) * mkCZ 10000 (cz n) := by ring
    rw [hsplit]
    calc ‖χ13 k (n : ZMod 13) * ((n : ℂ) ^ (-z) - mkCZ 10000 (cz n)) +
          (χ13 k (n : ZMod 13) - mkCZ 400000 (cχZ k n)) * mkCZ 10000 (cz n)‖
        ≤ ‖χ13 k (n : ZMod 13)‖ * ‖(n : ℂ) ^ (-z) - mkCZ 10000 (cz n)‖ +
          ‖χ13 k (n : ZMod 13) - mkCZ 400000 (cχZ k n)‖ * ‖mkCZ 10000 (cz n)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ 1 * rz + (1 / 200000) * 1 := add_le_add
          (mul_le_mul (χ13_norm_le_one k n) (hz_ball n hn14) (norm_nonneg _) zero_le_one)
          (mul_le_mul (χ13_ball k n) (hcz_norm n hn14) (norm_nonneg _) (by norm_num))
      _ = rz + 1 / 200000 := by ring
  have h14_err : ‖C_exact / (14 : ℂ) ^ z - mkCZ 5200000 (CχZ k) * mkCZ 10000 (cz 14)‖ ≤
      6 * rz + 6 / 200000 := by
    have hdiv : C_exact / (14 : ℂ) ^ z = C_exact * (14 : ℂ) ^ (-z) := by
      rw [div_eq_mul_inv, Complex.cpow_neg]
    rw [hdiv]
    have hsplit : C_exact * (14 : ℂ) ^ (-z) - mkCZ 5200000 (CχZ k) * mkCZ 10000 (cz 14) =
        C_exact * ((14 : ℂ) ^ (-z) - mkCZ 10000 (cz 14)) +
          (C_exact - mkCZ 5200000 (CχZ k)) * mkCZ 10000 (cz 14) := by ring
    rw [hsplit]
    have h14_ball := hz_ball 14 (by norm_num)
    have h14_norm := hcz_norm 14 (by norm_num)
    calc ‖C_exact * ((14 : ℂ) ^ (-z) - mkCZ 10000 (cz 14)) +
          (C_exact - mkCZ 5200000 (CχZ k)) * mkCZ 10000 (cz 14)‖
        ≤ ‖C_exact‖ * ‖(14 : ℂ) ^ (-z) - mkCZ 10000 (cz 14)‖ +
          ‖C_exact - mkCZ 5200000 (CχZ k)‖ * ‖mkCZ 10000 (cz 14)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ 6 * rz + (6 / 200000) * 1 := add_le_add
          (mul_le_mul hC_norm h14_ball (norm_nonneg _) (by norm_num))
          (mul_le_mul hC_err h14_norm (norm_nonneg _) (by norm_num))
      _ = 6 * rz + 6 / 200000 := by ring
  have hsum_err : ‖((∑ n ∈ Finset.Icc (1 : ℕ) 13, χ13 k (n : ZMod 13) / (n : ℂ) ^ z) + C_exact / (14 : ℂ) ^ z) -
      mkCZ 52000000000 cL‖ ≤ 19 * rz + 19 / 200000 := by
    rw [← hcL, LχZ_eq]
    calc ‖((∑ n ∈ Finset.Icc (1 : ℕ) 13, χ13 k (n : ZMod 13) / (n : ℂ) ^ z) + C_exact / (14 : ℂ) ^ z) -
          ((∑ n ∈ Finset.Icc (1 : ℕ) 13, mkCZ 400000 (cχZ k n) * mkCZ 10000 (cz n)) +
            mkCZ 5200000 (CχZ k) * mkCZ 10000 (cz 14))‖
        = ‖(∑ n ∈ Finset.Icc (1 : ℕ) 13, (χ13 k (n : ZMod 13) / (n : ℂ) ^ z -
            mkCZ 400000 (cχZ k n) * mkCZ 10000 (cz n))) +
            (C_exact / (14 : ℂ) ^ z - mkCZ 5200000 (CχZ k) * mkCZ 10000 (cz 14))‖ := by
          rw [Finset.sum_sub_distrib]; congr 1; ring
      _ ≤ ‖∑ n ∈ Finset.Icc (1 : ℕ) 13, (χ13 k (n : ZMod 13) / (n : ℂ) ^ z -
            mkCZ 400000 (cχZ k n) * mkCZ 10000 (cz n))‖ +
            ‖C_exact / (14 : ℂ) ^ z - mkCZ 5200000 (CχZ k) * mkCZ 10000 (cz 14)‖ := norm_add_le _ _
      _ ≤ (∑ _ ∈ Finset.Icc (1 : ℕ) 13, (rz + 1 / 200000)) + (6 * rz + 6 / 200000) :=
          (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_err)) h14_err)
      _ = 19 * rz + 19 / 200000 := by simp [Nat.card_Icc]; ring
  calc ‖(χ13 k).LFunction z - mkCZ 52000000000 cL‖
      = ‖((χ13 k).LFunction z - ((∑ n ∈ Finset.Icc (1 : ℕ) 13, χ13 k (n : ZMod 13) / (n : ℂ) ^ z) +
          C_exact / (14 : ℂ) ^ z)) +
          (((∑ n ∈ Finset.Icc (1 : ℕ) 13, χ13 k (n : ZMod 13) / (n : ℂ) ^ z) + C_exact / (14 : ℂ) ^ z) -
            mkCZ 52000000000 cL)‖ := by ring_nf
    _ ≤ ‖(χ13 k).LFunction z - ((∑ n ∈ Finset.Icc (1 : ℕ) 13, χ13 k (n : ZMod 13) / (n : ℂ) ^ z) +
          C_exact / (14 : ℂ) ^ z)‖ +
        ‖((∑ n ∈ Finset.Icc (1 : ℕ) 13, χ13 k (n : ZMod 13) / (n : ℂ) ^ z) + C_exact / (14 : ℂ) ^ z) -
          mkCZ 52000000000 cL‖ := norm_add_le _ _
    _ ≤ M_abel + (19 * rz + 19 / 200000) := add_le_add hAb hsum_err
    _ ≤ err_tot := by linarith [herr]


end Conjectures.Goldbach.AlpogeQ13
