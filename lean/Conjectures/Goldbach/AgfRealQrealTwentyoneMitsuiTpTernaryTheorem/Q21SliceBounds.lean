import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Arithmetic
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Torus
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Shared
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Vaughan
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Spacing
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.QGold5Spacing

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui

open scoped BigOperators Classical
open Complex Real Filter
open QGold5Mitsui (e1 e1_add norm_e1 distToInt majorUnion geomCap geomCap_nonneg
  norm_sum_Icc_e1_le finset_int_eq_Icc_of_convex norm_sum_Icc_abel_tv tv_unimodal_le
  vinogradov_1d_spacing vinogradov_2d_crt_spacing minor_arc_dirichlet)

noncomputable def freq1 (t1 t2 : ℝ) (w : Q21) : ℝ :=
  t1 * (w.re : ℝ) + t2 * (w.im : ℝ)

noncomputable def freq2 (t1 t2 : ℝ) (w : Q21) : ℝ :=
  5 * t1 * (w.im : ℝ) + t2 * ((w.re : ℝ) + (w.im : ℝ))

lemma e2_mul_eq (t1 t2 : ℝ) (w y : Q21) :
    e2 t1 t2 (w * y) = e1 (freq1 t1 t2 w * (y.re : ℝ)) * e1 (freq2 t1 t2 w * (y.im : ℝ)) := by
  unfold e2 freq1 freq2
  rw [← e1_add]
  congr 1
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat, one_mul]
  ring

def IsMixed (y : Q21) : Prop := 0 < y.im ∧ y.norm < 0

lemma isMixed_iff_emb (y : Q21) : IsMixed y ↔ 0 < emb1 y ∧ emb2 y < 0 := by
  have hs := emb1_sub_emb2 y
  have hp := emb1_mul_emb2 y
  have h3 := sqrt21_pos
  constructor
  · rintro ⟨him, hnm⟩
    have him' : (0 : ℝ) < (y.im : ℝ) := by exact_mod_cast him
    have hnm' : (y.norm : ℝ) < 0 := by exact_mod_cast hnm
    have hgt : emb2 y < emb1 y := by nlinarith [mul_pos him' h3]
    constructor
    · by_contra h
      rw [not_lt] at h
      nlinarith [mul_nonneg (neg_nonneg.mpr h) (neg_nonneg.mpr (hgt.le.trans h))]
    · by_contra h
      rw [not_lt] at h
      nlinarith [mul_nonneg (h.trans hgt.le) h]
  · rintro ⟨h1, h2⟩
    constructor
    · have him : (0 : ℝ) < (y.im : ℝ) := by
        by_contra h
        rw [not_lt] at h
        nlinarith [mul_nonneg (neg_nonneg.mpr h) h3.le]
      exact_mod_cast him
    · have hn : (y.norm : ℝ) < 0 := by rw [← hp]; exact mul_neg_of_pos_of_neg h1 h2
      exact_mod_cast hn

lemma IsMixed.emb1_pos {y : Q21} (h : IsMixed y) : 0 < emb1 y := ((isMixed_iff_emb y).mp h).1

lemma IsMixed.emb2_neg {y : Q21} (h : IsMixed y) : emb2 y < 0 := ((isMixed_iff_emb y).mp h).2

lemma IsMixed.norm_neg {y : Q21} (h : IsMixed y) : y.norm < 0 := h.2

lemma IsMixed.ne_zero {y : Q21} (h : IsMixed y) : y ≠ 0 := by
  intro hy
  have h1 := h.emb1_pos
  rw [hy] at h1
  simp [emb1] at h1

lemma IsMixed.not_isTP {y : Q21} (h : IsMixed y) : ¬ IsTP y := fun htp =>
  lt_asymm h.2 htp.2

lemma isTP_mk_iff {a b : ℤ} : IsTP (⟨a, b⟩ : Q21) ↔ 0 < 2 * a + b ∧ 0 < a ^ 2 + a*b - 5 * b ^ 2 := by
  unfold IsTP
  rw [q21_norm_def]

lemma isMixed_mk_iff {a b : ℤ} : IsMixed (⟨a, b⟩ : Q21) ↔ 0 < b ∧ a ^ 2 + a*b - 5 * b ^ 2 < 0 := by
  unfold IsMixed
  rw [q21_norm_def]

lemma qnorm_cast_of_isTP {a b : ℤ} (h : IsTP (⟨a, b⟩ : Q21)) :
    ((qnorm (⟨a, b⟩ : Q21) : ℕ) : ℤ) = a ^ 2 + a*b - 5 * b ^ 2 := by
  rw [qnorm, Int.natAbs_of_nonneg h.2.le, q21_norm_def]

lemma qnorm_cast_of_isMixed {a b : ℤ} (h : IsMixed (⟨a, b⟩ : Q21)) :
    ((qnorm (⟨a, b⟩ : Q21) : ℕ) : ℤ) = 5 * b ^ 2 - a ^ 2 - a*b := by
  rw [qnorm, Int.ofNat_natAbs_of_nonpos h.2.le, q21_norm_def]
  show -(a ^ 2 + a*b - 5 * b ^ 2) = 5 * b ^ 2 - a ^ 2 - a*b
  ring

lemma ne_zero_of_mul_mem_primeBox {z d y : Q21} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hdy : d * y ∈ primeBox z) : y ≠ 0 :=
  right_ne_zero_of_mul (isTP_of_mem_primeBox hz hN hdy).ne_zero

lemma sign_of_mul_mem_primeBox {z d y : Q21} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsRep d) (hdy : d * y ∈ primeBox z) :
    0 < emb1 y ∧ ((0 < d.norm → IsTP y) ∧ (d.norm < 0 → IsMixed y)) := by
  have htp := isTP_of_mem_primeBox hz hN hdy
  have h1 : 0 < emb1 d * emb1 y := by rw [← emb1_mul]; exact htp.emb1_pos
  have h2 : 0 < emb2 d * emb2 y := by rw [← emb2_mul]; exact htp.emb2_pos
  have hd1 := hd.emb1_pos
  have hy1 : 0 < emb1 y := pos_of_mul_pos_right h1 hd1.le
  have hprod : emb1 d * emb2 d = (d.norm : ℝ) := emb1_mul_emb2 d
  refine ⟨hy1, fun hpos => ?_, fun hneg => ?_⟩
  · have he2d : 0 < emb2 d := hd.norm_pos_iff_emb2_pos.mp hpos
    rw [isTP_iff_emb]
    exact ⟨hy1, pos_of_mul_pos_right h2 he2d.le⟩
  · have hnr : (d.norm : ℝ) < 0 := by exact_mod_cast hneg
    have he2d : emb2 d < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith [mul_nonneg hd1.le h]
    rw [isMixed_iff_emb]
    refine ⟨hy1, ?_⟩
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonneg (neg_nonneg.mpr he2d.le) h]

lemma emb_bounds_of_mul_mem_primeBox {z d y : Q21} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsRep d) (hdy : d * y ∈ primeBox z) :
    Real.sqrt (qnorm z : ℝ) / (20 * Real.sqrt (qnorm d : ℝ)) ≤ emb1 y ∧
    emb1 y ≤ (2) * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) ∧
    Real.sqrt (qnorm z : ℝ) / (100 * Real.sqrt (qnorm d : ℝ)) ≤ |emb2 y| ∧
    |emb2 y| ≤ (5 / 2) * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) := by
  have hd_pos : 0 < qnorm d := (qnorm_pos_iff d).mpr hd.ne_zero
  have hDpos : 0 < Real.sqrt (qnorm d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
  have htp := isTP_of_mem_primeBox hz hN hdy
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := emb_bounds_of_mem_primeBox hz hN hdy
  obtain ⟨hd2lo, hd2hi, hd1lo, hd1hi⟩ := hd.emb_bounds
  have habs : emb2 (d * y) = |emb2 d| * |emb2 y| := by
    rw [← abs_mul, ← emb2_mul, abs_of_pos htp.emb2_pos]
  rw [emb1_mul] at h1lo h1hi
  rw [habs] at h2lo h2hi
  have heta : etaR < 5 := etaR_lt_five
  have hy1pos : 0 < emb1 y := (sign_of_mul_mem_primeBox hz hN hd hdy).1
  have hb : 0 ≤ |emb2 y| := abs_nonneg _
  have ha : 0 ≤ |emb2 d| := abs_nonneg _
  set M : ℝ := Real.sqrt (qnorm z : ℝ)
  set D : ℝ := Real.sqrt (qnorm d : ℝ)
  set a : ℝ := |emb2 d|
  set b : ℝ := |emb2 y|
  have hDa : D < etaR * a := by
    rw [div_lt_iff₀ etaR_pos] at hd2lo
    linarith
  have hDa' : D ≤ 5 * a := by nlinarith
  have hd1' : emb1 d ≤ 5 * D := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hd1' hy1pos.le
    linarith
  · rw [le_div_iff₀ hDpos]
    have := mul_le_mul_of_nonneg_right hd1lo hy1pos.le
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hd2hi hb
    linarith
  · rw [le_div_iff₀ hDpos]
    have := mul_le_mul_of_nonneg_right hDa' hb
    linarith

lemma coord_bounds_of_mul_mem_primeBox {z d y : Q21} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsRep d) (hdy : d * y ∈ primeBox z) :
    |(y.re : ℝ)| ≤ 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) ∧
    |(y.im : ℝ)| ≤ 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) := by
  have hRpos : 0 < Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) := by
    have h1 : 0 < Real.sqrt (qnorm z : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
    have h2 : 0 < Real.sqrt (qnorm d : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (qnorm_pos_iff d).mpr hd.ne_zero)
    exact div_pos h1 h2
  obtain ⟨_, hy1hi, _, hy2hi⟩ := emb_bounds_of_mul_mem_primeBox hz hN hd hdy
  have hy1 : 0 < emb1 y := (sign_of_mul_mem_primeBox hz hN hd hdy).1
  set R : ℝ := Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) with hR
  have h1' : emb1 y ≤ 2 * R := by
    have : 2 * R = (2) * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) := by
      rw [hR]; ring
    linarith
  have h2' : |emb2 y| ≤ 5 / 2 * R := by
    have : 5 / 2 * R = (5 / 2) * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) := by
      rw [hR]; ring
    linarith
  have hgoal : 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) = 3 * R := by
    rw [hR]; ring
  rw [hgoal]
  have hlo := neg_abs_le (emb2 y)
  have hhi := le_abs_self (emb2 y)
  constructor
  · rw [abs_le]
    unfold emb1 at hy1 h1'
    unfold emb2 at hlo hhi h2'
    rcases le_total (0 : ℝ) (y.im : ℝ) with hi|hi
    · have hp := mul_nonneg hi phi_pos.le
      have hm := mul_nonpos_of_nonneg_of_nonpos hi phiBar_neg.le
      constructor <;> linarith
    · have hp := mul_nonpos_of_nonpos_of_nonneg hi phi_pos.le
      have hm := mul_nonneg_of_nonpos_of_nonpos hi phiBar_neg.le
      constructor <;> linarith
  · have h := emb1_sub_emb2 y
    have hle : 2 * |(y.im : ℝ)| ≤ |(y.im : ℝ)| * Real.sqrt 21 := by
      nlinarith [abs_nonneg (y.im : ℝ), sqrt21_gt]
    have h2 : |(y.im : ℝ)| * Real.sqrt 21 = |emb1 y - emb2 y| := by
      rw [h, abs_mul, abs_of_pos sqrt21_pos]
    have h3 : |emb1 y - emb2 y| ≤ emb1 y + |emb2 y| := by
      rw [abs_le]
      constructor <;> linarith
    linarith

lemma unit_shift_of_mul_mem_primeBox {z d y : Q21} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsRep d) (hdy : d * y ∈ primeBox z) :
    ∃ k : ℤ, (-3 ≤ k ∧ k ≤ 3) ∧ IsRep (etaZpow k * y) := by
  have hy1pos : 0 < emb1 y := (sign_of_mul_mem_primeBox hz hN hd hdy).1
  have hyne : y ≠ 0 := ne_zero_of_mul_mem_primeBox hz hN hdy
  rcases exists_unique_etaZpow_isRep hyne hy1pos with ⟨k, hk, _⟩
  obtain ⟨_, hP1, hP2⟩ := (isRep_etaZpow_mul_iff k y).mp hk
  obtain ⟨hy1lo, hy1hi, hy2lo, hy2hi⟩ := emb_bounds_of_mul_mem_primeBox hz hN hd hdy
  have hRpos : 0 < Real.sqrt (qnorm z : ℝ) / (100 * Real.sqrt (qnorm d : ℝ)) := by
    have h1 : 0 < Real.sqrt (qnorm z : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
    have h2 : 0 < Real.sqrt (qnorm d : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (qnorm_pos_iff d).mpr hd.ne_zero)
    positivity
  have hbpos : 0 < |emb2 y| := lt_of_lt_of_le hRpos hy2lo
  have hrat1 : emb1 y ≤ (200) * |emb2 y| := by
    have h200 : (2) * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) =
        (200) * (Real.sqrt (qnorm z : ℝ) / (100 * Real.sqrt (qnorm d : ℝ))) := by ring
    linarith
  have hrat2 : |emb2 y| ≤ (50) * emb1 y := by
    have h50 : (5 / 2) * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) =
        (50) * (Real.sqrt (qnorm z : ℝ) / (20 * Real.sqrt (qnorm d : ℝ))) := by ring
    linarith
  have hc256 : (256 : ℝ) < etaR ^ (4 : ℤ) := by
    have h1 : (4 : ℝ) ^ 4 < etaR ^ 4 :=
      pow_lt_pow_left₀ four_lt_etaR (by norm_num) (by norm_num)
    have h2 : etaR ^ (4 : ℤ) = etaR ^ 4 := by norm_cast
    rw [h2]; norm_num at h1; linarith
  have hone : etaR ^ (0 : ℤ) = 1 := zpow_zero _
  refine ⟨k, ⟨?_, ?_⟩, hk⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hpow : etaR ^ (4 : ℤ) ≤ etaR ^ (-k) :=
      zpow_le_zpow_right₀ one_lt_etaR.le (by omega)
    have hle1 : etaR ^ k ≤ 1 := by
      rw [← hone]; exact zpow_le_zpow_right₀ one_lt_etaR.le (by omega)
    have h1 := mul_le_mul_of_nonneg_right hpow hbpos.le
    have h2 := mul_le_mul_of_nonneg_right hle1 hy1pos.le
    have h3 := mul_lt_mul_of_pos_right hc256 hbpos
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    have hpow : etaR ^ (4 : ℤ) ≤ etaR ^ k :=
      zpow_le_zpow_right₀ one_lt_etaR.le (by omega)
    have hle1 : etaR ^ 2 * etaR ^ (-k) ≤ 1 := by
      have h2 : (etaR ^ 2 : ℝ) = etaR ^ (2 : ℤ) := by norm_cast
      rw [h2, ← zpow_add₀ etaR_pos.ne', ← hone]
      exact zpow_le_zpow_right₀ one_lt_etaR.le (by omega)
    have h1 := mul_le_mul_of_nonneg_right hpow hy1pos.le
    have h2 := mul_le_mul_of_nonneg_right hle1 hbpos.le
    have h3 := mul_lt_mul_of_pos_right hc256 hy1pos
    have h4 : etaR ^ 2 * (etaR ^ (-k) * |emb2 y|) = etaR ^ 2 * etaR ^ (-k) * |emb2 y| := by ring
    linarith

lemma divBox_isTP_or_isMixed {z d : Q21} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsRep d) :
    (∀ y ∈ divBox z d, IsTP y) ∨ (∀ y ∈ divBox z d, IsMixed y) := by
  rcases lt_or_gt_of_ne hd.norm_ne_zero with hneg | hpos
  · exact Or.inr fun y hy =>
      (sign_of_mul_mem_primeBox hz hN hd ((mem_divBox hd.ne_zero).mp hy)).2.2 hneg
  · exact Or.inl fun y hy =>
      (sign_of_mul_mem_primeBox hz hN hd ((mem_divBox hd.ne_zero).mp hy)).2.1 hpos

lemma mul_mem_primeBox_re_convex {z m : Q21} {b a1 a2 a3 : ℤ}
    (h1 : m * ⟨a1, b⟩ ∈ primeBox z) (h3 : m * ⟨a3, b⟩ ∈ primeBox z)
    (ha1 : a1 ≤ a2) (ha2 : a2 ≤ a3) : m * ⟨a2, b⟩ ∈ primeBox z := by
  rcases mem_primeBox.mp h1 with ⟨h1r1, h1r2, h1i1, h1i2⟩
  rcases mem_primeBox.mp h3 with ⟨h3r1, h3r2, h3i1, h3i2⟩
  rw [mem_primeBox]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul] at h1r1 h1r2 h1i1 h1i2 h3r1 h3r2 h3i1 h3i2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total 0 m.re with hm | hm <;> nlinarith
  · rcases le_total 0 m.re with hm | hm <;> nlinarith
  · rcases le_total 0 m.im with hm | hm <;> nlinarith
  · rcases le_total 0 m.im with hm | hm <;> nlinarith

lemma mul_mem_primeBox_im_convex {z m : Q21} {a b1 b2 b3 : ℤ}
    (h1 : m * ⟨a, b1⟩ ∈ primeBox z) (h3 : m * ⟨a, b3⟩ ∈ primeBox z)
    (hb1 : b1 ≤ b2) (hb2 : b2 ≤ b3) : m * ⟨a, b2⟩ ∈ primeBox z := by
  rcases mem_primeBox.mp h1 with ⟨h1r1, h1r2, h1i1, h1i2⟩
  rcases mem_primeBox.mp h3 with ⟨h3r1, h3r2, h3i1, h3i2⟩
  rw [mem_primeBox]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul] at h1r1 h1r2 h1i1 h1i2 h3r1 h3r2 h3i1 h3i2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total 0 m.im with hm | hm <;> nlinarith
  · rcases le_total 0 m.im with hm | hm <;> nlinarith
  · rcases le_total 0 (m.re + m.im) with hm | hm <;> nlinarith
  · rcases le_total 0 (m.re + m.im) with hm | hm <;> nlinarith

lemma qnorm_re_mono_of_isTP {b a1 a2 : ℤ} (h1 : IsTP ⟨a1, b⟩) (ha : a1 ≤ a2) :
    qnorm ⟨a1, b⟩ ≤ qnorm ⟨a2, b⟩ := by
  obtain ⟨h1a, h1n⟩ := isTP_mk_iff.mp h1
  have hm := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a2+a1+b by omega)
  have h2 : IsTP (⟨a2, b⟩ : Q21) := isTP_mk_iff.mpr ⟨by omega, by nlinarith⟩
  have h : ((qnorm (⟨a1, b⟩ : Q21) : ℕ) : ℤ) ≤ ((qnorm (⟨a2, b⟩ : Q21) : ℕ) : ℤ) := by
    rw [qnorm_cast_of_isTP h1, qnorm_cast_of_isTP h2]; nlinarith
  exact_mod_cast h

lemma qnorm_im_le_succ_of_isTP {a b : ℤ} (h0 : IsTP ⟨a, b⟩) (h1 : IsTP ⟨a, b + 1⟩)
    (hb : b < (a + 5) / 10) : qnorm ⟨a, b⟩ ≤ qnorm ⟨a, b + 1⟩ := by
  have h : ((qnorm (⟨a, b⟩ : Q21) : ℕ) : ℤ) ≤ ((qnorm (⟨a, b + 1⟩ : Q21) : ℕ) : ℤ) := by
    rw [qnorm_cast_of_isTP h0, qnorm_cast_of_isTP h1]
    have : 10 * b + 5 ≤ a := by omega
    nlinarith
  exact_mod_cast h

lemma qnorm_im_succ_le_of_isTP {a b : ℤ} (h0 : IsTP ⟨a, b⟩) (h1 : IsTP ⟨a, b + 1⟩)
    (hb : (a + 5) / 10 ≤ b) : qnorm ⟨a, b + 1⟩ ≤ qnorm ⟨a, b⟩ := by
  have h : ((qnorm (⟨a, b + 1⟩ : Q21) : ℕ) : ℤ) ≤ ((qnorm (⟨a, b⟩ : Q21) : ℕ) : ℤ) := by
    rw [qnorm_cast_of_isTP h0, qnorm_cast_of_isTP h1]
    have : a ≤ 10 * b + 5 := by omega
    nlinarith
  exact_mod_cast h

lemma qnorm_re_le_succ_of_isMixed {a b : ℤ} (h0 : IsMixed ⟨a, b⟩) (h1 : IsMixed ⟨a + 1, b⟩)
    (ha : a < (1 - b) / 2) : qnorm ⟨a, b⟩ ≤ qnorm ⟨a + 1, b⟩ := by
  have h : ((qnorm (⟨a, b⟩ : Q21) : ℕ) : ℤ) ≤ ((qnorm (⟨a + 1, b⟩ : Q21) : ℕ) : ℤ) := by
    rw [qnorm_cast_of_isMixed h0, qnorm_cast_of_isMixed h1]
    have : 2 * a + 1 + b ≤ 0 := by omega
    nlinarith
  exact_mod_cast h

lemma qnorm_re_succ_le_of_isMixed {a b : ℤ} (h0 : IsMixed ⟨a, b⟩) (h1 : IsMixed ⟨a + 1, b⟩)
    (ha : (1 - b) / 2 ≤ a) : qnorm ⟨a + 1, b⟩ ≤ qnorm ⟨a, b⟩ := by
  have h : ((qnorm (⟨a + 1, b⟩ : Q21) : ℕ) : ℤ) ≤ ((qnorm (⟨a, b⟩ : Q21) : ℕ) : ℤ) := by
    rw [qnorm_cast_of_isMixed h0, qnorm_cast_of_isMixed h1]
    have : 0 ≤ 2 * a + 1 + b := by omega
    nlinarith
  exact_mod_cast h

lemma qnorm_im_mono_of_isMixed {a b1 b2 : ℤ} (h1 : IsMixed ⟨a, b1⟩) (hb : b1 ≤ b2) :
    qnorm ⟨a, b1⟩ ≤ qnorm ⟨a, b2⟩ := by
  obtain ⟨h1b, h1n⟩ := isMixed_mk_iff.mp h1
  have hba : a < 10*b1 := by
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') h1b.le, sq_nonneg a]
  have hm := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 5*(b2+b1)-a by omega)
  have h2 : IsMixed (⟨a, b2⟩ : Q21) := isMixed_mk_iff.mpr ⟨by omega, by nlinarith⟩
  have h : ((qnorm (⟨a, b1⟩ : Q21) : ℕ) : ℤ) ≤ ((qnorm (⟨a, b2⟩ : Q21) : ℕ) : ℤ) := by
    rw [qnorm_cast_of_isMixed h1, qnorm_cast_of_isMixed h2]; nlinarith
  exact_mod_cast h

lemma qnorm_re_ge_of_isMixed {b a1 a2 a3 : ℤ} (h1 : IsMixed ⟨a1, b⟩) (h2 : IsMixed ⟨a2, b⟩)
    (h3 : IsMixed ⟨a3, b⟩) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) :
    qnorm ⟨a1, b⟩ ≤ qnorm ⟨a2, b⟩ ∨ qnorm ⟨a3, b⟩ ≤ qnorm ⟨a2, b⟩ := by
  rcases le_or_gt (2*a2+b) 0 with h | h
  · left
    have hm := mul_nonneg (sub_nonneg.mpr h12) (show 0 ≤ -(a1+a2+b) by omega)
    have hc : ((qnorm (⟨a1, b⟩ : Q21) : ℕ) : ℤ) ≤ ((qnorm (⟨a2, b⟩ : Q21) : ℕ) : ℤ) := by
      rw [qnorm_cast_of_isMixed h1, qnorm_cast_of_isMixed h2]; nlinarith
    exact_mod_cast hc
  · right
    have hm := mul_nonneg (sub_nonneg.mpr h23) (show 0 ≤ a3+a2+b by omega)
    have hc : ((qnorm (⟨a3, b⟩ : Q21) : ℕ) : ℤ) ≤ ((qnorm (⟨a2, b⟩ : Q21) : ℕ) : ℤ) := by
      rw [qnorm_cast_of_isMixed h3, qnorm_cast_of_isMixed h2]; nlinarith
    exact_mod_cast hc

lemma lt_qnorm_re_convex_of_mul_mem_primeBox {z m : Q21} (hz : IsPrimary z)
    (hN : 10000 ≤ qnorm z) (hm : IsRep m) {b a1 a2 a3 : ℤ} {U : ℕ}
    (h1 : m * ⟨a1, b⟩ ∈ primeBox z) (h3 : m * ⟨a3, b⟩ ∈ primeBox z)
    (ha1 : a1 ≤ a2) (ha2 : a2 ≤ a3)
    (h1U : U < qnorm (⟨a1, b⟩ : Q21)) (h3U : U < qnorm (⟨a3, b⟩ : Q21)) :
    U < qnorm (⟨a2, b⟩ : Q21) := by
  have h2 := mul_mem_primeBox_re_convex h1 h3 ha1 ha2
  rcases lt_or_gt_of_ne hm.norm_ne_zero with hneg | hpos
  · have m1 := (sign_of_mul_mem_primeBox hz hN hm h1).2.2 hneg
    have m2 := (sign_of_mul_mem_primeBox hz hN hm h2).2.2 hneg
    have m3 := (sign_of_mul_mem_primeBox hz hN hm h3).2.2 hneg
    rcases qnorm_re_ge_of_isMixed m1 m2 m3 ha1 ha2 with h | h
    · exact lt_of_lt_of_le h1U h
    · exact lt_of_lt_of_le h3U h
  · exact lt_of_lt_of_le h1U
      (qnorm_re_mono_of_isTP ((sign_of_mul_mem_primeBox hz hN hm h1).2.1 hpos) ha1)

private lemma norm_sum_le_of_re_slices {S : Finset Q21} {H0 : ℕ}
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hconv : ∀ b a1 a3 a2 : ℤ,
      (⟨a1, b⟩ : Q21) ∈ S → (⟨a3, b⟩ : Q21) ∈ S → a1 ≤ a2 → a2 ≤ a3 → (⟨a2, b⟩ : Q21) ∈ S)
    (F : Q21 → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hline : ∀ (b L R : ℤ), L ≤ R → (∀ a ∈ Finset.Icc L R, (⟨a, b⟩ : Q21) ∈ S) →
      ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 →
      ‖∑ a ∈ Finset.Icc L R, F ⟨a, b⟩‖ ≤ C) :
    ‖∑ y ∈ S, F y‖ ≤ (2 * (H0 : ℝ) + 1) * C := by
  set I := Finset.Icc (-(H0 : ℤ)) (H0 : ℤ)
  have hI_card : (I.card : ℝ) = 2 * (H0 : ℝ) + 1 := by
    dsimp [I]; rw [Int.card_Icc]
    have : ((H0 : ℤ) + 1 - -(H0 : ℤ)).toNat = 2 * H0 + 1 := by omega
    rw [this]; push_cast; ring
  have hrew : ∑ y ∈ S, F y =
      ∑ b ∈ I, ∑ a ∈ I.filter (fun a => (⟨a, b⟩ : Q21) ∈ S), F ⟨a, b⟩ := by
    have hrect : ∑ y ∈ S, F y =
        ∑ y ∈ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ),
          if y ∈ S then F y else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨hsub hy, hy⟩, fun h => h.2⟩
    rw [hrect]
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_filter]
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  rw [hrew]
  calc ‖∑ b ∈ I, ∑ a ∈ I.filter (fun a => (⟨a, b⟩ : Q21) ∈ S), F ⟨a, b⟩‖
      ≤ ∑ b ∈ I, ‖∑ a ∈ I.filter (fun a => (⟨a, b⟩ : Q21) ∈ S), F ⟨a, b⟩‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _b ∈ I, C := by
        refine Finset.sum_le_sum fun b _ => ?_
        set Sb := I.filter (fun a => (⟨a, b⟩ : Q21) ∈ S)
        have hSb_conv : ∀ a1 ∈ Sb, ∀ a3 ∈ Sb, ∀ a2 : ℤ, a1 ≤ a2 → a2 ≤ a3 → a2 ∈ Sb := by
          intro a1 ha1 a3 ha3 a2 hle1 hle2
          rcases Finset.mem_filter.mp ha1 with ⟨h1I, h1S⟩
          rcases Finset.mem_filter.mp ha3 with ⟨h3I, h3S⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1I).1.trans hle1,
            hle2.trans (Finset.mem_Icc.mp h3I).2⟩, hconv b a1 a3 a2 h1S h3S hle1 hle2⟩
        rcases finset_int_eq_Icc_of_convex Sb hSb_conv with hemp | ⟨L, R, hLR⟩
        · rw [hemp, Finset.sum_empty, norm_zero]; exact hC
        · by_cases hle : L ≤ R
          · have hmem : ∀ a ∈ Finset.Icc L R, (⟨a, b⟩ : Q21) ∈ S := by
              intro a ha
              have ha' : a ∈ Sb := by rw [hLR]; exact ha
              exact (Finset.mem_filter.mp ha').2
            have hcard : ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 := by
              rw [← hLR, ← hI_card]
              exact_mod_cast Finset.card_filter_le I _
            rw [hLR]
            exact hline b L R hle hmem hcard
          · rw [hLR, Finset.Icc_eq_empty hle, Finset.sum_empty, norm_zero]; exact hC
    _ = (2 * (H0 : ℝ) + 1) * C := by
        rw [Finset.sum_const, nsmul_eq_mul, hI_card]

private lemma norm_sum_le_of_im_slices {S : Finset Q21} {H0 : ℕ}
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hconv : ∀ a b1 b3 b2 : ℤ,
      (⟨a, b1⟩ : Q21) ∈ S → (⟨a, b3⟩ : Q21) ∈ S → b1 ≤ b2 → b2 ≤ b3 → (⟨a, b2⟩ : Q21) ∈ S)
    (F : Q21 → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hline : ∀ (a L R : ℤ), L ≤ R → (∀ b ∈ Finset.Icc L R, (⟨a, b⟩ : Q21) ∈ S) →
      ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 →
      ‖∑ b ∈ Finset.Icc L R, F ⟨a, b⟩‖ ≤ C) :
    ‖∑ y ∈ S, F y‖ ≤ (2 * (H0 : ℝ) + 1) * C := by
  set I := Finset.Icc (-(H0 : ℤ)) (H0 : ℤ)
  have hI_card : (I.card : ℝ) = 2 * (H0 : ℝ) + 1 := by
    dsimp [I]; rw [Int.card_Icc]
    have : ((H0 : ℤ) + 1 - -(H0 : ℤ)).toNat = 2 * H0 + 1 := by omega
    rw [this]; push_cast; ring
  have hrew : ∑ y ∈ S, F y =
      ∑ a ∈ I, ∑ b ∈ I.filter (fun b => (⟨a, b⟩ : Q21) ∈ S), F ⟨a, b⟩ := by
    have hrect : ∑ y ∈ S, F y =
        ∑ y ∈ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ),
          if y ∈ S then F y else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨hsub hy, hy⟩, fun h => h.2⟩
    rw [hrect]
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter]
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  rw [hrew]
  calc ‖∑ a ∈ I, ∑ b ∈ I.filter (fun b => (⟨a, b⟩ : Q21) ∈ S), F ⟨a, b⟩‖
      ≤ ∑ a ∈ I, ‖∑ b ∈ I.filter (fun b => (⟨a, b⟩ : Q21) ∈ S), F ⟨a, b⟩‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ I, C := by
        refine Finset.sum_le_sum fun a _ => ?_
        set Sa := I.filter (fun b => (⟨a, b⟩ : Q21) ∈ S)
        have hSa_conv : ∀ b1 ∈ Sa, ∀ b3 ∈ Sa, ∀ b2 : ℤ, b1 ≤ b2 → b2 ≤ b3 → b2 ∈ Sa := by
          intro b1 hb1 b3 hb3 b2 hle1 hle2
          rcases Finset.mem_filter.mp hb1 with ⟨h1I, h1S⟩
          rcases Finset.mem_filter.mp hb3 with ⟨h3I, h3S⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1I).1.trans hle1,
            hle2.trans (Finset.mem_Icc.mp h3I).2⟩, hconv a b1 b3 b2 h1S h3S hle1 hle2⟩
        rcases finset_int_eq_Icc_of_convex Sa hSa_conv with hemp | ⟨L, R, hLR⟩
        · rw [hemp, Finset.sum_empty, norm_zero]; exact hC
        · by_cases hle : L ≤ R
          · have hmem : ∀ b ∈ Finset.Icc L R, (⟨a, b⟩ : Q21) ∈ S := by
              intro b hb
              have hb' : b ∈ Sa := by rw [hLR]; exact hb
              exact (Finset.mem_filter.mp hb').2
            have hcard : ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 := by
              rw [← hLR, ← hI_card]
              exact_mod_cast Finset.card_filter_le I _
            rw [hLR]
            exact hline a L R hle hmem hcard
          · rw [hLR, Finset.Icc_eq_empty hle, Finset.sum_empty, norm_zero]; exact hC
    _ = (2 * (H0 : ℝ) + 1) * C := by
        rw [Finset.sum_const, nsmul_eq_mul, hI_card]

private lemma norm_sum_Icc_log_e1_le {L R : ℤ} (hLR : L ≤ R) (f : ℤ → ℕ) (θ : ℝ)
    {H Mlog : ℝ} (hH : ((Finset.Icc L R).card : ℝ) ≤ H) (m0 : ℤ)
    (h0 : ∀ n ∈ Finset.Icc L R, 1 ≤ f n)
    (hM : ∀ n ∈ Finset.Icc L R, Real.log (f n : ℝ) ≤ Mlog)
    (hinc : ∀ n, L ≤ n → n < R → n < m0 → f n ≤ f (n + 1))
    (hdec : ∀ n, L ≤ n → n < R → m0 ≤ n → f (n + 1) ≤ f n) :
    ‖∑ n ∈ Finset.Icc L R, (Real.log (f n : ℝ) : ℂ) * e1 (θ * (n : ℝ))‖ ≤
      3 * Mlog * geomCap H θ := by
  have hHnn : 0 ≤ H := le_trans (Nat.cast_nonneg _) hH
  have hBnn : 0 ≤ geomCap H θ := geomCap_nonneg hHnn _
  have hpart : ∀ m ∈ Finset.Icc L R,
      ‖∑ a ∈ Finset.Icc L m, e1 (θ * (a : ℝ))‖ ≤ geomCap H θ := by
    intro m hm
    refine norm_sum_Icc_e1_le θ L m ?_
    have hsubm : Finset.Icc L m ⊆ Finset.Icc L R :=
      Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2
    have hc : ((Finset.Icc L m).card : ℝ) ≤ ((Finset.Icc L R).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubm
    exact hc.trans hH
  have habel := norm_sum_Icc_abel_tv L R hLR (fun n => Real.log (f n : ℝ))
    (fun n => e1 (θ * (n : ℝ))) hBnn hpart
  have hpos : ∀ n ∈ Finset.Icc L R, (0 : ℝ) < (f n : ℝ) := fun n hn => by
    exact_mod_cast h0 n hn
  have htv : |Real.log (f R : ℝ)| +
      ∑ n ∈ Finset.Ico L R, |Real.log (f (n + 1) : ℝ) - Real.log (f n : ℝ)| ≤ 3 * Mlog := by
    refine tv_unimodal_le (m0 := m0) (f := fun n => Real.log (f n : ℝ)) hLR ?_ ?_ ?_ ?_
    · intro n hn
      exact Real.log_nonneg (by exact_mod_cast h0 n hn)
    · exact hM
    · intro n hn hlt
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      exact Real.log_le_log (hpos n (Finset.mem_Icc.mpr ⟨h1, h2.le⟩))
        (by exact_mod_cast hinc n h1 h2 hlt)
    · intro n hn hge
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      exact Real.log_le_log (hpos (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (by exact_mod_cast hdec n h1 h2 hge)
  exact habel.trans (mul_le_mul_of_nonneg_right htv hBnn)

lemma norm_sum_e2_mul_of_re_convex {S : Finset Q21} {H0 : ℕ}
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hconv : ∀ b a1 a3 a2 : ℤ,
      (⟨a1, b⟩ : Q21) ∈ S → (⟨a3, b⟩ : Q21) ∈ S → a1 ≤ a2 → a2 ≤ a3 → (⟨a2, b⟩ : Q21) ∈ S)
    (t1 t2 : ℝ) (w : Q21) :
    ‖∑ y ∈ S, e2 t1 t2 (w * y)‖ ≤
      (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
  have hline : ∀ (b L R : ℤ), L ≤ R → (∀ a ∈ Finset.Icc L R, (⟨a, b⟩ : Q21) ∈ S) →
      ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 →
      ‖∑ a ∈ Finset.Icc L R, e2 t1 t2 (w * ⟨a, b⟩)‖ ≤
        geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
    intro b L R _ _ hcard
    have hfac : ∑ a ∈ Finset.Icc L R, e2 t1 t2 (w * ⟨a, b⟩) =
        e1 (freq2 t1 t2 w * (b : ℝ)) *
          ∑ a ∈ Finset.Icc L R, e1 (freq1 t1 t2 w * (a : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [e2_mul_eq]; ring
    rw [hfac, norm_mul, norm_e1, one_mul]
    exact norm_sum_Icc_e1_le (freq1 t1 t2 w) L R hcard
  exact norm_sum_le_of_re_slices hsub hconv (fun y => e2 t1 t2 (w * y))
    (geomCap_nonneg (by positivity) _) hline

lemma norm_sum_e2_mul_of_im_convex {S : Finset Q21} {H0 : ℕ}
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hconv : ∀ a b1 b3 b2 : ℤ,
      (⟨a, b1⟩ : Q21) ∈ S → (⟨a, b3⟩ : Q21) ∈ S → b1 ≤ b2 → b2 ≤ b3 → (⟨a, b2⟩ : Q21) ∈ S)
    (t1 t2 : ℝ) (w : Q21) :
    ‖∑ y ∈ S, e2 t1 t2 (w * y)‖ ≤
      (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
  have hline : ∀ (a L R : ℤ), L ≤ R → (∀ b ∈ Finset.Icc L R, (⟨a, b⟩ : Q21) ∈ S) →
      ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 →
      ‖∑ b ∈ Finset.Icc L R, e2 t1 t2 (w * ⟨a, b⟩)‖ ≤
        geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
    intro a L R _ _ hcard
    have hfac : ∑ b ∈ Finset.Icc L R, e2 t1 t2 (w * ⟨a, b⟩) =
        e1 (freq1 t1 t2 w * (a : ℝ)) *
          ∑ b ∈ Finset.Icc L R, e1 (freq2 t1 t2 w * (b : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e2_mul_eq]
    rw [hfac, norm_mul, norm_e1, one_mul]
    exact norm_sum_Icc_e1_le (freq2 t1 t2 w) L R hcard
  exact norm_sum_le_of_im_slices hsub hconv (fun y => e2 t1 t2 (w * y))
    (geomCap_nonneg (by positivity) _) hline

lemma norm_sum_log_e2_mul_of_re_convex {S : Finset Q21} {H0 : ℕ} {Mlog : ℝ} (hMlog : 0 ≤ Mlog)
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hsig : (∀ y ∈ S, IsTP y) ∨ (∀ y ∈ S, IsMixed y))
    (hlog_le : ∀ y ∈ S, Real.log (qnorm y : ℝ) ≤ Mlog)
    (hconv : ∀ b a1 a3 a2 : ℤ,
      (⟨a1, b⟩ : Q21) ∈ S → (⟨a3, b⟩ : Q21) ∈ S → a1 ≤ a2 → a2 ≤ a3 → (⟨a2, b⟩ : Q21) ∈ S)
    (t1 t2 : ℝ) (w : Q21) :
    ‖∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y)‖ ≤
      3 * Mlog * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
  have hC : 0 ≤ 3 * Mlog * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) :=
    mul_nonneg (by positivity) (geomCap_nonneg (by positivity) _)
  have hne : ∀ y ∈ S, 1 ≤ qnorm y := by
    intro y hy
    rcases hsig with h | h
    · exact (qnorm_pos_iff y).mpr (h y hy).ne_zero
    · exact (qnorm_pos_iff y).mpr (h y hy).ne_zero
  have hline : ∀ (b L R : ℤ), L ≤ R → (∀ a ∈ Finset.Icc L R, (⟨a, b⟩ : Q21) ∈ S) →
      ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 →
      ‖∑ a ∈ Finset.Icc L R,
          (Real.log (qnorm (⟨a, b⟩ : Q21) : ℝ) : ℂ) * e2 t1 t2 (w * ⟨a, b⟩)‖ ≤
        3 * Mlog * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by
    intro b L R hLR hmem hcard
    have hfac : ∑ a ∈ Finset.Icc L R,
          (Real.log (qnorm (⟨a, b⟩ : Q21) : ℝ) : ℂ) * e2 t1 t2 (w * ⟨a, b⟩) =
        e1 (freq2 t1 t2 w * (b : ℝ)) *
          ∑ a ∈ Finset.Icc L R,
            (Real.log (qnorm (⟨a, b⟩ : Q21) : ℝ) : ℂ) * e1 (freq1 t1 t2 w * (a : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [e2_mul_eq]; ring
    rw [hfac, norm_mul, norm_e1, one_mul]
    have hmem' : ∀ a : ℤ, L ≤ a → a ≤ R → (⟨a, b⟩ : Q21) ∈ S := fun a h1 h2 =>
      hmem a (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    rcases hsig with hTP | hMix
    · exact norm_sum_Icc_log_e1_le hLR (fun a => qnorm (⟨a, b⟩ : Q21)) _ hcard (R + 1)
        (fun a ha => hne _ (hmem a ha)) (fun a ha => hlog_le _ (hmem a ha))
        (fun a h1 h2 _ => qnorm_re_mono_of_isTP (hTP _ (hmem' a h1 h2.le)) (by omega))
        (fun a _ h2 h3 => by omega)
    · exact norm_sum_Icc_log_e1_le hLR (fun a => qnorm (⟨a, b⟩ : Q21)) _ hcard ((1 - b) / 2)
        (fun a ha => hne _ (hmem a ha)) (fun a ha => hlog_le _ (hmem a ha))
        (fun a h1 h2 h0 => qnorm_re_le_succ_of_isMixed (hMix _ (hmem' a h1 h2.le))
          (hMix _ (hmem' (a + 1) (by omega) (by omega))) h0)
        (fun a h1 h2 h0 => qnorm_re_succ_le_of_isMixed (hMix _ (hmem' a h1 h2.le))
          (hMix _ (hmem' (a + 1) (by omega) (by omega))) h0)
  have h := norm_sum_le_of_re_slices hsub hconv
    (fun y => (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y)) hC hline
  calc ‖∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y)‖
      ≤ (2 * (H0 : ℝ) + 1) * (3 * Mlog * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w)) := h
    _ = 3 * Mlog * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 w) := by ring

lemma norm_sum_log_e2_mul_of_im_convex {S : Finset Q21} {H0 : ℕ} {Mlog : ℝ} (hMlog : 0 ≤ Mlog)
    (hsub : S ⊆ rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ))
    (hsig : (∀ y ∈ S, IsTP y) ∨ (∀ y ∈ S, IsMixed y))
    (hlog_le : ∀ y ∈ S, Real.log (qnorm y : ℝ) ≤ Mlog)
    (hconv : ∀ a b1 b3 b2 : ℤ,
      (⟨a, b1⟩ : Q21) ∈ S → (⟨a, b3⟩ : Q21) ∈ S → b1 ≤ b2 → b2 ≤ b3 → (⟨a, b2⟩ : Q21) ∈ S)
    (t1 t2 : ℝ) (w : Q21) :
    ‖∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y)‖ ≤
      3 * Mlog * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
  have hC : 0 ≤ 3 * Mlog * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) :=
    mul_nonneg (by positivity) (geomCap_nonneg (by positivity) _)
  have hne : ∀ y ∈ S, 1 ≤ qnorm y := by
    intro y hy
    rcases hsig with h | h
    · exact (qnorm_pos_iff y).mpr (h y hy).ne_zero
    · exact (qnorm_pos_iff y).mpr (h y hy).ne_zero
  have hline : ∀ (a L R : ℤ), L ≤ R → (∀ b ∈ Finset.Icc L R, (⟨a, b⟩ : Q21) ∈ S) →
      ((Finset.Icc L R).card : ℝ) ≤ 2 * (H0 : ℝ) + 1 →
      ‖∑ b ∈ Finset.Icc L R,
          (Real.log (qnorm (⟨a, b⟩ : Q21) : ℝ) : ℂ) * e2 t1 t2 (w * ⟨a, b⟩)‖ ≤
        3 * Mlog * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by
    intro a L R hLR hmem hcard
    have hfac : ∑ b ∈ Finset.Icc L R,
          (Real.log (qnorm (⟨a, b⟩ : Q21) : ℝ) : ℂ) * e2 t1 t2 (w * ⟨a, b⟩) =
        e1 (freq1 t1 t2 w * (a : ℝ)) *
          ∑ b ∈ Finset.Icc L R,
            (Real.log (qnorm (⟨a, b⟩ : Q21) : ℝ) : ℂ) * e1 (freq2 t1 t2 w * (b : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e2_mul_eq]; ring
    rw [hfac, norm_mul, norm_e1, one_mul]
    have hmem' : ∀ b : ℤ, L ≤ b → b ≤ R → (⟨a, b⟩ : Q21) ∈ S := fun b h1 h2 =>
      hmem b (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    rcases hsig with hTP | hMix
    · exact norm_sum_Icc_log_e1_le hLR (fun b => qnorm (⟨a, b⟩ : Q21)) _ hcard ((a + 5) / 10)
        (fun b hb => hne _ (hmem b hb)) (fun b hb => hlog_le _ (hmem b hb))
        (fun b h1 h2 h0 => qnorm_im_le_succ_of_isTP (hTP _ (hmem' b h1 h2.le))
          (hTP _ (hmem' (b + 1) (by omega) (by omega))) h0)
        (fun b h1 h2 h0 => qnorm_im_succ_le_of_isTP (hTP _ (hmem' b h1 h2.le))
          (hTP _ (hmem' (b + 1) (by omega) (by omega))) h0)
    · exact norm_sum_Icc_log_e1_le hLR (fun b => qnorm (⟨a, b⟩ : Q21)) _ hcard (R + 1)
        (fun b hb => hne _ (hmem b hb)) (fun b hb => hlog_le _ (hmem b hb))
        (fun b h1 h2 _ => qnorm_im_mono_of_isMixed (hMix _ (hmem' b h1 h2.le)) (by omega))
        (fun b _ h2 h3 => by omega)
  have h := norm_sum_le_of_im_slices hsub hconv
    (fun y => (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y)) hC hline
  calc ‖∑ y ∈ S, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (w * y)‖
      ≤ (2 * (H0 : ℝ) + 1) * (3 * Mlog * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w)) := h
    _ = 3 * Mlog * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (freq2 t1 t2 w) := by ring

lemma sum_rectBox_geomCap_freq1_1d {t1 t2 : ℝ} {q K : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hqK : q ≤ K) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |t1 - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (K : ℝ)))
    {H : ℝ} (hH : 0 ≤ H) (B : ℕ) :
    ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
      (2 * (B : ℝ) + 1) *
        (5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
         2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) +
         5 * H + 2 * (K : ℝ) * (Real.log (K : ℝ) + 1)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (hq.trans hqK)
  have happrox_sq : |t1 - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hqle : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hqK
    nlinarith
  set I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI_eq : I = Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)) := by
    ext x; simp only [I, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hI_card : (I.card : ℝ) = 2 * (B : ℝ) + 1 := by
    dsimp [I]; rw [Int.card_Icc]
    have : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
    rw [this]; push_cast; ring
  have hrew : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) =
      ∑ w2 ∈ I, ∑ w1 ∈ I, geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ)) := by
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product_right]
      rfl
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  rw [hrew]
  have hlog_le : Real.log (q : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_le_log hqpos (by exact_mod_cast hqK)
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (hq.trans hqK))
  have hqleK : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hqK
  have hline : ∀ w2 : ℤ,
      ∑ w1 ∈ I, geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ)) ≤
        5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
        2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) +
        5 * H + 2 * (K : ℝ) * (Real.log (K : ℝ) + 1) := by
    intro w2
    rw [hI_eq]
    have hv := vinogradov_1d_spacing hq hcop happrox_sq hH (-(B : ℤ)) (2 * B + 1) (t2 * (w2 : ℝ))
    have hcast : ((2 * B + 1 : ℕ) : ℝ) = 2 * (B : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hv
    have hexpand : ((2 * (B : ℝ) + 1) / (q : ℝ) + 1) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) =
        5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
        2 * (2 * (B : ℝ) + 1) * (Real.log (q : ℝ) + 1) +
        5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
      field_simp [hqpos.ne']; ring
    rw [hexpand] at hv
    have h1 : 2 * (2 * (B : ℝ) + 1) * (Real.log (q : ℝ) + 1) ≤
        2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) := by
      have : 0 ≤ 2 * (2 * (B : ℝ) + 1) := by positivity
      nlinarith
    have h2 : 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) ≤ 2 * (K : ℝ) * (Real.log (K : ℝ) + 1) := by
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      nlinarith
    linarith
  calc ∑ w2 ∈ I, ∑ w1 ∈ I, geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ))
      ≤ ∑ _w2 ∈ I, (5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
          2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) +
          5 * H + 2 * (K : ℝ) * (Real.log (K : ℝ) + 1)) :=
        Finset.sum_le_sum fun w2 _ => hline w2
    _ = (2 * (B : ℝ) + 1) * _ := by rw [Finset.sum_const, nsmul_eq_mul, hI_card]

lemma sum_rectBox_geomCap_freq1_1d_swap {t1 t2 : ℝ} {q K : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hqK : q ≤ K) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |t2 - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (K : ℝ)))
    {H : ℝ} (hH : 0 ≤ H) (B : ℕ) :
    ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
      (2 * (B : ℝ) + 1) *
        (5 * (2 * (B : ℝ) + 1) * H / (q : ℝ) +
         2 * (2 * (B : ℝ) + 1) * (Real.log (K : ℝ) + 1) +
         5 * H + 2 * (K : ℝ) * (Real.log (K : ℝ) + 1)) := by
  have hsym : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) =
      ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t2 t1 w) := by
    refine Finset.sum_bij (fun w _ => (⟨w.im, w.re⟩ : Q21)) ?_ ?_ ?_ ?_
    · intro w hw
      rcases mem_rectBox.mp hw with ⟨h1, h2, h3, h4⟩
      exact mem_rectBox.mpr ⟨h3, h4, h1, h2⟩
    · intro w1 _ w2 _ heq
      ext
      · exact congrArg QuadraticAlgebra.im heq
      · exact congrArg QuadraticAlgebra.re heq
    · intro w hw
      rcases mem_rectBox.mp hw with ⟨h1, h2, h3, h4⟩
      exact ⟨⟨w.im, w.re⟩, mem_rectBox.mpr ⟨h3, h4, h1, h2⟩, by ext <;> rfl⟩
    · intro w _
      unfold freq1; congr 1; ring
  rw [hsym]
  exact sum_rectBox_geomCap_freq1_1d hq hqK hcop happrox hH B

lemma minor_arc_box_geomCap_sum {t1 t2 : ℝ} (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1)
    (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1) {Q T K : ℕ} {δ : ℝ}
    (hminor : (t1, t2) ∉ majorUnion Q δ)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hK : 1 ≤ K) (hKδ : 1 / (K : ℝ) ≤ δ)
    (h4T2K : 4 * T ^ 2 ≤ K) (hT2K : T ^ 2 ≤ K)
    {H : ℝ} (hH : 0 ≤ H) (B : ℕ) :
    ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
      let S : ℝ := 2 * (B : ℝ) + 1
      let Λ : ℝ := Real.log (K : ℝ) + 1
      5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
      5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
      4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ := by
  rcases minor_arc_dirichlet ht10 ht11 ht20 ht21 hminor hK hKδ with
    ⟨q1, q2, a1, a2, hq1_1, hq1_K, hcop1, ha1, hq2_1, hq2_K, hcop2, ha2, hQlt⟩
  set S : ℝ := 2 * (B : ℝ) + 1
  set Λ : ℝ := Real.log (K : ℝ) + 1
  have hSnn : 0 ≤ S := by dsimp [S]; positivity
  have hΛnn : 0 ≤ Λ := by
    have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
    dsimp [Λ]; linarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_cases hcase : T < q1 ∨ T < q2
  · rcases hcase with hTq1 | hTq2
    · have hbd := sum_rectBox_geomCap_freq1_1d (t2 := t2) hq1_1 hq1_K hcop1 ha1 hH B
      have hq1_ge : (T : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hTq1.le
      have hdiv_le : 5 * S * H / (q1 : ℝ) ≤ 5 * S * H / (T : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hTpos hq1_ge
      have h1 : S * (5 * S * H / (q1 : ℝ) + 2 * S * Λ + 5 * H + 2 * (K : ℝ) * Λ) ≤
          5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ := by
        have hmul := mul_le_mul_of_nonneg_left hdiv_le hSnn
        have : S * (5 * S * H / (T : ℝ)) = 5 * S ^ 2 * H / (T : ℝ) := by ring
        nlinarith
      have hrest : 0 ≤ 5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
          4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ := by positivity
      change _ ≤ 5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
        5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
        4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ
      have hbd' : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
          S * (5 * S * H / (q1 : ℝ) + 2 * S * Λ + 5 * H + 2 * (K : ℝ) * Λ) := hbd
      linarith
    · have hbd := sum_rectBox_geomCap_freq1_1d_swap (t1 := t1) hq2_1 hq2_K hcop2 ha2 hH B
      have hq2_ge : (T : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hTq2.le
      have hdiv_le : 5 * S * H / (q2 : ℝ) ≤ 5 * S * H / (T : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hTpos hq2_ge
      have h1 : S * (5 * S * H / (q2 : ℝ) + 2 * S * Λ + 5 * H + 2 * (K : ℝ) * Λ) ≤
          5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ := by
        have hmul := mul_le_mul_of_nonneg_left hdiv_le hSnn
        have : S * (5 * S * H / (T : ℝ)) = 5 * S ^ 2 * H / (T : ℝ) := by ring
        nlinarith
      have hrest : 0 ≤ 5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
          4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ := by positivity
      change _ ≤ 5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
        5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
        4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ
      have hbd' : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
          S * (5 * S * H / (q2 : ℝ) + 2 * S * Λ + 5 * H + 2 * (K : ℝ) * Λ) := hbd
      linarith
  · push Not at hcase
    rcases hcase with ⟨hq1T, hq2T⟩
    set g := Nat.gcd q1 q2
    set q := Nat.lcm q1 q2
    set q2' := q2 / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q2 (by omega)
    have hq2g : q2' * g = q2 := Nat.div_mul_cancel (Nat.gcd_dvd_right q1 q2)
    have hq_prod : q1 * q2' = q := by
      have hmul := Nat.gcd_mul_lcm q1 q2
      have h1 : g * (q1 * q2') = g * q := by
        calc g * (q1 * q2') = q1 * (q2' * g) := by ring
          _ = q1 * q2 := by rw [hq2g]
          _ = g * q := hmul.symm
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hq2'_le : q2' ≤ T := (Nat.div_le_self q2 g).trans hq2T
    have hq2'_pos : 1 ≤ q2' :=
      Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hq2g; omega
    have hq_le_T2 : q ≤ T ^ 2 := by
      rw [← hq_prod, sq]; exact Nat.mul_le_mul hq1T hq2'_le
    have h4qK : 4 * q ≤ K := (Nat.mul_le_mul_left 4 hq_le_T2).trans h4T2K
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hrew : ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) =
        ∑ w1 ∈ Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)),
          ∑ w2 ∈ Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)),
            geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ)) := by
      unfold rectBox
      rw [Finset.sum_image]
      · rw [Finset.sum_product]
        have hI : Finset.Icc (-(B : ℤ)) (B : ℤ) =
            Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hI]; rfl
      · intro p1 _ p2 _ heq
        exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
    rw [hrew]
    have h2d := vinogradov_2d_crt_spacing hq1_1 hq2_1 hK hcop1 hcop2 ha1 ha2 h4qK hH
      (-(B : ℤ)) (-(B : ℤ)) (2 * B + 1) (2 * B + 1)
    have hcastS : ((2 * B + 1 : ℕ) : ℝ) = S := by dsimp [S]; push_cast; ring
    rw [hcastS] at h2d
    have hq1R : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_1
    have hq2'R : (0 : ℝ) < (q2' : ℝ) := by exact_mod_cast hq2'_pos
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hq_prodR : (q1 : ℝ) * (q2' : ℝ) = (q : ℝ) := by exact_mod_cast hq_prod
    have hlogq : Real.log (q : ℝ) + 1 ≤ Λ := by
      dsimp [Λ]
      have : Real.log (q : ℝ) ≤ Real.log (K : ℝ) :=
        Real.log_le_log hqR (by exact_mod_cast hq_le_T2.trans hT2K)
      linarith
    have hqQ : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQlt.le
    have hq1_lb : (Q : ℝ) / (T : ℝ) ≤ (q1 : ℝ) := by
      rw [div_le_iff₀ hTpos]
      have hq2'T : (q2' : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq2'_le
      nlinarith
    have hq2'_lb : (Q : ℝ) / (T : ℝ) ≤ (q2' : ℝ) := by
      rw [div_le_iff₀ hTpos]
      have hq1TR : (q1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq1T
      nlinarith
    have hstep1 : ((S / (q1 : ℝ) + 1) * (S / (q2' : ℝ) + 1)) * (5 * H + 2 * (q : ℝ) * Λ) =
        5 * S ^ 2 * H / (q : ℝ) + 5 * S * H / (q1 : ℝ) + 5 * S * H / (q2' : ℝ) + 5 * H +
        2 * S ^ 2 * Λ + 2 * S * (q2' : ℝ) * Λ + 2 * S * (q1 : ℝ) * Λ + 2 * (q : ℝ) * Λ := by
      field_simp [hq1R.ne', hq2'R.ne', hqR.ne']
      rw [← hq_prodR]; ring
    have hle_Λ : ((S / (q1 : ℝ) + 1) * (S / (q2' : ℝ) + 1)) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) ≤
        ((S / (q1 : ℝ) + 1) * (S / (q2' : ℝ) + 1)) * (5 * H + 2 * (q : ℝ) * Λ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlogq (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
      linarith only [hmul]
    have ht1 : 5 * S ^ 2 * H / (q : ℝ) ≤ 5 * S ^ 2 * H / (Q : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hQpos hqQ
    have ht2 : 5 * S * H / (q1 : ℝ) ≤ 5 * S * H * (T : ℝ) / (Q : ℝ) := by
      calc 5 * S * H / (q1 : ℝ) ≤ 5 * S * H / ((Q : ℝ) / (T : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hq1_lb
        _ = 5 * S * H * (T : ℝ) / (Q : ℝ) := by field_simp [hQpos.ne', hTpos.ne']
    have ht3 : 5 * S * H / (q2' : ℝ) ≤ 5 * S * H * (T : ℝ) / (Q : ℝ) := by
      calc 5 * S * H / (q2' : ℝ) ≤ 5 * S * H / ((Q : ℝ) / (T : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hq2'_lb
        _ = 5 * S * H * (T : ℝ) / (Q : ℝ) := by field_simp [hQpos.ne', hTpos.ne']
    have ht4 : 2 * S * (q2' : ℝ) * Λ + 2 * S * (q1 : ℝ) * Λ ≤ 4 * S * (T : ℝ) * Λ := by
      have h1 : (q1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq1T
      have h2 : (q2' : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq2'_le
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 h1) (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * S) hΛnn)
      linarith only [h3]
    have ht5 : 2 * (q : ℝ) * Λ ≤ 2 * (T : ℝ) ^ 2 * Λ := by
      have h1 : (q : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast hq_le_T2
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) hΛnn
      linarith only [h2]
    have hrest : 0 ≤ 5 * S ^ 2 * H / (T : ℝ) + 5 * S * H + 2 * S * (K : ℝ) * Λ := by positivity
    refine h2d.trans ?_
    change ((S / (q1 : ℝ) + 1) * (S / (q2' : ℝ) + 1)) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) ≤
      5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
      5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
      4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ
    have h55 : 5 * S * H * (T : ℝ) / (Q : ℝ) + 5 * S * H * (T : ℝ) / (Q : ℝ) =
        10 * S * H * (T : ℝ) / (Q : ℝ) := by ring
    linarith only [hle_Λ, hstep1, ht1, ht2, ht3, ht4, ht5, hrest, h55]

structure LargeNCond (N : ℕ) : Prop where
  hN_ge : 1000000 ≤ N
  hL_ge : (100 : ℝ) ≤ Real.log (N : ℝ)
  hL_rpow : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 300 : ℝ)

lemma exists_N_min_largeNCond : ∃ N_min : ℕ, 10000 ≤ N_min ∧ ∀ N : ℕ, N_min ≤ N → LargeNCond N := by
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 300)).bound
    (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at hlo
  rcases hlo with ⟨X0, hX0⟩
  set N_min : ℕ := max 1000000 (max (Nat.ceil X0) (Nat.ceil (Real.exp 100)))
  refine ⟨N_min, by omega, fun N hN => ?_⟩
  have hN1m : 1000000 ≤ N := (le_max_left _ _).trans hN
  have hNX0 : X0 ≤ (N : ℝ) := (Nat.le_ceil X0).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
  have hNexp : Real.exp 100 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hL100 : (100 : ℝ) ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 100) hNexp
    rwa [Real.log_exp] at this
  have hLr : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 300 : ℝ) := by
    have hb := hX0 (N : ℝ) hNX0
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)] at hb
    exact hb
  exact ⟨hN1m, hL100, hLr⟩

lemma LargeNCond.log_pow_le_rpow {N : ℕ} (h : LargeNCond N) (k : ℕ) :
    (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ ((k : ℝ) / 300) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by have := h.hN_ge; omega : 0 < N)
  have h1 : (Real.log (N : ℝ)) ^ k ≤ ((N : ℝ) ^ (1 / 300 : ℝ)) ^ k :=
    pow_le_pow_left₀ (by linarith [h.hL_ge]) h.hL_rpow k
  have h2 : ((N : ℝ) ^ (1 / 300 : ℝ)) ^ k = (N : ℝ) ^ ((k : ℝ) / 300) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1; ring
  linarith

lemma LargeNCond.rpow_le_rpow {N : ℕ} (h : LargeNCond N) {a b : ℝ} (hab : a ≤ b) :
    (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := h.hN_ge; omega : 1 ≤ N)) hab

lemma LargeNCond.log_pow_le_sqrt_rpow {N : ℕ} (h : LargeNCond N) {k : ℕ} (hk : k ≤ 50) :
    (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
  have h1 := h.log_pow_le_rpow k
  have h2 : (k : ℝ) / 300 ≤ 1 / 6 := by
    have : (k : ℝ) ≤ 50 := by exact_mod_cast hk
    linarith
  exact h1.trans (h.rpow_le_rpow h2)

lemma LargeNCond.log_pow_le_sqrt {N : ℕ} (h : LargeNCond N) {k : ℕ} (hk : k ≤ 150) :
    (Real.log (N : ℝ)) ^ k ≤ Real.sqrt (N : ℝ) := by
  have h1 := h.log_pow_le_rpow k
  have h2 : (k : ℝ) / 300 ≤ 1 / 2 := by
    have : (k : ℝ) ≤ 150 := by exact_mod_cast hk
    linarith
  have h3 := h1.trans (h.rpow_le_rpow h2)
  rwa [← Real.sqrt_eq_rpow] at h3

end Q21Mitsui
