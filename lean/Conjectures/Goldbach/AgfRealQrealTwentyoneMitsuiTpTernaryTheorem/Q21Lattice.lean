import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Arithmetic
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21LatticeAnalysis

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory Finset

noncomputable section

def theta (z : Q21) : ℝ :=
  Real.log (|emb1 z| / |emb2 z|) / (2 * Real.log etaR)

lemma two_log_etaR_pos : 0 < 2 * Real.log etaR := by
  have := log_etaR_pos; linarith

lemma theta_of_emb1_pos {z : Q21} (h : 0 < emb1 z) :
    theta z = Real.log (emb1 z / |emb2 z|) / (2 * Real.log etaR) := by
  unfold theta; rw [abs_of_pos h]

lemma theta_of_isTP {z : Q21} (hz : IsTP z) :
    theta z = Real.log (emb1 z / emb2 z) / (2 * Real.log etaR) := by
  unfold theta; rw [abs_of_pos hz.emb1_pos, abs_of_pos hz.emb2_pos]

def sqrt21Z : Q21 := ⟨-1, 2⟩

lemma emb1_sqrt21Z : emb1 sqrt21Z = Real.sqrt 21 := by
  norm_num [emb1, sqrt21Z, phi]
  <;> ring
lemma emb2_sqrt21Z : emb2 sqrt21Z = -Real.sqrt 21 := by
  norm_num [emb2, sqrt21Z, phiBar]
  <;> ring
lemma sqrt21Z_ne_zero : sqrt21Z ≠ 0 := by
  intro h
  have := congrArg emb1 h
  rw [emb1_sqrt21Z, emb1_zero] at this
  exact sqrt21_pos.ne' this
lemma qnorm_sqrt21Z : qnorm sqrt21Z = 21 := by
  norm_num [qnorm, sqrt21Z, QuadraticAlgebra.norm_def]

lemma theta_one : theta 1 = 0 := by
  simp [theta, emb1_one, emb2_one]

lemma theta_mul {x y : Q21} (hx : x ≠ 0) (hy : y ≠ 0) :
    theta (x * y) = theta x + theta y := by
  unfold theta
  rw [emb1_mul, emb2_mul, abs_mul, abs_mul, mul_div_mul_comm,
    Real.log_mul
      (div_ne_zero (abs_ne_zero.mpr (emb1_ne_zero hx)) (abs_ne_zero.mpr (emb2_ne_zero hx)))
      (div_ne_zero (abs_ne_zero.mpr (emb1_ne_zero hy)) (abs_ne_zero.mpr (emb2_ne_zero hy))), add_div]

lemma theta_sqrt21Z_mul (z : Q21) : theta (sqrt21Z * z) = theta z := by
  unfold theta
  rw [emb1_mul, emb2_mul, abs_mul, abs_mul, emb1_sqrt21Z, emb2_sqrt21Z, abs_neg,
    mul_div_mul_left _ _ (abs_ne_zero.mpr sqrt21_pos.ne')]

lemma theta_etaZpow (k : ℤ) : theta (etaZpow k) = (k : ℝ) := by
  unfold theta
  rw [emb1_etaZpow, emb2_etaZpow, abs_of_pos (zpow_pos etaR_pos _),
    abs_of_pos (zpow_pos etaR_pos _), ← zpow_sub₀ etaR_pos.ne']
  have he : k - -k = 2 * k := by ring
  rw [he, ← Real.rpow_intCast etaR (2 * k), Real.log_rpow etaR_pos]
  push_cast
  have hne : Real.log etaR ≠ 0 := log_etaR_pos.ne'
  field_simp [hne]

lemma theta_etaZpow_mul (k : ℤ) {x : Q21} (hx : x ≠ 0) :
    theta (etaZpow k * x) = (k : ℝ) + theta x := by
  rw [theta_mul (isTP_etaZpow k).ne_zero hx, theta_etaZpow]

lemma theta_neg (z : Q21) : theta (-z) = theta z := by
  unfold theta
  rw [emb1_neg, emb2_neg, abs_neg, abs_neg]

lemma emb1_div_abs_emb2_eq_etaR_rpow {z : Q21} (h1 : 0 < emb1 z) :
    emb1 z / |emb2 z| = etaR ^ (2 * theta z) := by
  have hz : z ≠ 0 := by rintro rfl; simp at h1
  have hpos : 0 < emb1 z / |emb2 z| := div_pos h1 (abs_pos.mpr (emb2_ne_zero hz))
  rw [Real.rpow_def_of_pos etaR_pos]
  have hmul : Real.log etaR * (2 * theta z) = Real.log (emb1 z / |emb2 z|) := by
    rw [theta_of_emb1_pos h1]
    have hne : Real.log etaR ≠ 0 := log_etaR_pos.ne'
    field_simp [hne]
  rw [hmul, Real.exp_log hpos]

lemma emb1_div_emb2_eq_etaR_rpow {z : Q21} (hz : IsTP z) :
    emb1 z / emb2 z = etaR ^ (2 * theta z) := by
  have h := emb1_div_abs_emb2_eq_etaR_rpow hz.emb1_pos
  rwa [abs_of_pos hz.emb2_pos] at h

lemma isRep_iff_theta {z : Q21} :
    IsRep z ↔ 0 < emb1 z ∧ 0 ≤ theta z ∧ theta z < 1 := by
  constructor
  · intro hz
    have h2 : 0 < |emb2 z| := hz.abs_emb2_pos
    refine ⟨hz.1, ?_, ?_⟩
    · rw [theta_of_emb1_pos hz.1]
      apply div_nonneg _ two_log_etaR_pos.le
      exact Real.log_nonneg ((one_le_div h2).mpr hz.2.1)
    · rw [theta_of_emb1_pos hz.1]
      rw [div_lt_one two_log_etaR_pos]
      have h1 : emb1 z / |emb2 z| < etaR ^ 2 := (div_lt_iff₀ h2).mpr hz.2.2
      have h3 := Real.log_lt_log (div_pos hz.1 h2) h1
      rwa [Real.log_pow] at h3
  · rintro ⟨h1, h0, h1'⟩
    have hz : z ≠ 0 := by rintro rfl; simp at h1
    have h2 : 0 < |emb2 z| := abs_pos.mpr (emb2_ne_zero hz)
    refine ⟨h1, ?_, ?_⟩
    · have hlog : 0 ≤ Real.log (emb1 z / |emb2 z|) := by
        rw [theta_of_emb1_pos h1] at h0
        exact (div_nonneg_iff.mp h0).resolve_right
          (fun h => by linarith [two_log_etaR_pos]) |>.1
      have hdiv : 1 ≤ emb1 z / |emb2 z| := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_zero, Real.exp_log (div_pos h1 h2)] at this
      exact (one_le_div h2).mp hdiv
    · have hlog : Real.log (emb1 z / |emb2 z|) < 2 * Real.log etaR := by
        rw [theta_of_emb1_pos h1] at h1'
        exact (div_lt_one two_log_etaR_pos).mp h1'
      have hdiv : emb1 z / |emb2 z| < etaR ^ 2 := by
        have := Real.exp_lt_exp.mpr hlog
        rw [Real.exp_log (div_pos h1 h2)] at this
        have hp4 : Real.exp (2 * Real.log etaR) = etaR ^ 2 := by
          rw [show (2 : ℝ) * Real.log etaR = Real.log (etaR ^ 2) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos etaR_pos 2)]
        linarith
      exact (div_lt_iff₀ h2).mp hdiv

lemma isPrimary_iff_theta {z : Q21} :
    IsPrimary z ↔ IsTP z ∧ 0 ≤ theta z ∧ theta z < 1 := by
  constructor
  · intro hz
    exact ⟨hz.isTP, (isRep_iff_theta.mp hz.1).2⟩
  · rintro ⟨htp, h⟩
    exact ⟨isRep_iff_theta.mpr ⟨htp.emb1_pos, h⟩, htp.2⟩

lemma norm_neg_iff_emb2_neg {z : Q21} (h1 : 0 < emb1 z) : z.norm < 0 ↔ emb2 z < 0 := by
  have he : (z.norm : ℝ) = emb1 z * emb2 z := (emb1_mul_emb2 z).symm
  constructor
  · intro hn
    have h0 : (z.norm : ℝ) < 0 := by exact_mod_cast hn
    rw [he] at h0
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg h1.le hc]
  · intro h2
    have h0 : (z.norm : ℝ) < 0 := by rw [he]; exact mul_neg_of_pos_of_neg h1 h2
    exact_mod_cast h0

lemma emb1_star (z : Q21) : emb1 (star z) = emb2 z := by
  simp only [emb1, emb2, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, Int.cast_add,
    Int.cast_neg, one_mul]
  linear_combination -(z.im : ℝ) * phi_add_phiBar

lemma emb2_star (z : Q21) : emb2 (star z) = emb1 z := by
  simp only [emb1, emb2, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, Int.cast_add,
    Int.cast_neg, one_mul]
  linear_combination -(z.im : ℝ) * phi_add_phiBar

lemma isTP_star_iff (z : Q21) : IsTP (star z) ↔ IsTP z := by
  simp only [isTP_iff_emb, emb1_star, emb2_star, and_comm]

lemma qnorm_star (z : Q21) : qnorm (star z) = qnorm z := by
  simp [qnorm, QuadraticAlgebra.norm_star]

lemma theta_star_of_ne_zero {z : Q21} (hz : z ≠ 0) : theta (star z) = -theta z := by
  have h1 := emb1_ne_zero hz
  have h2 := emb2_ne_zero hz
  unfold theta
  rw [emb1_star, emb2_star, Real.log_div (abs_ne_zero.mpr h2) (abs_ne_zero.mpr h1),
    Real.log_div (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2)]
  ring

lemma theta_star {z : Q21} (hz : IsTP z) : theta (star z) = -theta z :=
  theta_star_of_ne_zero hz.ne_zero

lemma emb1_neg_star (z : Q21) : emb1 (-star z) = -emb2 z := by
  rw [emb1_neg, emb1_star]

lemma emb2_neg_star (z : Q21) : emb2 (-star z) = -emb1 z := by
  rw [emb2_neg, emb2_star]

lemma qnorm_neg_star (z : Q21) : qnorm (-star z) = qnorm z := by
  rw [qnorm_neg, qnorm_star]

lemma theta_neg_star {z : Q21} (hz : z ≠ 0) : theta (-star z) = -theta z := by
  rw [theta_neg, theta_star_of_ne_zero hz]

lemma negCone_neg_star_iff (z : Q21) :
    (0 < emb1 (-star z) ∧ emb2 (-star z) < 0) ↔ (0 < emb1 z ∧ emb2 z < 0) := by
  rw [emb1_neg_star, emb2_neg_star]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

def qSectorBox (X : ℝ) : Finset Q21 :=
  let B : ℤ := 32 * (⌊Real.sqrt X⌋₊ + 1)
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).image (fun p => (⟨p.1, p.2⟩ : Q21))

def qSector (X α β : ℝ) : Finset Q21 :=
  (qSectorBox X).filter (fun z => IsTP z ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β)

def qSectorNeg (X α β : ℝ) : Finset Q21 :=
  (qSectorBox X).filter
    (fun z => 0 < emb1 z ∧ emb2 z < 0 ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β)

lemma mem_qSectorBox_of {X : ℝ} (hX : 0 ≤ X) {z : Q21} (h1 : 0 < emb1 z)
    (hle : (qnorm z : ℝ) ≤ X) (hta : -2 ≤ theta z) (htb : theta z ≤ 2) :
    z ∈ qSectorBox X := by
  have hz : z ≠ 0 := by rintro rfl; simp at h1
  have h2 : 0 < |emb2 z| := abs_pos.mpr (emb2_ne_zero hz)
  have hprod : emb1 z * |emb2 z| = (qnorm z : ℝ) := by
    rw [qnorm_eq_abs_emb, abs_of_pos h1]
  have hrat : emb1 z / |emb2 z| = etaR ^ (2 * theta z) := emb1_div_abs_emb2_eq_etaR_rpow h1
  have heta4_lt : etaR ^ (4 : ℝ) < 625 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hlt : etaR ^ 4 < 5 ^ 4 := pow_lt_pow_left₀ etaR_lt_five etaR_pos.le (by norm_num)
    linarith
  have he1_le : emb1 z ≤ 25 * Real.sqrt X := by
    have hsq : (emb1 z) ^ 2 ≤ (25 * Real.sqrt X) ^ 2 := by
      have hr : emb1 z / |emb2 z| ≤ etaR ^ (4 : ℝ) := by
        rw [hrat]
        exact Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
      have he12 : (emb1 z) ^ 2 = (emb1 z / |emb2 z|) * (emb1 z * |emb2 z|) := by
        field_simp [h2.ne']
      rw [he12, hprod, mul_pow, Real.sq_sqrt hX]
      have h1' : (emb1 z / |emb2 z|) * (qnorm z : ℝ) ≤ 625 * X :=
        mul_le_mul (hr.trans heta4_lt.le) hle (Nat.cast_nonneg _) (by norm_num)
      linarith
    nlinarith [Real.sqrt_nonneg X]
  have he2_le : |emb2 z| ≤ 25 * Real.sqrt X := by
    have hsq : |emb2 z| ^ 2 ≤ (25 * Real.sqrt X) ^ 2 := by
      have hr : |emb2 z| / emb1 z ≤ etaR ^ (4 : ℝ) := by
        have hinv : |emb2 z| / emb1 z = (emb1 z / |emb2 z|)⁻¹ := by
          field_simp [h1.ne', h2.ne']
        rw [hinv, hrat, ← Real.rpow_neg etaR_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
      have he22 : |emb2 z| ^ 2 = (|emb2 z| / emb1 z) * (emb1 z * |emb2 z|) := by
        field_simp [h1.ne']
      rw [he22, hprod, mul_pow, Real.sq_sqrt hX]
      have h1' : (|emb2 z| / emb1 z) * (qnorm z : ℝ) ≤ 625 * X :=
        mul_le_mul (hr.trans heta4_lt.le) hle (Nat.cast_nonneg _) (by norm_num)
      linarith
    nlinarith [Real.sqrt_nonneg X, abs_nonneg (emb2 z)]
  have hfl : Real.sqrt X ≤ (⌊Real.sqrt X⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hlo2 := neg_abs_le (emb2 z)
  have hhi2 := le_abs_self (emb2 z)

  have hnon := Real.sqrt_nonneg X
  have him' : |(z.im : ℝ)| ≤ 12 * Real.sqrt X := by
    have hd := emb1_sub_emb2 z
    have habs : |(z.im : ℝ) * Real.sqrt 21| ≤ 50 * Real.sqrt X := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos sqrt21_pos] at habs
    linarith [mul_le_mul_of_nonneg_left sqrt21_gt.le (abs_nonneg (z.im : ℝ))]
  have hre : |(z.re : ℝ)| ≤ 32 * ((⌊Real.sqrt X⌋₊ : ℝ) + 1) := by
    have hs := emb1_add_emb2 z
    push_cast at hs
    obtain ⟨hi, hi'⟩ := abs_le.mp him'
    rw [abs_le]
    constructor <;> linarith
  have him : |(z.im : ℝ)| ≤ 32 * ((⌊Real.sqrt X⌋₊ : ℝ) + 1) := by linarith
  set B : ℤ := 32 * (⌊Real.sqrt X⌋₊ + 1)
  have hreB : |z.re| ≤ B := by
    have : |(z.re : ℝ)| ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
    exact_mod_cast this
  have himB : |z.im| ≤ B := by
    have : |(z.im : ℝ)| ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
    exact_mod_cast this
  rcases abs_le.mp hreB with ⟨hre1, hre2⟩
  rcases abs_le.mp himB with ⟨him1, him2⟩
  simp only [qSectorBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨z.re, z.im, ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩, by cases z; rfl⟩

lemma mem_qSector {X α β : ℝ} (hX : 0 ≤ X) (hα : -2 ≤ α) (hβ : β ≤ 2) {z : Q21} :
    z ∈ qSector X α β ↔ IsTP z ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β := by
  simp only [qSector, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨htp, hle, hta, htb⟩
  exact mem_qSectorBox_of hX htp.emb1_pos hle (by linarith) (by linarith)

lemma mem_qSectorNeg {X α β : ℝ} (hX : 0 ≤ X) (hα : -2 ≤ α) (hβ : β ≤ 2) {z : Q21} :
    z ∈ qSectorNeg X α β ↔
      0 < emb1 z ∧ emb2 z < 0 ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β := by
  simp only [qSectorNeg, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hc, _, hle, hta, htb⟩
  exact mem_qSectorBox_of hX hc hle (by linarith) (by linarith)

lemma qSector_zero_one_eq_qPrimaryBall {X : ℝ} (hX : 0 ≤ X) :
    qSector X 0 1 = qPrimaryBall ⌊X⌋₊ := by
  ext z
  rw [mem_qSector hX (by norm_num) (by norm_num), mem_qPrimaryBall, isPrimary_iff_theta]
  constructor
  · rintro ⟨htp, hle, h0, h1⟩
    exact ⟨⟨htp, h0, h1⟩, Nat.le_floor hle⟩
  · rintro ⟨⟨htp, h0, h1⟩, hle⟩
    exact ⟨htp, (Nat.cast_le.mpr hle).trans (Nat.floor_le hX), h0, h1⟩

def qRepNegBall (X : ℕ) : Finset Q21 := (qRepBall X).filter (fun z => z.norm < 0)

lemma mem_qRepNegBall {X : ℕ} {z : Q21} :
    z ∈ qRepNegBall X ↔ IsRep z ∧ z.norm < 0 ∧ qnorm z ≤ X := by
  simp only [qRepNegBall, Finset.mem_filter, mem_qRepBall]
  tauto

lemma qSectorNeg_zero_one_eq_qRepNegBall {X : ℝ} (hX : 0 ≤ X) :
    qSectorNeg X 0 1 = qRepNegBall ⌊X⌋₊ := by
  ext z
  rw [mem_qSectorNeg hX (by norm_num) (by norm_num), mem_qRepNegBall, isRep_iff_theta]
  constructor
  · rintro ⟨h1, h2, hle, h0, h1'⟩
    exact ⟨⟨h1, h0, h1'⟩, (norm_neg_iff_emb2_neg h1).mpr h2, Nat.le_floor hle⟩
  · rintro ⟨⟨h1, h0, h1'⟩, hn, hle⟩
    exact ⟨h1, (norm_neg_iff_emb2_neg h1).mp hn,
      (Nat.cast_le.mpr hle).trans (Nat.floor_le hX), h0, h1'⟩

lemma disjoint_qSector_qSectorNeg (X α β α' β' : ℝ) :
    Disjoint (qSector X α β) (qSectorNeg X α' β') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h1 := (Finset.mem_filter.mp hz).2.1
  have h2 := (Finset.mem_filter.mp hz').2.2.1
  linarith [h1.emb2_pos, h2]

lemma disjoint_qPrimaryBall_qRepNegBall (X : ℕ) :
    Disjoint (qPrimaryBall X) (qRepNegBall X) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h1 := (mem_qPrimaryBall.mp hz).1.2
  have h2 := (mem_qRepNegBall.mp hz').2.1
  omega

lemma qRepBall_eq_union' (X : ℕ) : qRepBall X = qPrimaryBall X ∪ qRepNegBall X := by
  ext z
  rw [Finset.mem_union, mem_qPrimaryBall, mem_qRepNegBall, mem_qRepBall]
  constructor
  · rintro ⟨hrep, hle⟩
    rcases hrep.isPrimary_or_norm_neg with hp | hn
    · exact Or.inl ⟨hp, hle⟩
    · exact Or.inr ⟨hrep, hn, hle⟩
  · rintro (⟨hp, hle⟩ | ⟨h, _, hle⟩)
    · exact ⟨hp.1, hle⟩
    · exact ⟨h, hle⟩

lemma qRepBall_eq_union {X : ℝ} (hX : 0 ≤ X) :
    qRepBall ⌊X⌋₊ = qSector X 0 1 ∪ qSectorNeg X 0 1 := by
  rw [qSector_zero_one_eq_qPrimaryBall hX, qSectorNeg_zero_one_eq_qRepNegBall hX]
  exact qRepBall_eq_union' _

lemma sum_qRepBall_split {M : Type*} [AddCommMonoid M] (X : ℕ) (f : Q21 → M) :
    ∑ z ∈ qRepBall X, f z = ∑ z ∈ qPrimaryBall X, f z + ∑ z ∈ qRepNegBall X, f z := by
  rw [qRepBall_eq_union', Finset.sum_union (disjoint_qPrimaryBall_qRepNegBall X)]

set_option maxHeartbeats 1000000 in
lemma q21_shifted_sector_count {R A B s1 s2 ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hRpos : 0 < R) (hAlo : 1 / 576 ≤ A) (hAB : A ≤ B) (hBhi : B ≤ 576) :
    ∀ (F : Finset (ℤ × ℤ)),
      (∀ p : ℤ × ℤ, p ∈ F ↔
        let u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
        let v := ρ * ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2)
        0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v) →
      |(F.card : ℝ) - (R / (2 * Real.sqrt 21)) * Real.log (B / A)| ≤
        40 * Real.sqrt R + 10 := by
  intro F hF

  let x := phi
  let y := -phiBar
  have hx : 0 < x := phi_pos
  have hy : 0 < y := neg_pos.mpr phiBar_neg
  have hxy : x * y = 5 := by dsimp [x, y]; rw [mul_neg, phi_mul_phiBar]; norm_num
  have hs : x + y = Real.sqrt 21 := by
    dsimp [x, y]; rw [← sub_eq_add_neg, phi_sub_phiBar]
  have hpb : phiBar = -y := by simp [y]
  have hApos : 0 < A := by linarith
  rcases hρ with rfl | rfl
  · have h := shifted_sector_count (ω := x) (ν := y) (s1 := s1) (s2 := s2)
        (bnd := 24) (K := 14) (A := A) (B := B)
        (by positivity) (by norm_num) (by norm_num) (by linarith [sqrt21_gt]) hRpos
        (by norm_num; exact hAlo) hAB (by norm_num; exact hBhi) F (by
          intro p
          simpa only [x, y, mul_neg, sub_neg_eq_add, one_mul] using hF p)
    rw [hs] at h
    norm_num at h
    exact h
  · have hr : 0 < y / x := div_pos hy hx
    have hlow : (9 : ℝ) / 16 ≤ y / x := by
      rw [le_div_iff₀ hx]
      dsimp [x, y, phi, phiBar]
      linarith [sqrt21_gt]
    have hhigh : y / x ≤ 1 := by
      rw [div_le_one hx]
      dsimp [x, y, phi, phiBar]
      linarith
    have hspacing : x⁻¹ + y⁻¹ = Real.sqrt 21 / 5 := by
      rw [← hs, ← hxy]
      field_simp
      <;> ring
    have hA' : 1 / (32 : ℝ)^2 ≤ A * (y / x) := by
      have hh := mul_le_mul hAlo hlow (by norm_num) hApos.le
      linarith
    have hB' : B * (y / x) ≤ 32 ^ 2 := by
      have hh := mul_le_mul hBhi hhigh hr.le (by norm_num)
      linarith
    let G : Finset (ℤ × ℤ) := F.image Prod.swap
    have hcard : G.card = F.card := Finset.card_image_of_injective F Prod.swap_injective
    have hG : ∀ p : ℤ × ℤ, p ∈ G ↔
        let u := (p.1 : ℝ) + (p.2 : ℝ) * x⁻¹ + s1 * x⁻¹
        let v := (p.1 : ℝ) - (p.2 : ℝ) * y⁻¹ + (-s2) * y⁻¹
        0 < u ∧ 0 < v ∧ u * v ≤ R / 5 ∧ (A * (y / x)) * v ≤ u ∧ u < (B * (y / x)) * v := by
      intro p
      have hmem : p ∈ G ↔ p.swap ∈ F := by
        simp only [G, Finset.mem_image]
        constructor
        · rintro ⟨q, hq, rfl⟩
          simpa using hq
        · exact fun hp => ⟨p.swap, hp, Prod.swap_swap p⟩
      rw [hmem, hF p.swap]
      let u := (p.1 : ℝ) + (p.2 : ℝ) * x⁻¹ + s1 * x⁻¹
      let v := (p.1 : ℝ) - (p.2 : ℝ) * y⁻¹ + (-s2) * y⁻¹
      have hu : (p.2 : ℝ) + (p.1 : ℝ) * phi + s1 = x * u := by
        change (p.2 : ℝ) + (p.1 : ℝ) * x + s1 = x * u
        dsimp [u]
        field_simp
        <;> ring
      have hv : (-1 : ℝ) * ((p.2 : ℝ) + (p.1 : ℝ) * phiBar + s2) = y * v := by
        rw [hpb]; dsimp [v]
        field_simp
        <;> ring
      have hmul : x * u * (y * v) = 5 * (u * v) := by rw [← hxy]; ring
      have hAeq : A * (y * v) = x * ((A * (y / x)) * v) := by field_simp <;> ring
      have hBeq : B * (y * v) = x * ((B * (y / x)) * v) := by field_simp <;> ring
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      rw [hu, hv, hmul, hAeq, hBeq, mul_pos_iff_of_pos_left hx, mul_pos_iff_of_pos_left hy,
        mul_le_mul_iff_right₀ hx, mul_lt_mul_iff_right₀ hx]
      rw [show 5 * (u * v) ≤ R ↔ u * v ≤ R / 5 by constructor <;> intro h <;> linarith]
    have h := shifted_sector_count (ω := x⁻¹) (ν := y⁻¹) (s1 := s1 * x⁻¹) (s2 := (-s2) * y⁻¹)
        (bnd := 32) (K := 36)
        (by positivity) (by norm_num) (by norm_num) (by rw [hspacing]; linarith [sqrt21_gt])
        (show 0 < R / 5 by positivity) hA' (mul_le_mul_of_nonneg_right hAB hr.le) hB' G hG
    have hmain : R / 5 / (2 * (Real.sqrt 21 / 5)) = R / (2 * Real.sqrt 21) := by
      have := sqrt21_pos
      field_simp
      <;> ring
    rw [hcard, hspacing, hmain, mul_div_mul_right B A hr.ne'] at h
    have hsqrt : 84 * Real.sqrt (R / 5) ≤ 40 * Real.sqrt R := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hRpos.le, Real.sq_sqrt (show 0 ≤ R / 5 by positivity)]
      linarith
    linarith

lemma etaR_pow_four_lt : etaR ^ 4 < 576 := by
  have h2 : etaR ^ 2 < 24 := by
    rw [etaR_sq]; unfold etaR; linarith [sqrt21_lt]
  have h0 : 0 < etaR ^ 2 := pow_pos etaR_pos 2
  have : etaR ^ 4 = etaR ^ 2 * etaR ^ 2 := by ring
  rw [this]; nlinarith

set_option maxHeartbeats 800000 in

private lemma card_signed_sector_congruence_approx {X : ℝ} (hX : 0 ≤ X) {d : Q21} (hd : d ≠ 0)
    (r : Q21) {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (S : Finset Q21)
    (hS : ∀ z, z ∈ S ↔ 0 < emb1 z ∧ 0 < σ * emb2 z ∧ (qnorm z : ℝ) ≤ X ∧
      α ≤ theta z ∧ theta z < β) :
    |((S.filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * (β - α) * (X / (qnorm d : ℝ))| ≤
    40 * Real.sqrt (X / (qnorm d : ℝ)) + 10 := by
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : S.filter (fun z => d ∣ z - r) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hz _
      rw [hS] at hz
      have hz0 : z ≠ 0 := by rintro rfl; simpa using hz.1
      have hpos : 0 < qnorm z := (qnorm_pos_iff z).mpr hz0
      have hle : (qnorm z : ℝ) ≤ 0 := hz.2.2.1
      have : (0 : ℝ) < (qnorm z : ℝ) := by exact_mod_cast hpos
      linarith
    rw [hemp, Finset.card_empty]; simp
  have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
  set d0 : Q21 := toRep d
  have hd0_rep : IsRep d0 := toRep_isRep hd
  have hd0_ne : d0 ≠ 0 := hd0_rep.ne_zero
  have hD1 : 0 < emb1 d0 := hd0_rep.1
  have hD2 : 0 < |emb2 d0| := hd0_rep.abs_emb2_pos
  have hd0_assoc : Associated d0 d := toRep_associated d
  have hd0_norm : qnorm d0 = qnorm d := qnorm_toRep d
  have hdn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  set R : ℝ := X / (qnorm d : ℝ)
  have hRpos : 0 < R := div_pos hXpos hdn_pos
  set γ : ℝ := theta d0
  have hγ_bounds : 0 ≤ γ ∧ γ < 1 := (isRep_iff_theta.mp hd0_rep).2
  obtain ⟨τ, hτ, hτ2⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ emb2 d0 = τ * |emb2 d0| := by
    rcases lt_or_gt_of_ne hd0_rep.emb2_ne_zero with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hρ : σ * τ = 1 ∨ σ * τ = -1 := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  set A : ℝ := etaR ^ (2 * (α - γ))
  set B : ℝ := etaR ^ (2 * (β - γ))
  have hE4 : etaR ^ (4 : ℝ) ≤ 576 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact etaR_pow_four_lt.le
  have hAlo : 1 / 576 ≤ A := by
    have h1 : etaR ^ (-4 : ℝ) ≤ A :=
      Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
    have h2 : (1 : ℝ) / 576 ≤ etaR ^ (-4 : ℝ) := by
      rw [Real.rpow_neg etaR_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos etaR_pos _) hE4
    exact h2.trans h1
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
  have hBhi : B ≤ 576 :=
    (Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)).trans hE4
  set s1 : ℝ := emb1 r / emb1 d0
  set s2 : ℝ := emb2 r / emb2 d0
  have hS_eq : S.filter (fun z => d ∣ z - r) = S.filter (fun z => d0 ∣ z - r) := by
    ext z; simp only [Finset.mem_filter, hd0_assoc.dvd_iff_dvd_left]
  let S' := S.filter (fun z => d0 ∣ z - r)
  let toW : Q21 → ℤ × ℤ := fun z =>
    let w := EuclideanDomain.quotient (z - r) d0
    (w.re, w.im)
  let F : Finset (ℤ × ℤ) := S'.image toW
  have hdiv_exact : ∀ z, d0 ∣ z - r → d0 * EuclideanDomain.quotient (z - r) d0 = z - r := by
    intro z hdz
    have hrem : EuclideanDomain.remainder (z - r) d0 = 0 :=
      EuclideanDomain.mod_eq_zero.mpr hdz
    have hq := EuclideanDomain.quotient_mul_add_remainder_eq (z - r) d0
    rw [hrem, add_zero] at hq
    exact hq
  have hF_card : F.card = S'.card := by
    apply Finset.card_image_of_injOn
    intro z1 hz1 z2 hz2 heq
    have h1 := hdiv_exact z1 (Finset.mem_filter.mp hz1).2
    have h2 := hdiv_exact z2 (Finset.mem_filter.mp hz2).2
    have hw_eq : EuclideanDomain.quotient (z1 - r) d0 = EuclideanDomain.quotient (z2 - r) d0 := by
      have hr : (toW z1).1 = (toW z2).1 := congrArg Prod.fst heq
      have hi : (toW z1).2 = (toW z2).2 := congrArg Prod.snd heq
      exact QuadraticAlgebra.ext hr hi
    have hsub : z1 - r = z2 - r := by rw [← h1, ← h2, hw_eq]
    linear_combination hsub
  have hd0_prod : emb1 d0 * |emb2 d0| = (qnorm d : ℝ) := by
    rw [← hd0_norm, hd0_rep.qnorm_eq]
  have hd0_rat : emb1 d0 / |emb2 d0| = etaR ^ (2 * γ) := emb1_div_abs_emb2_eq_etaR_rpow hD1
  have hF_mem : ∀ p : ℤ × ℤ, p ∈ F ↔
      let u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
      let v := (σ * τ) * ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2)
      0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v := by
    intro p
    set w : Q21 := ⟨p.1, p.2⟩
    set z : Q21 := r + d0 * w
    have hw1 : emb1 w = (p.1 : ℝ) + (p.2 : ℝ) * phi := rfl
    have hw2 : emb2 w = (p.1 : ℝ) + (p.2 : ℝ) * phiBar := rfl
    have hu_eq : emb1 z = emb1 d0 * ((p.1 : ℝ) + (p.2 : ℝ) * phi + s1) := by
      dsimp [z, s1]
      rw [emb1_add, emb1_mul, hw1]
      field_simp [hD1.ne']; ring
    have hv_eq0 : emb2 z = emb2 d0 * ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2) := by
      dsimp [z, s2]
      rw [emb2_add, emb2_mul, hw2]
      field_simp [hd0_rep.emb2_ne_zero]; ring
    have hv_eq : σ * emb2 z =
        |emb2 d0| * ((σ * τ) * ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2)) := by
      linear_combination σ * hv_eq0 +
        σ * ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2) * hτ2
    have habs : |emb2 z| = |σ * emb2 z| := by
      rcases hσ with rfl | rfl <;> simp
    have htoW_z : toW z = p := by
      have hsub : z - r = d0 * w := by dsimp [z]; ring
      have hq : EuclideanDomain.quotient (d0 * w) d0 = w := by
        have hrem : EuclideanDomain.remainder (d0 * w) d0 = 0 :=
          EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right d0 w)
        have hmul := EuclideanDomain.quotient_mul_add_remainder_eq (d0 * w) d0
        rw [hrem, add_zero] at hmul
        exact mul_left_cancel₀ hd0_ne hmul
      dsimp [toW]; rw [hsub, hq]
    have hiff_z : p ∈ F ↔ z ∈ S' := by
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨z', hz', hto⟩
        have h1 := hdiv_exact z' (Finset.mem_filter.mp hz').2
        have hw' : EuclideanDomain.quotient (z' - r) d0 = w :=
          QuadraticAlgebra.ext (congrArg Prod.fst hto) (congrArg Prod.snd hto)
        have hz'eq : z' = z := by
          have : z' - r = d0 * w := by rw [← h1, hw']
          dsimp [z]; linear_combination this
        rwa [← hz'eq]
      · intro hz
        exact Finset.mem_image.mpr ⟨z, hz, htoW_z⟩
    rw [hiff_z]
    dsimp only [S']
    rw [Finset.mem_filter, hS]
    have hdvd_z : d0 ∣ z - r := ⟨w, by dsimp [z]; ring⟩
    simp only [hdvd_z, and_true]
    set u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
    set v := (σ * τ) * ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2)
    have hpos_iff : (0 < emb1 z ∧ 0 < σ * emb2 z) ↔ 0 < u ∧ 0 < v := by
      rw [hu_eq, hv_eq, mul_pos_iff_of_pos_left hD1, mul_pos_iff_of_pos_left hD2]
    have key : 0 < u → 0 < v →
        (((qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β) ↔
          (u * v ≤ R ∧ A * v ≤ u ∧ u < B * v)) := by
      intro hu_pos hv_pos
      obtain ⟨hz1, hz2⟩ := hpos_iff.mpr ⟨hu_pos, hv_pos⟩
      have habs2 : |emb2 z| = |emb2 d0| * v := by
        rw [habs, abs_of_pos hz2, hv_eq]
      have hmul : (qnorm d : ℝ) * (u * v) = (qnorm z : ℝ) := by
        rw [qnorm_eq_abs_emb z, abs_of_pos hz1, habs2, hu_eq, ← hd0_prod]; ring
      have hrat_z : emb1 z / |emb2 z| = etaR ^ (2 * γ) * (u / v) := by
        rw [habs2, hu_eq, mul_div_mul_comm, hd0_rat]
      have hphi_z : emb1 z / |emb2 z| = etaR ^ (2 * theta z) :=
        emb1_div_abs_emb2_eq_etaR_rpow hz1
      have hsplitA : etaR ^ (2 * α) = etaR ^ (2 * γ) * A := by
        dsimp [A]; rw [← Real.rpow_add etaR_pos]; congr 1; ring
      have hsplitB : etaR ^ (2 * β) = etaR ^ (2 * γ) * B := by
        dsimp [B]; rw [← Real.rpow_add etaR_pos]; congr 1; ring
      have hnorm_iff : (qnorm z : ℝ) ≤ X ↔ u * v ≤ R := by
        dsimp [R]; rw [le_div_iff₀ hdn_pos, ← hmul, mul_comm]
      have hA_iff : α ≤ theta z ↔ A * v ≤ u := by
        constructor
        · intro hta
          rw [← le_div_iff₀ hv_pos]
          have hpow : etaR ^ (2 * α) ≤ etaR ^ (2 * theta z) :=
            Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
          rw [← hphi_z, hrat_z, hsplitA] at hpow
          exact le_of_mul_le_mul_left hpow (Real.rpow_pos_of_pos etaR_pos _)
        · intro hAv
          have hpow : etaR ^ (2 * α) ≤ etaR ^ (2 * theta z) := by
            rw [← hphi_z, hrat_z, hsplitA]
            exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hv_pos).mpr hAv)
              (Real.rpow_pos_of_pos etaR_pos _).le
          have hlog := Real.log_le_log (Real.rpow_pos_of_pos etaR_pos _) hpow
          rw [Real.log_rpow etaR_pos, Real.log_rpow etaR_pos] at hlog
          nlinarith [log_etaR_pos]
      have hB_iff : theta z < β ↔ u < B * v := by
        constructor
        · intro htb
          rw [← div_lt_iff₀ hv_pos]
          have hpow : etaR ^ (2 * theta z) < etaR ^ (2 * β) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_etaR (by linarith)
          rw [← hphi_z, hrat_z, hsplitB] at hpow
          exact lt_of_mul_lt_mul_left hpow (Real.rpow_pos_of_pos etaR_pos _).le
        · intro hBv
          have hpow : etaR ^ (2 * theta z) < etaR ^ (2 * β) := by
            rw [← hphi_z, hrat_z, hsplitB]
            exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hv_pos).mpr hBv)
              (Real.rpow_pos_of_pos etaR_pos _)
          have hlog := Real.log_lt_log (Real.rpow_pos_of_pos etaR_pos _) hpow
          rw [Real.log_rpow etaR_pos, Real.log_rpow etaR_pos] at hlog
          nlinarith [log_etaR_pos]
      rw [hnorm_iff, hA_iff, hB_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨hu_pos, hv_pos⟩ := hpos_iff.mp ⟨h1, h2⟩
      exact ⟨hu_pos, hv_pos, (key hu_pos hv_pos).mp h3⟩
    · rintro ⟨hu_pos, hv_pos, h3⟩
      obtain ⟨h1, h2⟩ := hpos_iff.mpr ⟨hu_pos, hv_pos⟩
      exact ⟨h1, h2, (key hu_pos hv_pos).mpr h3⟩
  have hbound := q21_shifted_sector_count hρ hRpos hAlo hAB hBhi F hF_mem
  have hlog : Real.log (B / A) = 2 * (β - α) * Real.log etaR := by
    dsimp [A, B]
    rw [← Real.rpow_sub etaR_pos, Real.log_rpow etaR_pos]
    ring
  rw [hS_eq]
  have hcard : ((S.filter (fun z => d0 ∣ z - r)).card : ℝ) = (F.card : ℝ) := by
    rw [hF_card]
  rw [hcard]
  have hmain : (R / (2 * Real.sqrt 21)) * Real.log (B / A) =
      (Real.log etaR / Real.sqrt 21) * (β - α) * R := by
    rw [hlog]; ring
  rw [hmain] at hbound
  exact hbound

theorem card_sector_congruence_approx_sharp {X : ℝ} (hX : 0 ≤ X) {d : Q21} (hd : d ≠ 0)
    (r : Q21) {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSector X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * (β - α) * (X / (qnorm d : ℝ))| ≤
    40 * Real.sqrt (X / (qnorm d : ℝ)) + 10 := by
  refine card_signed_sector_congruence_approx hX hd r hα hαβ hβ (σ := 1) (Or.inl rfl) _ ?_
  intro z
  rw [mem_qSector hX (by linarith) hβ, isTP_iff_emb, one_mul, and_assoc]

theorem card_sectorNeg_congruence_approx_sharp {X : ℝ} (hX : 0 ≤ X) {d : Q21} (hd : d ≠ 0)
    (r : Q21) {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSectorNeg X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * (β - α) * (X / (qnorm d : ℝ))| ≤
    40 * Real.sqrt (X / (qnorm d : ℝ)) + 10 := by
  refine card_signed_sector_congruence_approx hX hd r hα hαβ hβ (σ := -1) (Or.inr rfl) _ ?_
  intro z
  rw [mem_qSectorNeg hX (by linarith) hβ]
  have h : (0 : ℝ) < -1 * emb2 z ↔ emb2 z < 0 := by
    constructor <;> intro h <;> linarith
  rw [h]

theorem card_sector_congruence_approx {X : ℝ} (hX : 0 ≤ X) {d : Q21} (hd : d ≠ 0) (r : Q21)
    {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSector X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * (β - α) * (X / (qnorm d : ℝ))| ≤
    80 * Real.sqrt (X / (qnorm d : ℝ)) + 20 := by
  have h := card_sector_congruence_approx_sharp hX hd r hα hαβ hβ
  linarith [Real.sqrt_nonneg (X / (qnorm d : ℝ))]

theorem card_sectorNeg_congruence_approx {X : ℝ} (hX : 0 ≤ X) {d : Q21} (hd : d ≠ 0) (r : Q21)
    {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSectorNeg X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * (β - α) * (X / (qnorm d : ℝ))| ≤
    80 * Real.sqrt (X / (qnorm d : ℝ)) + 20 := by
  have h := card_sectorNeg_congruence_approx_sharp hX hd r hα hαβ hβ
  linarith [Real.sqrt_nonneg (X / (qnorm d : ℝ))]

theorem card_qPrimaryBall_congruence_approx_sharp (X : ℕ) {d : Q21} (hd : d ≠ 0) (r : Q21) :
    |(((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 := by
  have h := card_sector_congruence_approx_sharp (X := (X : ℝ)) (Nat.cast_nonneg X) hd r
    (α := 0) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [qSector_zero_one_eq_qPrimaryBall (Nat.cast_nonneg X), Nat.floor_natCast] at h
  simpa using h

theorem card_qRepNegBall_congruence_approx_sharp (X : ℕ) {d : Q21} (hd : d ≠ 0) (r : Q21) :
    |(((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 := by
  have h := card_sectorNeg_congruence_approx_sharp (X := (X : ℝ)) (Nat.cast_nonneg X) hd r
    (α := 0) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [qSectorNeg_zero_one_eq_qRepNegBall (Nat.cast_nonneg X), Nat.floor_natCast] at h
  simpa using h

theorem card_qPrimaryBall_congruence_approx (X : ℕ) {d : Q21} (hd : d ≠ 0) (r : Q21) :
    |(((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    80 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 20 := by
  have h := card_qPrimaryBall_congruence_approx_sharp X hd r
  linarith [Real.sqrt_nonneg ((X : ℝ) / (qnorm d : ℝ))]

theorem card_qRepNegBall_congruence_approx (X : ℕ) {d : Q21} (hd : d ≠ 0) (r : Q21) :
    |(((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 21) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    80 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 20 := by
  have h := card_qRepNegBall_congruence_approx_sharp X hd r
  linarith [Real.sqrt_nonneg ((X : ℝ) / (qnorm d : ℝ))]

theorem card_qRepBall_congruence_approx (X : ℕ) {d : Q21} (hd : d ≠ 0) (r : Q21) :
    |(((qRepBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (2 * Real.log etaR / Real.sqrt 21) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    80 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 20 := by
  have h1 := card_qPrimaryBall_congruence_approx_sharp X hd r
  have h2 := card_qRepNegBall_congruence_approx_sharp X hd r
  have hcard : (((qRepBall X).filter (fun z => d ∣ z - r)).card : ℝ) =
      (((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) +
      (((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) := by
    rw [qRepBall_eq_union', Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (disjoint_qPrimaryBall_qRepNegBall X)), Nat.cast_add]
  rw [hcard]
  have hrew : (((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) +
      (((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (2 * Real.log etaR / Real.sqrt 21) * ((X : ℝ) / (qnorm d : ℝ)) =
      ((((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
        (Real.log etaR / Real.sqrt 21) * ((X : ℝ) / (qnorm d : ℝ))) +
      ((((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
        (Real.log etaR / Real.sqrt 21) * ((X : ℝ) / (qnorm d : ℝ))) := by
    ring
  rw [hrew]
  exact (abs_add_le _ _).trans (by linarith)

theorem card_qPrimaryBall_approx (X : ℕ) :
    |((qPrimaryBall X).card : ℝ) - (Real.log etaR / Real.sqrt 21) * (X : ℝ)| ≤
    80 * Real.sqrt (X : ℝ) + 20 := by
  have h := card_qPrimaryBall_congruence_approx X (d := 1) one_ne_zero 0
  have hfilt : (qPrimaryBall X).filter (fun z => (1 : Q21) ∣ z - 0) = qPrimaryBall X := by
    ext z; simp
  rw [hfilt, qnorm_one] at h
  simpa using h

theorem card_qRepNegBall_approx (X : ℕ) :
    |((qRepNegBall X).card : ℝ) - (Real.log etaR / Real.sqrt 21) * (X : ℝ)| ≤
    80 * Real.sqrt (X : ℝ) + 20 := by
  have h := card_qRepNegBall_congruence_approx X (d := 1) one_ne_zero 0
  have hfilt : (qRepNegBall X).filter (fun z => (1 : Q21) ∣ z - 0) = qRepNegBall X := by
    ext z; simp
  rw [hfilt, qnorm_one] at h
  simpa using h

theorem card_qRepBall_approx (X : ℕ) :
    |((qRepBall X).card : ℝ) - (2 * Real.log etaR / Real.sqrt 21) * (X : ℝ)| ≤
    80 * Real.sqrt (X : ℝ) + 20 := by
  have h := card_qRepBall_congruence_approx X (d := 1) one_ne_zero 0
  have hfilt : (qRepBall X).filter (fun z => (1 : Q21) ∣ z - 0) = qRepBall X := by
    ext z; simp
  rw [hfilt, qnorm_one] at h
  simpa using h

lemma log_etaR_lt_three : Real.log etaR < 3 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr etaR_pos)
  rw [Real.log_sqrt etaR_pos.le] at h
  have hs : Real.sqrt etaR < 5 / 2 := by
    nlinarith [Real.sq_sqrt etaR_pos.le, Real.sqrt_nonneg etaR, etaR_lt_five]
  linarith

private lemma sqrt_natCast_le_self {X : ℕ} (hX : 1 ≤ X) : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have : Real.sqrt (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; nlinarith
  nlinarith [Real.sqrt_nonneg (X : ℝ)]

private lemma half_coef_le_one : Real.log etaR / Real.sqrt 21 ≤ 1 := by
  rw [div_le_one (by linarith [sqrt21_pos])]; linarith [sqrt21_gt, log_etaR_lt_three]

lemma card_qPrimaryBall_le_linear {X : ℕ} (hX : 1 ≤ X) :
    ((qPrimaryBall X).card : ℝ) ≤ 120 * (X : ℝ) := by
  have h := (abs_le.mp (card_qPrimaryBall_approx X)).2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hsr := sqrt_natCast_le_self hX
  have hcoef := half_coef_le_one
  nlinarith

lemma card_qRepNegBall_le_linear {X : ℕ} (hX : 1 ≤ X) :
    ((qRepNegBall X).card : ℝ) ≤ 120 * (X : ℝ) := by
  have h := (abs_le.mp (card_qRepNegBall_approx X)).2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hsr := sqrt_natCast_le_self hX
  have hcoef := half_coef_le_one
  nlinarith

lemma card_qRepBall_le_linear {X : ℕ} (hX : 1 ≤ X) :
    ((qRepBall X).card : ℝ) ≤ 240 * (X : ℝ) := by
  have h1 := card_qPrimaryBall_le_linear hX
  have h2 := card_qRepNegBall_le_linear hX
  have hc : ((qRepBall X).card : ℝ) =
      ((qPrimaryBall X).card : ℝ) + ((qRepNegBall X).card : ℝ) := by
    rw [qRepBall_eq_union', Finset.card_union_of_disjoint
      (disjoint_qPrimaryBall_qRepNegBall X), Nat.cast_add]
  linarith

end

end Q21Mitsui
