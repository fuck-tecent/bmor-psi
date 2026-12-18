import Mathlib
import Conjectures.BenGreen.PyjamaPower.Defs

/-!
# Section 3: Rational Rotations (`lem_approx`)

Self-contained formalization of Section 3 of Korsky (2026):
- Gaussian rounding and 25-element difference box.
- Explicit quotient homomorphisms `ℤ[i] →+* ZMod (P ^ a)` for primes `P ≡ 1 (mod 4)`.
- Rational rotation representatives of `(ZMod (P ^ a))ˣ` with small common denominator.
- Second-moment discrepancy bound on `ZMod P` and `lem_pair`.
- Pairing, periodicity, and hitting-set net yielding `lem_spacing` and `lem_approx`.
-/

noncomputable section

namespace PyjamaUpper.Sec3

open Finset Real
open scoped BigOperators

/-! ## Part 1: Gaussian Rounding and Bounded Difference Box -/

def roundG (z : ℂ) : GaussianInt :=
  ⟨round z.re, round z.im⟩

lemma abs_re_sub_roundG (z : ℂ) : |z.re - ((roundG z).re : ℝ)| ≤ 1 / 2 :=
  abs_sub_round z.re

lemma abs_im_sub_roundG (z : ℂ) : |z.im - ((roundG z).im : ℝ)| ≤ 1 / 2 :=
  abs_sub_round z.im

lemma norm_sub_roundG_le_one (z : ℂ) : ‖z - gaussToC (roundG z)‖ ≤ 1 := by
  have hsq : ‖z - gaussToC (roundG z)‖ ^ 2 ≤ 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : |(z - gaussToC (roundG z)).re| ≤ 1 / 2 := by
      simpa [gaussToC_re] using abs_re_sub_roundG z
    have him : |(z - gaussToC (roundG z)).im| ≤ 1 / 2 := by
      simpa [gaussToC_im] using abs_im_sub_roundG z
    have hr2 : (z - gaussToC (roundG z)).re * (z - gaussToC (roundG z)).re ≤ 1 / 4 := by
      have h1 := abs_le.mp hre
      nlinarith
    have hi2 : (z - gaussToC (roundG z)).im * (z - gaussToC (roundG z)).im ≤ 1 / 4 := by
      have h1 := abs_le.mp him
      nlinarith
    linarith
  nlinarith [norm_nonneg (z - gaussToC (roundG z))]

def box2 : Finset GaussianInt :=
  ((Finset.Icc (-2 : ℤ) 2) ×ˢ (Finset.Icc (-2 : ℤ) 2)).image (fun p => ⟨p.1, p.2⟩)

lemma card_box2_le : box2.card ≤ 25 := by
  calc box2.card ≤ ((Finset.Icc (-2 : ℤ) 2) ×ˢ (Finset.Icc (-2 : ℤ) 2)).card := Finset.card_image_le
    _ = 25 := by decide

lemma sub_roundG_sub_mem_box2 {x y : ℂ} {A : GaussianInt}
    (hw : ‖x - y - gaussToC A‖ ≤ 1) :
    roundG x - roundG y - A ∈ box2 := by
  set d : GaussianInt := roundG x - roundG y - A
  have hdre : |(d.re : ℝ)| ≤ 2 := by
    have h1 : |((roundG x).re : ℝ) - x.re| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_re_sub_roundG x
    have h2 : |y.re - ((roundG y).re : ℝ)| ≤ 1 / 2 := abs_re_sub_roundG y
    have h3 : |(x - y - gaussToC A).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans hw
    have heq : (d.re : ℝ) = (((roundG x).re : ℝ) - x.re) + (y.re - ((roundG y).re : ℝ)) +
        (x - y - gaussToC A).re := by
      simp [d, gaussToC_re]; ring
    rw [heq]
    calc |(((roundG x).re : ℝ) - x.re) + (y.re - ((roundG y).re : ℝ)) + (x - y - gaussToC A).re|
        ≤ |(((roundG x).re : ℝ) - x.re) + (y.re - ((roundG y).re : ℝ))| +
            |(x - y - gaussToC A).re| := abs_add_le _ _
      _ ≤ |((roundG x).re : ℝ) - x.re| + |y.re - ((roundG y).re : ℝ)| +
            |(x - y - gaussToC A).re| := by linarith [abs_add_le (((roundG x).re : ℝ) - x.re) (y.re - ((roundG y).re : ℝ))]
      _ ≤ 2 := by linarith
  have hdim : |(d.im : ℝ)| ≤ 2 := by
    have h1 : |((roundG x).im : ℝ) - x.im| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_im_sub_roundG x
    have h2 : |y.im - ((roundG y).im : ℝ)| ≤ 1 / 2 := abs_im_sub_roundG y
    have h3 : |(x - y - gaussToC A).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans hw
    have heq : (d.im : ℝ) = (((roundG x).im : ℝ) - x.im) + (y.im - ((roundG y).im : ℝ)) +
        (x - y - gaussToC A).im := by
      simp [d, gaussToC_im]; ring
    rw [heq]
    calc |(((roundG x).im : ℝ) - x.im) + (y.im - ((roundG y).im : ℝ)) + (x - y - gaussToC A).im|
        ≤ |(((roundG x).im : ℝ) - x.im) + (y.im - ((roundG y).im : ℝ))| +
            |(x - y - gaussToC A).im| := abs_add_le _ _
      _ ≤ |((roundG x).im : ℝ) - x.im| + |y.im - ((roundG y).im : ℝ)| +
            |(x - y - gaussToC A).im| := by linarith [abs_add_le (((roundG x).im : ℝ) - x.im) (y.im - ((roundG y).im : ℝ))]
      _ ≤ 2 := by linarith
  have hreZ : -2 ≤ d.re ∧ d.re ≤ 2 := by
    have h := abs_le.mp hdre
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have himZ : -2 ≤ d.im ∧ d.im ≤ 2 := by
    have h := abs_le.mp hdim
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  refine Finset.mem_image.mpr ⟨(d.re, d.im), ?_, by ext <;> rfl⟩
  simp [Finset.mem_product, Finset.mem_Icc, hreZ, himZ]

lemma norm_gaussToC_ge_one {a : GaussianInt} (ha : a ≠ 0) :
    (1 : ℝ) ≤ ‖gaussToC a‖ := by
  have hne : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (by ext <;> simp [h.1, h.2])
  have hsq : (1 : ℝ) ≤ ‖gaussToC a‖ ^ 2 := by
    rw [norm_gaussToC_sq]
    rcases hne with hr | hi
    · have : (1 : ℤ) ≤ a.re ^ 2 := by
        have := Int.one_le_abs hr
        nlinarith [sq_abs a.re]
      have : (1 : ℝ) ≤ (a.re : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (a.im : ℝ)]
    · have : (1 : ℤ) ≤ a.im ^ 2 := by
        have := Int.one_le_abs hi
        nlinarith [sq_abs a.im]
      have : (1 : ℝ) ≤ (a.im : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (a.re : ℝ)]
  nlinarith [norm_nonneg (gaussToC a)]

lemma gaussianInt_norm_nonneg (a : GaussianInt) : 0 ≤ a.norm := by
  simp [Zsqrtd.norm]
  nlinarith [sq_nonneg a.re, sq_nonneg a.im]

lemma gaussianInt_norm_eq_natAbs (a : GaussianInt) :
    (a.norm.natAbs : ℤ) = a.norm :=
  Int.natAbs_of_nonneg (gaussianInt_norm_nonneg a)

lemma gaussianInt_mul_star (a : GaussianInt) :
    a * star a = (a.norm : GaussianInt) := by
  ext
  · simp [Zsqrtd.norm]
  · simp; ring

lemma gaussianInt_star_mul (a : GaussianInt) :
    star a * a = (a.norm : GaussianInt) := by
  rw [mul_comm, gaussianInt_mul_star]

/-! ## Part 2: Splitting Prime `P ≡ 1 (mod 4)` and `modPi` Homomorphisms -/

structure SplitPrime where
  P : ℕ
  hP : P.Prime
  hP4 : P % 4 = 1
  a₀ : ℕ
  b₀ : ℕ
  hsq : a₀ ^ 2 + b₀ ^ 2 = P

namespace SplitPrime

def ofPrime {P : ℕ} (hP : P.Prime) (hP4 : P % 4 = 1) : SplitPrime := by
  haveI : Fact P.Prime := ⟨hP⟩
  have hne3 : P % 4 ≠ 3 := by omega
  have hex := Nat.Prime.sq_add_sq hne3
  exact ⟨P, hP, hP4, hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec⟩

variable (sp : SplitPrime)

lemma P_ge_five : 5 ≤ sp.P := by
  have := sp.hP.two_le
  have := sp.hP4
  omega

lemma P_ne_two : sp.P ≠ 2 := by
  have := sp.P_ge_five; omega

lemma odd_P : Odd sp.P := by
  have := sp.hP4
  exact ⟨sp.P / 2, by omega⟩

lemma neZero_P_pow (a : ℕ) : NeZero (sp.P ^ a) :=
  ⟨pow_ne_zero a sp.hP.ne_zero⟩

def pi : GaussianInt := ⟨(sp.a₀ : ℤ), (sp.b₀ : ℤ)⟩

lemma pi_norm : sp.pi.norm = (sp.P : ℤ) := by
  simp only [pi, Zsqrtd.norm, neg_mul, sub_neg_eq_add]
  have h : (sp.a₀ : ℤ) * (sp.a₀ : ℤ) + (sp.b₀ : ℤ) * (sp.b₀ : ℤ) = (sp.P : ℤ) := by
    have := sp.hsq
    zify at this
    linarith [sq (sp.a₀ : ℤ), sq (sp.b₀ : ℤ)]
  linarith

lemma pi_mul_star : sp.pi * star sp.pi = (sp.P : GaussianInt) := by
  rw [gaussianInt_mul_star, sp.pi_norm]
  rfl

lemma pi_pow_mul_star (a : ℕ) :
    sp.pi ^ a * (star sp.pi) ^ a = ((sp.P ^ a : ℕ) : GaussianInt) := by
  rw [← mul_pow, sp.pi_mul_star]
  simp

lemma norm_gaussToC_pi : ‖gaussToC sp.pi‖ = Real.sqrt (sp.P : ℝ) := by
  have hsq : ‖gaussToC sp.pi‖ ^ 2 = (sp.P : ℝ) := by
    rw [norm_gaussToC_eq_sqrt_norm, sp.pi_norm]
    norm_cast
  rw [← Real.sqrt_sq (norm_nonneg (gaussToC sp.pi)), hsq]

lemma gaussToC_pi_ne_zero : gaussToC sp.pi ≠ 0 := by
  intro h
  have h1 := sp.norm_gaussToC_pi
  rw [h, norm_zero] at h1
  have hpos : (0 : ℝ) < Real.sqrt (sp.P : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast sp.hP.pos)
  linarith

lemma a₀_pos' : 0 < sp.a₀ ∧ sp.a₀ < sp.P ∧ 0 < sp.b₀ ∧ sp.b₀ < sp.P := by
  have ha0 : sp.a₀ ≠ 0 := by
    intro ha
    have hb : sp.b₀ * sp.b₀ = sp.P := by nlinarith [sp.hsq]
    rcases sp.hP.eq_one_or_self_of_dvd sp.b₀ (dvd_of_mul_left_eq sp.b₀ hb) with h1 | hP
    · rw [h1] at hb; have := sp.hP.two_le; omega
    · rw [hP] at hb; nlinarith [sp.hP.two_le]
  have hb0 : sp.b₀ ≠ 0 := by
    intro hb
    have ha : sp.a₀ * sp.a₀ = sp.P := by nlinarith [sp.hsq]
    rcases sp.hP.eq_one_or_self_of_dvd sp.a₀ (dvd_of_mul_left_eq sp.a₀ ha) with h1 | hP
    · rw [h1] at ha; have := sp.hP.two_le; omega
    · rw [hP] at ha; nlinarith [sp.hP.two_le]
  have ha_lt : sp.a₀ < sp.P := by nlinarith [sp.hsq, sp.hP.two_le]
  have hb_lt : sp.b₀ < sp.P := by nlinarith [sp.hsq, sp.hP.two_le]
  exact ⟨Nat.pos_of_ne_zero ha0, ha_lt, Nat.pos_of_ne_zero hb0, hb_lt⟩

lemma not_dvd_a₀ : ¬ (sp.P ∣ sp.a₀) := by
  intro h
  have h1 := Nat.le_of_dvd sp.a₀_pos'.1 h
  have h2 := sp.a₀_pos'.2.1
  omega

lemma not_dvd_b₀ : ¬ (sp.P ∣ sp.b₀) := by
  intro h
  have h1 := Nat.le_of_dvd sp.a₀_pos'.2.2.1 h
  have h2 := sp.a₀_pos'.2.2.2
  omega

/-- Congruence `ϖ^(a+1) ≡ (2a₀)^a * ϖ (mod P)` in `ℤ[i]`, showing `P ∤ (ϖ^a).im`. -/
lemma pi_pow_mod_P (a : ℕ) :
    ((sp.pi ^ (a + 1)).re : ZMod sp.P) = ((2 * sp.a₀ : ℕ) : ZMod sp.P) ^ a * (sp.a₀ : ZMod sp.P) ∧
    ((sp.pi ^ (a + 1)).im : ZMod sp.P) = ((2 * sp.a₀ : ℕ) : ZMod sp.P) ^ a * (sp.b₀ : ZMod sp.P) := by
  induction a with
  | zero =>
    simp [pi]
  | succ k ih =>
    have hrec : sp.pi ^ (k + 2) = (2 * (sp.a₀ : ℤ) : GaussianInt) * sp.pi ^ (k + 1) -
        (sp.P : GaussianInt) * sp.pi ^ k := by
      have hsqG : sp.pi ^ 2 = (2 * (sp.a₀ : ℤ) : GaussianInt) * sp.pi - (sp.P : GaussianInt) := by
        have hsum : sp.pi + star sp.pi = (2 * (sp.a₀ : ℤ) : GaussianInt) := by
          ext
          · simp [pi]; ring
          · simp [pi]
        calc sp.pi ^ 2 = (sp.pi + star sp.pi) * sp.pi - sp.pi * star sp.pi := by ring
          _ = (2 * (sp.a₀ : ℤ) : GaussianInt) * sp.pi - (sp.P : GaussianInt) := by
            rw [hsum, sp.pi_mul_star]
      calc sp.pi ^ (k + 2) = sp.pi ^ 2 * sp.pi ^ k := by ring
        _ = ((2 * (sp.a₀ : ℤ) : GaussianInt) * sp.pi - (sp.P : GaussianInt)) * sp.pi ^ k := by
          rw [hsqG]
        _ = (2 * (sp.a₀ : ℤ) : GaussianInt) * sp.pi ^ (k + 1) - (sp.P : GaussianInt) * sp.pi ^ k := by
          ring
    rw [hrec]
    constructor
    · have hre_eq : ((2 * (sp.a₀ : ℤ) : GaussianInt) * sp.pi ^ (k + 1) -
          (sp.P : GaussianInt) * sp.pi ^ k).re =
          2 * (sp.a₀ : ℤ) * (sp.pi ^ (k + 1)).re - (sp.P : ℤ) * (sp.pi ^ k).re := by
        simp
      rw [hre_eq]
      push_cast
      rw [ZMod.natCast_self, zero_mul, sub_zero, ih.1]
      push_cast; ring
    · have him_eq : ((2 * (sp.a₀ : ℤ) : GaussianInt) * sp.pi ^ (k + 1) -
          (sp.P : GaussianInt) * sp.pi ^ k).im =
          2 * (sp.a₀ : ℤ) * (sp.pi ^ (k + 1)).im - (sp.P : ℤ) * (sp.pi ^ k).im := by
        simp
      rw [him_eq]
      push_cast
      rw [ZMod.natCast_self, zero_mul, sub_zero, ih.2]
      push_cast; ring

lemma pi_pow_im_not_dvd_P (a : ℕ) (ha : 1 ≤ a) :
    ¬ ((sp.P : ℤ) ∣ (sp.pi ^ a).im) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  intro hdvd
  have h0 : ((sp.pi ^ (k + 1)).im : ZMod sp.P) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  rw [(sp.pi_pow_mod_P k).2] at h0
  have : Fact sp.P.Prime := ⟨sp.hP⟩
  rcases mul_eq_zero.mp h0 with h1 | h2
  · have h2a : ((2 * sp.a₀ : ℕ) : ZMod sp.P) = 0 := eq_zero_of_pow_eq_zero h1
    rw [ZMod.natCast_eq_zero_iff] at h2a
    rcases sp.hP.dvd_mul.mp h2a with h2d | had
    · have := Nat.le_of_dvd (by omega) h2d; have := sp.P_ge_five; omega
    · exact sp.not_dvd_a₀ had
  · rw [ZMod.natCast_eq_zero_iff] at h2
    exact sp.not_dvd_b₀ h2

lemma isUnit_pi_pow_im (a : ℕ) (ha : 1 ≤ a) :
    IsUnit (((sp.pi ^ a).im : ℤ) : ZMod (sp.P ^ a)) := by
  have hcopP : Nat.Coprime (sp.pi ^ a).im.natAbs sp.P := by
    rw [Nat.coprime_comm]
    refine sp.hP.coprime_iff_not_dvd.mpr fun hd => ?_
    exact sp.pi_pow_im_not_dvd_P a ha (Int.natCast_dvd.mpr hd)
  have hcop : Nat.Coprime (sp.pi ^ a).im.natAbs (sp.P ^ a) := hcopP.pow_right a
  have hunitNat : IsUnit (((sp.pi ^ a).im.natAbs : ℕ) : ZMod (sp.P ^ a)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq (sp.pi ^ a).im with heq | heq
  · rw [heq]; simpa using hunitNat
  · rw [heq]; simpa using hunitNat.neg

/-- Canonical square root of `-1` in `ZMod (P^a)` with `A_a + B_a * iota a = 0`. -/
def iota (a : ℕ) : ZMod (sp.P ^ a) :=
  -(((sp.pi ^ a).re : ℤ) : ZMod (sp.P ^ a)) * (((sp.pi ^ a).im : ℤ) : ZMod (sp.P ^ a))⁻¹

lemma pi_pow_sq_sum (a : ℕ) :
    (sp.pi ^ a).re ^ 2 + (sp.pi ^ a).im ^ 2 = (sp.P ^ a : ℤ) := by
  have hR : ((sp.pi ^ a).re : ℝ) ^ 2 + ((sp.pi ^ a).im : ℝ) ^ 2 = ((sp.P ^ a : ℕ) : ℝ) := by
    rw [← norm_gaussToC_sq, map_pow, norm_pow, ← pow_mul, mul_comm a 2, pow_mul,
        norm_gaussToC_eq_sqrt_norm, sp.pi_norm]
    norm_cast
  exact_mod_cast hR

lemma iota_sq (a : ℕ) (ha : 1 ≤ a) : sp.iota a ^ 2 = -1 := by
  have : NeZero (sp.P ^ a) := sp.neZero_P_pow a
  set A : ZMod (sp.P ^ a) := (((sp.pi ^ a).re : ℤ) : ZMod (sp.P ^ a))
  set B : ZMod (sp.P ^ a) := (((sp.pi ^ a).im : ℤ) : ZMod (sp.P ^ a))
  have hBu : IsUnit B := sp.isUnit_pi_pow_im a ha
  have hBinv : B * B⁻¹ = 1 := ZMod.mul_inv_of_unit B hBu
  have hsum : A ^ 2 + B ^ 2 = 0 := by
    have hZ := congr_arg (Int.cast : ℤ → ZMod (sp.P ^ a)) (sp.pi_pow_sq_sum a)
    push_cast at hZ
    rw [← Nat.cast_pow, ZMod.natCast_self] at hZ
    exact hZ
  change (-A * B⁻¹) ^ 2 = -1
  calc (-A * B⁻¹) ^ 2 = A ^ 2 * (B⁻¹) ^ 2 := by ring
    _ = (-(B ^ 2)) * (B⁻¹) ^ 2 := by rw [eq_neg_of_add_eq_zero_left hsum]
    _ = -(B * B⁻¹) ^ 2 := by ring
    _ = -1 := by rw [hBinv]; ring

/-- Explicit ring homomorphism `ℤ[i] →+* ZMod (P^a)` with kernel `ϖ^a ℤ[i]`. -/
def modPi (a : ℕ) (ha : 1 ≤ a) : GaussianInt →+* ZMod (sp.P ^ a) where
  toFun z := (z.re : ZMod (sp.P ^ a)) + (z.im : ZMod (sp.P ^ a)) * sp.iota a
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ZMod (sp.P ^ a)) + ((x.im + y.im : ℤ) : ZMod (sp.P ^ a)) * sp.iota a = _
    push_cast; ring
  map_mul' x y := by
    change ((x.re * y.re + (-1) * x.im * y.im : ℤ) : ZMod (sp.P ^ a)) +
        ((x.re * y.im + x.im * y.re : ℤ) : ZMod (sp.P ^ a)) * sp.iota a = _
    push_cast
    have hi2 : sp.iota a ^ 2 = -1 := sp.iota_sq a ha
    calc (x.re : ZMod (sp.P ^ a)) * (y.re : ZMod (sp.P ^ a)) +
          -1 * (x.im : ZMod (sp.P ^ a)) * (y.im : ZMod (sp.P ^ a)) +
          ((x.re : ZMod (sp.P ^ a)) * (y.im : ZMod (sp.P ^ a)) +
            (x.im : ZMod (sp.P ^ a)) * (y.re : ZMod (sp.P ^ a))) * sp.iota a
        = (x.re : ZMod (sp.P ^ a)) * (y.re : ZMod (sp.P ^ a)) +
          (x.im : ZMod (sp.P ^ a)) * (y.im : ZMod (sp.P ^ a)) * sp.iota a ^ 2 +
          ((x.re : ZMod (sp.P ^ a)) * (y.im : ZMod (sp.P ^ a)) +
            (x.im : ZMod (sp.P ^ a)) * (y.re : ZMod (sp.P ^ a))) * sp.iota a := by
          rw [hi2]; ring
      _ = ((x.re : ZMod (sp.P ^ a)) + (x.im : ZMod (sp.P ^ a)) * sp.iota a) *
          ((y.re : ZMod (sp.P ^ a)) + (y.im : ZMod (sp.P ^ a)) * sp.iota a) := by ring

lemma modPi_pi_pow (a : ℕ) (ha : 1 ≤ a) : sp.modPi a ha (sp.pi ^ a) = 0 := by
  have : NeZero (sp.P ^ a) := sp.neZero_P_pow a
  set B : ZMod (sp.P ^ a) := (((sp.pi ^ a).im : ℤ) : ZMod (sp.P ^ a))
  have hBinv : B * B⁻¹ = 1 := ZMod.mul_inv_of_unit B (sp.isUnit_pi_pow_im a ha)
  change (((sp.pi ^ a).re : ℤ) : ZMod (sp.P ^ a)) +
    B * (-(((sp.pi ^ a).re : ℤ) : ZMod (sp.P ^ a)) * B⁻¹) = 0
  calc (((sp.pi ^ a).re : ℤ) : ZMod (sp.P ^ a)) +
        B * (-(((sp.pi ^ a).re : ℤ) : ZMod (sp.P ^ a)) * B⁻¹)
      = (((sp.pi ^ a).re : ℤ) : ZMod (sp.P ^ a)) * (1 - B * B⁻¹) := by ring
    _ = 0 := by rw [hBinv]; ring

lemma modPi_eq_zero_iff_dvd (a : ℕ) (ha : 1 ≤ a) (z : GaussianInt) :
    sp.modPi a ha z = 0 ↔ sp.pi ^ a ∣ z := by
  have : NeZero (sp.P ^ a) := sp.neZero_P_pow a
  constructor
  · intro hz
    set A : ℤ := (sp.pi ^ a).re
    set B : ℤ := (sp.pi ^ a).im
    have hBu : IsUnit (B : ZMod (sp.P ^ a)) := sp.isUnit_pi_pow_im a ha
    have hBinv : (B : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hBu
    have hmul : (B : ZMod (sp.P ^ a)) * (z.re : ZMod (sp.P ^ a)) -
        (A : ZMod (sp.P ^ a)) * (z.im : ZMod (sp.P ^ a)) = 0 := by
      have h1 : (B : ZMod (sp.P ^ a)) * sp.modPi a ha z = 0 := by rw [hz, mul_zero]
      change (B : ZMod (sp.P ^ a)) * ((z.re : ZMod (sp.P ^ a)) +
        (z.im : ZMod (sp.P ^ a)) * (-(A : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a))⁻¹)) = 0 at h1
      calc (B : ZMod (sp.P ^ a)) * (z.re : ZMod (sp.P ^ a)) -
            (A : ZMod (sp.P ^ a)) * (z.im : ZMod (sp.P ^ a))
          = (B : ZMod (sp.P ^ a)) * (z.re : ZMod (sp.P ^ a)) -
            (A : ZMod (sp.P ^ a)) * (z.im : ZMod (sp.P ^ a)) *
              ((B : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a))⁻¹) := by rw [hBinv, mul_one]
        _ = (B : ZMod (sp.P ^ a)) * ((z.re : ZMod (sp.P ^ a)) +
            (z.im : ZMod (sp.P ^ a)) * (-(A : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a))⁻¹)) := by ring
        _ = 0 := h1
    have hsum : (A : ZMod (sp.P ^ a)) ^ 2 + (B : ZMod (sp.P ^ a)) ^ 2 = 0 := by
      have hZ := congr_arg (Int.cast : ℤ → ZMod (sp.P ^ a)) (sp.pi_pow_sq_sum a)
      push_cast at hZ; rw [← Nat.cast_pow, ZMod.natCast_self] at hZ; exact hZ
    have hre0 : (z.re : ZMod (sp.P ^ a)) * (A : ZMod (sp.P ^ a)) +
        (z.im : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a)) = 0 := by
      have hBmul : (B : ZMod (sp.P ^ a)) * ((z.re : ZMod (sp.P ^ a)) * (A : ZMod (sp.P ^ a)) +
          (z.im : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a))) = 0 := by
        calc (B : ZMod (sp.P ^ a)) * ((z.re : ZMod (sp.P ^ a)) * (A : ZMod (sp.P ^ a)) +
              (z.im : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a)))
            = ((B : ZMod (sp.P ^ a)) * (z.re : ZMod (sp.P ^ a)) -
                (A : ZMod (sp.P ^ a)) * (z.im : ZMod (sp.P ^ a))) * (A : ZMod (sp.P ^ a)) +
              (z.im : ZMod (sp.P ^ a)) * ((A : ZMod (sp.P ^ a)) ^ 2 + (B : ZMod (sp.P ^ a)) ^ 2) := by ring
          _ = 0 := by rw [hmul, hsum]; ring
      exact hBu.mul_right_eq_zero.mp hBmul
    have him0 : (z.im : ZMod (sp.P ^ a)) * (A : ZMod (sp.P ^ a)) -
        (z.re : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a)) = 0 := by
      calc (z.im : ZMod (sp.P ^ a)) * (A : ZMod (sp.P ^ a)) -
            (z.re : ZMod (sp.P ^ a)) * (B : ZMod (sp.P ^ a))
          = -((B : ZMod (sp.P ^ a)) * (z.re : ZMod (sp.P ^ a)) -
              (A : ZMod (sp.P ^ a)) * (z.im : ZMod (sp.P ^ a))) := by ring
        _ = 0 := by rw [hmul, neg_zero]
    have hdre : ((sp.P ^ a : ℕ) : ℤ) ∣ (z.re * A + z.im * B) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hre0
    have hdim : ((sp.P ^ a : ℕ) : ℤ) ∣ (z.im * A - z.re * B) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact him0
    obtain ⟨qr, hqr⟩ := hdre
    obtain ⟨qi, hqi⟩ := hdim
    refine ⟨⟨qr, qi⟩, ?_⟩
    have hprod : z * (star sp.pi) ^ a = sp.pi ^ a * ⟨qr, qi⟩ * (star sp.pi) ^ a := by
      have hstar : (star sp.pi) ^ a = star (sp.pi ^ a) := (map_pow (starRingEnd GaussianInt) sp.pi a).symm
      have h1 : z * (star sp.pi) ^ a = ((sp.P ^ a : ℕ) : GaussianInt) * ⟨qr, qi⟩ := by
        rw [hstar]
        ext
        · change z.re * A + (-1) * z.im * (-B) = ((sp.P ^ a : ℕ) : ℤ) * qr + (-1) * 0 * qi
          linarith
        · change z.re * (-B) + z.im * A = ((sp.P ^ a : ℕ) : ℤ) * qi + 0 * qr
          linarith
      rw [h1, ← sp.pi_pow_mul_star a]
      ring
    have hne : (star sp.pi) ^ a ≠ 0 := by
      intro h0
      have hC := congr_arg gaussToC h0
      rw [map_pow, map_zero, gaussToC_star] at hC
      have hst : starRingEnd ℂ (gaussToC sp.pi) ≠ 0 := by
        intro hs; exact sp.gaussToC_pi_ne_zero (by simpa using congr_arg (starRingEnd ℂ) hs)
      exact pow_ne_zero a hst hC
    exact mul_right_cancel₀ hne hprod
  · rintro ⟨q, rfl⟩
    rw [map_mul, sp.modPi_pi_pow a ha, zero_mul]

lemma modPi_castHom {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (z : GaussianInt) :
    ZMod.castHom (pow_dvd_pow sp.P hab) (ZMod (sp.P ^ a)) (sp.modPi b (ha.trans hab) z) =
      sp.modPi a ha z := by
  have hb : 1 ≤ b := ha.trans hab
  have : NeZero (sp.P ^ a) := sp.neZero_P_pow a
  have : NeZero (sp.P ^ b) := sp.neZero_P_pow b
  have hiota : ZMod.castHom (pow_dvd_pow sp.P hab) (ZMod (sp.P ^ a)) (sp.iota b) = sp.iota a := by
    have hdvd : sp.pi ^ a ∣ sp.pi ^ b := pow_dvd_pow sp.pi hab
    have h0 : sp.modPi a ha (sp.pi ^ b) = 0 := (sp.modPi_eq_zero_iff_dvd a ha _).mpr hdvd
    change (((sp.pi ^ b).re : ℤ) : ZMod (sp.P ^ a)) +
      (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ a)) * sp.iota a = 0 at h0
    have hBu : IsUnit (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ b)) := sp.isUnit_pi_pow_im b hb
    have hBuA : IsUnit (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ a)) := by
      have := hBu.map (ZMod.castHom (pow_dvd_pow sp.P hab) (ZMod (sp.P ^ a)))
      simpa using this
    apply hBuA.mul_left_cancel
    have hmulb : (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ b)) * sp.iota b =
        -(((sp.pi ^ b).re : ℤ) : ZMod (sp.P ^ b)) := by
      change (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ b)) *
        (-(((sp.pi ^ b).re : ℤ) : ZMod (sp.P ^ b)) *
          (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ b))⁻¹) = _
      have hinv := ZMod.mul_inv_of_unit _ hBu
      calc (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ b)) *
            (-(((sp.pi ^ b).re : ℤ) : ZMod (sp.P ^ b)) *
              (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ b))⁻¹)
          = -(((sp.pi ^ b).re : ℤ) : ZMod (sp.P ^ b)) *
            ((((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ b)) *
              (((sp.pi ^ b).im : ℤ) : ZMod (sp.P ^ b))⁻¹) := by ring
        _ = -(((sp.pi ^ b).re : ℤ) : ZMod (sp.P ^ b)) := by rw [hinv, mul_one]
    have hmap := congr_arg (ZMod.castHom (pow_dvd_pow sp.P hab) (ZMod (sp.P ^ a))) hmulb
    simp only [map_mul, map_neg, map_intCast] at hmap
    rw [hmap]
    exact (eq_neg_of_add_eq_zero_right h0).symm
  change ZMod.castHom (pow_dvd_pow sp.P hab) (ZMod (sp.P ^ a))
    ((z.re : ZMod (sp.P ^ b)) + (z.im : ZMod (sp.P ^ b)) * sp.iota b) =
    (z.re : ZMod (sp.P ^ a)) + (z.im : ZMod (sp.P ^ a)) * sp.iota a
  simp only [map_add, map_mul, map_intCast, hiota]

lemma isUnit_modPi_star_pi (a : ℕ) (ha : 1 ≤ a) :
    IsUnit (sp.modPi a ha (star sp.pi)) := by
  have : NeZero (sp.P ^ a) := sp.neZero_P_pow a
  have h1 : sp.modPi 1 le_rfl (star sp.pi) = ((2 * sp.a₀ : ℕ) : ZMod (sp.P ^ 1)) := by
    have hsum : sp.pi + star sp.pi = ((2 * sp.a₀ : ℕ) : GaussianInt) := by
      ext
      · simp [pi]; ring
      · simp [pi]
    have hm := congr_arg (sp.modPi 1 le_rfl) hsum
    rw [map_add, map_natCast] at hm
    have hp1 : sp.modPi 1 le_rfl sp.pi = 0 := by simpa using sp.modPi_pi_pow 1 le_rfl
    rw [hp1, zero_add] at hm
    exact hm
  have hcop : Nat.Coprime (2 * sp.a₀) sp.P := by
    refine Nat.Coprime.mul_left ?_ ?_
    · rw [Nat.coprime_comm]
      exact sp.hP.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (by omega) h; have := sp.P_ge_five; omega
    · rw [Nat.coprime_comm]
      exact sp.hP.coprime_iff_not_dvd.mpr sp.not_dvd_a₀
  have hred : ZMod.castHom (pow_dvd_pow sp.P ha) (ZMod (sp.P ^ 1)) (sp.modPi a ha (star sp.pi)) =
      ((2 * sp.a₀ : ℕ) : ZMod (sp.P ^ 1)) := by
    rw [sp.modPi_castHom le_rfl ha, h1]
  have hcop_val : Nat.Coprime (sp.modPi a ha (star sp.pi)).val sp.P := by
    rw [Nat.coprime_comm]
    refine sp.hP.coprime_iff_not_dvd.mpr fun hd => ?_
    have h0 : ZMod.castHom (pow_dvd_pow sp.P ha) (ZMod (sp.P ^ 1)) (sp.modPi a ha (star sp.pi)) = 0 := by
      have heq : (sp.modPi a ha (star sp.pi)) = ((sp.modPi a ha (star sp.pi)).val : ZMod (sp.P ^ a)) :=
        (ZMod.natCast_zmod_val _).symm
      rw [heq, map_natCast, pow_one, ZMod.natCast_eq_zero_iff]
      exact hd
    rw [hred, pow_one, ZMod.natCast_eq_zero_iff] at h0
    exact (sp.hP.coprime_iff_not_dvd.mp hcop.symm) h0
  rw [← ZMod.natCast_zmod_val (sp.modPi a ha (star sp.pi))]
  exact (ZMod.isUnit_iff_coprime _ _).mpr (hcop_val.pow_right a)

/-- Explicit CRT: given `u, v : ZMod (P^a)`, construct `c ∈ ℤ[i]` with
`modPi a c = u`, `modPi a (star c) = v`, and `0 ≤ c.re, c.im < P^a`. -/
lemma exists_crt (a : ℕ) (ha : 1 ≤ a) (u v : ZMod (sp.P ^ a)) :
    ∃ c : GaussianInt,
      sp.modPi a ha c = u ∧
      sp.modPi a ha (star c) = v ∧
      0 ≤ c.re ∧ c.re < (sp.P ^ a : ℤ) ∧
      0 ≤ c.im ∧ c.im < (sp.P ^ a : ℤ) := by
  have : NeZero (sp.P ^ a) := sp.neZero_P_pow a
  have h2cop : Nat.Coprime 2 (sp.P ^ a) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact sp.hP.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega) h; have := sp.P_ge_five; omega
  have h2u : IsUnit (2 : ZMod (sp.P ^ a)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (sp.P ^ a)).mpr h2cop
  have h2inv : (2 : ZMod (sp.P ^ a)) * (2 : ZMod (sp.P ^ a))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ h2u
  set x : ZMod (sp.P ^ a) := (2 : ZMod (sp.P ^ a))⁻¹ * (u + v)
  set y : ZMod (sp.P ^ a) := (2 : ZMod (sp.P ^ a))⁻¹ * (-sp.iota a) * (u - v)
  refine ⟨⟨(x.val : ℤ), (y.val : ℤ)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (((x.val : ℤ) : ZMod (sp.P ^ a)) + ((y.val : ℤ) : ZMod (sp.P ^ a)) * sp.iota a) = u
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hi2 := sp.iota_sq a ha
    calc x + y * sp.iota a
        = (2 : ZMod (sp.P ^ a))⁻¹ * (u + v) +
            (2 : ZMod (sp.P ^ a))⁻¹ * (-(sp.iota a ^ 2)) * (u - v) := by ring
      _ = (2 : ZMod (sp.P ^ a))⁻¹ * (u + v) + (2 : ZMod (sp.P ^ a))⁻¹ * (u - v) := by
          rw [hi2]; ring
      _ = ((2 : ZMod (sp.P ^ a)) * (2 : ZMod (sp.P ^ a))⁻¹) * u := by ring
      _ = u := by rw [h2inv, one_mul]
  · change (((x.val : ℤ) : ZMod (sp.P ^ a)) + ((-(y.val : ℤ) : ℤ) : ZMod (sp.P ^ a)) * sp.iota a) = v
    simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hi2 := sp.iota_sq a ha
    calc x + (-y) * sp.iota a
        = (2 : ZMod (sp.P ^ a))⁻¹ * (u + v) -
            (2 : ZMod (sp.P ^ a))⁻¹ * (-(sp.iota a ^ 2)) * (u - v) := by ring
      _ = (2 : ZMod (sp.P ^ a))⁻¹ * (u + v) - (2 : ZMod (sp.P ^ a))⁻¹ * (u - v) := by
          rw [hi2]; ring
      _ = ((2 : ZMod (sp.P ^ a)) * (2 : ZMod (sp.P ^ a))⁻¹) * v := by ring
      _ = v := by rw [h2inv, one_mul]
  · exact Int.natCast_nonneg _
  · change (x.val : ℤ) < ((sp.P ^ a : ℕ) : ℤ)
    exact_mod_cast x.val_lt
  · exact Int.natCast_nonneg _
  · change (y.val : ℤ) < ((sp.P ^ a : ℕ) : ℤ)
    exact_mod_cast y.val_lt

/-- Exact real-part formula modulo `P` for `v / ϖ`: `((v * star ϖ).re : ZMod P) = a₀ * modPi 1 v`. -/
lemma mul_star_pi_re_mod_P (v : GaussianInt) :
    (((v * star sp.pi).re : ℤ) : ZMod sp.P) =
      (sp.a₀ : ZMod sp.P) * (ZMod.castHom (by simp : sp.P ∣ sp.P ^ 1) (ZMod sp.P) (sp.modPi 1 le_rfl v)) := by
  have : NeZero sp.P := ⟨sp.hP.ne_zero⟩
  have : NeZero (sp.P ^ 1) := sp.neZero_P_pow 1
  have hre : (v * star sp.pi).re = v.re * (sp.a₀ : ℤ) + v.im * (sp.b₀ : ℤ) := by
    simp [pi]
  rw [hre]
  have hBu : IsUnit ((sp.b₀ : ℕ) : ZMod sp.P) := by
    refine (ZMod.isUnit_iff_coprime sp.b₀ sp.P).mpr ?_
    rw [Nat.coprime_comm]
    exact sp.hP.coprime_iff_not_dvd.mpr sp.not_dvd_b₀
  have hBinv : (sp.b₀ : ZMod sp.P) * (sp.b₀ : ZMod sp.P)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hBu
  have hsq : (sp.a₀ : ZMod sp.P) ^ 2 + (sp.b₀ : ZMod sp.P) ^ 2 = 0 := by
    have h := congr_arg (Nat.cast : ℕ → ZMod sp.P) sp.hsq
    push_cast at h; rw [ZMod.natCast_self] at h; exact h
  have hiota : ZMod.castHom (by simp : sp.P ∣ sp.P ^ 1) (ZMod sp.P) (sp.iota 1) =
      -(sp.a₀ : ZMod sp.P) * (sp.b₀ : ZMod sp.P)⁻¹ := by
    have h1 : sp.pi ^ 1 = sp.pi := pow_one _
    have hmul : (sp.b₀ : ZMod sp.P) *
        ZMod.castHom (by simp : sp.P ∣ sp.P ^ 1) (ZMod sp.P) (sp.iota 1) = -(sp.a₀ : ZMod sp.P) := by
      have hm1 : (((sp.pi ^ 1).im : ℤ) : ZMod (sp.P ^ 1)) * sp.iota 1 =
          -(((sp.pi ^ 1).re : ℤ) : ZMod (sp.P ^ 1)) := by
        have hBu1 := sp.isUnit_pi_pow_im 1 le_rfl
        have hinv1 := ZMod.mul_inv_of_unit _ hBu1
        change (((sp.pi ^ 1).im : ℤ) : ZMod (sp.P ^ 1)) *
          (-(((sp.pi ^ 1).re : ℤ) : ZMod (sp.P ^ 1)) *
            (((sp.pi ^ 1).im : ℤ) : ZMod (sp.P ^ 1))⁻¹) = _
        calc (((sp.pi ^ 1).im : ℤ) : ZMod (sp.P ^ 1)) *
              (-(((sp.pi ^ 1).re : ℤ) : ZMod (sp.P ^ 1)) *
                (((sp.pi ^ 1).im : ℤ) : ZMod (sp.P ^ 1))⁻¹)
            = -(((sp.pi ^ 1).re : ℤ) : ZMod (sp.P ^ 1)) *
              ((((sp.pi ^ 1).im : ℤ) : ZMod (sp.P ^ 1)) *
                (((sp.pi ^ 1).im : ℤ) : ZMod (sp.P ^ 1))⁻¹) := by ring
          _ = -(((sp.pi ^ 1).re : ℤ) : ZMod (sp.P ^ 1)) := by rw [hinv1, mul_one]
      have hmap := congr_arg (ZMod.castHom (by simp : sp.P ∣ sp.P ^ 1) (ZMod sp.P)) hm1
      rw [h1] at hmap
      simpa [pi] using hmap
    apply hBu.mul_left_cancel
    rw [hmul]
    calc -(sp.a₀ : ZMod sp.P) = -(sp.a₀ : ZMod sp.P) * ((sp.b₀ : ZMod sp.P) * (sp.b₀ : ZMod sp.P)⁻¹) := by
          rw [hBinv, mul_one]
      _ = (sp.b₀ : ZMod sp.P) * (-(sp.a₀ : ZMod sp.P) * (sp.b₀ : ZMod sp.P)⁻¹) := by ring
  change ((v.re * (sp.a₀ : ℤ) + v.im * (sp.b₀ : ℤ) : ℤ) : ZMod sp.P) =
    (sp.a₀ : ZMod sp.P) * ZMod.castHom (by simp : sp.P ∣ sp.P ^ 1) (ZMod sp.P)
      ((v.re : ZMod (sp.P ^ 1)) + (v.im : ZMod (sp.P ^ 1)) * sp.iota 1)
  simp only [map_add, map_mul, map_intCast, hiota]
  push_cast
  calc (v.re : ZMod sp.P) * (sp.a₀ : ZMod sp.P) + (v.im : ZMod sp.P) * (sp.b₀ : ZMod sp.P)
      = (v.re : ZMod sp.P) * (sp.a₀ : ZMod sp.P) +
        (v.im : ZMod sp.P) * ((sp.b₀ : ZMod sp.P) ^ 2 * (sp.b₀ : ZMod sp.P)⁻¹) := by
        have : (sp.b₀ : ZMod sp.P) ^ 2 * (sp.b₀ : ZMod sp.P)⁻¹ = (sp.b₀ : ZMod sp.P) := by
          calc (sp.b₀ : ZMod sp.P) ^ 2 * (sp.b₀ : ZMod sp.P)⁻¹
              = (sp.b₀ : ZMod sp.P) * ((sp.b₀ : ZMod sp.P) * (sp.b₀ : ZMod sp.P)⁻¹) := by ring
            _ = (sp.b₀ : ZMod sp.P) := by rw [hBinv, mul_one]
        rw [this]
    _ = (v.re : ZMod sp.P) * (sp.a₀ : ZMod sp.P) +
        (v.im : ZMod sp.P) * (-(sp.a₀ : ZMod sp.P) ^ 2 * (sp.b₀ : ZMod sp.P)⁻¹) := by
        rw [eq_neg_of_add_eq_zero_right hsq]
    _ = (sp.a₀ : ZMod sp.P) *
        ((v.re : ZMod sp.P) + (v.im : ZMod sp.P) * (-(sp.a₀ : ZMod sp.P) * (sp.b₀ : ZMod sp.P)⁻¹)) := by
        ring

/-- Basic rotation `θ = bar(ϖ) / ϖ`. -/
def theta : ℂ := gaussToC (star sp.pi) / gaussToC sp.pi

lemma norm_theta : ‖sp.theta‖ = 1 := by
  unfold theta
  rw [norm_div, gaussToC_star, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr sp.gaussToC_pi_ne_zero)

lemma theta_pow_eq (k : ℕ) :
    sp.theta ^ k = gaussToC ((star sp.pi) ^ (2 * k)) / ((sp.P ^ k : ℕ) : ℂ) := by
  have hpi : gaussToC sp.pi ≠ 0 := sp.gaussToC_pi_ne_zero
  have hP0 : ((sp.P : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr sp.hP.ne_zero
  have h1 : sp.theta = gaussToC ((star sp.pi) ^ 2) / ((sp.P : ℕ) : ℂ) := by
    unfold theta
    rw [div_eq_div_iff hpi hP0]
    have hm : gaussToC sp.pi * gaussToC (star sp.pi) = ((sp.P : ℕ) : ℂ) := by
      rw [← map_mul, sp.pi_mul_star, map_natCast]
    calc gaussToC (star sp.pi) * ((sp.P : ℕ) : ℂ)
        = gaussToC (star sp.pi) * (gaussToC sp.pi * gaussToC (star sp.pi)) := by rw [hm]
      _ = gaussToC ((star sp.pi) ^ 2) * gaussToC sp.pi := by rw [map_pow]; ring
  rw [h1, div_pow, ← map_pow, ← pow_mul, mul_comm 2 k, Nat.cast_pow]

/-! ## Part 3: Representing `(ZMod (P^a))ˣ` by Rational Rotations -/

structure UnitReps (a : ℕ) (ha : 1 ≤ a) where
  Den : ℕ
  hDen_pos : 1 ≤ Den
  hDen_cop : Nat.Coprime Den sp.P
  hDen_log : Real.log (Den : ℝ) ≤ 8 * ((a : ℝ) * Real.log (sp.P : ℝ) + 1) ^ 2
  num : (ZMod (sp.P ^ a))ˣ → GaussianInt
  hnorm : ∀ u, ‖gaussToC (num u)‖ = (Den : ℝ)
  hmod : ∀ u, sp.modPi a ha (num u) = (Den : ZMod (sp.P ^ a)) * (u : ZMod (sp.P ^ a))

def UnitReps.rot {sp : SplitPrime} {a : ℕ} {ha : 1 ≤ a} (R : sp.UnitReps a ha)
    (u : (ZMod (sp.P ^ a))ˣ) : ℂ :=
  gaussToC (R.num u) / (R.Den : ℂ)

lemma UnitReps.norm_rot {sp : SplitPrime} {a : ℕ} {ha : 1 ≤ a} (R : sp.UnitReps a ha)
    (u : (ZMod (sp.P ^ a))ˣ) : ‖R.rot u‖ = 1 := by
  unfold UnitReps.rot
  rw [norm_div, R.hnorm u, Complex.norm_natCast]
  have hne : R.Den ≠ 0 := by have := R.hDen_pos; omega
  exact div_self (Nat.cast_ne_zero.mpr hne)

lemma UnitReps.num_injective {sp : SplitPrime} {a : ℕ} {ha : 1 ≤ a} (R : sp.UnitReps a ha) :
    Function.Injective R.num := by
  intro u v huv
  have : NeZero (sp.P ^ a) := sp.neZero_P_pow a
  have h1 := congr_arg (sp.modPi a ha) huv
  rw [R.hmod u, R.hmod v] at h1
  have hDu : IsUnit (R.Den : ZMod (sp.P ^ a)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (R.hDen_cop.pow_right a)
  exact Units.ext (hDu.mul_left_cancel h1)

/-- Binary expansion identity: `e = ∑ j < K, if e.testBit j then 2^j else 0` when `e < 2^K`. -/
lemma eq_sum_testBit (K : ℕ) : ∀ e : ℕ, e < 2 ^ K →
    e = ∑ j : Fin K, if e.testBit j.val then 2 ^ j.val else 0 := by
  induction K with
  | zero =>
    intro e he
    simp at he ⊢; omega
  | succ K ih =>
    intro e he
    have hdiv : e / 2 < 2 ^ K := by omega
    have hrec := ih (e / 2) hdiv
    rw [Fin.sum_univ_succ]
    have hshift : ∀ j : Fin K,
        (if e.testBit j.succ.val then 2 ^ j.succ.val else 0) =
        2 * (if (e / 2).testBit j.val then 2 ^ j.val else 0) := by
      intro j
      simp only [Fin.val_succ, Nat.testBit_div_two]
      split_ifs <;> ring
    simp_rw [hshift, ← Finset.mul_sum, ← hrec]
    simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
    by_cases hmod : e % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega

/-- Binary power expansion in a commutative monoid. -/
lemma pow_eq_prod_testBit {M : Type*} [CommMonoid M] (g : M) {K e : ℕ} (he : e < 2 ^ K) :
    g ^ e = ∏ j : Fin K, if e.testBit j.val then g ^ (2 ^ j.val) else 1 := by
  conv_lhs => rw [eq_sum_testBit K e he]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

def buildUnitReps (a : ℕ) (ha : 1 ≤ a) : sp.UnitReps a ha := by
  haveI : NeZero (sp.P ^ a) := sp.neZero_P_pow a
  haveI hcyc : IsCyclic (ZMod (sp.P ^ a))ˣ :=
    ZMod.isCyclic_units_of_prime_pow sp.P sp.hP sp.P_ne_two a
  let u₀ : (ZMod (sp.P ^ a))ˣ := (IsCyclic.exists_generator (α := (ZMod (sp.P ^ a))ˣ)).choose
  have hu₀ : ∀ u : (ZMod (sp.P ^ a))ˣ, u ∈ Subgroup.zpowers u₀ :=
    (IsCyclic.exists_generator (α := (ZMod (sp.P ^ a))ˣ)).choose_spec
  let m : ℕ := Fintype.card (ZMod (sp.P ^ a))ˣ
  have hm_pos : 1 ≤ m := Fintype.card_pos
  have hm_le : m ≤ sp.P ^ a := by
    have hcard : m = Nat.totient (sp.P ^ a) := ZMod.card_units_eq_totient (sp.P ^ a)
    rw [hcard]
    exact Nat.totient_le _
  let K : ℕ := Nat.log 2 m + 1
  have hm_lt_pow : m < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  let c : Fin K → GaussianInt := fun j =>
    (sp.exists_crt a ha ((u₀ ^ (2 ^ j.val) : (ZMod (sp.P ^ a))ˣ) : ZMod (sp.P ^ a)) 1).choose
  have hc_spec : ∀ j : Fin K,
      sp.modPi a ha (c j) = ((u₀ ^ (2 ^ j.val) : (ZMod (sp.P ^ a))ˣ) : ZMod (sp.P ^ a)) ∧
      sp.modPi a ha (star (c j)) = 1 ∧
      0 ≤ (c j).re ∧ (c j).re < (sp.P ^ a : ℤ) ∧
      0 ≤ (c j).im ∧ (c j).im < (sp.P ^ a : ℤ) := fun j =>
    (sp.exists_crt a ha ((u₀ ^ (2 ^ j.val) : (ZMod (sp.P ^ a))ˣ) : ZMod (sp.P ^ a)) 1).choose_spec
  have hc_norm_cop : ∀ j : Fin K, Nat.Coprime (c j).norm.natAbs sp.P := by
    intro j
    have hm1 : sp.modPi a ha ((c j).norm : GaussianInt) =
        ((u₀ ^ (2 ^ j.val) : (ZMod (sp.P ^ a))ˣ) : ZMod (sp.P ^ a)) := by
      rw [← gaussianInt_mul_star, map_mul, (hc_spec j).1, (hc_spec j).2.1, mul_one]
    have hunit : IsUnit (((c j).norm.natAbs : ℕ) : ZMod (sp.P ^ a)) := by
      have : (((c j).norm.natAbs : ℕ) : ZMod (sp.P ^ a)) = sp.modPi a ha ((c j).norm : GaussianInt) := by
        rw [← gaussianInt_norm_eq_natAbs (c j)]
        simp [modPi]
      rw [this, hm1]
      exact (u₀ ^ (2 ^ j.val)).isUnit
    have hcop_pow : Nat.Coprime (c j).norm.natAbs (sp.P ^ a) :=
      (ZMod.isUnit_iff_coprime _ _).mp hunit
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self sp.P (by omega : a ≠ 0)) hcop_pow
  have hc_norm_pos : ∀ j : Fin K, 1 ≤ (c j).norm.natAbs := by
    intro j
    by_contra h
    have h0 : (c j).norm.natAbs = 0 := by omega
    have hcop := hc_norm_cop j
    rw [h0, Nat.coprime_zero_left] at hcop
    have := sp.P_ge_five; omega
  have hc_norm_le : ∀ j : Fin K, (c j).norm.natAbs ≤ 2 * sp.P ^ (2 * a) := by
    intro j
    have hspec := hc_spec j
    have hZ : (c j).norm ≤ 2 * (sp.P ^ a : ℤ) ^ 2 := by
      simp only [Zsqrtd.norm, neg_mul, sub_neg_eq_add]
      nlinarith [hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2]
    have hZ' : ((c j).norm.natAbs : ℤ) ≤ ((2 * sp.P ^ (2 * a) : ℕ) : ℤ) := by
      rw [gaussianInt_norm_eq_natAbs]
      calc (c j).norm ≤ 2 * (sp.P ^ a : ℤ) ^ 2 := hZ
        _ = ((2 * sp.P ^ (2 * a) : ℕ) : ℤ) := by push_cast; rw [← pow_mul, mul_comm a 2]
    exact_mod_cast hZ'
  let Den : ℕ := ∏ j : Fin K, (c j).norm.natAbs
  have hDen_pos : 1 ≤ Den := by
    have : 0 < Den := Finset.prod_pos fun j _ => hc_norm_pos j
    omega
  have hDen_cop : Nat.Coprime Den sp.P :=
    Nat.Coprime.prod_left fun j _ => hc_norm_cop j
  have hDen_log : Real.log (Den : ℝ) ≤ 8 * ((a : ℝ) * Real.log (sp.P : ℝ) + 1) ^ 2 := by
    have hDen_le : (Den : ℝ) ≤ (2 * (sp.P : ℝ) ^ (2 * a)) ^ K := by
      have h1 : Den ≤ ∏ _j : Fin K, (2 * sp.P ^ (2 * a)) :=
        Finset.prod_le_prod fun j _ => hc_norm_le j
      rw [Finset.prod_const, Finset.card_fin] at h1
      exact_mod_cast h1
    have hlog_le : Real.log (Den : ℝ) ≤ (K : ℝ) * (Real.log 2 + 2 * (a : ℝ) * Real.log (sp.P : ℝ)) := by
      have hposD : (0 : ℝ) < (Den : ℝ) := by exact_mod_cast hDen_pos
      have hposP : (0 : ℝ) < (sp.P : ℝ) := by exact_mod_cast sp.hP.pos
      calc Real.log (Den : ℝ) ≤ Real.log ((2 * (sp.P : ℝ) ^ (2 * a)) ^ K) :=
            Real.log_le_log hposD hDen_le
        _ = (K : ℝ) * Real.log (2 * (sp.P : ℝ) ^ (2 * a)) := Real.log_pow _ _
        _ = (K : ℝ) * (Real.log 2 + Real.log ((sp.P : ℝ) ^ (2 * a))) := by
            rw [Real.log_mul (by norm_num) (pow_ne_zero _ hposP.ne')]
        _ = (K : ℝ) * (Real.log 2 + 2 * (a : ℝ) * Real.log (sp.P : ℝ)) := by
            rw [Real.log_pow]; push_cast; ring
    have hK_le : (K : ℝ) ≤ 2 * (a : ℝ) * Real.log (sp.P : ℝ) + 1 := by
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 m) ≤ (sp.P : ℝ) ^ a := by
        have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast h1.trans hm_le
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlog_m : (Nat.log 2 m : ℝ) * Real.log 2 ≤ (a : ℝ) * Real.log (sp.P : ℝ) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 m) hpow_le
        rw [Real.log_pow, Real.log_pow] at h1
        exact h1
      have hnat : (Nat.log 2 m : ℝ) ≤ 2 * (a : ℝ) * Real.log (sp.P : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)]
      change ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ _
      push_cast; linarith
    have hlog2_pos' : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlogP_nn : 0 ≤ Real.log (sp.P : ℝ) := Real.log_nonneg (by exact_mod_cast sp.hP.one_le)
    have hX_nn : 0 ≤ (a : ℝ) * Real.log (sp.P : ℝ) := by positivity
    calc Real.log (Den : ℝ)
        ≤ (K : ℝ) * (Real.log 2 + 2 * (a : ℝ) * Real.log (sp.P : ℝ)) := hlog_le
      _ ≤ (2 * (a : ℝ) * Real.log (sp.P : ℝ) + 1) * (1 + 2 * (a : ℝ) * Real.log (sp.P : ℝ)) := by
          apply mul_le_mul hK_le (by linarith) (by linarith) (by linarith)
      _ ≤ 8 * ((a : ℝ) * Real.log (sp.P : ℝ) + 1) ^ 2 := by nlinarith
  have hex_exp : ∀ u : (ZMod (sp.P ^ a))ˣ, ∃ e : ℕ, e < m ∧ u₀ ^ e = u := by
    intro u
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu₀ u)
    let e : ℕ := (k % (m : ℤ)).toNat
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    have hmod_nn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hmZ.ne'
    have hmod_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hmZ
    refine ⟨e, ?_, ?_⟩
    · have : (e : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod_nn
      omega
    · have hpow_m : u₀ ^ m = 1 := pow_card_eq_one
      have hpow_z : u₀ ^ (e : ℤ) = u₀ ^ k := by
        have hdiv : k = (m : ℤ) * (k / (m : ℤ)) + (e : ℤ) := by
          have : (e : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod_nn
          rw [this]; linarith [Int.mul_ediv_add_emod k (m : ℤ)]
        conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hpow_m, one_zpow, one_mul]
      simpa [zpow_natCast] using hpow_z.trans hk
  let expOf : (ZMod (sp.P ^ a))ˣ → ℕ := fun u => (hex_exp u).choose
  have hexp_spec : ∀ u, expOf u < m ∧ u₀ ^ expOf u = u := fun u => (hex_exp u).choose_spec
  let num : (ZMod (sp.P ^ a))ˣ → GaussianInt := fun u =>
    ∏ j : Fin K, if (expOf u).testBit j.val then (c j) ^ 2 else ((c j).norm.natAbs : GaussianInt)
  refine ⟨Den, hDen_pos, hDen_cop, hDen_log, num, ?_, ?_⟩
  · intro u
    change ‖gaussToC (∏ j : Fin K,
        if (expOf u).testBit j.val then (c j) ^ 2 else ((c j).norm.natAbs : GaussianInt))‖ = _
    rw [map_prod, norm_prod]
    have hfac : ∀ j : Fin K,
        ‖gaussToC (if (expOf u).testBit j.val then (c j) ^ 2 else ((c j).norm.natAbs : GaussianInt))‖ =
          ((c j).norm.natAbs : ℝ) := by
      intro j
      split_ifs
      · rw [map_pow, norm_pow, norm_gaussToC_eq_sqrt_norm]
        conv_lhs => rw [← gaussianInt_norm_eq_natAbs (c j)]
        simp
      · rw [map_natCast, Complex.norm_natCast]
    simp_rw [hfac]
    change ∏ j : Fin K, ((c j).norm.natAbs : ℝ) = ((∏ j : Fin K, (c j).norm.natAbs : ℕ) : ℝ)
    push_cast; rfl
  · intro u
    change sp.modPi a ha (∏ j : Fin K,
        if (expOf u).testBit j.val then (c j) ^ 2 else ((c j).norm.natAbs : GaussianInt)) = _
    rw [map_prod]
    have hfac : ∀ j : Fin K,
        sp.modPi a ha (if (expOf u).testBit j.val then (c j) ^ 2 else ((c j).norm.natAbs : GaussianInt)) =
          ((c j).norm.natAbs : ZMod (sp.P ^ a)) *
            (if (expOf u).testBit j.val then
              ((u₀ ^ (2 ^ j.val) : (ZMod (sp.P ^ a))ˣ) : ZMod (sp.P ^ a)) else 1) := by
      intro j
      have hnorm_mod : ((c j).norm.natAbs : ZMod (sp.P ^ a)) =
          ((u₀ ^ (2 ^ j.val) : (ZMod (sp.P ^ a))ˣ) : ZMod (sp.P ^ a)) := by
        have h1 : sp.modPi a ha ((c j).norm : GaussianInt) =
            ((u₀ ^ (2 ^ j.val) : (ZMod (sp.P ^ a))ˣ) : ZMod (sp.P ^ a)) := by
          rw [← gaussianInt_mul_star, map_mul, (hc_spec j).1, (hc_spec j).2.1, mul_one]
        rw [← h1, ← gaussianInt_norm_eq_natAbs]
        simp [modPi]
      split_ifs
      · rw [map_pow, (hc_spec j).1, hnorm_mod, sq]
      · rw [map_natCast, mul_one]
    simp_rw [hfac, Finset.prod_mul_distrib]
    have hDen_eq : ∏ j : Fin K, ((c j).norm.natAbs : ZMod (sp.P ^ a)) = (Den : ZMod (sp.P ^ a)) := by
      change ∏ j : Fin K, ((c j).norm.natAbs : ZMod (sp.P ^ a)) =
        ((∏ j : Fin K, (c j).norm.natAbs : ℕ) : ZMod (sp.P ^ a))
      push_cast; rfl
    rw [hDen_eq]
    congr 1
    have hlt : expOf u < 2 ^ K := (hexp_spec u).1.trans hm_lt_pow
    have hpow := pow_eq_prod_testBit (u₀ : ZMod (sp.P ^ a)) hlt
    have hval : ((u₀ : ZMod (sp.P ^ a)) ^ expOf u) = (u : ZMod (sp.P ^ a)) := by
      rw [← Units.val_pow_eq_pow_val, (hexp_spec u).2]
    rw [← hval, hpow]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp

end SplitPrime

/-! ## Part 4a: Second-Moment Discrepancy Lemma on `ZMod P` -/

/-- For a prime `P`, the map `(a, b) ↦ (a * d₁ + b, a * d₂ + b)` is a bijection on `ZMod P × ZMod P`
whenever `d₁ ≠ d₂`. -/
def zmodAffinePairEquiv {P : ℕ} (hP : P.Prime) {d₁ d₂ : ZMod P} (hd : d₁ ≠ d₂) :
    (ZMod P × ZMod P) ≃ (ZMod P × ZMod P) := by
  have : Fact P.Prime := ⟨hP⟩
  let inv : ZMod P := (d₁ - d₂)⁻¹
  have hinv : (d₁ - d₂) * inv = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hd)
  exact
    { toFun := fun p => (p.1 * d₁ + p.2, p.1 * d₂ + p.2)
      invFun := fun q => ((q.1 - q.2) * inv, q.1 - ((q.1 - q.2) * inv) * d₁)
      left_inv := fun ⟨a, b⟩ => by
        ext
        · change ((a * d₁ + b) - (a * d₂ + b)) * inv = a
          calc ((a * d₁ + b) - (a * d₂ + b)) * inv = a * ((d₁ - d₂) * inv) := by ring
            _ = a := by rw [hinv, mul_one]
        · change (a * d₁ + b) - (((a * d₁ + b) - (a * d₂ + b)) * inv) * d₁ = b
          have h1 : ((a * d₁ + b) - (a * d₂ + b)) * inv = a := by
            calc ((a * d₁ + b) - (a * d₂ + b)) * inv = a * ((d₁ - d₂) * inv) := by ring
              _ = a := by rw [hinv, mul_one]
          rw [h1]; ring
      right_inv := fun ⟨u, v⟩ => by
        ext
        · change ((u - v) * inv) * d₁ + (u - ((u - v) * inv) * d₁) = u
          ring
        · change ((u - v) * inv) * d₂ + (u - ((u - v) * inv) * d₁) = v
          calc ((u - v) * inv) * d₂ + (u - ((u - v) * inv) * d₁)
              = u - (u - v) * ((d₁ - d₂) * inv) := by ring
            _ = v := by rw [hinv]; ring }

/-- Variance identity for a subset `I ⊆ ZMod P` under random affine map `d ↦ a * d + b`. -/
lemma zmod_affine_variance_le {P : ℕ} [NeZero P] (hP : P.Prime) (I : Finset (ZMod P))
    (ρ : ZMod P → ℝ) :
    let α := ∑ d : ZMod P, ρ d
    let μ := (I.card : ℝ) / (P : ℝ)
    ∑ a : ZMod P, ∑ b : ZMod P,
        ((∑ d : ZMod P, if a * d + b ∈ I then ρ d else 0) - α * μ) ^ 2 ≤
      (P : ℝ) * (I.card : ℝ) * ∑ d : ZMod P, (ρ d) ^ 2 := by
  intro α μ
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne_zero
  let f : ZMod P → ℝ := fun u => (if u ∈ I then (1 : ℝ) else 0) - μ
  have hf_sum : ∑ u : ZMod P, f u = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
    change (I.card : ℝ) - (P : ℝ) * ((I.card : ℝ) / (P : ℝ)) = 0
    field_simp [hP0]; ring
  have hf_sq : ∑ u : ZMod P, (f u) ^ 2 ≤ (I.card : ℝ) := by
    have hcalc : ∑ u : ZMod P, (f u) ^ 2 = (I.card : ℝ) * (1 - μ) := by
      have h1 : ∀ u : ZMod P, (f u) ^ 2 =
          (if u ∈ I then (1 : ℝ) else 0) - 2 * μ * (if u ∈ I then (1 : ℝ) else 0) + μ ^ 2 := by
        intro u; simp only [f]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_boole, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      change (I.card : ℝ) - 2 * ((I.card : ℝ) / (P : ℝ)) * (I.card : ℝ) +
          (P : ℝ) * ((I.card : ℝ) / (P : ℝ)) ^ 2 = (I.card : ℝ) * (1 - (I.card : ℝ) / (P : ℝ))
      field_simp [hP0]; ring
    rw [hcalc]
    have hμ0 : 0 ≤ μ := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) I.card]
  have hrew : ∀ a b : ZMod P,
      (∑ d : ZMod P, if a * d + b ∈ I then ρ d else 0) - α * μ =
        ∑ d : ZMod P, ρ d * f (a * d + b) := by
    intro a b
    have h1 : ∀ d : ZMod P, ρ d * f (a * d + b) =
        (if a * d + b ∈ I then ρ d else 0) - ρ d * μ := by
      intro d; simp only [f]; split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  simp_rw [hrew]
  have hprod : ∑ a : ZMod P, ∑ b : ZMod P, (∑ d : ZMod P, ρ d * f (a * d + b)) ^ 2 =
      ∑ p : ZMod P × ZMod P, (∑ d : ZMod P, ρ d * f (p.1 * d + p.2)) ^ 2 :=
    (Fintype.sum_prod_type (fun p : ZMod P × ZMod P =>
      (∑ d : ZMod P, ρ d * f (p.1 * d + p.2)) ^ 2)).symm
  rw [hprod]
  have hexp : ∀ p : ZMod P × ZMod P,
      (∑ d : ZMod P, ρ d * f (p.1 * d + p.2)) ^ 2 =
        ∑ d₁ : ZMod P, ∑ d₂ : ZMod P, (ρ d₁ * ρ d₂) * (f (p.1 * d₁ + p.2) * f (p.1 * d₂ + p.2)) := by
    intro p
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap2 : ∀ d₁ : ZMod P,
      ∑ p : ZMod P × ZMod P, ∑ d₂ : ZMod P,
          (ρ d₁ * ρ d₂) * (f (p.1 * d₁ + p.2) * f (p.1 * d₂ + p.2)) =
        ∑ d₂ : ZMod P, (ρ d₁ * ρ d₂) *
          ∑ p : ZMod P × ZMod P, f (p.1 * d₁ + p.2) * f (p.1 * d₂ + p.2) := by
    intro d₁
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d₂ _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hswap2]
  have hoff : ∀ d₁ d₂ : ZMod P, d₁ ≠ d₂ →
      ∑ p : ZMod P × ZMod P, f (p.1 * d₁ + p.2) * f (p.1 * d₂ + p.2) = 0 := by
    intro d₁ d₂ hd
    let e := zmodAffinePairEquiv hP hd
    have hbij : ∑ p : ZMod P × ZMod P, f (p.1 * d₁ + p.2) * f (p.1 * d₂ + p.2) =
        ∑ q : ZMod P × ZMod P, f q.1 * f q.2 :=
      Fintype.sum_equiv e _ _ fun p => rfl
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hf_sum, mul_zero, Finset.sum_const_zero]
  have hdiag : ∀ d : ZMod P,
      ∑ p : ZMod P × ZMod P, f (p.1 * d + p.2) * f (p.1 * d + p.2) =
        (P : ℝ) * ∑ u : ZMod P, (f u) ^ 2 := by
    intro d
    rw [Fintype.sum_prod_type]
    have hshift : ∀ a : ZMod P,
        ∑ b : ZMod P, f (a * d + b) * f (a * d + b) = ∑ u : ZMod P, (f u) ^ 2 := by
      intro a
      refine Fintype.sum_equiv (Equiv.addLeft (a * d)) _ _ fun b => ?_
      simp [sq]
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hsimp : ∀ d₁ : ZMod P,
      ∑ d₂ : ZMod P, (ρ d₁ * ρ d₂) *
          ∑ p : ZMod P × ZMod P, f (p.1 * d₁ + p.2) * f (p.1 * d₂ + p.2) =
        (ρ d₁) ^ 2 * ((P : ℝ) * ∑ u : ZMod P, (f u) ^ 2) := by
    intro d₁
    rw [Finset.sum_eq_single d₁]
    · rw [hdiag d₁, sq]
    · intro d₂ _ hd; rw [hoff d₁ d₂ hd.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ d₁) h
  simp_rw [hsimp, ← Finset.sum_mul]
  have hsum_nn : 0 ≤ ∑ d : ZMod P, (ρ d) ^ 2 := Finset.sum_nonneg fun d _ => sq_nonneg _
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  calc (∑ d : ZMod P, (ρ d) ^ 2) * ((P : ℝ) * ∑ u : ZMod P, (f u) ^ 2)
      ≤ (∑ d : ZMod P, (ρ d) ^ 2) * ((P : ℝ) * (I.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_sq hP_nn) hsum_nn
    _ = (P : ℝ) * (I.card : ℝ) * ∑ d : ZMod P, (ρ d) ^ 2 := by ring

/-- Second-moment discrepancy bound on `ZMod P` (Korsky Section 3, lines 201-208). -/
lemma zmod_discrepancy_hit {P : ℕ} [NeZero P] (hP : P.Prime) (hP5 : 5 ≤ P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hP_large : 1 / (P : ℝ) ≤ ε / 64)
    (ρ : ZMod P → ℝ) (hρ_nn : ∀ d, 0 ≤ ρ d)
    (hρ_max : ∀ d, ρ d ≤ (P : ℝ) ^ (-(1 : ℝ) / 4))
    (hρ_sum : ∑ d : ZMod P, ρ d ≤ 1)
    (β : (ZMod P)ˣ → ℝ) :
    ((P - 1 : ℕ) : ℝ) * ((ε / 32) * (∑ d : ZMod P, ρ d) -
        Real.sqrt 2 * (P : ℝ) ^ (-(1 : ℝ) / 8)) ≤
      ∑ a : (ZMod P)ˣ, ∑ d : ZMod P,
        if distInt ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) ≤ ε / 8 then ρ d else 0 := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP.pos
  set α : ℝ := ∑ d : ZMod P, ρ d
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun d _ => hρ_nn d
  set M_blk : ℕ := Nat.ceil (16 / ε)
  have hM_ge : 16 / ε ≤ (M_blk : ℝ) := Nat.le_ceil _
  have hM_pos : 0 < M_blk := by
    have : (0 : ℝ) < 16 / ε := by positivity
    exact Nat.ceil_pos.mpr this
  have hM_le : (M_blk : ℝ) ≤ 20 / ε := by
    have hlt : (M_blk : ℝ) < 16 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 4 / ε := by
      rw [le_div_iff₀ hε0]; linarith
    have hadd : 16 / ε + 4 / ε = 20 / ε := by ring
    linarith
  let blk : ZMod P → Fin M_blk := fun x =>
    ⟨(x.val * M_blk) / P, Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right x.val_lt hM_pos)⟩
  let I : Fin M_blk → Finset (ZMod P) := fun k => Finset.univ.filter fun x => blk x = k
  -- Block diameter bound: same block implies `|x.val - y.val| ≤ P / M_blk`.
  have hblk_diam : ∀ x y : ZMod P, blk x = blk y →
      |((x.val : ℝ) - (y.val : ℝ))| ≤ (P : ℝ) / (M_blk : ℝ) := by
    intro x y hxy
    have hval : (x.val * M_blk) / P = (y.val * M_blk) / P := congr_arg Fin.val hxy
    set k := (x.val * M_blk) / P
    have hx1 : k * P ≤ x.val * M_blk := Nat.div_mul_le_self _ _
    have hx2 : x.val * M_blk < (k + 1) * P := by
      have h1 : x.val * M_blk < P * (k + 1) := Nat.lt_mul_div_succ (x.val * M_blk) hP.pos
      linarith [mul_comm P (k + 1)]
    have hy1 : k * P ≤ y.val * M_blk := by rw [hval]; exact Nat.div_mul_le_self _ _
    have hy2 : y.val * M_blk < (k + 1) * P := by
      have h1 : y.val * M_blk < P * (k + 1) := by
        rw [hval]; exact Nat.lt_mul_div_succ (y.val * M_blk) hP.pos
      linarith [mul_comm P (k + 1)]
    have habs : |(x.val : ℝ) * (M_blk : ℝ) - (y.val : ℝ) * (M_blk : ℝ)| ≤ (P : ℝ) := by
      have hx1R : (k : ℝ) * (P : ℝ) ≤ (x.val : ℝ) * (M_blk : ℝ) := by exact_mod_cast hx1
      have hx2R : (x.val : ℝ) * (M_blk : ℝ) < ((k : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hx2
      have hy1R : (k : ℝ) * (P : ℝ) ≤ (y.val : ℝ) * (M_blk : ℝ) := by exact_mod_cast hy1
      have hy2R : (y.val : ℝ) * (M_blk : ℝ) < ((k : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hy2
      rw [abs_le]; constructor <;> linarith
    have hMposR : (0 : ℝ) < (M_blk : ℝ) := by exact_mod_cast hM_pos
    rw [le_div_iff₀ hMposR]
    calc |(x.val : ℝ) - (y.val : ℝ)| * (M_blk : ℝ)
        = |(x.val : ℝ) - (y.val : ℝ)| * |(M_blk : ℝ)| := by rw [abs_of_pos hMposR]
      _ = |((x.val : ℝ) - (y.val : ℝ)) * (M_blk : ℝ)| := (abs_mul _ _).symm
      _ = |(x.val : ℝ) * (M_blk : ℝ) - (y.val : ℝ) * (M_blk : ℝ)| := by ring_nf
      _ ≤ (P : ℝ) := habs
  -- Block cardinality lower bound: `(I k).card / P ≥ ε / 32`.
  have hblk_card : ∀ k : Fin M_blk, ε / 32 ≤ ((I k).card : ℝ) / (P : ℝ) := by
    intro k
    let L : ℕ := (k.val * P + M_blk - 1) / M_blk
    let R : ℕ := ((k.val + 1) * P + M_blk - 1) / M_blk
    have hR_le : R ≤ P := by
      have h1 : (k.val + 1) * P ≤ M_blk * P := Nat.mul_le_mul_right P k.isLt
      have h2 : (k.val + 1) * P + M_blk - 1 < M_blk * (P + 1) := by
        have hsub1 : (k.val + 1) * P + M_blk - 1 + 1 = (k.val + 1) * P + M_blk := by omega
        nlinarith [hM_pos]
      have h3 := Nat.div_lt_of_lt_mul h2
      omega
    have hsub : (Finset.Ico L R).image (fun n : ℕ => (n : ZMod P)) ⊆ I k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      simp only [Finset.mem_Ico] at hn
      have hnP : n < P := hn.2.trans_le hR_le
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Fin.ext
      change ((n : ZMod P).val * M_blk) / P = k.val
      rw [ZMod.val_natCast_of_lt hnP]
      have hlo : k.val * P ≤ n * M_blk := by
        have h1 : k.val * P ≤ L * M_blk := by
          have hlt := Nat.lt_mul_div_succ (k.val * P + M_blk - 1) hM_pos
          change k.val * P + M_blk - 1 < M_blk * (L + 1) at hlt
          have hsub1 : k.val * P + M_blk - 1 + 1 = k.val * P + M_blk := by omega
          nlinarith [hM_pos]
        exact h1.trans (Nat.mul_le_mul_right M_blk hn.1)
      have hhi : n * M_blk < (k.val + 1) * P := by
        have h1 : (n + 1) ≤ R := hn.2
        have h2 : R * M_blk ≤ (k.val + 1) * P + M_blk - 1 := Nat.div_mul_le_self _ _
        have hsub1 : (k.val + 1) * P + M_blk - 1 + 1 = (k.val + 1) * P + M_blk := by omega
        nlinarith [hM_pos]
      have hdiv_ge : k.val ≤ (n * M_blk) / P :=
        (Nat.le_div_iff_mul_le hP.pos).mpr hlo
      have hdiv_lt : (n * M_blk) / P < k.val + 1 :=
        Nat.div_lt_of_lt_mul (by linarith [mul_comm P (k.val + 1)])
      omega
    have hinj : Set.InjOn (fun n : ℕ => (n : ZMod P)) (Finset.Ico L R : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
      have h1 := congr_arg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (hn₁.2.trans_le hR_le),
          ZMod.val_natCast_of_lt (hn₂.2.trans_le hR_le)] at h1
      exact h1
    have hcard_ge : R - L ≤ (I k).card := by
      calc R - L = (Finset.Ico L R).card := (Nat.card_Ico L R).symm
        _ = ((Finset.Ico L R).image (fun n : ℕ => (n : ZMod P))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (I k).card := Finset.card_le_card hsub
    have hL_le : (L : ℝ) * (M_blk : ℝ) ≤ (k.val : ℝ) * (P : ℝ) + (M_blk : ℝ) := by
      have h1 : L * M_blk ≤ k.val * P + M_blk - 1 := Nat.div_mul_le_self _ _
      have h2 : L * M_blk ≤ k.val * P + M_blk := h1.trans (Nat.sub_le _ _)
      exact_mod_cast h2
    have hR_ge : ((k.val : ℝ) + 1) * (P : ℝ) ≤ (R : ℝ) * (M_blk : ℝ) := by
      have h1 : (k.val + 1) * P ≤ R * M_blk := by
        have hlt := Nat.lt_mul_div_succ ((k.val + 1) * P + M_blk - 1) hM_pos
        change (k.val + 1) * P + M_blk - 1 < M_blk * (R + 1) at hlt
        have hsub1 : (k.val + 1) * P + M_blk - 1 + 1 = (k.val + 1) * P + M_blk := by omega
        nlinarith [hM_pos]
      exact_mod_cast h1
    have hMposR : (0 : ℝ) < (M_blk : ℝ) := by exact_mod_cast hM_pos
    have hRL_ge : (P : ℝ) / (M_blk : ℝ) - 1 ≤ ((I k).card : ℝ) := by
      have h1 : (P : ℝ) - (M_blk : ℝ) ≤ ((R : ℝ) - (L : ℝ)) * (M_blk : ℝ) := by linarith
      have h2 : (P : ℝ) / (M_blk : ℝ) - 1 ≤ (R : ℝ) - (L : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hMposR]; linarith
      have h3 : (R : ℝ) - (L : ℝ) ≤ ((R - L : ℕ) : ℝ) := by
        by_cases hLR : L ≤ R
        · rw [Nat.cast_sub hLR]
        · push Not at hLR
          have hsub0 : R - L = 0 := Nat.sub_eq_zero_of_le hLR.le
          rw [hsub0, Nat.cast_zero]
          have : (R : ℝ) < (L : ℝ) := by exact_mod_cast hLR
          linarith
      exact h2.trans (h3.trans (by exact_mod_cast hcard_ge))
    have h1M : ε / 20 ≤ 1 / (M_blk : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 20) hMposR]
      have : (M_blk : ℝ) * ε ≤ 20 := (le_div_iff₀ hε0).mp hM_le
      linarith
    calc ε / 32 ≤ ε / 20 - ε / 64 := by linarith
      _ ≤ 1 / (M_blk : ℝ) - 1 / (P : ℝ) := by linarith
      _ = ((P : ℝ) / (M_blk : ℝ) - 1) / (P : ℝ) := by field_simp [hPpos.ne']
      _ ≤ ((I k).card : ℝ) / (P : ℝ) := div_le_div_of_nonneg_right hRL_ge hPpos.le
  -- Sum of block cardinalities equals `P`.
  have hsum_card : ∑ k : Fin M_blk, ((I k).card : ℝ) = (P : ℝ) := by
    have hnat : ∑ k : Fin M_blk, (I k).card = P := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := blk)
        (s := (Finset.univ : Finset (ZMod P))) (t := (Finset.univ : Finset (Fin M_blk)))
        (fun _ _ => Finset.mem_univ _)
      simpa [I, ZMod.card] using h1.symm
    exact_mod_cast hnat
  -- Total variance bound summed over `a, b, k`.
  let W : Fin M_blk → ZMod P → ZMod P → ℝ := fun k a b =>
    ∑ d : ZMod P, if a * d + b ∈ I k then ρ d else 0
  have hsum_ρsq : ∑ d : ZMod P, (ρ d) ^ 2 ≤ (P : ℝ) ^ (-(1 : ℝ) / 4) := by
    calc ∑ d : ZMod P, (ρ d) ^ 2
        ≤ ∑ d : ZMod P, (P : ℝ) ^ (-(1 : ℝ) / 4) * ρ d := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hρ_max d) (hρ_nn d)
      _ = (P : ℝ) ^ (-(1 : ℝ) / 4) * ∑ d : ZMod P, ρ d := (Finset.mul_sum _ _ _).symm
      _ ≤ (P : ℝ) ^ (-(1 : ℝ) / 4) * 1 :=
          mul_le_mul_of_nonneg_left hρ_sum (Real.rpow_nonneg hPpos.le _)
      _ = (P : ℝ) ^ (-(1 : ℝ) / 4) := mul_one _
  have htot_var :
      ∑ a : ZMod P, ∑ b : ZMod P, ∑ k : Fin M_blk,
          (W k a b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2 ≤
        (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hcomm :
        ∑ a : ZMod P, ∑ b : ZMod P, ∑ k : Fin M_blk,
            (W k a b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2 =
          ∑ k : Fin M_blk, ∑ a : ZMod P, ∑ b : ZMod P,
            (W k a b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2 := by
      trans ∑ a : ZMod P, ∑ k : Fin M_blk, ∑ b : ZMod P,
          (W k a b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hcomm]
    calc ∑ k : Fin M_blk, ∑ a : ZMod P, ∑ b : ZMod P,
            (W k a b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2
        ≤ ∑ k : Fin M_blk, (P : ℝ) * ((I k).card : ℝ) * ∑ d : ZMod P, (ρ d) ^ 2 :=
          Finset.sum_le_sum fun k _ => zmod_affine_variance_le hP (I k) ρ
      _ = (P : ℝ) * (∑ k : Fin M_blk, ((I k).card : ℝ)) * ∑ d : ZMod P, (ρ d) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (P : ℝ) ^ 2 * ∑ d : ZMod P, (ρ d) ^ 2 := by rw [hsum_card]; ring
      _ ≤ (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hsum_ρsq (sq_nonneg _)
  -- For each `(a : (ZMod P)ˣ, b : ZMod P)`, pick a block `k_of a b` contained in the hit interval.
  let k_of : (ZMod P)ˣ → ZMod P → Fin M_blk := fun a b =>
    let γ : ℝ := -((β a) - (b.val : ℝ) / (P : ℝ))
    let t : ℝ := γ - (Int.floor γ : ℝ)
    let x₀ : ℕ := Nat.floor (t * (P : ℝ))
    blk (x₀ : ZMod P)
  have hk_hits : ∀ (a : (ZMod P)ˣ) (b : ZMod P) (d : ZMod P),
      (a : ZMod P) * d + b ∈ I (k_of a b) →
      distInt ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) ≤ ε / 8 := by
    intro a b d hmem
    set γ : ℝ := -(β a - (b.val : ℝ) / (P : ℝ))
    set t : ℝ := γ - (Int.floor γ : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le γ)
    have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one γ)
    set x₀ : ℕ := Nat.floor (t * (P : ℝ))
    have hx₀_lt : x₀ < P := by
      have : (x₀ : ℝ) < (P : ℝ) := (Nat.floor_le (by positivity)).trans_lt (by nlinarith)
      exact_mod_cast this
    have hblk_eq : blk ((a : ZMod P) * d + b) = blk (x₀ : ZMod P) := by
      simpa [I, k_of, γ, t, x₀] using (Finset.mem_filter.mp hmem).2
    have hdiam := hblk_diam ((a : ZMod P) * d + b) (x₀ : ZMod P) hblk_eq
    rw [ZMod.val_natCast_of_lt hx₀_lt] at hdiam
    have hx₀_close : |(x₀ : ℝ) / (P : ℝ) - t| ≤ 1 / (P : ℝ) := by
      have h1 : (x₀ : ℝ) ≤ t * (P : ℝ) := Nat.floor_le (by positivity)
      have h2 : t * (P : ℝ) < (x₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have heq : (x₀ : ℝ) / (P : ℝ) - t = ((x₀ : ℝ) - t * (P : ℝ)) / (P : ℝ) := by
        field_simp [hPpos.ne']
      rw [heq, abs_div, abs_of_pos hPpos, div_le_div_iff_of_pos_right hPpos, abs_le]
      constructor <;> linarith
    have hdist_t : |((((a : ZMod P) * d + b).val : ℝ) / (P : ℝ)) - t| ≤ ε / 8 := by
      have hstep1 : |((((a : ZMod P) * d + b).val : ℝ) / (P : ℝ)) - (x₀ : ℝ) / (P : ℝ)| ≤
          1 / (M_blk : ℝ) := by
        have hMposR : (0 : ℝ) < (M_blk : ℝ) := by exact_mod_cast hM_pos
        rw [← sub_div, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos]
        calc |(((a : ZMod P) * d + b).val : ℝ) - (x₀ : ℝ)|
            ≤ (P : ℝ) / (M_blk : ℝ) := hdiam
          _ = 1 / (M_blk : ℝ) * (P : ℝ) := by ring
      have h1M : 1 / (M_blk : ℝ) ≤ ε / 16 := by
        have hMposR : (0 : ℝ) < (M_blk : ℝ) := by exact_mod_cast hM_pos
        rw [div_le_div_iff₀ hMposR (by norm_num : (0 : ℝ) < 16)]
        have := (div_le_iff₀ hε0).mp hM_ge
        linarith
      calc |((((a : ZMod P) * d + b).val : ℝ) / (P : ℝ)) - t|
          = |(((((a : ZMod P) * d + b).val : ℝ) / (P : ℝ)) - (x₀ : ℝ) / (P : ℝ)) +
              ((x₀ : ℝ) / (P : ℝ) - t)| := by ring_nf
        _ ≤ |((((a : ZMod P) * d + b).val : ℝ) / (P : ℝ)) - (x₀ : ℝ) / (P : ℝ)| +
            |(x₀ : ℝ) / (P : ℝ) - t| := abs_add_le _ _
        _ ≤ 1 / (M_blk : ℝ) + 1 / (P : ℝ) := add_le_add hstep1 hx₀_close
        _ ≤ ε / 16 + ε / 64 := add_le_add h1M hP_large
        _ ≤ ε / 8 := by linarith
    -- Relate `((a * d).val / P) + β a` to `((a * d + b).val / P) - t` modulo `ℤ`.
    have hmod_int : ∃ k : ℤ,
        ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) -
          (((((a : ZMod P) * d + b).val : ℝ) / (P : ℝ)) - t) = (k : ℝ) := by
      have hZ : (((a : ZMod P) * d + b).val : ZMod P) =
          (((a : ZMod P) * d).val : ZMod P) + (b.val : ZMod P) := by
        simp
      have hdvd : (P : ℤ) ∣ (((((a : ZMod P) * d).val : ℤ) + (b.val : ℤ)) -
          (((a : ZMod P) * d + b).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hZ]; ring
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨m - Int.floor γ, ?_⟩
      have hmR : (((((a : ZMod P) * d).val : ℝ) + (b.val : ℝ)) -
          (((a : ZMod P) * d + b).val : ℝ)) / (P : ℝ) = (m : ℝ) := by
        have hm' : ((((a : ZMod P) * d).val : ℝ) + (b.val : ℝ)) -
            (((a : ZMod P) * d + b).val : ℝ) = (P : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [hm', mul_div_cancel_left₀ _ hPpos.ne']
      push_cast
      have hgt : β a - (b.val : ℝ) / (P : ℝ) + t = -(Int.floor γ : ℝ) := by
        simp only [t, γ]; ring
      linarith [show ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) -
            (((((a : ZMod P) * d + b).val : ℝ) / (P : ℝ)) - t) =
          (((((a : ZMod P) * d).val : ℝ) + (b.val : ℝ)) -
            (((a : ZMod P) * d + b).val : ℝ)) / (P : ℝ) +
            (β a - (b.val : ℝ) / (P : ℝ) + t) by ring]
    obtain ⟨k, hk⟩ := hmod_int
    have hshift : ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) =
        (((((a : ZMod P) * d + b).val : ℝ) / (P : ℝ)) - t) + (k : ℝ) := by linarith
    rw [hshift, distInt_add_int]
    exact (distInt_le_abs _).trans hdist_t
  -- Restrict total variance to units `a : (ZMod P)ˣ` and `k = k_of a b`.
  let Err : (ZMod P)ˣ × ZMod P → ℝ := fun p =>
    W (k_of p.1 p.2) (p.1 : ZMod P) p.2 - α * (((I (k_of p.1 p.2)).card : ℝ) / (P : ℝ))
  have hErr_sq : ∑ p : (ZMod P)ˣ × ZMod P, (Err p) ^ 2 ≤
      (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [Fintype.sum_prod_type]
    have hle1 : ∑ a : (ZMod P)ˣ, ∑ b : ZMod P, (Err (a, b)) ^ 2 ≤
        ∑ a : (ZMod P)ˣ, ∑ b : ZMod P, ∑ k : Fin M_blk,
          (W k (a : ZMod P) b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      exact Finset.single_le_sum (f := fun k : Fin M_blk =>
        (W k (a : ZMod P) b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ (k_of a b))
    have hle2 : ∑ a : (ZMod P)ˣ, ∑ b : ZMod P, ∑ k : Fin M_blk,
          (W k (a : ZMod P) b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2 ≤
        ∑ a : ZMod P, ∑ b : ZMod P, ∑ k : Fin M_blk,
          (W k a b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2 := by
      have hinj : Function.Injective (fun a : (ZMod P)ˣ => (a : ZMod P)) := Units.val_injective
      rw [← Finset.sum_image (f := fun a : ZMod P => ∑ b : ZMod P, ∑ k : Fin M_blk,
        (W k a b - α * (((I k).card : ℝ) / (P : ℝ))) ^ 2) (fun x _ y _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun a =>
        Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    exact hle1.trans (hle2.trans htot_var)
  -- Cauchy-Schwarz bound on `∑ |Err p|`.
  have hcard_units : Fintype.card (ZMod P)ˣ = P - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hP]
  have hErr_abs : ∑ p : (ZMod P)ˣ × ZMod P, |Err p| ≤
      ((P - 1 : ℕ) : ℝ) * (P : ℝ) * (Real.sqrt 2 * (P : ℝ) ^ (-(1 : ℝ) / 8)) := by
    have hcs : (∑ p : (ZMod P)ˣ × ZMod P, |Err p|) ^ 2 ≤
        ((P - 1 : ℕ) : ℝ) * (P : ℝ) * ∑ p : (ZMod P)ˣ × ZMod P, (Err p) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq
        (s := (Finset.univ : Finset ((ZMod P)ˣ × ZMod P)))
        (f := fun _ => (1 : ℝ)) (g := fun p => |Err p|)
      simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        hcard_units, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_mul] at h1
      exact h1
    have hsq_le : (∑ p : (ZMod P)ˣ × ZMod P, |Err p|) ^ 2 ≤
        (((P - 1 : ℕ) : ℝ) * (P : ℝ) * (Real.sqrt 2 * (P : ℝ) ^ (-(1 : ℝ) / 8))) ^ 2 := by
      have hP2 : (P : ℝ) ≤ 2 * ((P - 1 : ℕ) : ℝ) := by
        have : P ≤ 2 * (P - 1) := by omega
        exact_mod_cast this
      have hrpow_sq : ((P : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 = (P : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]
        norm_num
      have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (∑ p : (ZMod P)ˣ × ZMod P, |Err p|) ^ 2
          ≤ ((P - 1 : ℕ) : ℝ) * (P : ℝ) * ∑ p : (ZMod P)ˣ × ZMod P, (Err p) ^ 2 := hcs
        _ ≤ ((P - 1 : ℕ) : ℝ) * (P : ℝ) * ((P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 : ℝ) / 4)) := by
            apply mul_le_mul_of_nonneg_left hErr_sq (by positivity)
        _ = ((P - 1 : ℕ) : ℝ) * (P : ℝ) ^ 2 * (P : ℝ) * (P : ℝ) ^ (-(1 : ℝ) / 4) := by ring
        _ ≤ ((P - 1 : ℕ) : ℝ) * (P : ℝ) ^ 2 * (2 * ((P - 1 : ℕ) : ℝ)) *
              (P : ℝ) ^ (-(1 : ℝ) / 4) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hPpos.le _)
            apply mul_le_mul_of_nonneg_left hP2 (by positivity)
        _ = (((P - 1 : ℕ) : ℝ) * (P : ℝ) * (Real.sqrt 2 * (P : ℝ) ^ (-(1 : ℝ) / 8))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hrt2, hrpow_sq]; ring
    have hrhs_nn : 0 ≤ ((P - 1 : ℕ) : ℝ) * (P : ℝ) * (Real.sqrt 2 * (P : ℝ) ^ (-(1 : ℝ) / 8)) := by
      positivity
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset ((ZMod P)ˣ × ZMod P)))
      (f := fun p => |Err p|) (fun p _ => abs_nonneg _)]
  -- Compare each `hit_mass a` with `W (k_of a b) a b` and average over `b : ZMod P`.
  have hpoint : ∀ (a : (ZMod P)ˣ) (b : ZMod P),
      (ε / 32) * α - |Err (a, b)| ≤
        ∑ d : ZMod P, if distInt ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) ≤ ε / 8
          then ρ d else 0 := by
    intro a b
    have h1 : W (k_of a b) (a : ZMod P) b ≤
        ∑ d : ZMod P, if distInt ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) ≤ ε / 8
          then ρ d else 0 := by
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases hm : (a : ZMod P) * d + b ∈ I (k_of a b)
      · simp only [hm, hk_hits a b d hm, ↓reduceIte, le_rfl]
      · simp only [hm, ↓reduceIte]
        split_ifs
        · exact hρ_nn d
        · exact le_rfl
    have h2 : (ε / 32) * α ≤ α * (((I (k_of a b)).card : ℝ) / (P : ℝ)) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hblk_card (k_of a b)) hα_nn
    have h3 : -|Err (a, b)| ≤ Err (a, b) := neg_abs_le _
    dsimp only [Err] at h3
    linarith
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset ((ZMod P)ˣ × ZMod P)))
    (fun p _ => hpoint p.1 p.2)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    hcard_units, ZMod.card, nsmul_eq_mul, Nat.cast_mul] at hsum_all
  have hrhs_eq :
      ∑ p : (ZMod P)ˣ × ZMod P,
        (∑ d : ZMod P, if distInt ((((p.1 : ZMod P) * d).val : ℝ) / (P : ℝ) + β p.1) ≤ ε / 8
          then ρ d else 0) =
      (P : ℝ) * ∑ a : (ZMod P)ˣ, ∑ d : ZMod P,
        if distInt ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) ≤ ε / 8 then ρ d else 0 := by
    refine (Fintype.sum_prod_type _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [ZMod.card]
  rw [hrhs_eq] at hsum_all
  have hbound : (P : ℝ) * (((P - 1 : ℕ) : ℝ) * ((ε / 32) * α -
        Real.sqrt 2 * (P : ℝ) ^ (-(1 : ℝ) / 8))) ≤
      (P : ℝ) * ∑ a : (ZMod P)ˣ, ∑ d : ZMod P,
        if distInt ((((a : ZMod P) * d).val : ℝ) / (P : ℝ) + β a) ≤ ε / 8 then ρ d else 0 := by
    linarith
  exact le_of_mul_le_mul_left hbound hPpos

/-! ## Part 4b: Grid Cells, Heavy-Digit Bound, and `lem_pair` -/

def cell1D (M : ℕ) (hM : 0 < M) (t : ℝ) : Fin M :=
  ⟨min (M - 1) (Nat.floor ((t + 1 / 2) * (M : ℝ))), by omega⟩

def cellCenter1D (M : ℕ) (c : Fin M) : ℝ :=
  -(1 / 2 : ℝ) + ((c.val : ℝ) + 1 / 2) / (M : ℝ)

lemma abs_sub_cellCenter1D_le {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t - cellCenter1D M (cell1D M hM t)| ≤ 1 / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have ht_lo : 0 ≤ t + 1 / 2 := by linarith [(abs_le.mp ht).1]
  have ht_hi : t + 1 / 2 ≤ 1 := by linarith [(abs_le.mp ht).2]
  set u : ℝ := (t + 1 / 2) * (M : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have huM : u ≤ (M : ℝ) := by
    simpa [u] using mul_le_mul_of_nonneg_right ht_hi hMpos.le
  set k : ℕ := min (M - 1) (Nat.floor u)
  have huk : |u - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    by_cases hlt : Nat.floor u ≤ M - 1
    · have hk : k = Nat.floor u := min_eq_right hlt
      rw [hk]
      have h1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
      have h2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
      rw [abs_le]; constructor <;> linarith
    · push Not at hlt
      have hk : k = M - 1 := min_eq_left hlt.le
      rw [hk]
      have hge_nat : M ≤ Nat.floor u := by omega
      have hge : (M : ℝ) ≤ (Nat.floor u : ℝ) := by exact_mod_cast hge_nat
      have hfl : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
      have hu_eq : u = (M : ℝ) := le_antisymm huM (hge.trans hfl)
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [hu_eq, hM1, abs_le]; constructor <;> linarith
  have heq : t - cellCenter1D M (cell1D M hM t) = (u - ((k : ℝ) + 1 / 2)) / (M : ℝ) := by
    change t - (-(1 / 2 : ℝ) + ((k : ℝ) + 1 / 2) / (M : ℝ)) = _
    simp only [u]; field_simp [hMpos.ne']; ring
  rw [heq, abs_div, abs_of_pos hMpos]
  calc |u - ((k : ℝ) + 1 / 2)| / (M : ℝ)
      ≤ (1 / 2) / (M : ℝ) := div_le_div_of_nonneg_right huk hMpos.le
    _ = 1 / (2 * (M : ℝ)) := by ring

def cellCenter2D (M : ℕ) (c : Fin M × Fin M) : ℂ :=
  ⟨cellCenter1D M c.1, cellCenter1D M c.2⟩

lemma norm_sub_cellCenter2D_le {M : ℕ} (hM : 0 < M) {e : ℂ}
    (hre : |e.re| ≤ 1 / 2) (him : |e.im| ≤ 1 / 2) :
    ‖e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)‖ ≤ 1 / (M : ℝ) := by
  have h1 := abs_sub_cellCenter1D_le hM hre
  have h2 := abs_sub_cellCenter1D_le hM him
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsq : ‖e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)‖ ^ 2 ≤
      (1 / (M : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hdx : |(e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)).re| ≤
        1 / (2 * (M : ℝ)) := by simpa [cellCenter2D] using h1
    have hdy : |(e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)).im| ≤
        1 / (2 * (M : ℝ)) := by simpa [cellCenter2D] using h2
    have hx := abs_le.mp hdx
    have hy := abs_le.mp hdy
    have hx2 : (e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)).re *
        (e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)).re ≤
        (1 / (2 * (M : ℝ))) ^ 2 := by nlinarith
    have hy2 : (e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)).im *
        (e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)).im ≤
        (1 / (2 * (M : ℝ))) ^ 2 := by nlinarith
    have hsum : (1 / (2 * (M : ℝ))) ^ 2 + (1 / (2 * (M : ℝ))) ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by
      have : (1 / (2 * (M : ℝ))) ^ 2 + (1 / (2 * (M : ℝ))) ^ 2 = (1 / 2) * (1 / (M : ℝ)) ^ 2 := by
        field_simp [hMpos.ne']; ring
      rw [this]; nlinarith [sq_nonneg (1 / (M : ℝ))]
    linarith
  nlinarith [norm_nonneg (e - cellCenter2D M (cell1D M hM e.re, cell1D M hM e.im)),
    div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) hMpos.le]

namespace SplitPrime

variable (sp : SplitPrime)

/-- Unified `modPi0 k : GaussianInt →+* ZMod (P ^ k)` for all `k : ℕ` (including `k = 0`). -/
def modPi0 (k : ℕ) : GaussianInt →+* ZMod (sp.P ^ k) :=
  if hk : 1 ≤ k then sp.modPi k hk
  else
    { toFun := fun _ => 0
      map_one' := by
        have hk0 : k = 0 := by omega
        subst hk0; rw [pow_zero]; exact Subsingleton.elim _ _
      map_mul' := fun _ _ => by simp
      map_zero' := rfl
      map_add' := fun _ _ => by simp }

lemma modPi0_eq_zero_iff_dvd (k : ℕ) (z : GaussianInt) :
    sp.modPi0 k z = 0 ↔ sp.pi ^ k ∣ z := by
  by_cases hk : 1 ≤ k
  · simp only [modPi0, hk, ↓reduceDIte]
    exact sp.modPi_eq_zero_iff_dvd k hk z
  · have hk0 : k = 0 := by omega
    subst hk0
    have hsub : Subsingleton (ZMod (sp.P ^ 0)) := by rw [pow_zero]; infer_instance
    simp only [pow_zero, one_dvd, iff_true]
    exact Subsingleton.elim _ _

lemma modPi0_castHom {j k : ℕ} (hjk : j ≤ k) (z : GaussianInt) :
    ZMod.castHom (pow_dvd_pow sp.P hjk) (ZMod (sp.P ^ j)) (sp.modPi0 k z) = sp.modPi0 j z := by
  by_cases hj : 1 ≤ j
  · have hk : 1 ≤ k := hj.trans hjk
    simp only [modPi0, hj, hk, ↓reduceDIte]
    exact sp.modPi_castHom hj hjk z
  · have hj0 : j = 0 := by omega
    subst hj0
    have hsub : Subsingleton (ZMod (sp.P ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

end SplitPrime

section Sec3Aux

open scoped Classical

/-- Inductive heavy-string counting bound: for fixed record, the set of `k`-step residues
whose every initial step is heavy has cardinality at most `(P^(1/4))^k`. -/
lemma heavy_prefix_card_le (sp : SplitPrime) {Ω : Type*} [Fintype Ω]
    (U : Ω → GaussianInt) (S : Finset Ω) :
    ∀ k : ℕ,
      letI : NeZero (sp.P ^ k) := sp.neZero_P_pow k
      ((Finset.univ.filter fun x : ZMod (sp.P ^ k) =>
          ∀ j : ℕ, (hj : j < k) →
            ((S.filter fun ω => sp.modPi0 j (U ω) =
              ZMod.castHom (pow_dvd_pow sp.P (Nat.le_succ j)) (ZMod (sp.P ^ j))
                (ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x)).card : ℝ) *
                (sp.P : ℝ) ^ (-(1 : ℝ) / 4) <
              ((S.filter fun ω => sp.modPi0 (j + 1) (U ω) =
                ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x).card : ℝ)).card : ℝ) ≤
        ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ k := by
  intro k
  have hPpos : (0 : ℝ) < (sp.P : ℝ) := by exact_mod_cast sp.hP.pos
  induction k with
  | zero =>
    have : NeZero (sp.P ^ 0) := sp.neZero_P_pow 0
    have hcard1 : Fintype.card (ZMod (sp.P ^ 0)) = 1 := by simp
    have hle : (Finset.univ.filter fun x : ZMod (sp.P ^ 0) =>
        ∀ j : ℕ, (hj : j < 0) →
          ((S.filter fun ω => sp.modPi0 j (U ω) =
            ZMod.castHom (pow_dvd_pow sp.P (Nat.le_succ j)) (ZMod (sp.P ^ j))
              (ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x)).card : ℝ) *
              (sp.P : ℝ) ^ (-(1 : ℝ) / 4) <
            ((S.filter fun ω => sp.modPi0 (j + 1) (U ω) =
              ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x).card : ℝ)).card ≤ 1 := by
      calc _ ≤ (Finset.univ : Finset (ZMod (sp.P ^ 0))).card := Finset.card_filter_le _ _
        _ = 1 := by rw [Finset.card_univ, hcard1]
    have hleR : ((Finset.univ.filter fun x : ZMod (sp.P ^ 0) =>
        ∀ j : ℕ, (hj : j < 0) →
          ((S.filter fun ω => sp.modPi0 j (U ω) =
            ZMod.castHom (pow_dvd_pow sp.P (Nat.le_succ j)) (ZMod (sp.P ^ j))
              (ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x)).card : ℝ) *
              (sp.P : ℝ) ^ (-(1 : ℝ) / 4) <
            ((S.filter fun ω => sp.modPi0 (j + 1) (U ω) =
              ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x).card : ℝ)).card : ℝ) ≤ 1 := by
      exact_mod_cast hle
    simpa [pow_zero] using hleR
  | succ k ih =>
    have : NeZero (sp.P ^ k) := sp.neZero_P_pow k
    have : NeZero (sp.P ^ (k + 1)) := sp.neZero_P_pow (k + 1)
    let proj : ZMod (sp.P ^ (k + 1)) →+* ZMod (sp.P ^ k) :=
      ZMod.castHom (pow_dvd_pow sp.P (Nat.le_succ k)) (ZMod (sp.P ^ k))
    set A_succ : Finset (ZMod (sp.P ^ (k + 1))) := Finset.univ.filter fun x =>
      ∀ j : ℕ, (hj : j < k + 1) →
        ((S.filter fun ω => sp.modPi0 j (U ω) =
          ZMod.castHom (pow_dvd_pow sp.P (Nat.le_succ j)) (ZMod (sp.P ^ j))
            (ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x)).card : ℝ) *
            (sp.P : ℝ) ^ (-(1 : ℝ) / 4) <
          ((S.filter fun ω => sp.modPi0 (j + 1) (U ω) =
            ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x).card : ℝ)
    set A_prev : Finset (ZMod (sp.P ^ k)) := Finset.univ.filter fun x =>
      ∀ j : ℕ, (hj : j < k) →
        ((S.filter fun ω => sp.modPi0 j (U ω) =
          ZMod.castHom (pow_dvd_pow sp.P (Nat.le_succ j)) (ZMod (sp.P ^ j))
            (ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x)).card : ℝ) *
            (sp.P : ℝ) ^ (-(1 : ℝ) / 4) <
          ((S.filter fun ω => sp.modPi0 (j + 1) (U ω) =
            ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) x).card : ℝ)
    have hmaps : ∀ y ∈ A_succ, proj y ∈ A_prev := by
      intro y hy
      simp only [A_succ, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [A_prev, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      have hcomp : ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) (proj y) =
          ZMod.castHom (pow_dvd_pow sp.P (Nat.lt_succ_of_lt hj)) (ZMod (sp.P ^ (j + 1))) y := by
        change ((ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1)))).comp proj) y = _
        rw [ZMod.castHom_comp]
      rw [hcomp]
      exact hy j (Nat.lt_succ_of_lt hj)
    have hfib_le : ∀ x ∈ A_prev,
        ((A_succ.filter fun y => proj y = x).card : ℝ) ≤ (sp.P : ℝ) ^ ((1 : ℝ) / 4) := by
      intro x _
      set F := A_succ.filter fun y => proj y = x
      set S_x := S.filter fun ω => sp.modPi0 k (U ω) = x
      by_cases hF : F = ∅
      · rw [hF, Finset.card_empty, Nat.cast_zero]; exact Real.rpow_nonneg hPpos.le _
      obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      have hSx_pos : (0 : ℝ) < (S_x.card : ℝ) := by
        have hyA : y₀ ∈ A_succ := (Finset.mem_filter.mp hy₀).1
        have hyx : proj y₀ = x := (Finset.mem_filter.mp hy₀).2
        have hstep := (Finset.mem_filter.mp hyA).2 k (Nat.lt_succ_self k)
        have hid : ZMod.castHom (pow_dvd_pow sp.P (Nat.lt_succ_self k)) (ZMod (sp.P ^ (k + 1))) y₀ = y₀ := by
          simp [ZMod.castHom_self]
        rw [hid] at hstep
        change ((S.filter fun ω => sp.modPi0 k (U ω) = proj y₀).card : ℝ) * _ < _ at hstep
        rw [hyx] at hstep
        have hsub : S.filter (fun ω => sp.modPi0 (k + 1) (U ω) = y₀) ⊆ S_x := by
          intro ω hω
          simp only [S_x, Finset.mem_filter] at hω ⊢
          exact ⟨hω.1, by rw [← sp.modPi0_castHom (Nat.le_succ k) (U ω), hω.2, hyx]⟩
        have hle_R : ((S.filter fun ω => sp.modPi0 (k + 1) (U ω) = y₀).card : ℝ) ≤ (S_x.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hnn : 0 ≤ (S_x.card : ℝ) * (sp.P : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
        linarith
      have hsum_le : ∑ y ∈ F, ((S.filter fun ω => sp.modPi0 (k + 1) (U ω) = y).card : ℝ) ≤
          (S_x.card : ℝ) := by
        have hnat : ∑ y ∈ F, (S.filter fun ω => sp.modPi0 (k + 1) (U ω) = y).card ≤ S_x.card := by
          have hbi : ∑ y ∈ F, (S.filter fun ω => sp.modPi0 (k + 1) (U ω) = y).card =
              (F.biUnion fun y => S.filter fun ω => sp.modPi0 (k + 1) (U ω) = y).card := by
            rw [Finset.card_biUnion]
            intro y₁ _ y₂ _ hne
            exact Finset.disjoint_left.mpr fun ω h₁ h₂ => by
              simp only [Finset.mem_filter] at h₁ h₂
              exact hne (h₁.2.symm.trans h₂.2)
          rw [hbi]
          apply Finset.card_le_card
          intro ω hω
          rcases Finset.mem_biUnion.mp hω with ⟨y, hyF, hωy⟩
          simp only [S_x, F, Finset.mem_filter] at hyF hωy ⊢
          exact ⟨hωy.1, by rw [← sp.modPi0_castHom (Nat.le_succ k) (U ω), hωy.2, hyF.2]⟩
        exact_mod_cast hnat
      have hsum_gt : (F.card : ℝ) * ((S_x.card : ℝ) * (sp.P : ℝ) ^ (-(1 : ℝ) / 4)) ≤
          ∑ y ∈ F, ((S.filter fun ω => sp.modPi0 (k + 1) (U ω) = y).card : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y hy => ?_
        have hyA : y ∈ A_succ := (Finset.mem_filter.mp hy).1
        have hyx : proj y = x := (Finset.mem_filter.mp hy).2
        have hstep := (Finset.mem_filter.mp hyA).2 k (Nat.lt_succ_self k)
        have hid : ZMod.castHom (pow_dvd_pow sp.P (Nat.lt_succ_self k)) (ZMod (sp.P ^ (k + 1))) y = y := by
          simp [ZMod.castHom_self]
        rw [hid] at hstep
        change ((S.filter fun ω => sp.modPi0 k (U ω) = proj y).card : ℝ) * _ < _ at hstep
        rw [hyx] at hstep
        exact hstep.le
      have hmul : (F.card : ℝ) * (sp.P : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
        have h1 : (S_x.card : ℝ) * ((F.card : ℝ) * (sp.P : ℝ) ^ (-(1 : ℝ) / 4)) ≤
            (S_x.card : ℝ) * 1 := by linarith
        exact le_of_mul_le_mul_left h1 hSx_pos
      have hrp : (sp.P : ℝ) ^ (-(1 : ℝ) / 4) * (sp.P : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hPpos]; norm_num
      calc (F.card : ℝ) = ((F.card : ℝ) * (sp.P : ℝ) ^ (-(1 : ℝ) / 4)) *
            (sp.P : ℝ) ^ ((1 : ℝ) / 4) := by rw [mul_assoc, hrp, mul_one]
        _ ≤ 1 * (sp.P : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hPpos.le _)
        _ = (sp.P : ℝ) ^ ((1 : ℝ) / 4) := one_mul _
    have hcard_eq : (A_succ.card : ℝ) =
        ∑ x ∈ A_prev, ((A_succ.filter fun y => proj y = x).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
    change (A_succ.card : ℝ) ≤ ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (k + 1)
    rw [hcard_eq, pow_succ ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) k]
    calc ∑ x ∈ A_prev, ((A_succ.filter fun y => proj y = x).card : ℝ)
        ≤ ∑ _x ∈ A_prev, (sp.P : ℝ) ^ ((1 : ℝ) / 4) := Finset.sum_le_sum hfib_le
      _ = (A_prev.card : ℝ) * (sp.P : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ k * (sp.P : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right ih (Real.rpow_nonneg hPpos.le _)

/-- Difference residue multiplicity bound: for each `r : ZMod (P^n)`, at most `25` units `μ`
have `modPi n (roundG (Rn.rot μ * θ^t * x) - roundG (Rn.rot μ * θ^t * y)) = r`. -/
lemma diff_residue_card_le (sp : SplitPrime) {n : ℕ} (hn : 1 ≤ n) (Rn : sp.UnitReps n hn)
    {x y : ℂ} {A : GaussianInt} (hA_dvd : (Rn.Den : GaussianInt) ∣ A)
    (hw : ‖x - y - gaussToC A‖ ≤ 1)
    {t : ℕ} (ht_dvd : sp.pi ^ t ∣ A) (ht_max : ¬ (sp.pi ^ (t + 1) ∣ A))
    (r : ZMod (sp.P ^ n)) :
    letI : NeZero (sp.P ^ n) := sp.neZero_P_pow n
    (Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
      sp.modPi n hn (roundG (Rn.rot μ * sp.theta ^ t * x) -
        roundG (Rn.rot μ * sp.theta ^ t * y)) = r).card ≤ 25 := by
  have : NeZero (sp.P ^ n) := sp.neZero_P_pow n
  obtain ⟨A₂, hA₂⟩ := hA_dvd
  have hpi_dvd_A₂ : sp.pi ^ t ∣ A₂ := by
    rw [← sp.modPi0_eq_zero_iff_dvd]
    by_cases ht0 : t = 0
    · subst ht0
      have : Subsingleton (ZMod (sp.P ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · have : NeZero (sp.P ^ t) := sp.neZero_P_pow t
      have h0 : sp.modPi0 t A = 0 := (sp.modPi0_eq_zero_iff_dvd t A).mpr ht_dvd
      rw [hA₂, map_mul, map_natCast] at h0
      have hDu : IsUnit (Rn.Den : ZMod (sp.P ^ t)) :=
        (ZMod.isUnit_iff_coprime _ _).mpr (Rn.hDen_cop.pow_right t)
      exact hDu.mul_right_eq_zero.mp h0
  obtain ⟨A₃, hA₃⟩ := hpi_dvd_A₂
  let At' : GaussianInt := (star sp.pi) ^ t * A₃
  let At : GaussianInt := (Rn.Den : GaussianInt) * At'
  have hAt_C : gaussToC At = sp.theta ^ t * gaussToC A := by
    have hpow : sp.theta ^ t * gaussToC (sp.pi ^ t) = gaussToC ((star sp.pi) ^ t) := by
      unfold SplitPrime.theta
      rw [div_pow, map_pow, map_pow, div_mul_cancel₀ _ (pow_ne_zero t sp.gaussToC_pi_ne_zero)]
    calc gaussToC At = ((Rn.Den : ℕ) : ℂ) * (gaussToC ((star sp.pi) ^ t) * gaussToC A₃) := by
          simp [At, At']
      _ = ((Rn.Den : ℕ) : ℂ) * ((sp.theta ^ t * gaussToC (sp.pi ^ t)) * gaussToC A₃) := by
          rw [hpow]
      _ = sp.theta ^ t * gaussToC ((Rn.Den : GaussianInt) * (sp.pi ^ t * A₃)) := by
          simp only [map_mul, map_natCast]; ring
      _ = sp.theta ^ t * gaussToC A := by rw [← hA₃, ← hA₂]
  have hAt_unit : IsUnit (sp.modPi n hn At) := by
    have hnot : ¬ (sp.pi ∣ At) := by
      intro hdvd
      have hdvd1 : sp.pi ^ (t + 1) ∣ (star sp.pi) ^ t * A := by
        have hAt_eq : sp.pi ^ t * At = (star sp.pi) ^ t * A := by
          calc sp.pi ^ t * At = (Rn.Den : GaussianInt) * (sp.pi ^ t * ((star sp.pi) ^ t * A₃)) := by
                simp only [At, At']; ring
            _ = (star sp.pi) ^ t * ((Rn.Den : GaussianInt) * (sp.pi ^ t * A₃)) := by ring
            _ = (star sp.pi) ^ t * A := by rw [← hA₃, ← hA₂]
        rw [← hAt_eq, pow_succ]
        exact mul_dvd_mul_left (sp.pi ^ t) hdvd
      have h0 : sp.modPi (t + 1) (by omega) ((star sp.pi) ^ t * A) = 0 :=
        (sp.modPi_eq_zero_iff_dvd (t + 1) (by omega) _).mpr hdvd1
      rw [map_mul, map_pow] at h0
      have hu : IsUnit ((sp.modPi (t + 1) (by omega) (star sp.pi)) ^ t) :=
        (sp.isUnit_modPi_star_pi (t + 1) (by omega)).pow t
      have hA0 : sp.modPi (t + 1) (by omega) A = 0 := hu.mul_right_eq_zero.mp h0
      exact ht_max ((sp.modPi_eq_zero_iff_dvd (t + 1) (by omega) A).mp hA0)
    have h1ne : sp.modPi 1 le_rfl At ≠ 0 := by
      intro h0
      exact hnot (by simpa [pow_one] using (sp.modPi_eq_zero_iff_dvd 1 le_rfl At).mp h0)
    have hcop_val : Nat.Coprime (sp.modPi n hn At).val sp.P := by
      rw [Nat.coprime_comm]
      refine sp.hP.coprime_iff_not_dvd.mpr fun hd => ?_
      apply h1ne
      rw [← sp.modPi_castHom le_rfl hn At, ← ZMod.natCast_zmod_val (sp.modPi n hn At),
          map_natCast, pow_one, ZMod.natCast_eq_zero_iff]
      exact hd
    rw [← ZMod.natCast_zmod_val (sp.modPi n hn At)]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (hcop_val.pow_right n)
  let F := Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
    sp.modPi n hn (roundG (Rn.rot μ * sp.theta ^ t * x) -
      roundG (Rn.rot μ * sp.theta ^ t * y)) = r
  let errOf : (ZMod (sp.P ^ n))ˣ → GaussianInt := fun μ =>
    roundG (Rn.rot μ * sp.theta ^ t * x) - roundG (Rn.rot μ * sp.theta ^ t * y) - Rn.num μ * At'
  have herr_mem : ∀ μ : (ZMod (sp.P ^ n))ˣ, errOf μ ∈ box2 := by
    intro μ
    apply sub_roundG_sub_mem_box2
    have hmul_eq : Rn.rot μ * sp.theta ^ t * x - Rn.rot μ * sp.theta ^ t * y -
        gaussToC (Rn.num μ * At') = Rn.rot μ * sp.theta ^ t * (x - y - gaussToC A) := by
      have hD0 : ((Rn.Den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Rn.hDen_pos; omega)
      have hA_eq : gaussToC (Rn.num μ * At') = Rn.rot μ * sp.theta ^ t * gaussToC A := by
        unfold SplitPrime.UnitReps.rot
        rw [mul_assoc (gaussToC (Rn.num μ) / ((Rn.Den : ℕ) : ℂ)), ← hAt_C, map_mul]
        simp only [At, map_mul, map_natCast]
        field_simp [hD0]
      rw [hA_eq]; ring
    rw [hmul_eq, norm_mul, norm_mul, Rn.norm_rot μ, norm_pow, sp.norm_theta, one_pow, one_mul, one_mul]
    exact hw
  have hinj : Set.InjOn errOf (F : Set (ZMod (sp.P ^ n))ˣ) := by
    intro μ₁ hμ₁ μ₂ hμ₂ heq
    have hr₁ := (Finset.mem_filter.mp hμ₁).2
    have hr₂ := (Finset.mem_filter.mp hμ₂).2
    have hm_eq := congr_arg (sp.modPi n hn) heq
    simp only [errOf, map_sub, hr₁, hr₂] at hm_eq
    have hnum_eq : sp.modPi n hn (Rn.num μ₁ * At') = sp.modPi n hn (Rn.num μ₂ * At') :=
      sub_right_inj.mp hm_eq
    have hrewrite : ∀ μ : (ZMod (sp.P ^ n))ˣ,
        sp.modPi n hn (Rn.num μ * At') = (μ : ZMod (sp.P ^ n)) * sp.modPi n hn At := by
      intro μ; rw [map_mul, Rn.hmod μ]; simp only [At, map_mul, map_natCast]; ring
    rw [hrewrite μ₁, hrewrite μ₂] at hnum_eq
    exact Units.ext (hAt_unit.mul_left_cancel (by simpa [mul_comm] using hnum_eq))
  calc F.card = (F.image errOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ box2.card := Finset.card_le_card fun δ hδ => by
        rcases Finset.mem_image.mp hδ with ⟨μ, _, rfl⟩; exact herr_mem μ
    _ ≤ 25 := card_box2_le


/-- Fiberwise pairing: given `f : α → ι` between finite types, there exist a subset `Paired` and a
fixed-point-free involution `mate` preserving `f` and leaving at most `Fintype.card ι` elements
unpaired. -/
lemma exists_fiber_pairing {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι) :
    ∃ (Paired : Finset α) (mate : α → α),
      (∀ x ∈ Paired, mate x ∈ Paired ∧ mate (mate x) = x ∧ mate x ≠ x ∧ f (mate x) = f x) ∧
      Fintype.card α ≤ Paired.card + Fintype.card ι := by
  let S : ι → Finset α := fun y => Finset.univ.filter (fun x : α => f x = y)
  let e : ∀ y : ι, S y ≃ Fin (S y).card := fun y => (S y).equivFin
  let memS : ∀ x : α, x ∈ S (f x) := fun x => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let mateOf : ∀ (y : ι) (x : α), x ∈ S y → α := fun y x hx =>
    let idx := (e y ⟨x, hx⟩).val
    if h : idx < 2 * ((S y).card / 2) then
      let j := if idx % 2 = 0 then idx + 1 else idx - 1
      have hj : j < (S y).card := by dsimp only [j]; split_ifs <;> omega
      ((e y).symm ⟨j, hj⟩).val
    else x
  let mate : α → α := fun x => mateOf (f x) x (memS x)
  let Paired : Finset α := Finset.univ.filter fun x : α =>
    (e (f x) ⟨x, memS x⟩).val < 2 * ((S (f x)).card / 2)
  have hmate_eq : ∀ (y : ι) (x : α) (hx : x ∈ S y), f x = y → mate x = mateOf y x hx := by
    intro y x hx hfx
    subst hfx
    rfl
  have hS_congr : ∀ {y₁ y₂ : ι}, y₁ = y₂ → ∀ (a : α) (ha₁ : a ∈ S y₁) (ha₂ : a ∈ S y₂),
      (e y₁ ⟨a, ha₁⟩).val = (e y₂ ⟨a, ha₂⟩).val ∧ (S y₁).card = (S y₂).card := by
    rintro y₁ _ rfl a ha₁ ha₂
    exact ⟨rfl, rfl⟩
  refine ⟨Paired, mate, ?_, ?_⟩
  · intro x hx
    let y := f x
    have hxlt : (e y ⟨x, memS x⟩).val < 2 * ((S y).card / 2) := (Finset.mem_filter.mp hx).2
    let idx := (e y ⟨x, memS x⟩).val
    let j : ℕ := if idx % 2 = 0 then idx + 1 else idx - 1
    have hj_lt : j < 2 * ((S y).card / 2) := by
      have hlt : idx < 2 * ((S y).card / 2) := hxlt
      dsimp only [j]; split_ifs <;> omega
    have hj_card : j < (S y).card := by omega
    have hmx_val : mate x = ((e y).symm ⟨j, hj_card⟩).val := by
      change mateOf y x (memS x) = _
      dsimp only [mateOf]
      simp only [hxlt, ↓reduceDIte]
      rfl
    have hmx_mem : mate x ∈ S y := by
      rw [hmx_val]
      exact ((e y).symm ⟨j, hj_card⟩).prop
    have hfmx : f (mate x) = y := (Finset.mem_filter.mp hmx_mem).2
    have he_mx : e y ⟨mate x, hmx_mem⟩ = ⟨j, hj_card⟩ := by
      have hsub : (⟨mate x, hmx_mem⟩ : S y) = (e y).symm ⟨j, hj_card⟩ := Subtype.ext hmx_val
      rw [hsub, Equiv.apply_symm_apply]
    have hmx_paired : mate x ∈ Paired := by
      simp only [Paired, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsame := hS_congr hfmx (mate x) (memS (mate x)) hmx_mem
      rw [hsame.1, hsame.2, he_mx]
      exact hj_lt
    have hmx_invol : mate (mate x) = x := by
      rw [hmate_eq y (mate x) hmx_mem hfmx]
      dsimp only [mateOf]
      have hcond : (e y ⟨mate x, hmx_mem⟩).val < 2 * ((S y).card / 2) := by
        rw [he_mx]; exact hj_lt
      simp only [hcond, ↓reduceDIte]
      have hj2 : (if (e y ⟨mate x, hmx_mem⟩).val % 2 = 0 then (e y ⟨mate x, hmx_mem⟩).val + 1
          else (e y ⟨mate x, hmx_mem⟩).val - 1) = idx := by
        rw [he_mx]; dsimp only [j]; split_ifs <;> omega
      have hfin : (⟨if (e y ⟨mate x, hmx_mem⟩).val % 2 = 0 then (e y ⟨mate x, hmx_mem⟩).val + 1
            else (e y ⟨mate x, hmx_mem⟩).val - 1, by omega⟩ : Fin (S y).card) =
          e y ⟨x, memS x⟩ := Fin.ext hj2
      rw [hfin, Equiv.symm_apply_apply]
    have hmx_ne : mate x ≠ x := by
      intro hEq
      have hsub : (⟨mate x, hmx_mem⟩ : S y) = ⟨x, memS x⟩ := Subtype.ext hEq
      have hval := congr_arg (fun z => (e y z).val) hsub
      rw [he_mx] at hval
      dsimp only [j] at hval
      split_ifs at hval <;> omega
    exact ⟨hmx_paired, hmx_invol, hmx_ne, hfmx⟩
  · have hfib_all : Fintype.card α = ∑ y : ι, (S y).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset α))
        (t := (Finset.univ : Finset ι)) (fun _ _ => Finset.mem_univ _)
      simpa [S] using this
    have hfib_p : Paired.card = ∑ y : ι, (Paired.filter fun x => f x = y).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hfib_le : ∀ y : ι, (S y).card ≤ (Paired.filter fun x => f x = y).card + 1 := by
      intro y
      let k := 2 * ((S y).card / 2)
      have hk_le : k ≤ (S y).card := by omega
      have hcard_fin : (Finset.univ.filter fun i : Fin (S y).card => i.val < k).card = k := by
        have hbij : (Finset.univ.filter fun i : Fin (S y).card => i.val < k) =
            (Finset.range k).attach.image (fun m => ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) hk_le⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · intro hi
            exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
          · rintro ⟨⟨m, hm⟩, rfl⟩
            exact Finset.mem_range.mp hm
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab
          exact Subtype.ext (congr_arg Fin.val hab)
      have hcard_eq : (Paired.filter fun x => f x = y).card =
          (Finset.univ.filter fun i : Fin (S y).card => i.val < k).card := by
        refine Finset.card_bij (fun x hx => e y ⟨x, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2⟩)
          ?_ ?_ ?_
        · intro x hx
          simp only [Paired, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨hplt, hfx⟩
          cases hfx
          exact hplt
        · intro x₁ hx₁ x₂ hx₂ hEq
          have := (e y).injective hEq
          exact congr_arg Subtype.val this
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨((e y).symm i).val, ?_, ?_⟩
          · have hmem : ((e y).symm i).val ∈ S y := ((e y).symm i).prop
            have hfy : f ((e y).symm i).val = y := (Finset.mem_filter.mp hmem).2
            simp only [Paired, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, hfy⟩
            have hsame := hS_congr hfy ((e y).symm i).val (memS _) hmem
            rw [hsame.1, hsame.2, Equiv.apply_symm_apply]
            exact hi
          · exact Equiv.apply_symm_apply (e y) i
      rw [hcard_eq, hcard_fin]
      omega
    rw [hfib_all, hfib_p]
    calc ∑ y : ι, (S y).card
        ≤ ∑ y : ι, ((Paired.filter fun x => f x = y).card + 1) :=
          Finset.sum_le_sum fun y _ => hfib_le y
      _ = (∑ y : ι, (Paired.filter fun x => f x = y).card) + Fintype.card ι := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Two complex numbers in `[-1/2, 1/2]^2` lying in the same quadrant differ by norm at most `1`. -/
lemma quadrant_diff_norm_le_one {e₁ e₂ : ℂ}
    (hr₁ : |e₁.re| ≤ 1 / 2) (hi₁ : |e₁.im| ≤ 1 / 2)
    (hr₂ : |e₂.re| ≤ 1 / 2) (hi₂ : |e₂.im| ≤ 1 / 2)
    (hsr : (0 ≤ e₁.re) ↔ (0 ≤ e₂.re)) (hsi : (0 ≤ e₁.im) ↔ (0 ≤ e₂.im)) :
    ‖e₁ - e₂‖ ≤ 1 := by
  have h1D : ∀ a b : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → ((0 ≤ a) ↔ (0 ≤ b)) → |a - b| ≤ 1 / 2 := by
    intro a b ha hb hs
    rw [abs_le] at ha hb ⊢
    by_cases ha0 : 0 ≤ a
    · have hb0 : 0 ≤ b := hs.mp ha0
      constructor <;> linarith
    · have hb0 : ¬ (0 ≤ b) := fun h => ha0 (hs.mpr h)
      constructor <;> linarith
  have hre : |(e₁ - e₂).re| ≤ 1 / 2 := by
    simpa [Complex.sub_re] using h1D e₁.re e₂.re hr₁ hr₂ hsr
  have him : |(e₁ - e₂).im| ≤ 1 / 2 := by
    simpa [Complex.sub_im] using h1D e₁.im e₂.im hi₁ hi₂ hsi
  have hsq : ‖e₁ - e₂‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hr2 : (e₁ - e₂).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [abs_le.mp hre]
    have hi2 : (e₁ - e₂).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [abs_le.mp him]
    nlinarith
  nlinarith [norm_nonneg (e₁ - e₂)]

/-- Maximal power of `sp.pi` dividing `A` below `T`. -/
lemma exists_max_pow_dvd (sp : SplitPrime) (A : GaussianInt) :
    ∀ T : ℕ, ¬ (sp.pi ^ T ∣ A) →
      ∃ t : Fin T, sp.pi ^ t.val ∣ A ∧ ¬ (sp.pi ^ (t.val + 1) ∣ A) := by
  intro T
  induction T with
  | zero =>
    intro h
    exact (h (by simp)).elim
  | succ k ih =>
    intro h
    by_cases hk : sp.pi ^ k ∣ A
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hk, h⟩
    · obtain ⟨t, ht1, ht2⟩ := ih hk
      exact ⟨⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ht1, ht2⟩

/-- If a distinct pair in `RPhi` produces a difference whose rounded integer is divisible by `γ`,
then `z` has a rational Gaussian approximation with denominator `≤ 10 * RPhi.Den ^ 2` and
numerator divisible by `γ`. -/
lemma exists_approx_of_pair_dvd (sp : SplitPrime) {a₀ : ℕ} (ha₀ : 1 ≤ a₀)
    (RPhi : sp.UnitReps a₀ ha₀) {φ₁ φ₂ : (ZMod (sp.P ^ a₀))ˣ} (hne : φ₁ ≠ φ₂)
    {z : ℂ} {γ A : GaussianInt} (hγ : γ ∣ A)
    (hw : ‖(RPhi.rot φ₁ - RPhi.rot φ₂) * z - gaussToC A‖ ≤ 1) :
    ∃ (a : GaussianInt) (b : ℕ),
      1 ≤ b ∧ b ≤ 10 * RPhi.Den ^ 2 ∧ γ ∣ a ∧
      ‖z - gaussToC a / (b : ℂ)‖ ≤ ((10 * RPhi.Den ^ 2 : ℕ) : ℝ) := by
  let c : GaussianInt := RPhi.num φ₁ - RPhi.num φ₂
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr fun h => hne (RPhi.num_injective h)
  have hc_ge1 : (1 : ℝ) ≤ ‖gaussToC c‖ := norm_gaussToC_ge_one hc_ne
  let b : ℕ := c.norm.natAbs
  have hb_eq : (b : ℝ) = ‖gaussToC c‖ ^ 2 := by
    rw [norm_gaussToC_eq_sqrt_norm, ← gaussianInt_norm_eq_natAbs c, Int.cast_natCast]
  have hb_pos : 1 ≤ b := by
    have : (1 : ℝ) ≤ (b : ℝ) := by rw [hb_eq]; nlinarith
    exact_mod_cast this
  have hnum_norm : ∀ φ : (ZMod (sp.P ^ a₀))ˣ, ‖gaussToC (RPhi.num φ)‖ = (RPhi.Den : ℝ) := by
    intro φ
    have hD_pos : (0 : ℝ) < (RPhi.Den : ℝ) := by exact_mod_cast RPhi.hDen_pos
    have h1 := RPhi.norm_rot φ
    unfold SplitPrime.UnitReps.rot at h1
    rw [norm_div, Complex.norm_natCast] at h1
    rwa [div_eq_one_iff_eq hD_pos.ne'] at h1
  have hc_le : ‖gaussToC c‖ ≤ 2 * (RPhi.Den : ℝ) := by
    calc ‖gaussToC c‖ = ‖gaussToC (RPhi.num φ₁) - gaussToC (RPhi.num φ₂)‖ := by simp [c]
      _ ≤ ‖gaussToC (RPhi.num φ₁)‖ + ‖gaussToC (RPhi.num φ₂)‖ := norm_sub_le _ _
      _ = 2 * (RPhi.Den : ℝ) := by rw [hnum_norm φ₁, hnum_norm φ₂]; ring
  have hb_le : b ≤ 10 * RPhi.Den ^ 2 := by
    have hleR : (b : ℝ) ≤ ((10 * RPhi.Den ^ 2 : ℕ) : ℝ) := by
      rw [hb_eq]; push_cast; nlinarith [norm_nonneg (gaussToC c)]
    exact_mod_cast hleR
  let a : GaussianInt := (RPhi.Den : GaussianInt) * star c * A
  have hγa : γ ∣ a := dvd_mul_of_dvd_right hγ _
  have hD0C : ((RPhi.Den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := RPhi.hDen_pos; omega)
  have hb0C : ((b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcs : gaussToC c * gaussToC (star c) = ((b : ℕ) : ℂ) := by
    rw [← map_mul, gaussianInt_mul_star, ← gaussianInt_norm_eq_natAbs c]
    simp [b]
  have hrot_diff : RPhi.rot φ₁ - RPhi.rot φ₂ = gaussToC c / ((RPhi.Den : ℕ) : ℂ) := by
    unfold SplitPrime.UnitReps.rot
    rw [← sub_div, ← map_sub]
  have herr_id : z - gaussToC a / ((b : ℕ) : ℂ) =
      (((RPhi.Den : ℕ) : ℂ) * gaussToC (star c) / ((b : ℕ) : ℂ)) *
        ((RPhi.rot φ₁ - RPhi.rot φ₂) * z - gaussToC A) := by
    rw [hrot_diff]
    simp only [a, map_mul, map_natCast]
    field_simp [hD0C, hb0C]
    rw [← hcs]
    ring
  have hstar_norm : ‖gaussToC (star c)‖ = ‖gaussToC c‖ := by
    rw [gaussToC_star, Complex.norm_conj]
  have hnorm_le : ‖z - gaussToC a / ((b : ℕ) : ℂ)‖ ≤ ((10 * RPhi.Den ^ 2 : ℕ) : ℝ) := by
    rw [herr_id, norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      hstar_norm, hb_eq]
    have hc_pos : (0 : ℝ) < ‖gaussToC c‖ := by linarith
    have hcoeff : (RPhi.Den : ℝ) * ‖gaussToC c‖ / ‖gaussToC c‖ ^ 2 = (RPhi.Den : ℝ) / ‖gaussToC c‖ := by
      field_simp [hc_pos.ne']
    rw [hcoeff]
    have hdiv_le : (RPhi.Den : ℝ) / ‖gaussToC c‖ ≤ (RPhi.Den : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hc_ge1
    have hD_le : (RPhi.Den : ℝ) ≤ ((10 * RPhi.Den ^ 2 : ℕ) : ℝ) := by
      have h1 : RPhi.Den ≤ 10 * RPhi.Den ^ 2 := by
        have := RPhi.hDen_pos; nlinarith
      exact_mod_cast h1
    calc ((RPhi.Den : ℝ) / ‖gaussToC c‖) * ‖(RPhi.rot φ₁ - RPhi.rot φ₂) * z - gaussToC A‖
        ≤ ((RPhi.Den : ℝ) / ‖gaussToC c‖) * 1 :=
          mul_le_mul_of_nonneg_left hw (div_nonneg (Nat.cast_nonneg _) hc_pos.le)
      _ = (RPhi.Den : ℝ) / ‖gaussToC c‖ := mul_one _
      _ ≤ (RPhi.Den : ℝ) := hdiv_le
      _ ≤ ((10 * RPhi.Den ^ 2 : ℕ) : ℝ) := hD_le
  exact ⟨a, b, hb_pos, hb_le, hγa, hnorm_le⟩


/-- Every complex number of modulus at most `2` is the sum of two unit complex numbers. -/
lemma two_unit_sum (w : ℂ) (hw : ‖w‖ ≤ 2) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u + v = w := by
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨1, -1, by simp, by simp, by ring⟩
  · let r : ℝ := ‖w‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hw0
    have hr_le : r ≤ 2 := hw
    let dir : ℂ := w / (r : ℂ)
    have hdir : ‖dir‖ = 1 := by
      simp only [dir, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact div_self hr_pos.ne'
    let t : ℝ := Real.sqrt (1 - (r / 2) ^ 2)
    have hrad_nn : 0 ≤ 1 - (r / 2) ^ 2 := by nlinarith
    have ht_sq : t ^ 2 = 1 - (r / 2) ^ 2 := Real.sq_sqrt hrad_nn
    let a : ℂ := ((r / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let b : ℂ := ((r / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I
    have ha : ‖a‖ = 1 := by
      have hsq : ‖a‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [a, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
        nlinarith [ht_sq]
      nlinarith [norm_nonneg a]
    have hb : ‖b‖ = 1 := by
      have hsq : ‖b‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [b, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im]
        nlinarith [ht_sq]
      nlinarith [norm_nonneg b]
    refine ⟨a * dir, b * dir, by rw [norm_mul, ha, hdir, mul_one],
      by rw [norm_mul, hb, hdir, mul_one], ?_⟩
    have hsum : a + b = (r : ℂ) := by
      simp only [a, b]; push_cast; ring
    have hr0C : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    calc a * dir + b * dir = (a + b) * dir := by ring
      _ = (r : ℂ) * (w / (r : ℂ)) := by rw [hsum]
      _ = w := mul_div_cancel₀ w hr0C


end Sec3Aux

end PyjamaUpper.Sec3
