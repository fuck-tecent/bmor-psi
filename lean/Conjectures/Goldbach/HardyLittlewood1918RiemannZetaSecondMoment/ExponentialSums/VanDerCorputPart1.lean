import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.Summation.Poisson
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section

open Complex Finset MeasureTheory Set
open scoped BigOperators Topology
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.ExponentialSums

abbrev smVD_vdcE (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (α : ℂ) * Complex.I)

lemma smVD_vdcE_add (α β : ℝ) : smVD_vdcE (α + β) = smVD_vdcE α * smVD_vdcE β := by
  simp only [smVD_vdcE, Complex.ofReal_add, ← Complex.exp_add]
  congr 1; ring

lemma smVD_vdcE_neg (α : ℝ) : smVD_vdcE (-α) = (smVD_vdcE α)⁻¹ := by
  simp only [smVD_vdcE, Complex.ofReal_neg, ← Complex.exp_neg]
  congr 1; ring

lemma smVD_vdcE_sub (α β : ℝ) : smVD_vdcE (α - β) = smVD_vdcE α * (smVD_vdcE β)⁻¹ := by
  rw [sub_eq_add_neg, smVD_vdcE_add, smVD_vdcE_neg]

lemma smVD_vdcE_intCast (n : ℤ) : smVD_vdcE (n : ℝ) = 1 := by
  simp only [smVD_vdcE, Complex.ofReal_intCast]
  rw [show 2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma smVD_vdcE_add_int (α : ℝ) (n : ℤ) : smVD_vdcE (α + n) = smVD_vdcE α := by
  rw [smVD_vdcE_add, smVD_vdcE_intCast, mul_one]

lemma smVD_norm_vdcE (α : ℝ) : ‖smVD_vdcE α‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [smVD_vdcE, h, Complex.norm_exp_ofReal_mul_I]

lemma smVD_star_vdcE (α : ℝ) : star (smVD_vdcE α) = smVD_vdcE (-α) := by
  simp only [smVD_vdcE, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

section KusminLandau

lemma smVD_cot_eq_cos_div_sin (x : ℝ) : Real.cot x = Real.cos x / Real.sin x :=
  Real.cot_eq_cos_div_sin x

lemma smVD_cot_strict_antitone_sub {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi) :
    Real.cot y ≤ Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ← sub_nonneg]
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (lt_of_le_of_lt hxy hy)
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hx0 hxy) hy
  have hdiff : Real.cos x / Real.sin x - Real.cos y / Real.sin y =
      Real.sin (y - x) / (Real.sin x * Real.sin y) := by
    rw [Real.sin_sub]
    field_simp [hsx.ne', hsy.ne']
  rw [hdiff]
  refine div_nonneg ?_ (mul_pos hsx hsy).le
  exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hxy) (by linarith)

lemma smVD_cexp_sub_one_inv_eq_cot {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Complex.exp (2 * Real.pi * (δ : ℂ) * Complex.I) - 1)⁻¹ =
      (-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * Real.cot (Real.pi * δ) : ℝ) * Complex.I := by
  let φ : ℝ := Real.pi * δ
  have hφ0 : 0 < φ := mul_pos Real.pi_pos hδ0
  have hφ1 : φ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hδ1
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ1
  have hexp : Complex.exp (2 * Real.pi * (δ : ℂ) * Complex.I) =
      (Real.cos (2 * φ) : ℂ) + (Real.sin (2 * φ) : ℂ) * Complex.I := by
    have harg : (2 * Real.pi * (δ : ℂ) * Complex.I : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I := by
      dsimp only [φ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply inv_eq_of_mul_eq_one_right
  rw [hexp]
  have hφ_eq : Real.pi * δ = φ := rfl
  rw [hφ_eq]
  have h1re : (1 : ℂ).re = 1 := rfl
  have h1im : (1 : ℂ).im = 0 := rfl
  apply Complex.ext
  · simp only [h1re, h1im, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, add_zero,
      sub_self, mul_one]
    rw [Real.cos_two_mul, Real.sin_two_mul, Real.cot_eq_cos_div_sin]
    field_simp [hsin_pos.ne']
    linarith [Real.sin_sq_add_cos_sq φ]
  · simp only [h1re, h1im, Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      Complex.sub_im, Complex.add_im, Complex.mul_re, mul_zero, sub_zero, add_zero,
      sub_self, mul_one]
    rw [Real.cos_two_mul, Real.sin_two_mul, Real.cot_eq_cos_div_sin]
    field_simp [hsin_pos.ne']
    calc (2 * Real.cos φ ^ 2 - 1 - 1) * (-(2 * 0 * Real.sin φ) - Real.cos φ) +
            -(Real.sin φ * (0 + 2 * Real.cos φ * Real.sin φ))
        = 2 * Real.cos φ * (1 - (Real.sin φ ^ 2 + Real.cos φ ^ 2)) := by ring
      _ = 2 * 0 * Real.sin φ := by rw [Real.sin_sq_add_cos_sq]; ring

lemma smVD_norm_cexp_sub_one_inv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖(Complex.exp (2 * Real.pi * (δ : ℂ) * Complex.I) - 1)⁻¹‖ =
      1 / (2 * Real.sin (Real.pi * δ)) := by
  rw [smVD_cexp_sub_one_inv_eq_cot hδ0 hδ1]
  have hφ0 : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ0
  have hφ1 : Real.pi * δ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hδ1
  have hsin_pos : 0 < Real.sin (Real.pi * δ) := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ1
  have hsq :
      ‖(-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * Real.cot (Real.pi * δ) : ℝ) * Complex.I‖ ^ 2 =
        (1 / (2 * Real.sin (Real.pi * δ))) ^ 2 := by
    have hz : (-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * Real.cot (Real.pi * δ) : ℝ) * Complex.I =
        ((-1 / 2 : ℝ) : ℂ) + (((-((1 / 2 : ℝ) * Real.cot (Real.pi * δ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, Real.cot_eq_cos_div_sin]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * δ)
    field_simp [hsin_pos.ne']
    nlinarith [hsc]
  have h1 : 0 ≤ ‖(-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * Real.cot (Real.pi * δ) : ℝ) * Complex.I‖ :=
    norm_nonneg _
  have h2 : 0 ≤ 1 / (2 * Real.sin (Real.pi * δ)) := by positivity
  nlinarith

lemma smVD_norm_cexp_sub_one_inv_add_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖(Complex.exp (2 * Real.pi * (δ : ℂ) * Complex.I) - 1)⁻¹ + 1‖ =
      1 / (2 * Real.sin (Real.pi * δ)) := by
  rw [smVD_cexp_sub_one_inv_eq_cot hδ0 hδ1]
  have hφ0 : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ0
  have hφ1 : Real.pi * δ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hδ1
  have hsin_pos : 0 < Real.sin (Real.pi * δ) := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ1
  have hsq :
      ‖(-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * Real.cot (Real.pi * δ) : ℝ) * Complex.I + 1‖ ^ 2 =
        (1 / (2 * Real.sin (Real.pi * δ))) ^ 2 := by
    have hz : (-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * Real.cot (Real.pi * δ) : ℝ) * Complex.I + 1 =
        ((1 / 2 : ℝ) : ℂ) + (((-((1 / 2 : ℝ) * Real.cot (Real.pi * δ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, Real.cot_eq_cos_div_sin]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * δ)
    field_simp [hsin_pos.ne']
    nlinarith [hsc]
  have h1 : 0 ≤ ‖(-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * Real.cot (Real.pi * δ) : ℝ) * Complex.I + 1‖ :=
    norm_nonneg _
  have h2 : 0 ≤ 1 / (2 * Real.sin (Real.pi * δ)) := by positivity
  nlinarith

lemma smVD_sum_Ico_weight_diff {a b : ℕ} (hab : a < b) (c : ℕ → ℂ) (z : ℕ → ℂ) :
    (∑ n ∈ Finset.Ico a b, c n * (z (n + 1) - z n)) + z b =
      (c (b - 1) + 1) * z b - c a * z a -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * z (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp; ring
  | succ b hab ih =>
    have hIco1 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hb_not1 : b ∉ Finset.Ico a b := by simp
    have hIco2 : Finset.Ico a b = insert (b - 1) (Finset.Ico a (b - 1)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hb_not2 : b - 1 ∉ Finset.Ico a (b - 1) := by simp
    rw [hIco1, Finset.sum_insert hb_not1]
    have hih : (∑ n ∈ Finset.Ico a b, c n * (z (n + 1) - z n)) =
        (c (b - 1) + 1) * z b - c a * z a -
          ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * z (n + 1) - z b :=
      eq_sub_of_add_eq ih
    rw [hih, show b + 1 - 1 = b by omega, hIco2, Finset.sum_insert hb_not2]
    have hb1 : b - 1 + 1 = b := by omega
    rw [hb1]
    ring

lemma smVD_one_le_cot_half_pi_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    1 ≤ Real.cot (Real.pi * θ / 2) := by
  have hx0 : 0 < Real.pi * θ / 2 := by positivity
  have hx_le : Real.pi * θ / 2 ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
  have hx_lt : Real.pi * θ / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have htan : Real.tan (Real.pi * θ / 2) ≤ Real.tan (Real.pi / 4) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hx_lt⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx_le
  rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos] at htan
  have hcos_pos : 0 < Real.cos (Real.pi * θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_lt⟩
  rw [Real.cot_eq_cos_div_sin, one_le_div hsin_pos]
  exact (div_le_one hcos_pos).mp htan

theorem cot_half_pi_mul_le_inv {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    Real.cot (Real.pi * θ / 2) ≤ 1 / θ := by
  have hx0 : 0 ≤ Real.pi * θ / 2 := by positivity
  have hx_le : Real.pi * θ / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hx0 hx_le
  have hsin_eq : 2 / Real.pi * (Real.pi * θ / 2) = θ := by
    field_simp [Real.pi_ne_zero]
  rw [hsin_eq] at hsin
  rw [Real.cot_eq_cos_div_sin]
  calc Real.cos (Real.pi * θ / 2) / Real.sin (Real.pi * θ / 2)
      ≤ 1 / Real.sin (Real.pi * θ / 2) := div_le_div_of_nonneg_right (Real.cos_le_one _) (hθ0.le.trans hsin)
    _ ≤ 1 / θ := one_div_le_one_div_of_le hθ0 hsin

theorem smVD_kusmin_landau_mono {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b) {m : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hmono : MonotoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico a b))
    (hbd : ∀ n ∈ Finset.Ico a b,
      (m : ℝ) + θ ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ∧
        f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ≤ (m : ℝ) + 1 - θ) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.cot (Real.pi * θ / 2) := by
  change ‖∑ n ∈ Finset.Icc a b, smVD_vdcE (f (n : ℝ))‖ ≤ Real.cot (Real.pi * θ / 2)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, smVD_norm_vdcE]
    exact smVD_one_le_cot_half_pi_mul hθ0 hθ1
  let δ : ℕ → ℝ := fun n => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) - (m : ℝ)
  have hδ_bd : ∀ n ∈ Finset.Ico a b, θ ≤ δ n ∧ δ n ≤ 1 - θ := fun n hn => by
    have := hbd n hn
    dsimp only [δ]
    constructor <;> linarith
  have hδ_01 : ∀ n ∈ Finset.Ico a b, 0 < δ n ∧ δ n < 1 := fun n hn =>
    ⟨lt_of_lt_of_le hθ0 (hδ_bd n hn).1, lt_of_le_of_lt (hδ_bd n hn).2 (by linarith)⟩
  let c : ℕ → ℂ := fun n => (smVD_vdcE (δ n) - 1)⁻¹
  have hc_term : ∀ n ∈ Finset.Ico a b,
      c n * (smVD_vdcE (f ((n + 1 : ℕ) : ℝ)) - smVD_vdcE (f (n : ℝ))) = smVD_vdcE (f (n : ℝ)) := by
    intro n hn
    have hsplit : f ((n + 1 : ℕ) : ℝ) = f (n : ℝ) + δ n + (m : ℝ) := by
      dsimp only [δ]; ring
    have hexp_diff : smVD_vdcE (f ((n + 1 : ℕ) : ℝ)) - smVD_vdcE (f (n : ℝ)) =
        smVD_vdcE (f (n : ℝ)) * (smVD_vdcE (δ n) - 1) := by
      rw [hsplit, smVD_vdcE_add_int, smVD_vdcE_add]; ring
    have hne : smVD_vdcE (δ n) - 1 ≠ 0 := by
      intro hz
      have hnorm : ‖(smVD_vdcE (δ n) - 1)⁻¹‖ = 0 := by rw [hz, inv_zero, norm_zero]
      have hnorm' := smVD_norm_cexp_sub_one_inv (hδ_01 n hn).1 (hδ_01 n hn).2
      change ‖(smVD_vdcE (δ n) - 1)⁻¹‖ = 1 / (2 * Real.sin (Real.pi * δ n)) at hnorm'
      have hsin_pos : 0 < Real.sin (Real.pi * δ n) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hδ_01 n hn).1)
          (mul_lt_of_lt_one_right Real.pi_pos (hδ_01 n hn).2)
      linarith [show (0 : ℝ) < 1 / (2 * Real.sin (Real.pi * δ n)) by positivity]
    rw [hexp_diff]
    calc c n * (smVD_vdcE (f (n : ℝ)) * (smVD_vdcE (δ n) - 1))
        = (c n * (smVD_vdcE (δ n) - 1)) * smVD_vdcE (f (n : ℝ)) := by ring
      _ = 1 * smVD_vdcE (f (n : ℝ)) := by rw [inv_mul_cancel₀ hne]
      _ = smVD_vdcE (f (n : ℝ)) := one_mul _
  have hsum_split :
      ∑ n ∈ Finset.Icc a b, smVD_vdcE (f (n : ℝ)) =
        (c (b - 1) + 1) * smVD_vdcE (f (b : ℝ)) - c a * smVD_vdcE (f (a : ℝ)) -
          ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * smVD_vdcE (f ((n + 1 : ℕ) : ℝ)) := by
    have hIcc : Finset.Icc a b = insert b (Finset.Ico a b) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm (smVD_vdcE (f (b : ℝ)))]
    have hcongr : ∑ n ∈ Finset.Ico a b, smVD_vdcE (f (n : ℝ)) =
        ∑ n ∈ Finset.Ico a b, c n * (smVD_vdcE (f ((n + 1 : ℕ) : ℝ)) - smVD_vdcE (f (n : ℝ))) :=
      Finset.sum_congr rfl fun n hn => (hc_term n hn).symm
    rw [hcongr]
    exact smVD_sum_Ico_weight_diff hlt c (fun n => smVD_vdcE (f (n : ℝ)))
  have ha_mem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
  have hb1_mem : b - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hnorm_b : ‖(c (b - 1) + 1) * smVD_vdcE (f (b : ℝ))‖ =
      1 / (2 * Real.sin (Real.pi * δ (b - 1))) := by
    rw [norm_mul, smVD_norm_vdcE, mul_one]
    exact smVD_norm_cexp_sub_one_inv_add_one (hδ_01 (b - 1) hb1_mem).1 (hδ_01 (b - 1) hb1_mem).2
  have hnorm_a : ‖c a * smVD_vdcE (f (a : ℝ))‖ =
      1 / (2 * Real.sin (Real.pi * δ a)) := by
    rw [norm_mul, smVD_norm_vdcE, mul_one]
    exact smVD_norm_cexp_sub_one_inv (hδ_01 a ha_mem).1 (hδ_01 a ha_mem).2
  have hnorm_diff : ∀ n ∈ Finset.Ico a (b - 1),
      ‖(c (n + 1) - c n) * smVD_vdcE (f ((n + 1 : ℕ) : ℝ))‖ =
        (1 / 2 : ℝ) * (Real.cot (Real.pi * δ n) - Real.cot (Real.pi * δ (n + 1))) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    have hn_mem : n ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hn.1, by omega⟩
    have hn1_mem : n + 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [norm_mul, smVD_norm_vdcE, mul_one]
    have hc1 := smVD_cexp_sub_one_inv_eq_cot (hδ_01 (n + 1) hn1_mem).1 (hδ_01 (n + 1) hn1_mem).2
    have hc0 := smVD_cexp_sub_one_inv_eq_cot (hδ_01 n hn_mem).1 (hδ_01 n hn_mem).2
    change c (n + 1) = _ at hc1
    change c n = _ at hc0
    have hsub_eq : c (n + 1) - c n =
        (((1 / 2 : ℝ) * (Real.cot (Real.pi * δ n) - Real.cot (Real.pi * δ (n + 1))) : ℝ) : ℂ) *
          Complex.I := by
      rw [hc1, hc0]
      push_cast
      ring
    rw [hsub_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hδ_le : δ n ≤ δ (n + 1) := by
      have hm_le := hmono (show n ∈ Set.Ico a b from ⟨hn.1, by omega⟩)
        (show n + 1 ∈ Set.Ico a b from ⟨by omega, by omega⟩) (Nat.le_succ n)
      dsimp only [δ]
      linarith
    have hcot_le := smVD_cot_strict_antitone_sub (mul_pos Real.pi_pos (hδ_01 n hn_mem).1)
      (mul_le_mul_of_nonneg_left hδ_le Real.pi_pos.le)
      (mul_lt_of_lt_one_right Real.pi_pos (hδ_01 (n + 1) hn1_mem).2)
    rw [abs_of_nonneg (by linarith)]
  have htelescoping :
      ∑ n ∈ Finset.Ico a (b - 1),
          (1 / 2 : ℝ) * (Real.cot (Real.pi * δ n) - Real.cot (Real.pi * δ (n + 1))) =
        (1 / 2 : ℝ) * (Real.cot (Real.pi * δ a) - Real.cot (Real.pi * δ (b - 1))) := by
    rw [← Finset.mul_sum]
    congr 1
    let gcot : ℕ → ℝ := fun n => Real.cot (Real.pi * δ n)
    have hbij : ∑ n ∈ Finset.Ico a (b - 1), (gcot n - gcot (n + 1)) =
        ∑ j ∈ Finset.range (b - 1 - a), (gcot (a + j) - gcot (a + (j + 1))) := by
      refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn; simp only [Finset.mem_range]; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj; exact ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        rw [show a + (n - a) = n by omega, show a + (n - a + 1) = n + 1 by omega]
    rw [hbij, Finset.sum_range_sub' (fun j => gcot (a + j)) (b - 1 - a), add_zero,
      show a + (b - 1 - a) = b - 1 by omega]
  have hnorm_sum :
      ‖∑ n ∈ Finset.Icc a b, smVD_vdcE (f (n : ℝ))‖ ≤
        1 / (2 * Real.sin (Real.pi * δ (b - 1))) + 1 / (2 * Real.sin (Real.pi * δ a)) +
          (1 / 2 : ℝ) * (Real.cot (Real.pi * δ a) - Real.cot (Real.pi * δ (b - 1))) := by
    rw [hsum_split]
    calc ‖(c (b - 1) + 1) * smVD_vdcE (f (b : ℝ)) - c a * smVD_vdcE (f (a : ℝ)) -
            ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * smVD_vdcE (f ((n + 1 : ℕ) : ℝ))‖
        ≤ ‖(c (b - 1) + 1) * smVD_vdcE (f (b : ℝ)) - c a * smVD_vdcE (f (a : ℝ))‖ +
            ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * smVD_vdcE (f ((n + 1 : ℕ) : ℝ))‖ :=
          norm_sub_le _ _
      _ ≤ (‖(c (b - 1) + 1) * smVD_vdcE (f (b : ℝ))‖ + ‖c a * smVD_vdcE (f (a : ℝ))‖) +
            ∑ n ∈ Finset.Ico a (b - 1), ‖(c (n + 1) - c n) * smVD_vdcE (f ((n + 1 : ℕ) : ℝ))‖ :=
          id <| add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
      _ = 1 / (2 * Real.sin (Real.pi * δ (b - 1))) + 1 / (2 * Real.sin (Real.pi * δ a)) +
            (1 / 2 : ℝ) * (Real.cot (Real.pi * δ a) - Real.cot (Real.pi * δ (b - 1))) := by
          rw [hnorm_b, hnorm_a, Finset.sum_congr rfl hnorm_diff, htelescoping]
  have hid_a : 1 / (2 * Real.sin (Real.pi * δ a)) + (1 / 2 : ℝ) * Real.cot (Real.pi * δ a) =
      (1 / 2 : ℝ) * Real.cot (Real.pi * δ a / 2) := by
    have hsin_a : 0 < Real.sin (Real.pi * δ a) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hδ_01 a ha_mem).1)
        (mul_lt_of_lt_one_right Real.pi_pos (hδ_01 a ha_mem).2)
    have hsin_half : 0 < Real.sin (Real.pi * δ a / 2) :=
      Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos Real.pi_pos (hδ_01 a ha_mem).1) two_pos)
        (by nlinarith [Real.pi_pos, (hδ_01 a ha_mem).2])
    have hsin2 : Real.sin (Real.pi * δ a) =
        2 * Real.sin (Real.pi * δ a / 2) * Real.cos (Real.pi * δ a / 2) := by
      simpa [show 2 * (Real.pi * δ a / 2) = Real.pi * δ a by ring] using
        Real.sin_two_mul (Real.pi * δ a / 2)
    have hcos2 : Real.cos (Real.pi * δ a) = 2 * Real.cos (Real.pi * δ a / 2) ^ 2 - 1 := by
      simpa [show 2 * (Real.pi * δ a / 2) = Real.pi * δ a by ring] using
        Real.cos_two_mul (Real.pi * δ a / 2)
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, hsin2, hcos2]
    have hcos_half : Real.cos (Real.pi * δ a / 2) ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hsin2
      linarith
    field_simp [hsin_half.ne', hcos_half]
    ring
  have hid_b : 1 / (2 * Real.sin (Real.pi * δ (b - 1))) -
        (1 / 2 : ℝ) * Real.cot (Real.pi * δ (b - 1)) =
      (1 / 2 : ℝ) * Real.tan (Real.pi * δ (b - 1) / 2) := by
    have hsin_b : 0 < Real.sin (Real.pi * δ (b - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hδ_01 (b - 1) hb1_mem).1)
        (mul_lt_of_lt_one_right Real.pi_pos (hδ_01 (b - 1) hb1_mem).2)
    have hcos_half : 0 < Real.cos (Real.pi * δ (b - 1) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, (hδ_01 (b - 1) hb1_mem).1],
        by nlinarith [Real.pi_pos, (hδ_01 (b - 1) hb1_mem).2]⟩
    have hsin2 : Real.sin (Real.pi * δ (b - 1)) =
        2 * Real.sin (Real.pi * δ (b - 1) / 2) * Real.cos (Real.pi * δ (b - 1) / 2) := by
      simpa [show 2 * (Real.pi * δ (b - 1) / 2) = Real.pi * δ (b - 1) by ring] using
        Real.sin_two_mul (Real.pi * δ (b - 1) / 2)
    have hcos2 : Real.cos (Real.pi * δ (b - 1)) = 1 - 2 * Real.sin (Real.pi * δ (b - 1) / 2) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * δ (b - 1) / 2)
      rw [show 2 * (Real.pi * δ (b - 1) / 2) = Real.pi * δ (b - 1) by ring] at h
      linarith [Real.sin_sq_add_cos_sq (Real.pi * δ (b - 1) / 2)]
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, hsin2, hcos2]
    have hsin_half : Real.sin (Real.pi * δ (b - 1) / 2) ≠ 0 := by
      intro hs
      rw [hs, mul_zero, zero_mul] at hsin2
      linarith
    field_simp [hsin_half, hcos_half.ne']
    ring
  have hcot_a : Real.cot (Real.pi * δ a / 2) ≤ Real.cot (Real.pi * θ / 2) :=
    smVD_cot_strict_antitone_sub (by positivity) (by nlinarith [Real.pi_pos, (hδ_bd a ha_mem).1])
      (by nlinarith [Real.pi_pos, (hδ_01 a ha_mem).2])
  have htan_b : Real.tan (Real.pi * δ (b - 1) / 2) ≤ Real.cot (Real.pi * θ / 2) := by
    have hle : Real.pi * δ (b - 1) / 2 ≤ Real.pi / 2 - Real.pi * θ / 2 := by
      nlinarith [Real.pi_pos, (hδ_bd (b - 1) hb1_mem).2]
    have htan_le := Real.strictMonoOn_tan.monotoneOn
      ⟨by nlinarith [Real.pi_pos, (hδ_01 (b - 1) hb1_mem).1],
        by nlinarith [Real.pi_pos, (hδ_01 (b - 1) hb1_mem).2]⟩
      ⟨by nlinarith [Real.pi_pos, hθ1], by nlinarith [Real.pi_pos, hθ0]⟩ hle
    rw [Real.tan_pi_div_two_sub,
      show (Real.tan (Real.pi * θ / 2))⁻¹ = Real.cot (Real.pi * θ / 2) by
        rw [Real.tan_eq_sin_div_cos, inv_div, ← Real.cot_eq_cos_div_sin]] at htan_le
    exact htan_le
  calc ‖∑ n ∈ Finset.Icc a b, smVD_vdcE (f (n : ℝ))‖
      ≤ (1 / 2 : ℝ) * Real.cot (Real.pi * δ a / 2) +
          (1 / 2 : ℝ) * Real.tan (Real.pi * δ (b - 1) / 2) := by
        linarith [hnorm_sum, hid_a, hid_b]
    _ ≤ (1 / 2 : ℝ) * Real.cot (Real.pi * θ / 2) +
          (1 / 2 : ℝ) * Real.cot (Real.pi * θ / 2) := by gcongr
    _ = Real.cot (Real.pi * θ / 2) := by ring

theorem kusmin_landau {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b) {m : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hmono : MonotoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico a b) ∨
      AntitoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico a b))
    (hbd : ∀ n ∈ Finset.Ico a b,
      (m : ℝ) + θ ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ∧
        f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ≤ (m : ℝ) + 1 - θ) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.cot (Real.pi * θ / 2) := by
  rcases hmono with hm | ha
  · exact smVD_kusmin_landau_mono hab hθ0 hθ1 hm hbd
  · let g : ℝ → ℝ := fun t => -f t
    have hg_mono : MonotoneOn (fun n : ℕ => g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) (Set.Ico a b) := by
      intro n₁ hn₁ n₂ hn₂ h12
      have h := ha hn₁ hn₂ h12
      dsimp only [g]
      linarith
    have hg_bd : ∀ n ∈ Finset.Ico a b,
        ((-(m + 1) : ℤ) : ℝ) + θ ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ∧
          g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ≤ ((-(m + 1) : ℤ) : ℝ) + 1 - θ := by
      intro n hn
      have h := hbd n hn
      dsimp only [g]
      simp only [Int.cast_neg, Int.cast_add, Int.cast_one]
      constructor <;> linarith
    have hconj :
        ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ =
          ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * (g (n : ℝ) : ℂ) * Complex.I)‖ := by
      have hs : ∑ n ∈ Finset.Icc a b, smVD_vdcE (g (n : ℝ)) =
          starRingEnd ℂ (∑ n ∈ Finset.Icc a b, smVD_vdcE (f (n : ℝ))) := by
        simp only [map_sum, ← Complex.star_def, smVD_star_vdcE, g]
      change ‖∑ n ∈ Finset.Icc a b, smVD_vdcE (f (n : ℝ))‖ = ‖∑ n ∈ Finset.Icc a b, smVD_vdcE (g (n : ℝ))‖
      rw [hs, Complex.norm_conj]
    rw [hconj]
    exact smVD_kusmin_landau_mono hab hθ0 hθ1 hg_mono hg_bd

theorem kusmin_landau_le_inv {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b) {m : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hmono : MonotoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico a b) ∨
      AntitoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico a b))
    (hbd : ∀ n ∈ Finset.Ico a b,
      (m : ℝ) + θ ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ∧
        f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ≤ (m : ℝ) + 1 - θ) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / θ :=
  (kusmin_landau hab hθ0 hθ1 hmono hbd).trans (cot_half_pi_mul_le_inv hθ0 hθ1)

theorem kusmin_landau_Ioc {f : ℝ → ℝ} (M N : ℕ) {m : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hmono : MonotoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico (M + 1) (M + N)) ∨
      AntitoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico (M + 1) (M + N)))
    (hbd : ∀ n ∈ Finset.Ico (M + 1) (M + N),
      (m : ℝ) + θ ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ∧
        f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ≤ (m : ℝ) + 1 - θ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / θ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  have hIoc : Finset.Ioc M (M + N) = Finset.Icc (M + 1) (M + N) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc]
  have h1 := kusmin_landau_le_inv (by omega : M + 1 ≤ M + N) hθ0 hθ1 hmono hbd
  linarith [show (1 / θ : ℝ) ≤ 2 / θ by gcongr; norm_num]

end KusminLandau

section DerivativeTests

lemma smVD_diff_mono_of_deriv_mono {f f' : ℝ → ℝ} {a b : ℕ}
    (hderiv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (a : ℝ) (b : ℝ))) :
    MonotoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico a b) := by
  intro n₁ hn₁ n₂ hn₂ h12
  simp only [Set.mem_Ico] at hn₁ hn₂
  have hle : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast h12
  let g : ℝ → ℝ := fun t => f ((n₂ : ℝ) + t) - f ((n₁ : ℝ) + t)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (f' ((n₂ : ℝ) + t) - f' ((n₁ : ℝ) + t)) t := by
    intro t ht
    have h2 : HasDerivAt (fun s => f ((n₂ : ℝ) + s)) (f' ((n₂ : ℝ) + t)) t := by
      have hd := hderiv ((n₂ : ℝ) + t) ⟨by
          have ha2 : (a : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : a ≤ n₂)
          linarith [ht.1],
        by
          have hb2 : (n₂ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hn₂.2
          linarith [ht.2]⟩
      have hlin : HasDerivAt (fun s : ℝ => (n₂ : ℝ) + s) 1 t :=
        ((hasDerivAt_const t (n₂ : ℝ)).add (hasDerivAt_id t)).congr_deriv (zero_add 1)
      simpa [Function.comp_def] using hd.comp t hlin
    have h1 : HasDerivAt (fun s => f ((n₁ : ℝ) + s)) (f' ((n₁ : ℝ) + t)) t := by
      have hd := hderiv ((n₁ : ℝ) + t) ⟨by
          have ha1 : (a : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (by omega : a ≤ n₁)
          linarith [ht.1],
        by
          have hb1 : (n₁ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hn₁.2
          linarith [ht.2]⟩
      have hlin : HasDerivAt (fun s : ℝ => (n₁ : ℝ) + s) 1 t :=
        ((hasDerivAt_const t (n₁ : ℝ)).add (hasDerivAt_id t)).congr_deriv (zero_add 1)
      simpa [Function.comp_def] using hd.comp t hlin
    exact h2.sub h1
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hg_deriv t htI).deriv]
    have h1m : (n₁ : ℝ) + t ∈ Set.Icc (a : ℝ) (b : ℝ) := by
      have ha1 : (a : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (by omega : a ≤ n₁)
      have hb1 : (n₁ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hn₁.2
      exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
    have h2m : (n₂ : ℝ) + t ∈ Set.Icc (a : ℝ) (b : ℝ) := by
      have ha2 : (a : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : a ≤ n₂)
      have hb2 : (n₂ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hn₂.2
      exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
    exact sub_nonneg.mpr (hmono h1m h2m (by linarith))
  have hg01 := hg_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [g] at hg01
  simp only [Nat.cast_add, Nat.cast_one, add_zero] at hg01 ⊢
  linarith

lemma smVD_diff_bounds_of_deriv {f f' : ℝ → ℝ} {a b : ℕ} {m : ℤ} {θ : ℝ}
    (hderiv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), (m : ℝ) + θ ≤ f' t ∧ f' t ≤ (m : ℝ) + 1 - θ) :
    ∀ n ∈ Finset.Ico a b,
      (m : ℝ) + θ ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ∧
        f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ≤ (m : ℝ) + 1 - θ := by
  intro n hn
  simp only [Finset.mem_Ico] at hn
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn f (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro t ht
    have htI : t ∈ Set.Icc (a : ℝ) (b : ℝ) :=
      ⟨le_trans (by exact_mod_cast hn.1) ht.1, le_trans ht.2 (by exact_mod_cast hn.2)⟩
    exact (hderiv t htI).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt f (f' t) t := fun t ht =>
    hderiv t ⟨le_trans (by exact_mod_cast hn.1) ht.1.le,
      le_trans ht.2.le (by exact_mod_cast hn.2)⟩
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
  have hξI : ξ ∈ Set.Icc (a : ℝ) (b : ℝ) :=
    ⟨le_trans (by exact_mod_cast hn.1) hξ.1.le, le_trans hξ.2.le (by exact_mod_cast hn.2)⟩
  have hdiff_eq : f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) = f' ξ := by
    have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hEq
    exact hEq.symm
  rw [hdiff_eq]
  exact hbd ξ hξI

theorem vanDerCorput_first_deriv_mod_one {f f' : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b) {m : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hderiv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (a : ℝ) (b : ℝ)) ∨
      AntitoneOn f' (Set.Icc (a : ℝ) (b : ℝ)))
    (hbd : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), (m : ℝ) + θ ≤ f' t ∧ f' t ≤ (m : ℝ) + 1 - θ) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / θ := by
  have hdiff_bd := smVD_diff_bounds_of_deriv hderiv hbd
  rcases hmono with hm | ha
  · exact (kusmin_landau_le_inv hab hθ0 hθ1 (Or.inl (smVD_diff_mono_of_deriv_mono hderiv hm))
      hdiff_bd).trans (by gcongr; norm_num)
  · have hanti : AntitoneOn (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) (Set.Ico a b) := by
      have hneg := smVD_diff_mono_of_deriv_mono (f := fun t => -f t) (f' := fun t => -f' t)
        (fun t ht => (hderiv t ht).neg) (fun t₁ h1 t₂ h2 h12 => neg_le_neg (ha h1 h2 h12))
      intro n₁ hn₁ n₂ hn₂ h12
      have h := hneg hn₁ hn₂ h12
      dsimp only at h
      linarith
    exact (kusmin_landau_le_inv hab hθ0 hθ1 (Or.inr hanti) hdiff_bd).trans (by gcongr; norm_num)

theorem vanDerCorput_first_deriv {f f' : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b) {lam₁ : ℝ}
    (hlam0 : 0 < lam₁) (hderiv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (a : ℝ) (b : ℝ)))
    (hmono : MonotoneOn f' (Set.Icc (a : ℝ) (b : ℝ)) ∨
      AntitoneOn f' (Set.Icc (a : ℝ) (b : ℝ)))
    (hbd : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₁ ≤ |f' t| ∧ |f' t| ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤
      2 / lam₁ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp; positivity
  have hlam_half : lam₁ ≤ 1 / 2 :=
    (hbd (a : ℝ) (Set.left_mem_Icc.mpr (by exact_mod_cast hab))).1.trans
      (hbd (a : ℝ) (Set.left_mem_Icc.mpr (by exact_mod_cast hab))).2
  have hne0 : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), f' t ≠ 0 := fun t ht =>
    abs_pos.mp (lt_of_lt_of_le hlam0 (hbd t ht).1)
  have hsign : (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₁ ≤ f' t ∧ f' t ≤ 1 / 2) ∨
      (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), -1 / 2 ≤ f' t ∧ f' t ≤ -lam₁) := by
    by_cases ha_pos : 0 < f' (a : ℝ)
    · left
      intro t ht
      have ht_pos : 0 < f' t := by
        by_contra hle
        have hle0 : f' t ≤ 0 := not_lt.mp hle
        have hmem_neg : f' t < 0 := lt_of_le_of_ne hle0 (hne0 t ht)
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1
          (hf'_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨hmem_neg.le, ha_pos.le⟩
        exact hne0 c (Set.Icc_subset_Icc_right ht.2 hc) hc0
      have hbt := hbd t ht
      rw [abs_of_pos ht_pos] at hbt
      exact hbt
    · right
      intro t ht
      have ha_neg : f' (a : ℝ) < 0 :=
        lt_of_le_of_ne (not_lt.mp ha_pos) (hne0 (a : ℝ) (Set.left_mem_Icc.mpr (by exact_mod_cast hab)))
      have ht_neg : f' t < 0 := by
        by_contra hle
        have hge0 : 0 ≤ f' t := not_lt.mp hle
        have ht_pos : 0 < f' t := lt_of_le_of_ne hge0 (hne0 t ht).symm
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1
          (hf'_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨ha_neg.le, ht_pos.le⟩
        exact hne0 c (Set.Icc_subset_Icc_right ht.2 hc) hc0
      have hbt := hbd t ht
      rw [abs_of_neg ht_neg] at hbt
      constructor <;> linarith
  have hIoc : Finset.Ioc a b = Finset.Icc (a + 1) b := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc]
  have hsub : Set.Icc ((a + 1 : ℕ) : ℝ) (b : ℝ) ⊆ Set.Icc (a : ℝ) (b : ℝ) :=
    Set.Icc_subset_Icc_left (by exact_mod_cast Nat.le_succ a)
  have hderiv' : ∀ t ∈ Set.Icc ((a + 1 : ℕ) : ℝ) (b : ℝ), HasDerivAt f (f' t) t :=
    fun t ht => hderiv t (hsub ht)
  have hmono' : MonotoneOn f' (Set.Icc ((a + 1 : ℕ) : ℝ) (b : ℝ)) ∨
      AntitoneOn f' (Set.Icc ((a + 1 : ℕ) : ℝ) (b : ℝ)) :=
    hmono.imp (fun hm => hm.mono hsub) (fun ha => ha.mono hsub)
  rcases hsign with hpos | hneg
  · exact vanDerCorput_first_deriv_mod_one (by omega : a + 1 ≤ b) (m := 0) hlam0 hlam_half
      hderiv' hmono' fun t ht => by
        have h := hpos t (hsub ht)
        push_cast
        constructor <;> linarith
  · exact vanDerCorput_first_deriv_mod_one (by omega : a + 1 ≤ b) (m := -1) hlam0 hlam_half
      hderiv' hmono' fun t ht => by
        have h := hneg t (hsub ht)
        push_cast
        constructor <;> linarith

lemma smVD_filter_monotone_interval {g : ℝ → ℝ} {a b : ℕ}
    (hg : MonotoneOn g (Set.Icc (a : ℝ) (b : ℝ))) (P : ℝ → Prop) [DecidablePred P]
    (hconv : ∀ x y z : ℝ, x ≤ y → y ≤ z → P x → P z → P y) :
    ∀ S : Finset ℕ, S = (Finset.Ioc a b).filter (fun n : ℕ => P (g (n : ℝ))) →
      S = ∅ ∨ ∃ u v : ℕ, u ≤ v ∧ a < u ∧ v ≤ b ∧ S = Finset.Icc u v := by
  intro S hS
  by_cases hne : S.Nonempty
  · right
    let u := S.min' hne
    let v := S.max' hne
    have hu : u ∈ S := Finset.min'_mem S hne
    have hv : v ∈ S := Finset.max'_mem S hne
    have huv : u ≤ v := Finset.min'_le S v hv
    have hu_ioc : u ∈ Finset.Ioc a b := by
      rw [hS] at hu; exact (Finset.mem_filter.mp hu).1
    have hv_ioc : v ∈ Finset.Ioc a b := by
      rw [hS] at hv; exact (Finset.mem_filter.mp hv).1
    have hau : a < u := (Finset.mem_Ioc.mp hu_ioc).1
    have hvb : v ≤ b := (Finset.mem_Ioc.mp hv_ioc).2
    refine ⟨u, v, huv, hau, hvb, ?_⟩
    ext n
    constructor
    · intro hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
    · intro hn
      simp only [Finset.mem_Icc] at hn
      rw [hS, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have huP : P (g (u : ℝ)) := by rw [hS] at hu; exact (Finset.mem_filter.mp hu).2
      have hvP : P (g (v : ℝ)) := by rw [hS] at hv; exact (Finset.mem_filter.mp hv).2
      have hgu : g (u : ℝ) ≤ g (n : ℝ) := hg ⟨by exact_mod_cast (by omega : a ≤ u),
        by exact_mod_cast (by omega : u ≤ b)⟩ ⟨by exact_mod_cast (by omega : a ≤ n),
        by exact_mod_cast (by omega : n ≤ b)⟩ (by exact_mod_cast hn.1)
      have hgv : g (n : ℝ) ≤ g (v : ℝ) := hg ⟨by exact_mod_cast (by omega : a ≤ n),
        by exact_mod_cast (by omega : n ≤ b)⟩ ⟨by exact_mod_cast (by omega : a ≤ v),
        by exact_mod_cast (by omega : v ≤ b)⟩ (by exact_mod_cast hn.2)
      exact hconv _ _ _ hgu hgv huP hvP
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

lemma smVD_vanDerCorput_second_deriv_pos {f f' f'' : ℝ → ℝ} {a b : ℕ}
    (hab : a + 1 ≤ b) {lam₂ c : ℝ} (hlam0 : 0 < lam₂) (hc : 1 ≤ c)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₂ ≤ f'' t ∧ f'' t ≤ c * lam₂) :
    ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤
      (20 * c + 20) * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ))) := by
  let N : ℝ := (b : ℝ) - a
  have hN1 : 1 ≤ N := by
    dsimp only [N]
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hsqrt_pos : 0 < lam₂ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlam0 _
  have hinv_sqrt_pos : 0 < lam₂ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hlam0 _
  have hsum_ge2 : 2 ≤ N * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ)) := by
    have hprod : lam₂ ^ (1 / 2 : ℝ) * lam₂ ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hlam0]
      simp
    have hsq : 0 ≤ (lam₂ ^ (1 / 2 : ℝ) - lam₂ ^ (-(1 / 2 : ℝ))) ^ 2 := sq_nonneg _
    have ham : 2 ≤ lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ)) := by nlinarith [hprod, hsq]
    have hN_mul : lam₂ ^ (1 / 2 : ℝ) ≤ N * lam₂ ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_left hsqrt_pos.le hN1
    linarith
  by_cases hbig : 1 / 16 ≤ lam₂
  · have hsqrt_ge : 1 / 4 ≤ lam₂ ^ (1 / 2 : ℝ) := by
      calc (1 / 4 : ℝ) = (1 / 16 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num,
              ← Real.rpow_natCast (1 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ lam₂ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hbig (by norm_num)
    have htriv : ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ))‖ ≤ N := by
      calc ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ))‖
          ≤ ∑ _n ∈ Finset.Ioc a b, (1 : ℝ) := (norm_sum_le _ _).trans_eq (by simp [smVD_norm_vdcE])
        _ = N := by simp [N, Nat.card_Ioc, Nat.cast_sub (by omega : a ≤ b)]
    have hN_le : N ≤ 4 * (N * lam₂ ^ (1 / 2 : ℝ)) := by nlinarith [hN1, hsqrt_ge]
    calc ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ))‖
        ≤ N := htriv
      _ ≤ 4 * (N * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ))) := by linarith [hinv_sqrt_pos]
      _ ≤ (20 * c + 20) * (N * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ))) := by
          gcongr; linarith
  have hsmall : lam₂ < 1 / 16 := not_le.mp hbig
  let δ : ℝ := lam₂ ^ (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := hsqrt_pos
  have hδ_lt : δ < 1 / 4 := by
    calc δ = lam₂ ^ (1 / 2 : ℝ) := rfl
      _ < (1 / 16 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow hlam0.le hsmall (by norm_num)
      _ = 1 / 4 := by
          rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num,
            ← Real.rpow_natCast (1 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hδ_half : δ ≤ 1 / 2 := by linarith
  have hf'_mono : StrictMonoOn f' (Set.Icc (a : ℝ) (b : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hf' t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have htI : t ∈ Set.Icc (a : ℝ) (b : ℝ) := interior_subset ht
    rw [(hf' t htI).deriv]
    exact lt_of_lt_of_le hlam0 (hf'' t htI).1
  have hf'_mvt_lb : ∀ {x y : ℝ}, (a : ℝ) ≤ x → x ≤ y → y ≤ (b : ℝ) →
      lam₂ * (y - x) ≤ f' y - f' x := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    have hcont : ContinuousOn f' (Set.Icc x y) := fun t ht =>
      (hf' t ⟨hx.trans ht.1, ht.2.trans hy⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt f' (f'' t) t := fun t ht =>
      hf' t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f' f'' hlt hcont hdiff
    have hξI : ξ ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨hx.trans hξ.1.le, hξ.2.le.trans hy⟩
    have hlb : lam₂ ≤ (f' y - f' x) / (y - x) := hEq ▸ (hf'' ξ hξI).1
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hlb
  have hf'_mvt_ub : f' (b : ℝ) - f' (a : ℝ) ≤ c * lam₂ * N := by
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : a < b)
    have hcont : ContinuousOn f' (Set.Icc (a : ℝ) (b : ℝ)) := fun t ht =>
      (hf' t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f' f'' hlt hcont fun t ht =>
      hf' t ⟨ht.1.le, ht.2.le⟩
    have hξI : ξ ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨hξ.1.le, hξ.2.le⟩
    have hub : (f' (b : ℝ) - f' (a : ℝ)) / ((b : ℝ) - a) ≤ c * lam₂ := hEq ▸ (hf'' ξ hξI).2
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hub
  let Kset := Finset.Icc ⌊f' (a : ℝ)⌋ ⌈f' (b : ℝ)⌉
  have hmaps_K : ∀ n ∈ Finset.Ioc a b, round (f' (n : ℝ)) ∈ Kset := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hfa : f' (a : ℝ) ≤ f' (n : ℝ) := hf'_mono.monotoneOn
      (Set.left_mem_Icc.mpr (by exact_mod_cast (by omega : a ≤ b)))
      ⟨by exact_mod_cast (by omega : a ≤ n), by exact_mod_cast hn.2⟩ (by exact_mod_cast (by omega : a ≤ n))
    have hfb : f' (n : ℝ) ≤ f' (b : ℝ) := hf'_mono.monotoneOn
      ⟨by exact_mod_cast (by omega : a ≤ n), by exact_mod_cast hn.2⟩
      (Set.right_mem_Icc.mpr (by exact_mod_cast (by omega : a ≤ b))) (by exact_mod_cast hn.2)
    have hr_lo : f' (n : ℝ) - 1 / 2 < (round (f' (n : ℝ)) : ℝ) := sub_half_lt_round _
    have hr_hi : (round (f' (n : ℝ)) : ℝ) ≤ f' (n : ℝ) + 1 / 2 := round_le_add_half _
    have hfl : (⌊f' (a : ℝ)⌋ : ℝ) ≤ f' (a : ℝ) := Int.floor_le _
    have hcl : f' (b : ℝ) ≤ (⌈f' (b : ℝ)⌉ : ℝ) := Int.le_ceil _
    simp only [Kset, Finset.mem_Icc]
    constructor
    · exact Int.lt_add_one_iff.mp ((Int.cast_lt (R := ℝ)).mp (by push_cast; linarith))
    · exact Int.lt_add_one_iff.mp ((Int.cast_lt (R := ℝ)).mp (by push_cast; linarith))
  have hfiber :
      ∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ)) =
        ∑ k ∈ Kset, ∑ n ∈ (Finset.Ioc a b).filter (fun (n : ℕ) => round (f' (n : ℝ)) = k),
          smVD_vdcE (f (n : ℝ)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to hmaps_K _
  have hk_bound : ∀ k ∈ Kset,
      ‖∑ n ∈ (Finset.Ioc a b).filter (fun (n : ℕ) => round (f' (n : ℝ)) = k),
          smVD_vdcE (f (n : ℝ))‖ ≤
        2 * δ / lam₂ + 1 + 4 / δ := by
    intro k _
    let Sk : Finset ℕ := (Finset.Ioc a b).filter (fun (n : ℕ) => round (f' (n : ℝ)) = k)
    let Sk_mid : Finset ℕ :=
      (Finset.Ioc a b).filter (fun (n : ℕ) => round (f' (n : ℝ)) = k ∧ |f' (n : ℝ) - k| < δ)
    let Sk_lo : Finset ℕ :=
      (Finset.Ioc a b).filter (fun (n : ℕ) => round (f' (n : ℝ)) = k ∧ f' (n : ℝ) ≤ (k : ℝ) - δ)
    let Sk_hi : Finset ℕ :=
      (Finset.Ioc a b).filter (fun (n : ℕ) => round (f' (n : ℝ)) = k ∧ (k : ℝ) + δ ≤ f' (n : ℝ))
    have hpart : Sk = Sk_mid ∪ (Sk_lo ∪ Sk_hi) := by
      ext n
      simp only [Sk, Sk_mid, Sk_lo, Sk_hi, Finset.mem_filter, Finset.mem_union, abs_lt]
      constructor
      · rintro ⟨hn, hk⟩
        by_cases h1 : (k : ℝ) - δ < f' (n : ℝ)
        · by_cases h2 : f' (n : ℝ) < (k : ℝ) + δ
          · left; exact ⟨hn, hk, by linarith, by linarith⟩
          · right; right; exact ⟨hn, hk, not_lt.mp h2⟩
        · right; left; exact ⟨hn, hk, not_lt.mp h1⟩
      · rintro (⟨hn, hk, _⟩ | ⟨hn, hk, _⟩ | ⟨hn, hk, _⟩) <;> exact ⟨hn, hk⟩
    have hdisj1 : Disjoint Sk_mid (Sk_lo ∪ Sk_hi) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Sk_mid, Sk_lo, Sk_hi, Finset.mem_filter, Finset.mem_union, abs_lt] at hn1 hn2
      rcases hn2 with ⟨_, _, hle⟩ | ⟨_, _, hge⟩ <;> linarith [hn1.2.2]
    have hdisj2 : Disjoint Sk_lo Sk_hi := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Sk_lo, Sk_hi, Finset.mem_filter] at hn1 hn2
      linarith [hn1.2.2, hn2.2.2]
    have hmid_bd : ‖∑ n ∈ Sk_mid, smVD_vdcE (f (n : ℝ))‖ ≤ 2 * δ / lam₂ + 1 := by
      by_cases hne : Sk_mid.Nonempty
      · let u := Sk_mid.min' hne
        let v := Sk_mid.max' hne
        have hu : u ∈ Sk_mid := Finset.min'_mem Sk_mid hne
        have hv_mem : v ∈ Sk_mid := Finset.max'_mem Sk_mid hne
        have hv : v ∈ Sk_mid := hv_mem
        simp only [Sk_mid, Finset.mem_filter, Finset.mem_Ioc] at hu hv
        have huv : u ≤ v := Finset.min'_le Sk_mid v hv_mem
        have hmvt := @hf'_mvt_lb (u : ℝ) (v : ℝ) (by exact_mod_cast (by omega : a ≤ u))
          (by exact_mod_cast huv) (by exact_mod_cast hv.1.2)
        have hdiff_lt : f' (v : ℝ) - f' (u : ℝ) < 2 * δ := by
          rw [abs_lt] at hu hv
          linarith [hu.2.2.1, hv.2.2.2]
        have hlen_R : (v : ℝ) - u < 2 * δ / lam₂ := by
          rw [lt_div_iff₀ hlam0]
          linarith
        have hsub_Icc : Sk_mid ⊆ Finset.Icc u v := fun n hn =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le Sk_mid n hn, Finset.le_max' Sk_mid n hn⟩
        have hcard : (Sk_mid.card : ℝ) ≤ (v : ℝ) - u + 1 := by
          have : Sk_mid.card ≤ v - u + 1 := (Finset.card_le_card hsub_Icc).trans (by rw [Nat.card_Icc]; omega)
          have hcast : ((v - u + 1 : ℕ) : ℝ) = (v : ℝ) - u + 1 := by
            rw [Nat.cast_add, Nat.cast_sub huv, Nat.cast_one]
          exact (Nat.cast_le.mpr this).trans_eq hcast
        calc ‖∑ n ∈ Sk_mid, smVD_vdcE (f (n : ℝ))‖
            ≤ ∑ _n ∈ Sk_mid, (1 : ℝ) := (norm_sum_le _ _).trans_eq (by simp [smVD_norm_vdcE])
          _ = (Sk_mid.card : ℝ) := by simp
          _ ≤ (v : ℝ) - u + 1 := hcard
          _ ≤ 2 * δ / lam₂ + 1 := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
        positivity
    have hlo_bd : ‖∑ n ∈ Sk_lo, smVD_vdcE (f (n : ℝ))‖ ≤ 2 / δ := by
      have hconv : ∀ x y z : ℝ, x ≤ y → y ≤ z →
          (round x = k ∧ x ≤ (k : ℝ) - δ) → (round z = k ∧ z ≤ (k : ℝ) - δ) →
          (round y = k ∧ y ≤ (k : ℝ) - δ) := by
        intro x y z hxy hyz hx hz
        rw [round_eq_iff] at hx hz ⊢
        refine ⟨⟨hx.1.1.trans hxy, lt_of_le_of_lt hyz hz.1.2⟩, hyz.trans hz.2⟩
      rcases smVD_filter_monotone_interval hf'_mono.monotoneOn _ hconv Sk_lo rfl with
        h0 | ⟨u, v, huv, hau, hvb, hEq⟩
      · rw [h0, Finset.sum_empty, norm_zero]; positivity
      · rw [hEq]
        have hsub : Set.Icc (u : ℝ) (v : ℝ) ⊆ Set.Icc (a : ℝ) (b : ℝ) :=
          Set.Icc_subset_Icc (by exact_mod_cast (by omega : a ≤ u)) (by exact_mod_cast hvb)
        refine vanDerCorput_first_deriv_mod_one huv hδ_pos hδ_half (m := k - 1)
          (fun t ht => hf t (hsub ht)) (Or.inl (hf'_mono.monotoneOn.mono hsub)) fun t ht => ?_
        have hut : u ≤ v := huv
        have hu_mem : u ∈ Sk_lo := by rw [hEq]; exact Finset.left_mem_Icc.mpr huv
        have hv_mem : v ∈ Sk_lo := by rw [hEq]; exact Finset.right_mem_Icc.mpr huv
        simp only [Sk_lo, Finset.mem_filter] at hu_mem hv_mem
        have hfu : f' (u : ℝ) ≤ f' t := hf'_mono.monotoneOn (hsub (Set.left_mem_Icc.mpr (by exact_mod_cast huv)))
          (hsub ht) ht.1
        have hfv : f' t ≤ f' (v : ℝ) := hf'_mono.monotoneOn (hsub ht)
          (hsub (Set.right_mem_Icc.mpr (by exact_mod_cast huv))) ht.2
        have hru := (round_eq_iff.mp hu_mem.2.1).1
        push_cast
        constructor <;> linarith [hδ_lt, hv_mem.2.2]
    have hhi_bd : ‖∑ n ∈ Sk_hi, smVD_vdcE (f (n : ℝ))‖ ≤ 2 / δ := by
      have hconv : ∀ x y z : ℝ, x ≤ y → y ≤ z →
          (round x = k ∧ (k : ℝ) + δ ≤ x) → (round z = k ∧ (k : ℝ) + δ ≤ z) →
          (round y = k ∧ (k : ℝ) + δ ≤ y) := by
        intro x y z hxy hyz hx hz
        rw [round_eq_iff] at hx hz ⊢
        refine ⟨⟨hx.1.1.trans hxy, lt_of_le_of_lt hyz hz.1.2⟩, hx.2.trans hxy⟩
      rcases smVD_filter_monotone_interval hf'_mono.monotoneOn _ hconv Sk_hi rfl with
        h0 | ⟨u, v, huv, hau, hvb, hEq⟩
      · rw [h0, Finset.sum_empty, norm_zero]; positivity
      · rw [hEq]
        have hsub : Set.Icc (u : ℝ) (v : ℝ) ⊆ Set.Icc (a : ℝ) (b : ℝ) :=
          Set.Icc_subset_Icc (by exact_mod_cast (by omega : a ≤ u)) (by exact_mod_cast hvb)
        refine vanDerCorput_first_deriv_mod_one huv hδ_pos hδ_half (m := k)
          (fun t ht => hf t (hsub ht)) (Or.inl (hf'_mono.monotoneOn.mono hsub)) fun t ht => ?_
        have hu_mem : u ∈ Sk_hi := by rw [hEq]; exact Finset.left_mem_Icc.mpr huv
        have hv_mem : v ∈ Sk_hi := by rw [hEq]; exact Finset.right_mem_Icc.mpr huv
        simp only [Sk_hi, Finset.mem_filter] at hu_mem hv_mem
        have hfu : f' (u : ℝ) ≤ f' t := hf'_mono.monotoneOn (hsub (Set.left_mem_Icc.mpr (by exact_mod_cast huv)))
          (hsub ht) ht.1
        have hfv : f' t ≤ f' (v : ℝ) := hf'_mono.monotoneOn (hsub ht)
          (hsub (Set.right_mem_Icc.mpr (by exact_mod_cast huv))) ht.2
        have hrv := (round_eq_iff.mp hv_mem.2.1).2
        constructor <;> linarith [hδ_lt, hu_mem.2.2]
    change ‖∑ n ∈ Sk, smVD_vdcE (f (n : ℝ))‖ ≤ 2 * δ / lam₂ + 1 + 4 / δ
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    calc ‖∑ n ∈ Sk_mid, smVD_vdcE (f (n : ℝ)) +
            (∑ n ∈ Sk_lo, smVD_vdcE (f (n : ℝ)) + ∑ n ∈ Sk_hi, smVD_vdcE (f (n : ℝ)))‖
        ≤ ‖∑ n ∈ Sk_mid, smVD_vdcE (f (n : ℝ))‖ +
            (‖∑ n ∈ Sk_lo, smVD_vdcE (f (n : ℝ))‖ + ‖∑ n ∈ Sk_hi, smVD_vdcE (f (n : ℝ))‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ (2 * δ / lam₂ + 1) + (2 / δ + 2 / δ) := add_le_add hmid_bd (add_le_add hlo_bd hhi_bd)
      _ = 2 * δ / lam₂ + 1 + 4 / δ := by ring
  have hK_card : (Kset.card : ℝ) ≤ c * lam₂ * N + 4 := by
    have hcard_int : Kset.card ≤ (⌈f' (b : ℝ)⌉ + 1 - ⌊f' (a : ℝ)⌋).toNat := by
      dsimp only [Kset]
      rw [Int.card_Icc]
    have hcard_R : (Kset.card : ℝ) ≤ (⌈f' (b : ℝ)⌉ : ℝ) + 1 - (⌊f' (a : ℝ)⌋ : ℝ) := by
      have hle : (Kset.card : ℤ) ≤ ⌈f' (b : ℝ)⌉ + 1 - ⌊f' (a : ℝ)⌋ := by
        have h1 : ⌊f' (a : ℝ)⌋ ≤ ⌈f' (b : ℝ)⌉ + 1 := by
          have hfab : f' (a : ℝ) ≤ f' (b : ℝ) := hf'_mono.monotoneOn
            (Set.left_mem_Icc.mpr (by exact_mod_cast (by omega : a ≤ b)))
            (Set.right_mem_Icc.mpr (by exact_mod_cast (by omega : a ≤ b)))
            (by exact_mod_cast (by omega : a ≤ b))
          have h1' : (⌊f' (a : ℝ)⌋ : ℝ) ≤ f' (a : ℝ) := Int.floor_le _
          have h2' : f' (b : ℝ) ≤ (⌈f' (b : ℝ)⌉ : ℝ) := Int.le_ceil _
          exact (Int.cast_le (R := ℝ)).mp (by push_cast; linarith)
        omega
      exact_mod_cast hle
    have hceil_lt : (⌈f' (b : ℝ)⌉ : ℝ) < f' (b : ℝ) + 1 := Int.ceil_lt_add_one _
    have hfloor_gt : f' (a : ℝ) - 1 < (⌊f' (a : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith [hf'_mvt_ub]
  have hδ_inv : δ⁻¹ = lam₂ ^ (-(1 / 2 : ℝ)) := by
    dsimp only [δ]
    rw [← Real.rpow_neg hlam0.le]
  have hδ_div : δ / lam₂ = lam₂ ^ (-(1 / 2 : ℝ)) := by
    dsimp only [δ]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one lam₂, ← Real.rpow_add hlam0]
    norm_num
  have hinner_eq : 2 * δ / lam₂ + 1 + 4 / δ = 6 * lam₂ ^ (-(1 / 2 : ℝ)) + 1 := by
    rw [mul_div_assoc, hδ_div, show 4 / δ = 4 * δ⁻¹ from div_eq_mul_inv 4 δ, hδ_inv]
    ring
  have hlam_le_sqrt : lam₂ ≤ lam₂ ^ (1 / 2 : ℝ) := by
    have h1 : lam₂ ≤ 1 := hsmall.le.trans (by norm_num)
    have hpow1 : lam₂ ^ (1 : ℝ) ≤ lam₂ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hlam0 h1 (by norm_num)
    simpa [Real.rpow_one] using hpow1
  calc ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ))‖
      ≤ ∑ k ∈ Kset,
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun (n : ℕ) => round (f' (n : ℝ)) = k),
            smVD_vdcE (f (n : ℝ))‖ := by
        rw [hfiber]; exact norm_sum_le _ _
    _ ≤ ∑ _k ∈ Kset, (2 * δ / lam₂ + 1 + 4 / δ) := Finset.sum_le_sum hk_bound
    _ = (Kset.card : ℝ) * (6 * lam₂ ^ (-(1 / 2 : ℝ)) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hinner_eq]
    _ ≤ (c * lam₂ * N + 4) * (6 * lam₂ ^ (-(1 / 2 : ℝ)) + 1) := by
        gcongr
    _ = 6 * c * N * (lam₂ * lam₂ ^ (-(1 / 2 : ℝ))) + c * N * lam₂ +
          24 * lam₂ ^ (-(1 / 2 : ℝ)) + 4 := by ring
    _ ≤ 6 * c * N * lam₂ ^ (1 / 2 : ℝ) + c * N * lam₂ ^ (1 / 2 : ℝ) +
          24 * lam₂ ^ (-(1 / 2 : ℝ)) + 2 * (N * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ))) := by
        have hmul : lam₂ * lam₂ ^ (-(1 / 2 : ℝ)) = lam₂ ^ (1 / 2 : ℝ) := by
          conv_lhs => (lhs; rw [← Real.rpow_one lam₂])
          rw [← Real.rpow_add hlam0]
          norm_num
        rw [hmul]
        have hcn : c * N * lam₂ ≤ c * N * lam₂ ^ (1 / 2 : ℝ) := by gcongr
        linarith [hsum_ge2, hcn]
    _ = (7 * c + 2) * (N * lam₂ ^ (1 / 2 : ℝ)) + 26 * lam₂ ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ (20 * c + 20) * (N * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ))) := by
        have h1 : 7 * c + 2 ≤ 20 * c + 20 := by linarith
        have h2 : (26 : ℝ) ≤ 20 * c + 20 := by linarith
        nlinarith [mul_pos (show 0 < N by linarith) hsqrt_pos, hinv_sqrt_pos]

theorem vanDerCorput_second_deriv {f f' f'' : ℝ → ℝ} {a b : ℕ}
    (hab : a + 1 ≤ b) {lam₂ c : ℝ} (hlam0 : 0 < lam₂) (hc : 1 ≤ c)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc (a : ℝ) (b : ℝ)))
    (hbd : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₂ ≤ |f'' t| ∧ |f'' t| ≤ c * lam₂) :
    ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤
      (20 * c + 20) * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ))) := by
  have hne0 : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), f'' t ≠ 0 := fun t ht =>
    abs_pos.mp (lt_of_lt_of_le hlam0 (hbd t ht).1)
  have hle_ab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : a ≤ b)
  by_cases ha_pos : 0 < f'' (a : ℝ)
  · refine smVD_vanDerCorput_second_deriv_pos hab hlam0 hc hf hf' fun t ht => ?_
    have ht_pos : 0 < f'' t := by
      by_contra hle
      have hlt0 : f'' t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht)
      obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' ht.1
        (hf''_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨hlt0.le, ha_pos.le⟩
      exact hne0 ξ (Set.Icc_subset_Icc_right ht.2 hξ) hξ0
    simpa [abs_of_pos ht_pos] using hbd t ht
  · have ha_neg : f'' (a : ℝ) < 0 :=
      lt_of_le_of_ne (not_lt.mp ha_pos) (hne0 (a : ℝ) (Set.left_mem_Icc.mpr hle_ab))
    let gf : ℝ → ℝ := fun t => -f t
    let gf' : ℝ → ℝ := fun t => -f' t
    let gf'' : ℝ → ℝ := fun t => -f'' t
    have hconj :
        ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ =
          ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * (gf (n : ℝ) : ℂ) * Complex.I)‖ := by
      have hs : ∑ n ∈ Finset.Ioc a b, smVD_vdcE (gf (n : ℝ)) =
          starRingEnd ℂ (∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ))) := by
        simp only [gf, map_sum, ← Complex.star_def, smVD_star_vdcE]
      change ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ))‖ = ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (gf (n : ℝ))‖
      rw [hs, Complex.norm_conj]
    rw [hconj]
    have hgf : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt gf (gf' t) t := fun t ht => (hf t ht).neg
    have hgf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt gf' (gf'' t) t := fun t ht => (hf' t ht).neg
    refine smVD_vanDerCorput_second_deriv_pos hab hlam0 hc hgf hgf' fun t ht => ?_
    have ht_neg : f'' t < 0 := by
      by_contra hle
      have hgt0 : 0 < f'' t := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht).symm
      obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc ht.1
        (hf''_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨ha_neg.le, hgt0.le⟩
      exact hne0 ξ (Set.Icc_subset_Icc_right ht.2 hξ) hξ0
    simpa [gf'', abs_of_neg ht_neg] using hbd t ht

end DerivativeTests

end AnalyticNumberTheory.ExponentialSums
