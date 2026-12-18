import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.PrimeSum
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.QuarticMellin

noncomputable section

open Complex Real Filter MeasureTheory Set
open scoped Topology BigOperators Classical
open Conjectures.Goldbach.GmDirichletZeroCountAux
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.QuarticMellin

namespace Conjectures.PaperProblems.PrimitiveLLineSimpleGain.ExplicitFormula

/-! ### 1. Zero sum and archimedean main term -/

/-- Critical-zero sum on the critical line with quartic weight psi. -/
def zeroSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x t : ℝ) : ℂ :=
  ∑' z : ℂ,
    if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
      (analyticOrderNatAt χ.LFunction z : ℂ) * (psi (t - z.im) : ℂ) *
        Complex.exp (((z.im * Real.log x : ℝ) : ℂ) * I)
    else 0

/-- Archimedean logarithmic main term. -/
def mainLog (x t : ℝ) : ℂ :=
  Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) *
    (((1 / 2 : ℝ) * x⁻¹ - (1 / 4 : ℝ) * (x ^ 2)⁻¹) * Real.log t : ℝ)

lemma norm_zeroSum_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x : ℝ} (_hx : 0 < x) (t : ℝ) :
    ‖zeroSum χ x⁻¹ t‖ = ‖zeroSum χ x t‖ := by
  have hconj : zeroSum χ x⁻¹ t = starRingEnd ℂ (zeroSum χ x t) := by
    unfold zeroSum
    rw [Complex.conj_tsum]
    congr 1; ext z
    split_ifs with hz
    · rw [Real.log_inv, mul_neg, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, mul_neg, Complex.exp_neg]
    · simp
  rw [hconj, Complex.norm_conj]

/-! ### 2. Reflected logarithmic derivative at -1/2 + it and -3/2 + it -/

private lemma norm_clog_sub_log_im_le_five {w : ℂ} (hre : |w.re| ≤ 3) (him : 2 ≤ |w.im|) :
    ‖Complex.log w - (Real.log |w.im| : ℂ)‖ ≤ 5 := by
  have him0 : 0 < |w.im| := by linarith
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im, abs_zero] at him; linarith
  have hnorm_ge : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hnorm_le : ‖w‖ ≤ 3 * |w.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w; linarith
  have hre_diff : |(Complex.log w - (Real.log |w.im| : ℂ)).re| ≤ Real.log 3 := by
    rw [Complex.sub_re, Complex.log_re, Complex.ofReal_re]
    have h1 : 0 ≤ Real.log ‖w‖ - Real.log |w.im| :=
      sub_nonneg.mpr (Real.log_le_log him0 hnorm_ge)
    have h2 : Real.log ‖w‖ - Real.log |w.im| ≤ Real.log 3 := by
      rw [← Real.log_div (norm_pos_iff.mpr hw0).ne' him0.ne']
      exact Real.log_le_log (div_pos (norm_pos_iff.mpr hw0) him0) ((div_le_iff₀ him0).mpr hnorm_le)
    rw [abs_of_nonneg h1]; exact h2
  have him_diff : |(Complex.log w - (Real.log |w.im| : ℂ)).im| ≤ Real.pi := by
    rw [Complex.sub_im, Complex.log_im, Complex.ofReal_im, sub_zero]
    exact Complex.abs_arg_le_pi w
  have hlog3 : Real.log 3 ≤ 1.5 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h3 : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith [Real.log_two_lt_d9]
  have hsum := Complex.norm_le_abs_re_add_abs_im (Complex.log w - (Real.log |w.im| : ℂ))
  linarith [Real.pi_lt_d2]

private lemma norm_digamma_sub_log_le {w : ℂ} (hre0 : 0 < w.re) (hre3 : |w.re| ≤ 3) (him : 2 ≤ |w.im|) :
    ‖Complex.digamma w - (Real.log |w.im| : ℂ)‖ ≤ 7 := by
  have hst := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hre0 (by linarith)
  have h1 : ‖(1 / 2 : ℂ) / w‖ ≤ 1 / 4 := by
    rw [norm_div]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hw : 2 ≤ ‖w‖ := him.trans (Complex.abs_im_le_norm w)
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 3 / w.im ^ 2 ≤ 3 / 4 := by
    have hsq : 4 ≤ w.im ^ 2 := by nlinarith [sq_abs w.im]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 := norm_clog_sub_log_im_le_five hre3 him
  have hid : Complex.digamma w - (Real.log |w.im| : ℂ) =
      (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w +
        (Complex.log w - (Real.log |w.im| : ℂ)) := by ring
  rw [hid]
  have t1 := norm_add_le ((Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w)
    (Complex.log w - (Real.log |w.im| : ℂ))
  have t2 := norm_sub_le (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) ((1 / 2 : ℂ) / w)
  linarith

private lemma norm_cot_le_two_of_two_le_abs_im {w : ℂ} (hw : 2 ≤ |w.im|) :
    ‖Complex.cot w‖ ≤ 2 := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cos, Complex.sin]
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0), norm_div, norm_mul, Complex.norm_I, mul_one]
  have he1 : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]; simp
  have he2 : ‖Complex.exp (-w * I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]; simp
  have hexp : Real.exp 2 ≥ 3 := by
    have h1 := Real.add_one_le_exp (2 : ℝ); linarith
  rcases le_or_gt 0 w.im with him | him
  · rw [abs_of_nonneg him] at hw
    have hbig : 3 ≤ Real.exp w.im := hexp.trans (Real.exp_le_exp.mpr hw)
    have hsmall : Real.exp (-w.im) ≤ 1 / 3 := by
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    have hnum : ‖Complex.exp (w * I) + Complex.exp (-w * I)‖ ≤ Real.exp w.im + Real.exp (-w.im) := by
      have := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
      rw [he1, he2] at this; linarith
    have hden : Real.exp w.im - Real.exp (-w.im) ≤ ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ := by
      have := norm_sub_norm_le (Complex.exp (-w * I)) (Complex.exp (w * I))
      rw [he1, he2] at this; exact this
    have hden_pos : 0 < Real.exp w.im - Real.exp (-w.im) := by linarith
    have hfrac : (Real.exp w.im + Real.exp (-w.im)) / (Real.exp w.im - Real.exp (-w.im)) ≤ 2 := by
      rw [div_le_iff₀ hden_pos]; linarith
    exact (div_le_div₀ (by positivity) hnum hden_pos hden).trans hfrac
  · rw [abs_of_neg him] at hw
    have hbig : 3 ≤ Real.exp (-w.im) := hexp.trans (Real.exp_le_exp.mpr hw)
    have hsmall : Real.exp w.im ≤ 1 / 3 := by
      have : Real.exp w.im = (Real.exp (-w.im))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [this]; exact inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    have hnum : ‖Complex.exp (w * I) + Complex.exp (-w * I)‖ ≤ Real.exp (-w.im) + Real.exp w.im := by
      have := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
      rw [he1, he2] at this; linarith
    have hden : Real.exp (-w.im) - Real.exp w.im ≤ ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ := by
      rw [norm_sub_rev]
      have := norm_sub_norm_le (Complex.exp (w * I)) (Complex.exp (-w * I))
      rw [he1, he2] at this; exact this
    have hden_pos : 0 < Real.exp (-w.im) - Real.exp w.im := by linarith
    have hfrac : (Real.exp (-w.im) + Real.exp w.im) / (Real.exp (-w.im) - Real.exp w.im) ≤ 2 := by
      rw [div_le_iff₀ hden_pos]; linarith
    exact (div_le_div₀ (by positivity) hnum hden_pos hden).trans hfrac

private lemma neg_logDeriv_at_left_half_approx {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), m ≤ 1 → ∀ t : ℝ, 4 ≤ t →
      ‖(-logDeriv χ.LFunction (GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) t)) - (Real.log t : ℂ)‖ ≤ C := by
  obtain ⟨D, hD, hright⟩ := GoldbachR581.norm_logDeriv_dirichletL_le_of_re_ge χ⁻¹ (σ := 3 / 2) (by norm_num)
  refine ⟨‖Complex.log (N : ℂ)‖ + D + ‖Complex.log (Real.pi : ℂ)‖ + Real.log 2 + 7 + Real.pi, by positivity, ?_⟩
  intro m hm t ht
  let z : ℂ := GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) t
  have hm_le : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hzre : z.re = -((m : ℝ) + 1 / 2) := GoldbachR581.verticalPoint_re _ _
  have hzim : z.im = t := GoldbachR581.verticalPoint_im _ _
  have hzlt : z.re < 0 := by rw [hzre]; linarith
  have hR : 3 / 2 ≤ ((1 : ℂ) - z).re := by rw [Complex.sub_re, Complex.one_re, hzre]; linarith
  have hLΓ : χ.gammaFactor z ≠ 0 := by
    intro hh
    have horder := GoldbachR581.dirichletOrder_eq_zero_on_left_halfInteger hχ m hzre
    have hn : z ≠ 0 := fun he => by rw [he, Complex.zero_re] at hzlt; exact lt_irrefl _ hzlt
    rw [GoldbachR581.dirichletOrder_of_re_nonpos hχ hzlt.le (.inl hn), ite_eq_left hh] at horder
    norm_num at horder
  have hRΓ : χ⁻¹.gammaFactor (1 - z) ≠ 0 := by
    rcases (χ⁻¹).even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [GoldbachR581.neg_logDeriv_dirichletL_eq_reflected hχ hzlt hLΓ,
    GoldbachR581.logDeriv_gammaFactor_eq_digamma hRΓ,
    GoldbachR581.logDeriv_gammaFactor_eq_digamma hLΓ]
  let a : ℂ := if χ.Even then 0 else 1
  let a' : ℂ := if χ⁻¹.Even then 0 else 1
  let u : ℂ := (z + a) / 2
  let v : ℂ := (1 - z + a') / 2
  have hare : 0 ≤ a.re ∧ a.re ≤ 1 := by dsimp [a]; split_ifs <;> simp
  have ha're : 0 ≤ a'.re ∧ a'.re ≤ 1 := by dsimp [a']; split_ifs <;> simp
  have haim : a.im = 0 := by dsimp [a]; split_ifs <;> simp
  have ha'im : a'.im = 0 := by dsimp [a']; split_ifs <;> simp
  have hu_im : u.im = t / 2 := by dsimp [u]; simp [hzim, haim]
  have hv_im : v.im = -t / 2 := by dsimp [v]; simp [hzim, ha'im]
  have h1u_re : 3 / 4 ≤ (1 - u).re ∧ (1 - u).re ≤ 2 := by
    dsimp [u]; rw [Complex.div_ofNat_re, Complex.add_re, hzre]
    constructor <;> linarith [hare.1, hare.2]
  have hv_re : 3 / 4 ≤ v.re ∧ v.re ≤ 2 := by
    dsimp [v]; simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.one_re, hzre]
    constructor <;> linarith [ha're.1, ha're.2]
  have hu_nint : ∀ k : ℤ, u ≠ k := fun k he => by
    have := congrArg Complex.im he; rw [hu_im, Complex.intCast_im] at this; linarith
  have hrefl : Complex.digamma u = Complex.digamma (1 - u) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u) := by
    linear_combination -(Complex.digamma_one_sub hu_nint)
  have hcot : ‖Complex.cot ((Real.pi : ℂ) * u)‖ ≤ 2 := by
    apply norm_cot_le_two_of_two_le_abs_im
    have him' : ((Real.pi : ℂ) * u).im = Real.pi * (t / 2) := by simp [Complex.mul_im, hu_im]
    rw [him', abs_of_nonneg (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hst1 : ‖Complex.digamma (1 - u) - (Real.log (t / 2) : ℂ)‖ ≤ 7 := by
    have him' : |(1 - u).im| = t / 2 := by
      rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, hu_im, abs_of_nonneg (by linarith)]
    simpa only [him'] using norm_digamma_sub_log_le (w := 1 - u) (by linarith [h1u_re.1])
      (by rw [abs_of_nonneg (by linarith [h1u_re.1])]; linarith [h1u_re.2]) (by rw [him']; linarith)
  have hst2 : ‖Complex.digamma v - (Real.log (t / 2) : ℂ)‖ ≤ 7 := by
    have him' : |v.im| = t / 2 := by
      rw [hv_im, neg_div, abs_neg, abs_of_nonneg (by linarith)]
    simpa only [him'] using norm_digamma_sub_log_le (w := v) (by linarith [hv_re.1])
      (by rw [abs_of_nonneg (by linarith [hv_re.1])]; linarith [hv_re.2]) (by rw [him']; linarith)
  have hlogt2 : (Real.log (t / 2) : ℂ) = (Real.log t : ℂ) - (Real.log 2 : ℂ) := by
    rw [Real.log_div (by linarith) (by norm_num), Complex.ofReal_sub]
  have hdecomp :
      Complex.log (N : ℂ) + logDeriv χ⁻¹.LFunction (1 - z) +
        (-Complex.log (Real.pi : ℂ) + Complex.digamma v) / 2 +
        (-Complex.log (Real.pi : ℂ) + Complex.digamma u) / 2 - (Real.log t : ℂ) =
      Complex.log (N : ℂ) + logDeriv χ⁻¹.LFunction (1 - z) - Complex.log (Real.pi : ℂ) -
        (Real.log 2 : ℂ) +
        ((Complex.digamma v - (Real.log (t / 2) : ℂ)) +
          (Complex.digamma (1 - u) - (Real.log (t / 2) : ℂ))) / 2 -
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u)) / 2 := by
    rw [hrefl, hlogt2]; ring
  change ‖Complex.log (N : ℂ) + logDeriv χ⁻¹.LFunction (1 - z) +
    (-Complex.log (Real.pi : ℂ) + Complex.digamma v) / 2 +
    (-Complex.log (Real.pi : ℂ) + Complex.digamma u) / 2 - (Real.log t : ℂ)‖ ≤ _
  rw [hdecomp]
  have hb_right := hright (1 - z) hR
  have hb_log2 : ‖(Real.log 2 : ℂ)‖ = Real.log 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
  have hb_cot : ‖((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u)) / 2‖ ≤ Real.pi := by
    rw [norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg]
    linarith [mul_le_mul_of_nonneg_left hcot Real.pi_nonneg]
  have hb_st : ‖((Complex.digamma v - (Real.log (t / 2) : ℂ)) +
      (Complex.digamma (1 - u) - (Real.log (t / 2) : ℂ))) / 2‖ ≤ 7 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (Complex.digamma v - (Real.log (t / 2) : ℂ))
      (Complex.digamma (1 - u) - (Real.log (t / 2) : ℂ))]
  have t1 := norm_sub_le (Complex.log (N : ℂ) + logDeriv χ⁻¹.LFunction (1 - z) -
    Complex.log (Real.pi : ℂ) - (Real.log 2 : ℂ) +
    ((Complex.digamma v - (Real.log (t / 2) : ℂ)) +
      (Complex.digamma (1 - u) - (Real.log (t / 2) : ℂ))) / 2)
    (((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u)) / 2)
  have t2 := norm_add_le (Complex.log (N : ℂ) + logDeriv χ⁻¹.LFunction (1 - z) -
    Complex.log (Real.pi : ℂ) - (Real.log 2 : ℂ))
    (((Complex.digamma v - (Real.log (t / 2) : ℂ)) +
      (Complex.digamma (1 - u) - (Real.log (t / 2) : ℂ))) / 2)
  have t3 := norm_sub_le (Complex.log (N : ℂ) + logDeriv χ⁻¹.LFunction (1 - z) -
    Complex.log (Real.pi : ℂ)) (Real.log 2 : ℂ)
  have t4 := norm_sub_le (Complex.log (N : ℂ) + logDeriv χ⁻¹.LFunction (1 - z)) (Complex.log (Real.pi : ℂ))
  have t5 := norm_add_le (Complex.log (N : ℂ)) (logDeriv χ⁻¹.LFunction (1 - z))
  linarith

/-! ### 3. Trivial zeros and pole at s = 1 bounds -/

private lemma norm_quarticKernel_at_trivial {N : ℕ} (χ : DirichletCharacter ℂ N)
    {t : ℝ} (ht : 4 ≤ t) (n : ℕ) :
    ‖quarticKernel t (GoldbachR581.dirichletTrivialZero χ n)‖ ≤
      3 / (((n : ℝ) + 1) ^ 2 * t ^ 2) := by
  let r : ℝ := (GoldbachR581.dirichletTrivialZero χ n).re
  have him : (GoldbachR581.dirichletTrivialZero χ n).im = 0 := by
    unfold GoldbachR581.dirichletTrivialZero
    split_ifs <;> simp [Complex.mul_im]
  have hre_le : r ≤ -(n : ℝ) := by
    dsimp [r]; unfold GoldbachR581.dirichletTrivialZero
    split_ifs <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  let z : ℂ := GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ) - (t : ℂ) * I
  have hzre : z.re = r - 1 / 2 := by dsimp [z, r]; simp
  have hzim : z.im = -t := by dsimp [z]; simp [him]
  rw [quarticKernel_eq_base]
  change ‖quarticBase z‖ ≤ _
  unfold quarticBase
  rw [quarticBase_denom_factor, norm_div, Complex.norm_ofNat, norm_mul, norm_mul, norm_mul]
  have ha : (n : ℝ) + 1 ≤ ‖z - 1‖ := by
    have h := Complex.abs_re_le_norm (z - 1)
    rw [Complex.sub_re, hzre, Complex.one_re, abs_of_nonpos (by linarith)] at h; linarith
  have hc : (n : ℝ) + 1 ≤ ‖z - 2‖ := by
    have h := Complex.abs_re_le_norm (z - 2)
    rw [Complex.sub_re, hzre, Complex.re_ofNat, abs_of_nonpos (by linarith)] at h; linarith
  have hb : t ≤ ‖z + 1‖ := by
    have h := Complex.abs_im_le_norm (z + 1)
    rw [Complex.add_im, hzim, Complex.one_im, add_zero, abs_neg, abs_of_nonneg (by linarith)] at h; exact h
  have hd : t ≤ ‖z + 2‖ := by
    have h := Complex.abs_im_le_norm (z + 2)
    rw [Complex.add_im, hzim, Complex.im_ofNat, add_zero, abs_neg, abs_of_nonneg (by linarith)] at h; exact h
  have hprod : ((n : ℝ) + 1) ^ 2 * t ^ 2 ≤ ‖z - 1‖ * ‖z + 1‖ * ‖z - 2‖ * ‖z + 2‖ := by
    have p1 := mul_le_mul ha hb (by linarith) (norm_nonneg _)
    have p2 := mul_le_mul hc hd (by linarith) (norm_nonneg _)
    have p3 := mul_le_mul p1 p2 (by positivity) (by positivity)
    linarith [show ((n : ℝ) + 1) * t * (((n : ℝ) + 1) * t) = ((n : ℝ) + 1) ^ 2 * t ^ 2 by ring]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod

private lemma summable_trivial_zero_quartic {N : ℕ} (χ : DirichletCharacter ℂ N)
    {x t : ℝ} (hx : 1 ≤ x) (ht : 4 ≤ t) :
    Summable (fun n : ℕ => ‖(x : ℂ) ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)) *
      quarticKernel t (GoldbachR581.dirichletTrivialZero χ n)‖) := by
  have hx0 : 0 < x := by linarith
  have hshift : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hshift.mul_left (3 / t ^ 2))
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)).re ≤ 0 := by
    rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [GoldbachR581.dirichletTrivialZero_re_nonpos χ n]
  have hx1 : x ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)).re ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx hre
  have hk := norm_quarticKernel_at_trivial χ ht n
  calc
    _ ≤ 1 * (3 / (((n : ℝ) + 1) ^ 2 * t ^ 2)) := mul_le_mul hx1 hk (norm_nonneg _) zero_le_one
    _ = (3 / t ^ 2) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
        field_simp [show (t : ℝ) ≠ 0 by linarith, show ((n : ℝ) + 1) ≠ 0 by positivity]

private lemma norm_tsum_trivial_zero_le {N : ℕ} (χ : DirichletCharacter ℂ N)
    {x t : ℝ} (hx : 1 ≤ x) (ht : 4 ≤ t) :
    ‖∑' n : ℕ, (x : ℂ) ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)) *
      quarticKernel t (GoldbachR581.dirichletTrivialZero χ n)‖ ≤ 6 / t ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hs := summable_trivial_zero_quartic χ hx ht
  have hbase : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hsum2 : (∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹) ≤ 2 := by
    have hbound : ∀ m : ℕ, (∑ n ∈ Finset.range (m + 1), (((n : ℝ) + 1) ^ 2)⁻¹) ≤
        2 - ((m : ℝ) + 1)⁻¹ := by
      intro m
      induction m with
      | zero => simp; norm_num
      | succ r ihr =>
        rw [Finset.sum_range_succ]
        have hstep : (((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ ((r : ℝ) + 1 + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        have hinv : (((r : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ (((r : ℝ) + 1) * ((r : ℝ) + 2))⁻¹ :=
          inv_anti₀ (by positivity) hstep
        have hpf : (((r : ℝ) + 1) * ((r : ℝ) + 2))⁻¹ = ((r : ℝ) + 1)⁻¹ - ((r : ℝ) + 2)⁻¹ := by
          field_simp [show (r : ℝ) + 1 ≠ 0 by positivity, show (r : ℝ) + 2 ≠ 0 by positivity]; ring
        have hcast : (((r + 1 : ℕ) : ℝ) + 1) = (r : ℝ) + 2 := by push_cast; ring
        have hcast2 : ((r : ℝ) + 1 + 1) = (r : ℝ) + 2 := by ring
        rw [hcast2] at hinv
        rw [hcast]
        linarith
    have htele : ∀ K : ℕ, (∑ n ∈ Finset.range K, (((n : ℝ) + 1) ^ 2)⁻¹) ≤ 2 := by
      intro K
      cases K with
      | zero => simp
      | succ k =>
        have hpos : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
        linarith [hbound k]
    exact hbase.tsum_le_of_sum_range_le htele
  calc
    ‖∑' n : ℕ, (x : ℂ) ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)) *
        quarticKernel t (GoldbachR581.dirichletTrivialZero χ n)‖
      ≤ ∑' n : ℕ, ‖(x : ℂ) ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)) *
        quarticKernel t (GoldbachR581.dirichletTrivialZero χ n)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, (3 / t ^ 2) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
        refine hs.tsum_le_tsum (fun n => ?_) (hbase.mul_left _)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hre : (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)).re ≤ 0 := by
          rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
          linarith [GoldbachR581.dirichletTrivialZero_re_nonpos χ n]
        have hx1 : x ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)).re ≤ 1 := by
          simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx hre
        calc
          _ ≤ 1 * (3 / (((n : ℝ) + 1) ^ 2 * t ^ 2)) :=
            mul_le_mul hx1 (norm_quarticKernel_at_trivial χ ht n) (norm_nonneg _) zero_le_one
          _ = (3 / t ^ 2) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
              field_simp [show (t : ℝ) ≠ 0 by linarith, show ((n : ℝ) + 1) ≠ 0 by positivity]
    _ = (3 / t ^ 2) * ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ (3 / t ^ 2) * 2 := mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = 6 / t ^ 2 := by ring

private lemma norm_pole_at_one_le {x t : ℝ} (hx : 1 ≤ x) (ht : 4 ≤ t) :
    ‖(x : ℂ) ^ ((1 : ℂ) - (1 / 2 : ℂ)) * quarticKernel t 1‖ ≤ 3 * Real.sqrt x / t ^ 4 := by
  have hx0 : 0 < x := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : ((1 : ℂ) - (1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [hre, ← Real.sqrt_eq_rpow]
  have hk : ‖quarticKernel t 1‖ ≤ 3 / t ^ 4 := by
    have hz : (1 : ℂ) - (1 / 2 : ℂ) - (t : ℂ) * I = (1 / 2 : ℂ) - (t : ℂ) * I := by ring
    rw [quarticKernel_eq_base, hz]
    have hb := norm_quarticBase_le_inv_im_pow4 (z := (1 / 2 : ℂ) - (t : ℂ) * I)
      (by simp; linarith)
    simpa [abs_of_nonneg (by linarith : 0 ≤ t)] using hb
  calc
    Real.sqrt x * ‖quarticKernel t 1‖ ≤ Real.sqrt x * (3 / t ^ 4) :=
      mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg x)
    _ = 3 * Real.sqrt x / t ^ 4 := by ring

/-! ### 4. Left vertical contour integral and vanishing -/

private lemma continuous_left_line_quartic {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {x t : ℝ} (hx : 0 < x)
    {m : ℕ} (hm : 2 ≤ m) :
    let a := -((m : ℝ) + 1 / 2)
    Continuous (fun u : ℝ =>
      (-logDeriv χ.LFunction (GoldbachR581.verticalPoint a u)) *
        ((x : ℂ) ^ (GoldbachR581.verticalPoint a u - (1 / 2 : ℂ)) *
          quarticKernel t (GoldbachR581.verticalPoint a u))) := by
  intro a
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hv : Continuous (GoldbachR581.verticalPoint a) := by
    unfold GoldbachR581.verticalPoint; fun_prop
  refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
  · exact continuous_iff_continuousAt.mpr fun u => by
      let z := GoldbachR581.verticalPoint a u
      have ho : GoldbachR581.dirichletOrder χ z = 0 :=
        GoldbachR581.dirichletOrder_eq_zero_on_left_halfInteger hχ m (GoldbachR581.verticalPoint_re a u)
      have ho' : meromorphicOrderAt χ.LFunction z = 0 := by
        simpa only [ho, WithTop.coe_zero] using (GoldbachR581.dirichletOrder_spec χ z).symm
      obtain ⟨hA, hn⟩ := GoldbachR581.analytic_ne_zero_of_dirichlet_order_zero ho'
      have hld : AnalyticAt ℂ (fun w => -logDeriv χ.LFunction w) z := (hA.deriv.div hA hn).neg
      exact hld.continuousAt.comp (f := GoldbachR581.verticalPoint a) hv.continuousAt
  · have hc : Continuous (fun u : ℝ => Complex.exp (Complex.log (x : ℂ) *
        (GoldbachR581.verticalPoint a u - (1 / 2 : ℂ)))) := by
      unfold GoldbachR581.verticalPoint; fun_prop
    exact hc.congr fun u => (Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne') _).symm
  · exact continuous_iff_continuousAt.mpr fun u => by
      have hana := quarticKernel_analyticAt (t := t) (s := GoldbachR581.verticalPoint a u)
        (fun h => by have := congrArg Complex.re h; simp [GoldbachR581.verticalPoint, a] at this; linarith)
        (fun h => by have := congrArg Complex.re h; simp [GoldbachR581.verticalPoint, a] at this; linarith)
        (fun h => by have := congrArg Complex.re h; simp [GoldbachR581.verticalPoint, a] at this; linarith)
        (fun h => by have := congrArg Complex.re h; simp [GoldbachR581.verticalPoint, a] at this; linarith)
      exact hana.continuousAt.comp (f := GoldbachR581.verticalPoint a) hv.continuousAt

private lemma left_line_quartic_pointwise {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (_hχ : χ.IsPrimitive) {x t : ℝ} (hx : 1 ≤ x)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ (m : ℕ) (z : ℂ), z.re = -((m : ℝ) + 1 / 2) → ‖logDeriv χ.LFunction z‖ ≤ C * (1 + ‖z‖))
    {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    let a : ℝ := -((m : ℝ) + 1 / 2)
    let R : ℝ := (m : ℝ) - 1
    ‖(-logDeriv χ.LFunction (GoldbachR581.verticalPoint a u)) *
      ((x : ℂ) ^ (GoldbachR581.verticalPoint a u - (1 / 2 : ℂ)) *
        quarticKernel t (GoldbachR581.verticalPoint a u))‖ ≤
      (6 * C * (4 + |t|) / R ^ 2) * (1 + ((u - t) / R) ^ 2)⁻¹ := by
  intro a R
  have hx0 : 0 < x := by linarith
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hRpos : 0 < R := by linarith
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (GoldbachR581.verticalPoint a u - (1 / 2 : ℂ)).re = -((m : ℝ) + 1) := by
    simp [GoldbachR581.verticalPoint, a]; ring
  rw [hre]
  have hx1 : x ^ (-((m : ℝ) + 1)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx (by linarith : -((m : ℝ) + 1) ≤ 0)
  have hL1 := hL m (GoldbachR581.verticalPoint a u) (GoldbachR581.verticalPoint_re a u)
  have hzn : ‖GoldbachR581.verticalPoint a u‖ ≤ (m : ℝ) + 1 / 2 + |u| := by
    have := Complex.norm_le_abs_re_add_abs_im (GoldbachR581.verticalPoint a u)
    rw [GoldbachR581.verticalPoint_re, GoldbachR581.verticalPoint_im] at this
    dsimp [a] at this; rw [abs_neg, abs_of_nonneg (by positivity)] at this; exact this
  have hu_tri : |u| ≤ |t| + |u - t| := by
    have := abs_add_le t (u - t); rwa [show t + (u - t) = u by ring] at this
  have hlin : 1 + ‖GoldbachR581.verticalPoint a u‖ ≤ (4 + |t|) * (R + |u - t|) := by
    nlinarith [abs_nonneg t, abs_nonneg (u - t)]
  have hk := norm_quarticKernel_on_left_line t hm u
  have hden : (R + |u - t|) / (R ^ 2 + (u - t) ^ 2) ^ 2 ≤
      (2 / R ^ 2) * (1 + ((u - t) / R) ^ 2)⁻¹ := by
    have heq1 : R ^ 2 + (u - t) ^ 2 = R ^ 2 * (1 + ((u - t) / R) ^ 2) := by
      field_simp [hRpos.ne']
    rw [heq1]
    have hmid : R + |u - t| ≤ 2 * (R ^ 2 * (1 + ((u - t) / R) ^ 2)) := by
      rw [← heq1]
      have hsq : |u - t| ^ 2 = (u - t) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (2 * |u - t| - 1 / 2)]
    calc
      (R + |u - t|) / (R ^ 2 * (1 + ((u - t) / R) ^ 2)) ^ 2
        ≤ (2 * (R ^ 2 * (1 + ((u - t) / R) ^ 2))) / (R ^ 2 * (1 + ((u - t) / R) ^ 2)) ^ 2 :=
          div_le_div_of_nonneg_right hmid (by positivity)
      _ = (2 / R ^ 2) * (1 + ((u - t) / R) ^ 2)⁻¹ := by
          field_simp [hRpos.ne', show (1 + ((u - t) / R) ^ 2) ≠ 0 by positivity]
  calc
    ‖logDeriv χ.LFunction (GoldbachR581.verticalPoint a u)‖ *
        (x ^ (-((m : ℝ) + 1)) * ‖quarticKernel t (GoldbachR581.verticalPoint a u)‖)
      ≤ (C * ((4 + |t|) * (R + |u - t|))) * (1 * (3 / (R ^ 2 + (u - t) ^ 2) ^ 2)) :=
        mul_le_mul (hL1.trans (mul_le_mul_of_nonneg_left hlin hC))
          (mul_le_mul hx1 hk (norm_nonneg _) zero_le_one) (by positivity) (by positivity)
    _ = (3 * C * (4 + |t|)) * ((R + |u - t|) / (R ^ 2 + (u - t) ^ 2) ^ 2) := by ring
    _ ≤ (3 * C * (4 + |t|)) * ((2 / R ^ 2) * (1 + ((u - t) / R) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (6 * C * (4 + |t|) / R ^ 2) * (1 + ((u - t) / R) ^ 2)⁻¹ := by ring

private lemma integrable_left_line_quartic {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {x t : ℝ} (hx : 1 ≤ x)
    {m : ℕ} (hm : 2 ≤ m) :
    let a := -((m : ℝ) + 1 / 2)
    Integrable (fun u : ℝ =>
      (-logDeriv χ.LFunction (GoldbachR581.verticalPoint a u)) *
        ((x : ℂ) ^ (GoldbachR581.verticalPoint a u - (1 / 2 : ℂ)) *
          quarticKernel t (GoldbachR581.verticalPoint a u))) := by
  intro a
  obtain ⟨C, hC, hL⟩ := GoldbachR581.norm_logDeriv_dirichletL_le_linear_on_left_lines hχ
  let R : ℝ := (m : ℝ) - 1
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hdom : Integrable (fun u : ℝ => (6 * C * (4 + |t|) / R ^ 2) * (1 + ((u - t) / R) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_div hRpos.ne').comp_sub_right t).const_mul _
  exact hdom.mono' (continuous_left_line_quartic hχ (by linarith) hm).aestronglyMeasurable
    (Eventually.of_forall fun u => left_line_quartic_pointwise hχ hx hC hL hm u)

private lemma tendsto_left_line_quartic_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {x t : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun m : ℕ => ∫ u : ℝ,
      (-logDeriv χ.LFunction (GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) u)) *
        ((x : ℂ) ^ (GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) u - (1 / 2 : ℂ)) *
          quarticKernel t (GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) u)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hL⟩ := GoldbachR581.norm_logDeriv_dirichletL_le_linear_on_left_lines hχ
  have hpi : ∫ v : ℝ, (1 + v ^ 2)⁻¹ = Real.pi := integral_univ_inv_one_add_sq
  have hlim : Tendsto (fun m : ℕ => (6 * C * Real.pi * (4 + |t|)) / ((m : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with m hm
  let R : ℝ := (m : ℝ) - 1
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hdom : Integrable (fun u : ℝ => (6 * C * (4 + |t|) / R ^ 2) * (1 + ((u - t) / R) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_div hRpos.ne').comp_sub_right t).const_mul _
  refine (norm_integral_le_of_norm_le hdom
    (Eventually.of_forall fun u => left_line_quartic_pointwise hχ hx hC hL hm u)).trans_eq ?_
  rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun v : ℝ => (1 + (v / R) ^ 2)⁻¹) t,
    Measure.integral_comp_div (fun v : ℝ => (1 + v ^ 2)⁻¹) R, abs_of_pos hRpos, hpi]
  dsimp [R]
  have hmne : (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hmne]

/-! ### 5. Contour shift on [-(m + 1/2), 5/4] x [c_k, d_k] -/

private lemma quarticKernel_pp_neg_half (t : ℝ) :
    let w1 : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h w1 ∧
      quarticKernel t =ᶠ[𝓝[≠] w1] fun s => (1 / 2 : ℂ) * (s - w1)⁻¹ + h s := by
  intro w1
  obtain ⟨h0, hh0, heq0⟩ := quarticBase_principal_part_neg_one
  have hval : w1 - (1 / 2 : ℂ) - (t : ℂ) * I = -1 := by dsimp [w1]; ring
  have hana : AnalyticAt ℂ (fun s => h0 (s - (1 / 2 : ℂ) - (t : ℂ) * I)) w1 := by
    have hcomp : AnalyticAt ℂ h0 (w1 - (1 / 2 : ℂ) - (t : ℂ) * I) := by rwa [hval]
    have hsh : AnalyticAt ℂ (fun s : ℂ => s - (1 / 2 : ℂ) - (t : ℂ) * I) w1 :=
      (analyticAt_id.sub analyticAt_const).sub analyticAt_const
    exact AnalyticAt.comp (f := fun s : ℂ => s - (1 / 2 : ℂ) - (t : ℂ) * I) (g := h0) hcomp hsh
  refine ⟨fun s => h0 (s - (1 / 2 : ℂ) - (t : ℂ) * I), hana, ?_⟩
  have hshift : Tendsto (fun s : ℂ => s - (1 / 2 : ℂ) - (t : ℂ) * I) (𝓝[≠] w1) (𝓝[≠] (-1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc' : ContinuousAt (fun s : ℂ => s - (1 / 2 : ℂ) - (t : ℂ) * I) w1 := by fun_prop
      rw [← hval]
      exact hc'.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      intro h; apply hs; dsimp [w1]; linear_combination h
  filter_upwards [hshift.eventually heq0] with s hs
  have hsub : s - (1 / 2 : ℂ) - (t : ℂ) * I - (-1 : ℂ) = s - w1 := by dsimp [w1]; ring
  rw [quarticKernel_eq_base, hs, hsub]

private lemma quarticKernel_pp_neg_three_halves (t : ℝ) :
    let w2 : ℂ := -(3 / 2 : ℂ) + (t : ℂ) * I
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h w2 ∧
      quarticKernel t =ᶠ[𝓝[≠] w2] fun s => -(1 / 4 : ℂ) * (s - w2)⁻¹ + h s := by
  intro w2
  obtain ⟨h0, hh0, heq0⟩ := quarticBase_principal_part_neg_two
  have hval : w2 - (1 / 2 : ℂ) - (t : ℂ) * I = -2 := by dsimp [w2]; ring
  have hana : AnalyticAt ℂ (fun s => h0 (s - (1 / 2 : ℂ) - (t : ℂ) * I)) w2 := by
    have hcomp : AnalyticAt ℂ h0 (w2 - (1 / 2 : ℂ) - (t : ℂ) * I) := by rwa [hval]
    have hsh : AnalyticAt ℂ (fun s : ℂ => s - (1 / 2 : ℂ) - (t : ℂ) * I) w2 :=
      (analyticAt_id.sub analyticAt_const).sub analyticAt_const
    exact AnalyticAt.comp (f := fun s : ℂ => s - (1 / 2 : ℂ) - (t : ℂ) * I) (g := h0) hcomp hsh
  refine ⟨fun s => h0 (s - (1 / 2 : ℂ) - (t : ℂ) * I), hana, ?_⟩
  have hshift : Tendsto (fun s : ℂ => s - (1 / 2 : ℂ) - (t : ℂ) * I) (𝓝[≠] w2) (𝓝[≠] (-2 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc' : ContinuousAt (fun s : ℂ => s - (1 / 2 : ℂ) - (t : ℂ) * I) w2 := by fun_prop
      rw [← hval]
      exact hc'.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      intro h; apply hs; dsimp [w2]; linear_combination h
  filter_upwards [hshift.eventually heq0] with s hs
  have hsub : s - (1 / 2 : ℂ) - (t : ℂ) * I - (-2 : ℂ) = s - w2 := by dsimp [w2]; ring
  rw [quarticKernel_eq_base, hs, hsub]

private lemma analyticAt_cpow_shift {x : ℝ} (hx : 0 < x) (z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ (s - (1 / 2 : ℂ))) z := by
  have hd : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ (s - (1 / 2 : ℂ))) := by
    have heq : (fun s : ℂ => (x : ℂ) ^ (s - (1 / 2 : ℂ))) =
        fun s : ℂ => Complex.exp (Complex.log (x : ℂ) * (s - (1 / 2 : ℂ))) := by
      ext s; exact Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne') _
    rw [heq]
    exact Complex.differentiable_exp.comp
      ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))
  exact hd.analyticAt z

private lemma finite_rect_residue_quartic {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {x t : ℝ} (hx : 1 ≤ x) (ht : 4 ≤ t)
    {m : ℕ} (hm : 2 ≤ m) {c d : ℝ} (hc : c < -3) (hd : t + 3 < d)
    (hreg : ∀ σ ∈ Set.Icc (-((m : ℝ) + 1 / 2)) (5 / 4),
      GoldbachR581.dirichletOrder χ (GoldbachR581.verticalPoint σ c) = 0 ∧
      GoldbachR581.dirichletOrder χ (GoldbachR581.verticalPoint σ d) = 0) :
    let a : ℝ := -((m : ℝ) + 1 / 2)
    let W : ℂ → ℂ := fun s => (x : ℂ) ^ (s - (1 / 2 : ℂ)) * quarticKernel t s
    let w1 : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
    let w2 : ℂ := -(3 / 2 : ℂ) + (t : ℂ) * I
    GoldbachR581.rectangleIntegral (fun s => (-logDeriv χ.LFunction s) * W s) a (5 / 4) c d =
      (↑(2 * Real.pi) : ℂ) * I *
        ((1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
         (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
         (if N = 1 then W 1 else 0) -
         (∑ n ∈ GoldbachR581.dirichletTrivialIndices χ a, W (GoldbachR581.dirichletTrivialZero χ n)) -
         ∑ z ∈ GoldbachR581.dirichletRectangleSingularities χ a 2 c d,
           GoldbachR581.dirichletCriticalZeroTerm χ W z) := by
  intro a W w1 w2
  have hx0 : 0 < x := by linarith
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha_le : a ≤ -5 / 2 := by dsimp [a]; linarith
  let F : ℂ → ℂ := fun s => (-logDeriv χ.LFunction s) * W s
  let S := GoldbachR581.dirichletRectangleSingularities χ a 2 c d
  have hS_eq : S = GoldbachR581.dirichletRectangleSingularities χ a (5 / 4) c d := by
    ext z
    rw [GoldbachR581.mem_dirichletRectangleSingularities, GoldbachR581.mem_dirichletRectangleSingularities,
      Complex.mem_reProdIm, Complex.mem_reProdIm]
    refine ⟨fun ⟨⟨⟨h1, _⟩, hy⟩, ho⟩ => ⟨⟨⟨h1, ?_⟩, hy⟩, ho⟩,
      fun ⟨⟨⟨h1, h2⟩, hy⟩, ho⟩ => ⟨⟨⟨h1, h2.trans (by norm_num)⟩, hy⟩, ho⟩⟩
    by_contra hgt; push Not at hgt
    exact ho (GoldbachR581.dirichletOrder_eq_zero_of_one_le_re χ (by linarith)
      (.inl fun h => by rw [h, Complex.one_re] at hgt; norm_num at hgt))
  have hw1_ord : GoldbachR581.dirichletOrder χ w1 = 0 :=
    GoldbachR581.dirichletOrder_eq_zero_on_left_halfInteger hχ 0 (by simp [w1])
  have hw2_ord : GoldbachR581.dirichletOrder χ w2 = 0 :=
    GoldbachR581.dirichletOrder_eq_zero_on_left_halfInteger hχ 1 (by simp [w2]; norm_num)
  have hw12 : w1 ≠ w2 := fun h => by
    have := congrArg Complex.re h; simp [w1, w2] at this; norm_num at this
  have hw1_not : w1 ∉ S := fun h =>
    ((GoldbachR581.mem_dirichletRectangleSingularities χ).mp h).2 hw1_ord
  have hw2_not : w2 ∉ S := fun h =>
    ((GoldbachR581.mem_dirichletRectangleSingularities χ).mp h).2 hw2_ord
  have hcpow_at : ∀ z : ℂ, AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ (s - (1 / 2 : ℂ))) z :=
    analyticAt_cpow_shift hx0
  have hL_w1 : AnalyticAt ℂ (fun s => (-logDeriv χ.LFunction s) * (x : ℂ) ^ (s - (1 / 2 : ℂ))) w1 := by
    have ho' : meromorphicOrderAt χ.LFunction w1 = 0 := by
      simpa only [hw1_ord, WithTop.coe_zero] using (GoldbachR581.dirichletOrder_spec χ w1).symm
    obtain ⟨hA, hn⟩ := GoldbachR581.analytic_ne_zero_of_dirichlet_order_zero ho'
    exact (hA.deriv.div hA hn).neg.mul (hcpow_at w1)
  have hL_w2 : AnalyticAt ℂ (fun s => (-logDeriv χ.LFunction s) * (x : ℂ) ^ (s - (1 / 2 : ℂ))) w2 := by
    have ho' : meromorphicOrderAt χ.LFunction w2 = 0 := by
      simpa only [hw2_ord, WithTop.coe_zero] using (GoldbachR581.dirichletOrder_spec χ w2).symm
    obtain ⟨hA, hn⟩ := GoldbachR581.analytic_ne_zero_of_dirichlet_order_zero ho'
    exact (hA.deriv.div hA hn).neg.mul (hcpow_at w2)
  let poles : Finset ℂ := insert w1 (insert w2 S)
  let res : ℂ → ℂ := fun w =>
    if w = w1 then (1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ))
    else if w = w2 then -(1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ))
    else -(GoldbachR581.dirichletOrder χ w : ℂ) * W w
  have hsum := GoldbachR581.rectangleIntegral_eq_sum_residues (f := F) (a := a) (b := 5 / 4)
    (c := c) (d := d) (by linarith) (by linarith) poles res
    (fun w hw => by
      simp only [poles, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hwS
      · rw [Complex.mem_reProdIm]; simp [w1]; exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
      · rw [Complex.mem_reProdIm]; simp [w2]; exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
      · rw [hS_eq, GoldbachR581.mem_dirichletRectangleSingularities] at hwS
        obtain ⟨hK, ho⟩ := hwS
        obtain ⟨hre, him⟩ := Complex.mem_reProdIm.mp hK
        have e0 : GoldbachR581.verticalPoint w.re w.im = w :=
          Complex.ext (GoldbachR581.verticalPoint_re _ _) (GoldbachR581.verticalPoint_im _ _)
        have hzl : w.re ≠ a := fun e => ho (GoldbachR581.dirichletOrder_eq_zero_on_left_halfInteger hχ m e)
        have hzr : w.re ≠ 5 / 4 := fun e => ho (GoldbachR581.dirichletOrder_eq_zero_of_one_le_re χ
          (by linarith) (.inl fun h => by rw [h, Complex.one_re] at e; norm_num at e))
        have hzb : w.im ≠ c := fun e => ho (by simpa [← e, e0] using (hreg w.re hre).1)
        have hzt : w.im ≠ d := fun e => ho (by simpa [← e, e0] using (hreg w.re hre).2)
        exact Complex.mem_reProdIm.mpr
          ⟨⟨lt_of_le_of_ne hre.1 hzl.symm, lt_of_le_of_ne hre.2 hzr⟩,
           ⟨lt_of_le_of_ne him.1 hzb.symm, lt_of_le_of_ne him.2 hzt⟩⟩)
    (fun z hz hnp => by
      simp only [poles, Finset.mem_insert, not_or] at hnp
      have hre := (Complex.mem_reProdIm.mp hz).1
      have ho : GoldbachR581.dirichletOrder χ z = 0 := by
        by_contra hne
        exact hnp.2.2 (hS_eq.symm ▸ (GoldbachR581.mem_dirichletRectangleSingularities χ).mpr ⟨hz, hne⟩)
      have ho' : meromorphicOrderAt χ.LFunction z = 0 := by
        simpa only [ho, WithTop.coe_zero] using (GoldbachR581.dirichletOrder_spec χ z).symm
      obtain ⟨hA, hn⟩ := GoldbachR581.analytic_ne_zero_of_dirichlet_order_zero ho'
      have hK : AnalyticAt ℂ (quarticKernel t) z := quarticKernel_analyticAt
        (fun h => by have := congrArg Complex.re h; simp at this; linarith [hre.2])
        hnp.1
        (fun h => by have := congrArg Complex.re h; simp at this; linarith [hre.2])
        hnp.2.1
      have hcpow : AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ (s - (1 / 2 : ℂ))) z := hcpow_at z
      exact (hA.deriv.div hA hn).neg.mul (hcpow.mul hK))
    (fun w hw => by
      simp only [poles, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hwS
      · obtain ⟨h', hh', heq'⟩ := mul_simple_pole_principal_part hL_w1 (quarticKernel_pp_neg_half t)
        refine ⟨h', hh', heq'.mono fun s hs => ?_⟩
        simp only [F, W, res, ite_true]
        dsimp only at hs
        rw [← mul_assoc, hs]; ring
      · obtain ⟨h', hh', heq'⟩ := mul_simple_pole_principal_part hL_w2 (quarticKernel_pp_neg_three_halves t)
        refine ⟨h', hh', heq'.mono fun s hs => ?_⟩
        simp only [F, W, res, hw12.symm, ite_false, ite_true]
        dsimp only at hs
        rw [← mul_assoc, hs]; ring
      · have hw1 : w ≠ w1 := fun h => hw1_not (h ▸ hwS)
        have hw2 : w ≠ w2 := fun h => hw2_not (h ▸ hwS)
        have hre := (Complex.mem_reProdIm.mp ((GoldbachR581.mem_dirichletRectangleSingularities χ).mp
          (hS_eq ▸ hwS)).1).1
        have hcpow : AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ (s - (1 / 2 : ℂ))) w := hcpow_at w
        have hW : AnalyticAt ℂ W w := hcpow.mul
          (quarticKernel_analyticAt
            (fun h => by have := congrArg Complex.re h; simp at this; linarith [hre.2])
            hw1
            (fun h => by have := congrArg Complex.re h; simp at this; linarith [hre.2])
            hw2)
        obtain ⟨G, hG, he⟩ := GoldbachR581.exists_analytic_remainder_neg_logDeriv_mul
          (GoldbachR581.meromorphic_dirichletL χ w) (GoldbachR581.dirichletOrder_spec χ w).symm hW
        refine ⟨G, hG, he.mono fun s hs => ?_⟩
        simp only [F, res, hw1, hw2, ite_false]
        simpa only [div_eq_mul_inv] using hs)
  rw [hsum]
  congr 1
  have hnotin1 : w1 ∉ insert w2 S := by simp [hw12, hw1_not]
  rw [Finset.sum_insert hnotin1, Finset.sum_insert hw2_not]
  simp only [res, ite_true, hw12.symm, ite_false]
  have hSsum : (∑ w ∈ S, if w = w1 then
      (1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ))
      else if w = w2 then -(1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ))
      else -(GoldbachR581.dirichletOrder χ w : ℂ) * W w) =
      ∑ w ∈ S, -(GoldbachR581.dirichletOrder χ w : ℂ) * W w :=
    Finset.sum_congr rfl fun w hw => by
      have h1 : w ≠ w1 := fun h => hw1_not (h ▸ hw)
      have h2 : w ≠ w2 := fun h => hw2_not (h ▸ hw)
      simp [h1, h2]
  rw [hSsum, GoldbachR581.dirichletRectangle_residueSum_eq hχ W (by linarith) (by linarith) (by linarith)]
  ring

private lemma horiz_quartic_vanish {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x t a Ch : ℝ} (hx : 1 ≤ x) (ha : a ≤ 5 / 4) (hCh : 0 ≤ Ch)
    {s : ℕ → ℝ} (hs : Tendsto (fun k => |s k|) atTop atTop)
    (hbd : ∀ k, ∀ σ ∈ Set.Icc a (5 / 4),
      ‖logDeriv χ.LFunction (GoldbachR581.verticalPoint σ (s k))‖ ≤ Ch * (2 + |s k|) ^ 2) :
    Tendsto (fun k => ∫ σ in a..(5 / 4 : ℝ),
      (-logDeriv χ.LFunction (GoldbachR581.verticalPoint σ (s k))) *
        ((x : ℂ) ^ (GoldbachR581.verticalPoint σ (s k) - (1 / 2 : ℂ)) *
          quarticKernel t (GoldbachR581.verticalPoint σ (s k)))) atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith
  let D : ℝ := (5 / 4 - a) * Ch * (x ^ (3 / 4 : ℝ) * 3)
  have hD : 0 ≤ D := by
    have hsub : (0 : ℝ) ≤ 5 / 4 - a := by linarith
    exact mul_nonneg (mul_nonneg hsub hCh) (by positivity)
  have hlim : Tendsto (fun k => (D * 144) / |s k| ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hs.eventually_ge_atTop (2 * |t| + 2)] with k hk
  have hdiff : |s k| / 2 ≤ |s k - t| := by
    have htri : |s k| ≤ |s k - t| + |t| := by
      have := abs_add_le (s k - t) t; rwa [sub_add_cancel] at this
    linarith
  have hdiff_pos : 0 < |s k - t| := by linarith [abs_nonneg t]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := 5 / 4)
    (f := fun σ => (-logDeriv χ.LFunction (GoldbachR581.verticalPoint σ (s k))) *
      ((x : ℂ) ^ (GoldbachR581.verticalPoint σ (s k) - (1 / 2 : ℂ)) *
        quarticKernel t (GoldbachR581.verticalPoint σ (s k))))
    (C := Ch * (2 + |s k|) ^ 2 * (x ^ (3 / 4 : ℝ) * (3 / |s k - t| ^ 4)))
    (fun σ hσ => by
      rw [Set.uIoc_of_le ha] at hσ
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (GoldbachR581.verticalPoint σ (s k) - (1 / 2 : ℂ)).re = σ - 1 / 2 := by
        simp [GoldbachR581.verticalPoint]
      rw [hre]
      have hxle : x ^ (σ - 1 / 2) ≤ x ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith [hσ.2])
      have hk' := norm_quarticBase_le_inv_im_pow4
        (z := GoldbachR581.verticalPoint σ (s k) - (1 / 2 : ℂ) - (t : ℂ) * I)
        (by simp [GoldbachR581.verticalPoint]; exact abs_pos.mp hdiff_pos)
      have him_eq : (GoldbachR581.verticalPoint σ (s k) - (1 / 2 : ℂ) - (t : ℂ) * I).im = s k - t := by
        simp [GoldbachR581.verticalPoint]
      rw [him_eq] at hk'
      exact mul_le_mul (hbd k σ (Set.Ioc_subset_Icc_self hσ))
        (mul_le_mul hxle hk' (norm_nonneg _) (by positivity)) (by positivity) (by positivity))
  refine hint.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ (5 / 4 : ℝ) - a)]
  have hs_pos : 0 < |s k| := by linarith [abs_nonneg t]
  have hnum : (2 + |s k|) ^ 2 ≤ 9 * |s k| ^ 2 := by nlinarith [abs_nonneg t]
  have hden : (|s k| / 2) ^ 4 ≤ |s k - t| ^ 4 := pow_le_pow_left₀ (by positivity) hdiff 4
  have hfrac : (2 + |s k|) ^ 2 / |s k - t| ^ 4 ≤ 144 / |s k| ^ 2 := by
    calc
      (2 + |s k|) ^ 2 / |s k - t| ^ 4 ≤ (9 * |s k| ^ 2) / (|s k| / 2) ^ 4 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 144 / |s k| ^ 2 := by field_simp [hs_pos.ne']; ring
  calc
    Ch * (2 + |s k|) ^ 2 * (x ^ (3 / 4 : ℝ) * (3 / |s k - t| ^ 4)) * (5 / 4 - a)
      = D * ((2 + |s k|) ^ 2 / |s k - t| ^ 4) := by dsimp [D]; ring
    _ ≤ D * (144 / |s k| ^ 2) := mul_le_mul_of_nonneg_left hfrac hD
    _ = (D * 144) / |s k| ^ 2 := by ring

private lemma integrable_right_line_full {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable (fun u : ℝ =>
      (-logDeriv χ.LFunction (GoldbachR581.verticalPoint (5 / 4) u)) *
        ((x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)) *
          quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u))) := by
  obtain ⟨CR, hCR, hRbd⟩ := GoldbachR581.norm_logDeriv_dirichletL_le_of_re_ge χ (σ := 5 / 4) (by norm_num)
  have hv : Continuous (GoldbachR581.verticalPoint (5 / 4)) := by
    unfold GoldbachR581.verticalPoint; fun_prop
  refine ((integrable_right_line_kernel hx t).norm.const_mul CR).mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_).mul (integrable_right_line_kernel hx t).aestronglyMeasurable
    exact continuous_iff_continuousAt.mpr fun u => by
      let z := GoldbachR581.verticalPoint (5 / 4) u
      have hre : 1 ≤ z.re := by simp [z, GoldbachR581.verticalPoint]; norm_num
      have hne1 : z ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp [z, GoldbachR581.verticalPoint] at this; norm_num at this
      have hA := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (.inl hne1)
      have hnz := χ.LFunction_ne_zero_of_one_le_re (.inr hne1) hre
      exact (hA.deriv.div hA hnz).neg.continuousAt.comp (f := GoldbachR581.verticalPoint (5 / 4)) hv.continuousAt
  · filter_upwards with u
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (hRbd _ (GoldbachR581.verticalPoint_re _ _).ge) (norm_nonneg _)

private lemma contour_shift_fixed_left {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {x t : ℝ} (hx : 1 ≤ x) (ht : 4 ≤ t)
    {m : ℕ} (hm : 2 ≤ m) :
    let a : ℝ := -((m : ℝ) + 1 / 2)
    let W : ℂ → ℂ := fun s => (x : ℂ) ^ (s - (1 / 2 : ℂ)) * quarticKernel t s
    let w1 : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
    let w2 : ℂ := -(3 / 2 : ℂ) + (t : ℂ) * I
    Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t -
      (↑(2 * Real.pi) : ℂ)⁻¹ *
        ∫ u : ℝ, (-logDeriv χ.LFunction (GoldbachR581.verticalPoint a u)) *
          W (GoldbachR581.verticalPoint a u) =
      (1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
      (if N = 1 then W 1 else 0) -
      (∑ n ∈ GoldbachR581.dirichletTrivialIndices χ a, W (GoldbachR581.dirichletTrivialZero χ n)) -
      ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z := by
  intro a W w1 w2
  have hx0 : 0 < x := by linarith
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha_le : a ≤ -5 / 2 := by dsimp [a]; linarith
  obtain ⟨Ch, hCh, hgood⟩ := GoldbachR581.exists_good_horizontal_edges hχ a
  choose c hc hc' using fun k : ℕ => hgood (-(k : ℝ) - 5) (by
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])]; linarith [Nat.cast_nonneg (α := ℝ) k])
  choose d hd hd' using fun k : ℕ => hgood ((k : ℝ) + t + 4) (by
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hc_tend : Tendsto c atTop atBot := by
    refine tendsto_atBot.2 fun B => ?_
    obtain ⟨j, hj⟩ := exists_nat_ge (-B)
    filter_upwards [eventually_ge_atTop j] with k hk
    linarith [(hc k).2, show (j : ℝ) ≤ k by exact_mod_cast hk]
  have hd_tend : Tendsto d atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    obtain ⟨j, hj⟩ := exists_nat_ge B
    filter_upwards [eventually_ge_atTop j] with k hk
    linarith [(hd k).1, show (j : ℝ) ≤ k by exact_mod_cast hk]
  let F : ℂ → ℂ := fun s => (-logDeriv χ.LFunction s) * W s
  have hRect (k : ℕ) := finite_rect_residue_quartic hχ hx ht hm
    (c := c k) (d := d k)
    (by linarith [(hc k).2, Nat.cast_nonneg (α := ℝ) k])
    (by linarith [(hd k).1, Nat.cast_nonneg (α := ℝ) k])
    (fun σ hσ => ⟨(hc' k σ ⟨hσ.1, hσ.2.trans (by norm_num)⟩).1,
      (hd' k σ ⟨hσ.1, hσ.2.trans (by norm_num)⟩).1⟩)
  have hCrit_summable : Summable (GoldbachR581.dirichletCriticalZeroTerm χ W) := by
    refine (GoldbachR581.summable_norm_dirichletCriticalZeroTerm χ
      (A := Real.sqrt x * (192 * (2 + |t|) ^ 4)) (by positivity) fun z hz => ?_).of_norm
    dsimp [W]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    have hx_le : x ^ (z.re - 1 / 2) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hz.2])
    have hk := norm_quarticKernel_in_strip t hz
    have h4to3 : 192 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 4 ≤ 192 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 3 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h2 : (2 : ℝ) ≤ 2 + |z.im| := by linarith [abs_nonneg z.im]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < 2 + |z.im|) 3]
    calc
      x ^ (z.re - 1 / 2) * ‖quarticKernel t z‖
        ≤ Real.sqrt x * (192 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 3) :=
          mul_le_mul hx_le (hk.trans h4to3) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt x * (192 * (2 + |t|) ^ 4) / (2 + |z.im|) ^ 3 := by ring
  have hCrit := GoldbachR581.tendsto_dirichletCriticalZero_sum_rectangles χ hCrit_summable
    (by linarith : a ≤ 0) (by norm_num : (1 : ℝ) ≤ 2) hc_tend hd_tend
  have hRes : Tendsto (fun k => GoldbachR581.rectangleIntegral F a (5 / 4) (c k) (d k)) atTop
      (𝓝 ((↑(2 * Real.pi) : ℂ) * I *
        ((1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
         (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
         (if N = 1 then W 1 else 0) -
         (∑ n ∈ GoldbachR581.dirichletTrivialIndices χ a, W (GoldbachR581.dirichletTrivialZero χ n)) -
         ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z))) :=
    ((tendsto_const_nhds.sub hCrit).const_mul ((↑(2 * Real.pi) : ℂ) * I)).congr fun k => (hRect k).symm
  have hhor1 := horiz_quartic_vanish χ (t := t) hx (by linarith) hCh
    (tendsto_abs_atBot_atTop.comp hc_tend)
    (fun k σ hσ => (hc' k σ ⟨hσ.1, hσ.2.trans (by norm_num)⟩).2)
  have hhor2 := horiz_quartic_vanish χ (t := t) hx (by linarith) hCh
    (tendsto_abs_atTop_atTop.comp hd_tend)
    (fun k σ hσ => (hd' k σ ⟨hσ.1, hσ.2.trans (by norm_num)⟩).2)
  have hR_tend := intervalIntegral_tendsto_integral (integrable_right_line_full χ hx0 t) hc_tend hd_tend
  have hL_tend := intervalIntegral_tendsto_integral (integrable_left_line_quartic hχ (t := t) hx hm) hc_tend hd_tend
  have hCont : Tendsto (fun k => GoldbachR581.rectangleIntegral F a (5 / 4) (c k) (d k)) atTop
      (𝓝 (I * (∫ u : ℝ, F (GoldbachR581.verticalPoint (5 / 4) u)) -
          I * (∫ u : ℝ, F (GoldbachR581.verticalPoint a u)))) := by
    simpa only [GoldbachR581.rectangleIntegral, zero_sub, sub_zero, zero_add] using
      (((hhor1.sub hhor2).add (hR_tend.const_mul I)).sub (hL_tend.const_mul I))
  have heq := tendsto_nhds_unique hCont hRes
  have hP : (↑(2 * Real.pi) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hUV : (∫ u : ℝ, F (GoldbachR581.verticalPoint (5 / 4) u)) -
      (∫ u : ℝ, F (GoldbachR581.verticalPoint a u)) =
      (↑(2 * Real.pi) : ℂ) *
        ((1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
         (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
         (if N = 1 then W 1 else 0) -
         (∑ n ∈ GoldbachR581.dirichletTrivialIndices χ a, W (GoldbachR581.dirichletTrivialZero χ n)) -
         ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination heq
  rw [← right_line_eq_primeSum χ hx0 t]
  change (↑(2 * Real.pi) : ℂ)⁻¹ * (∫ u : ℝ, F (GoldbachR581.verticalPoint (5 / 4) u)) -
    (↑(2 * Real.pi) : ℂ)⁻¹ * (∫ u : ℝ, F (GoldbachR581.verticalPoint a u)) = _
  rw [← mul_sub, hUV, ← mul_assoc, inv_mul_cancel₀ hP, one_mul]

private lemma exact_explicit_formula {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {x t : ℝ} (hx : 1 ≤ x) (ht : 4 ≤ t) :
    let W : ℂ → ℂ := fun s => (x : ℂ) ^ (s - (1 / 2 : ℂ)) * quarticKernel t s
    let w1 : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
    let w2 : ℂ := -(3 / 2 : ℂ) + (t : ℂ) * I
    ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z =
      (1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) -
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t +
      (if N = 1 then W 1 else 0) -
      ∑' n : ℕ, W (GoldbachR581.dirichletTrivialZero χ n) := by
  intro W w1 w2
  have hL := tendsto_left_line_quartic_zero hχ (t := t) hx
  have hT : Tendsto (fun m : ℕ =>
      ∑ n ∈ GoldbachR581.dirichletTrivialIndices χ (-((m : ℝ) + 1 / 2)),
        W (GoldbachR581.dirichletTrivialZero χ n))
      atTop (𝓝 (∑' n : ℕ, W (GoldbachR581.dirichletTrivialZero χ n))) :=
    (summable_trivial_zero_quartic χ hx ht).of_norm.hasSum.comp
      (GoldbachR581.tendsto_dirichletTrivialIndices_atTop hχ)
  have h1 : Tendsto (fun m : ℕ =>
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t -
      (↑(2 * Real.pi) : ℂ)⁻¹ *
        ∫ u : ℝ, (-logDeriv χ.LFunction (GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) u)) *
          W (GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) u))
      atTop (𝓝 (Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t)) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds.sub (hL.const_mul (↑(2 * Real.pi) : ℂ)⁻¹))
  have h2 : Tendsto (fun m : ℕ =>
      (1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
      (if N = 1 then W 1 else 0) -
      (∑ n ∈ GoldbachR581.dirichletTrivialIndices χ (-((m : ℝ) + 1 / 2)),
        W (GoldbachR581.dirichletTrivialZero χ n)) -
      ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z)
      atTop (𝓝 (
      (1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
      (if N = 1 then W 1 else 0) -
      (∑' n : ℕ, W (GoldbachR581.dirichletTrivialZero χ n)) -
      ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z)) :=
    (tendsto_const_nhds.sub hT).sub tendsto_const_nhds
  have h1' : Tendsto (fun m : ℕ =>
      (1 / 2 : ℂ) * (-logDeriv χ.LFunction w1) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
      (if N = 1 then W 1 else 0) -
      (∑ n ∈ GoldbachR581.dirichletTrivialIndices χ (-((m : ℝ) + 1 / 2)),
        W (GoldbachR581.dirichletTrivialZero χ n)) -
      ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z)
      atTop (𝓝 (Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t)) :=
    h1.congr' (by filter_upwards [eventually_ge_atTop 2] with m hm; exact contour_shift_fixed_left hχ hx ht hm)
  have heq := tendsto_nhds_unique h1' h2
  linear_combination heq

/-! ### 6. Connecting dirichletCriticalZeroTerm to zeroSum under GRH -/

lemma dirichletOrder_eq_analyticOrderNatAt {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : z.re ∈ Set.Ioo (0 : ℝ) 1) :
    GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have hne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; exact lt_irrefl _ hz.2
  have hA := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (.inl hne1)
  have hspec := GoldbachR581.dirichletOrder_spec χ z
  rw [hA.meromorphicOrderAt_eq] at hspec
  have hntop : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro htop
    exact GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
      (by rw [hA.meromorphicOrderAt_eq, htop, ENat.map_top])
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
  have hnat : analyticOrderNatAt χ.LFunction z = k := by
    rw [analyticOrderNatAt, ← hk]; rfl
  rw [hnat]
  rw [← hk, ENat.map_natCast] at hspec
  exact WithTop.coe_injective hspec

/-- Universal summability of critical zeros weighted by (2 + |Im z|)^{-3}. -/
theorem summable_criticalZeros_inv_cube {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Summable (fun z : ℂ =>
      if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
        (analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3
      else 0) := by
  let W : ℂ → ℂ := fun z => (((2 + |z.im|) ^ 3 : ℝ) : ℂ)⁻¹
  have hs := GoldbachR581.summable_norm_dirichletCriticalZeroTerm χ (W := W) (A := 1) zero_le_one
    (fun z _ => by
      dsimp [W]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div])
  refine hs.congr fun z => ?_
  dsimp [GoldbachR581.dirichletCriticalZeroTerm, W]
  by_cases hstrip : z.re ∈ Set.Ioo (0 : ℝ) 1
  · rw [ite_eq_left hstrip, dirichletOrder_eq_analyticOrderNatAt χ hstrip]
    by_cases hzero : χ.LFunction z = 0
    · rw [ite_eq_left ⟨hstrip.1, hstrip.2, hzero⟩, norm_mul, Complex.norm_intCast, Int.cast_natCast,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    · have hne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hstrip; exact lt_irrefl _ hstrip.2
      have hA := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (.inl hne1)
      have ho0 : analyticOrderNatAt χ.LFunction z = 0 := by
        rw [analyticOrderNatAt, hA.analyticOrderAt_eq_zero.mpr hzero]; rfl
      rw [ite_eq_right (fun h => hzero h.2.2), ho0]
      simp
  · rw [ite_eq_right hstrip, ite_eq_right (fun h => hstrip ⟨h.1, h.2.1⟩), norm_zero]

/-- Summability of norms of zeroSum terms for any x > 0 and t. -/
theorem summable_norm_zeroSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x t : ℝ) :
    Summable (fun z : ℂ =>
      ‖if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
        (analyticOrderNatAt χ.LFunction z : ℂ) * (psi (t - z.im) : ℂ) *
          Complex.exp (((z.im * Real.log x : ℝ) : ℂ) * I)
      else 0‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    ((summable_criticalZeros_inv_cube χ).mul_left (48 * (2 + |t|) ^ 4))
  split_ifs with hz
  · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (psi_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpsi := psi_le_const_div_fourth t z.im
    have h4to3 : 48 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 4 ≤ 48 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 3 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h2 : (2 : ℝ) ≤ 2 + |z.im| := by linarith [abs_nonneg z.im]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < 2 + |z.im|) 3]
    calc
      (analyticOrderNatAt χ.LFunction z : ℝ) * psi (t - z.im)
        ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * (48 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 3) :=
          mul_le_mul_of_nonneg_left (hpsi.trans h4to3) (Nat.cast_nonneg _)
      _ = 48 * (2 + |t|) ^ 4 * ((analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3) := by ring
  · simp

private lemma criticalZeroSum_eq_zeroSum_of_grh {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N}
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm χ
      (fun s => (x : ℂ) ^ (s - (1 / 2 : ℂ)) * quarticKernel t s) z) =
    zeroSum χ x t := by
  unfold zeroSum
  congr 1; ext z
  dsimp [GoldbachR581.dirichletCriticalZeroTerm]
  by_cases hstrip : z.re ∈ Set.Ioo (0 : ℝ) 1
  · rw [ite_eq_left hstrip, dirichletOrder_eq_analyticOrderNatAt χ hstrip]
    by_cases hzero : χ.LFunction z = 0
    · rw [ite_eq_left ⟨hstrip.1, hstrip.2, hzero⟩]
      have hre : z.re = 1 / 2 := hGRH z hstrip.1 hstrip.2 hzero
      have hz_eq : z = (1 / 2 : ℂ) + (z.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre]
      have hk : quarticKernel t z = (psi (t - z.im) : ℂ) := by
        conv_lhs => rw [hz_eq]
        exact quarticKernel_on_half t z.im
      have hsub : z - (1 / 2 : ℂ) = (z.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre]
      have hpow : (x : ℂ) ^ (z - (1 / 2 : ℂ)) = Complex.exp (((z.im * Real.log x : ℝ) : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le, hsub]
        congr 1; push_cast; ring
      rw [hk, hpow, Int.cast_natCast]; ring
    · have hne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hstrip; exact lt_irrefl _ hstrip.2
      have hA := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (.inl hne1)
      have ho0 : analyticOrderNatAt χ.LFunction z = 0 := by
        rw [analyticOrderNatAt, hA.analyticOrderAt_eq_zero.mpr hzero]; rfl
      rw [ite_eq_right (fun h => hzero h.2.2), ho0]
      simp
  · rw [ite_eq_right hstrip, ite_eq_right (fun h => hstrip ⟨h.1, h.2.1⟩)]

/-! ### 7. Main exported explicit formula bound -/

/-- Main quartic-decay Montgomery explicit formula bound for a primitive character under GRH:
    ||zeroSum chi x t - (mainLog x t - exp(i t log x) * primeSum chi x t)|| <= C * (x⁻¹ + sqrt x / t^2). -/
theorem explicit_formula_bound {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x → 4 ≤ t →
      ‖zeroSum χ x t - (mainLog x t - Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t)‖ ≤
        C * (x⁻¹ + Real.sqrt x / t ^ 2) := by
  obtain ⟨C0, hC0, hlog⟩ := neg_logDeriv_at_left_half_approx hχ
  refine ⟨C0 + 10, by linarith, fun x t hx ht => ?_⟩
  have hx0 : 0 < x := by linarith
  have hex := exact_explicit_formula hχ hx ht
  dsimp only at hex
  rw [criticalZeroSum_eq_zeroSum_of_grh hGRH hx0 t] at hex
  let w1 : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
  let w2 : ℂ := -(3 / 2 : ℂ) + (t : ℂ) * I
  have hw1_pow : (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) =
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * ((x⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'), ← Complex.ofReal_log hx0.le]
    have hxinv : ((x⁻¹ : ℝ) : ℂ) = Complex.exp (-(Real.log x : ℂ)) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx0, Complex.ofReal_inv]
    rw [hxinv, ← Complex.exp_add]
    congr 1; dsimp [w1]; push_cast; ring
  have hw2_pow : (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) =
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * (((x ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'), ← Complex.ofReal_log hx0.le]
    have hxinv2 : (((x ^ 2)⁻¹ : ℝ) : ℂ) = Complex.exp (-2 * (Real.log x : ℂ)) := by
      rw [show -2 * (Real.log x : ℂ) = ((-(2 * Real.log x) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_neg, show 2 * Real.log x = Real.log (x ^ 2) by
          rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos hx0), Complex.ofReal_inv]
    rw [hxinv2, ← Complex.exp_add]
    congr 1; dsimp [w2]; push_cast; ring
  have hmain : mainLog x t =
      (1 / 2 : ℂ) * (Real.log t : ℂ) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * (Real.log t : ℂ) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) := by
    unfold mainLog; rw [hw1_pow, hw2_pow]; push_cast; ring
  have hdiff : zeroSum χ x t - (mainLog x t - Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t) =
      (1 / 2 : ℂ) * ((-logDeriv χ.LFunction w1) - (Real.log t : ℂ)) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * ((-logDeriv χ.LFunction w2) - (Real.log t : ℂ)) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
      (if N = 1 then (x : ℂ) ^ ((1 : ℂ) - (1 / 2 : ℂ)) * quarticKernel t 1 else 0) -
      ∑' n : ℕ, (x : ℂ) ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)) *
        quarticKernel t (GoldbachR581.dirichletTrivialZero χ n) := by
    rw [hex, hmain]; ring
  rw [hdiff]
  have h1 : ‖(1 / 2 : ℂ) * ((-logDeriv χ.LFunction w1) - (Real.log t : ℂ)) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ))‖ ≤
      (1 / 2 : ℝ) * C0 * x⁻¹ := by
    rw [norm_mul, norm_mul, hw1_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hbd := hlog 0 (by omega) t ht
    have heq : GoldbachR581.verticalPoint (-((0 : ℕ) + 1 / 2 : ℝ)) t = w1 := by
      unfold GoldbachR581.verticalPoint; dsimp [w1]; push_cast; ring
    rw [heq] at hbd
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by norm_num)) (by positivity)
  have h2 : ‖(1 / 4 : ℂ) * ((-logDeriv χ.LFunction w2) - (Real.log t : ℂ)) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ))‖ ≤
      (1 / 4 : ℝ) * C0 * x⁻¹ := by
    rw [norm_mul, norm_mul, hw2_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hq]
    have hbd := hlog 1 (by omega) t ht
    have heq : GoldbachR581.verticalPoint (-((1 : ℕ) + 1 / 2 : ℝ)) t = w2 := by
      unfold GoldbachR581.verticalPoint; dsimp [w2]; push_cast; ring
    rw [heq] at hbd
    have hx2 : (x ^ 2)⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 (by nlinarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hbd (by norm_num)) hx2 (by positivity) (by positivity)
  have h3 : ‖if N = 1 then (x : ℂ) ^ ((1 : ℂ) - (1 / 2 : ℂ)) * quarticKernel t 1 else 0‖ ≤
      3 * Real.sqrt x / t ^ 2 := by
    split_ifs
    · refine (norm_pole_at_one_le hx ht).trans ?_
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [show t ^ 4 = t ^ 2 * t ^ 2 by ring]
    · rw [norm_zero]; positivity
  have h4 : ‖∑' n : ℕ, (x : ℂ) ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)) *
      quarticKernel t (GoldbachR581.dirichletTrivialZero χ n)‖ ≤ 6 * Real.sqrt x / t ^ 2 := by
    refine (norm_tsum_trivial_zero_le χ hx ht).trans ?_
    have hsqx : 1 ≤ Real.sqrt x := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t1 := norm_sub_le
    ((1 / 2 : ℂ) * (-logDeriv χ.LFunction w1 - (Real.log t : ℂ)) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2 - (Real.log t : ℂ)) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)) +
      (if N = 1 then (x : ℂ) ^ ((1 : ℂ) - (1 / 2 : ℂ)) * quarticKernel t 1 else 0))
    (∑' n : ℕ, (x : ℂ) ^ (GoldbachR581.dirichletTrivialZero χ n - (1 / 2 : ℂ)) *
      quarticKernel t (GoldbachR581.dirichletTrivialZero χ n))
  have t2 := norm_add_le
    ((1 / 2 : ℂ) * (-logDeriv χ.LFunction w1 - (Real.log t : ℂ)) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)) -
      (1 / 4 : ℂ) * (-logDeriv χ.LFunction w2 - (Real.log t : ℂ)) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)))
    (if N = 1 then (x : ℂ) ^ ((1 : ℂ) - (1 / 2 : ℂ)) * quarticKernel t 1 else 0)
  have t3 := norm_sub_le
    ((1 / 2 : ℂ) * (-logDeriv χ.LFunction w1 - (Real.log t : ℂ)) * (x : ℂ) ^ (w1 - (1 / 2 : ℂ)))
    ((1 / 4 : ℂ) * (-logDeriv χ.LFunction w2 - (Real.log t : ℂ)) * (x : ℂ) ^ (w2 - (1 / 2 : ℂ)))
  have hxinv_nn : 0 ≤ x⁻¹ := by positivity
  have hsqt_nn : 0 ≤ Real.sqrt x / t ^ 2 := by positivity
  have hcomb : (1 / 2 : ℝ) * C0 * x⁻¹ + (1 / 4 : ℝ) * C0 * x⁻¹ + 3 * Real.sqrt x / t ^ 2 +
      6 * Real.sqrt x / t ^ 2 ≤ (C0 + 10) * (x⁻¹ + Real.sqrt x / t ^ 2) := by
    have h1' : 3 * Real.sqrt x / t ^ 2 + 6 * Real.sqrt x / t ^ 2 = 9 * (Real.sqrt x / t ^ 2) := by ring
    nlinarith
  linarith

end Conjectures.PaperProblems.PrimitiveLLineSimpleGain.ExplicitFormula
