import Mathlib

/-!
# Exponential Smoothing and Mellin Inversion for Dirichlet Series

Provides the analytic Mellin-inversion toolkit needed for the Granville–Soundararajan
major-arc bound (`GranvilleSoundararajanMajor.lean`):
1. `norm_Gamma_le_two_div_norm`, `norm_Gamma_le_seven_div_abs_cube`: elementary vertical
   bounds for `Complex.Gamma (c + t * I)` (`0 < c ≤ 1`) via 3 applications of `Complex.Gamma_add_one`.
2. `integrable_Gamma_vertical`: `VerticalIntegrable Complex.Gamma c` via domination by
   `(14 / c) * (1 + t^2)⁻¹`.
3. `dirichlet_exp_mellin_inversion`: for bounded `a : ℕ → ℂ` (`a 0 = 0`, `‖a n‖ ≤ 1`),
   `x > 0`, `0 < c ≤ 1`, expresses `∑' n, (a n / n) * exp (-n / x)` as the vertical Mellin
   integral of `L(1 + c + it, a) * Γ(c + it) * x^(c + it) / (2π)`.
4. `smoothing_error_le_three`: sharp-cutoff vs exponential-smoothing error `≤ 3`.
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Complex Real MeasureTheory Set Filter Topology BigOperators
open scoped Classical

section GammaVerticalBounds

private lemma rpow_le_one_add_pow {u a : ℝ} {k : ℕ} (hu : 0 < u) (ha0 : 0 ≤ a)
    (hak : a ≤ (k : ℝ)) : u ^ a ≤ 1 + u ^ k := by
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ a ≤ 1 := Real.rpow_le_one hu.le hu1 ha0
    have h2 : 0 ≤ u ^ k := pow_nonneg hu.le k
    linarith
  · push Not at hu1
    have h1 : u ^ a ≤ u ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hak
    rw [Real.rpow_natCast] at h1
    linarith

private lemma norm_Gamma_le_integral_real {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ ∫ u : ℝ in Ioi 0, Real.exp (-u) * u ^ (w.re - 1) := by
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu_pos : (0 : ℝ) < u := hu
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
  simp

private lemma integral_exp_neg_mul_pow (k : ℕ) :
    ∫ u : ℝ in Ioi 0, Real.exp (-u) * u ^ k = (k.factorial : ℝ) := by
  have hG := Real.Gamma_nat_eq_factorial k
  rw [Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hG
  simpa [add_sub_cancel_right, Real.rpow_natCast] using hG

private lemma integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  simp [add_sub_cancel_right, Real.rpow_natCast]

lemma norm_Gamma_le_two_of_re_mem {w : ℂ} (hw1 : 1 ≤ w.re) (hw2 : w.re ≤ 2) :
    ‖Complex.Gamma w‖ ≤ 2 := by
  have hw0 : 0 < w.re := by linarith
  have hle := norm_Gamma_le_integral_real hw0
  have hint_w : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (w.re - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hw0
  have hint_dom : IntegrableOn (fun u : ℝ => Real.exp (-u) * (1 : ℝ) + Real.exp (-u) * u ^ 1) (Ioi 0) :=
    (integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ => by simp) measurableSet_Ioi |>.add
      (integrableOn_exp_neg_mul_pow 1)
  have hmono : ∫ u : ℝ in Ioi 0, Real.exp (-u) * u ^ (w.re - 1) ≤
      ∫ u : ℝ in Ioi 0, (Real.exp (-u) * (1 : ℝ) + Real.exp (-u) * u ^ 1) := by
    refine setIntegral_mono_on hint_w hint_dom measurableSet_Ioi fun u hu => ?_
    have hpow : u ^ (w.re - 1) ≤ 1 + u ^ 1 :=
      rpow_le_one_add_pow hu (by linarith) (by push_cast; linarith)
    have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    nlinarith
  have hval : ∫ u : ℝ in Ioi 0, (Real.exp (-u) * (1 : ℝ) + Real.exp (-u) * u ^ 1) = 2 := by
    rw [integral_add
      ((integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ => by simp) measurableSet_Ioi)
      (integrableOn_exp_neg_mul_pow 1)]
    have h0 : ∫ u : ℝ in Ioi 0, Real.exp (-u) * (1 : ℝ) = 1 := by
      simpa using integral_exp_neg_mul_pow 0
    have h1 : ∫ u : ℝ in Ioi 0, Real.exp (-u) * u ^ 1 = 1 := by
      simpa using integral_exp_neg_mul_pow 1
    linarith
  linarith

lemma norm_Gamma_le_seven_of_re_mem {w : ℂ} (hw3 : 3 ≤ w.re) (hw4 : w.re ≤ 4) :
    ‖Complex.Gamma w‖ ≤ 7 := by
  have hw0 : 0 < w.re := by linarith
  have hle := norm_Gamma_le_integral_real hw0
  have hint_w : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (w.re - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hw0
  have hint_dom : IntegrableOn (fun u : ℝ => Real.exp (-u) * (1 : ℝ) + Real.exp (-u) * u ^ 3) (Ioi 0) :=
    (integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ => by simp) measurableSet_Ioi |>.add
      (integrableOn_exp_neg_mul_pow 3)
  have hmono : ∫ u : ℝ in Ioi 0, Real.exp (-u) * u ^ (w.re - 1) ≤
      ∫ u : ℝ in Ioi 0, (Real.exp (-u) * (1 : ℝ) + Real.exp (-u) * u ^ 3) := by
    refine setIntegral_mono_on hint_w hint_dom measurableSet_Ioi fun u hu => ?_
    have hpow : u ^ (w.re - 1) ≤ 1 + u ^ 3 :=
      rpow_le_one_add_pow hu (by linarith) (by push_cast; linarith)
    have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    nlinarith
  have hval : ∫ u : ℝ in Ioi 0, (Real.exp (-u) * (1 : ℝ) + Real.exp (-u) * u ^ 3) = 7 := by
    rw [integral_add
      ((integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ => by simp) measurableSet_Ioi)
      (integrableOn_exp_neg_mul_pow 3)]
    have h0 : ∫ u : ℝ in Ioi 0, Real.exp (-u) * (1 : ℝ) = 1 := by
      simpa using integral_exp_neg_mul_pow 0
    have h3 : ∫ u : ℝ in Ioi 0, Real.exp (-u) * u ^ 3 = 6 := by
      have := integral_exp_neg_mul_pow 3
      norm_num [Nat.factorial] at this
      exact this
    linarith
  linarith

lemma norm_Gamma_le_two_div_norm {c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ 2 / ‖(c : ℂ) + (t : ℂ) * I‖ := by
  let s : ℂ := (c : ℂ) + (t : ℂ) * I
  have hs_re : s.re = c := by simp [s]
  have hs_ne0 : s ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
  have hadd1 := Complex.Gamma_add_one s hs_ne0
  have hnorm1 : ‖Complex.Gamma (s + 1)‖ = ‖s‖ * ‖Complex.Gamma s‖ := by
    rw [hadd1, norm_mul]
  have h2 : ‖Complex.Gamma (s + 1)‖ ≤ 2 :=
    norm_Gamma_le_two_of_re_mem (by simp [s]; linarith) (by simp [s]; linarith)
  rw [le_div_iff₀ (norm_pos_iff.mpr hs_ne0)]
  linarith

lemma norm_Gamma_le_two_div_c {c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ 2 / c := by
  have h1 := norm_Gamma_le_two_div_norm (t := t) hc hc1
  have hre : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
    simpa [abs_of_pos hc] using this
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hc hre)

lemma norm_Gamma_le_seven_div_abs_cube {c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : t ≠ 0) :
    ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ 7 / |t| ^ 3 := by
  let s : ℂ := (c : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hs2 : s + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hrec : Complex.Gamma (s + 3) = (s + 2) * (s + 1) * s * Complex.Gamma s := by
    have h1 := Complex.Gamma_add_one (s + 2) hs2
    have h2 := Complex.Gamma_add_one (s + 1) hs1
    have h3 := Complex.Gamma_add_one s hs0
    have h3eq : s + 3 = (s + 2) + 1 := by ring
    have h2eq : s + 2 = (s + 1) + 1 := by ring
    rw [h3eq, h1, h2eq, h2, h3]
    ring
  have h7 : ‖Complex.Gamma (s + 3)‖ ≤ 7 :=
    norm_Gamma_le_seven_of_re_mem (by simp [s]; linarith) (by simp [s]; linarith)
  have him0 : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
  have him1 : |t| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
  have him2 : |t| ≤ ‖s + 2‖ := by simpa [s] using Complex.abs_im_le_norm (s + 2)
  have hprod_ge : |t| ^ 3 ≤ ‖s + 2‖ * ‖s + 1‖ * ‖s‖ := by
    have ht_pos : 0 ≤ |t| := abs_nonneg t
    calc
      |t| ^ 3 = |t| * |t| * |t| := by ring
      _ ≤ ‖s + 2‖ * ‖s + 1‖ * ‖s‖ := by gcongr
  have hnorm_rec : ‖Complex.Gamma (s + 3)‖ = ‖s + 2‖ * ‖s + 1‖ * ‖s‖ * ‖Complex.Gamma s‖ := by
    rw [hrec, norm_mul, norm_mul, norm_mul]
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr ht) 3)]
  calc
    ‖Complex.Gamma s‖ * |t| ^ 3
      ≤ ‖Complex.Gamma s‖ * (‖s + 2‖ * ‖s + 1‖ * ‖s‖) :=
        mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _)
    _ = ‖Complex.Gamma (s + 3)‖ := by linarith
    _ ≤ 7 := h7

lemma norm_Gamma_le_dom {c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ (14 / c) * (1 + t ^ 2)⁻¹ := by
  by_cases ht : |t| ≤ 1
  · have h1 := norm_Gamma_le_two_div_c (t := t) hc hc1
    have hsq : 1 + t ^ 2 ≤ 2 := by
      have : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
      linarith
    have hinv : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) hsq
    calc
      ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ 2 / c := h1
      _ ≤ (14 / c) * (1 / 2 : ℝ) := by
          have : 0 < 1 / c := by positivity
          have h2 : 2 / c = 2 * (1 / c) := by ring
          have h7 : (14 / c) * (1 / 2 : ℝ) = 7 * (1 / c) := by ring
          linarith
      _ ≤ (14 / c) * (1 + t ^ 2)⁻¹ := by gcongr
  · push Not at ht
    have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht; linarith
    have h1 := norm_Gamma_le_seven_div_abs_cube (t := t) hc hc1 ht_ne
    have hsq : 1 + t ^ 2 ≤ 2 * |t| ^ 3 := by
      have habs : 1 ≤ |t| := ht.le
      have hsq_eq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [hsq_eq]
      nlinarith [sq_nonneg (|t| - 1)]
    have hinv : (2 * |t| ^ 3)⁻¹ ≤ (1 + t ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
    have h14_ge : (14 : ℝ) ≤ 14 / c := by
      rw [le_div_iff₀ hc]; linarith
    calc
      ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ 7 / |t| ^ 3 := h1
      _ = 14 * (2 * |t| ^ 3)⁻¹ := by field_simp; ring
      _ ≤ (14 / c) * (1 + t ^ 2)⁻¹ := by gcongr

lemma continuous_Gamma_vertical {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => Complex.Gamma ((c : ℂ) + (t : ℂ) * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hdiff : DifferentiableAt ℂ Complex.Gamma ((c : ℂ) + (t : ℂ) * I) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let L : ℝ → ℂ := fun x => (c : ℂ) + (x : ℂ) * I
  have hcont : ContinuousAt Complex.Gamma (L t) := hdiff.continuousAt
  have hline : ContinuousAt L t :=
    continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  exact hcont.comp hline

lemma verticalIntegrable_Gamma {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    VerticalIntegrable Complex.Gamma c := by
  have hdom : Integrable (fun t : ℝ => (14 / c) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (14 / c)
  exact hdom.mono' (continuous_Gamma_vertical hc).aestronglyMeasurable
    (ae_of_all _ fun t => norm_Gamma_le_dom hc hc1)

end GammaVerticalBounds

section ExponentialMellinInversion

lemma mellin_exp_neg_eq_Gamma {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u : ℝ => Complex.exp (-(u : ℂ))) s = Complex.Gamma s := by
  rw [mellin, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm, smul_eq_mul]

lemma mellinConvergent_exp_neg {c : ℝ} (hc : 0 < c) :
    MellinConvergent (fun u : ℝ => Complex.exp (-(u : ℂ))) (c : ℂ) := by
  rw [MellinConvergent]
  have h := Real.GammaIntegral_convergent hc
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ ((c : ℂ) - 1) • Complex.exp (-(u : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ ((c : ℂ) - 1) • Complex.exp (-(u : ℂ))) (Ioi 0) := by
      intro u hu
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
      have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ ((c : ℂ) - 1)) u :=
        (Complex.continuousAt_ofReal_cpow_const u ((c : ℂ) - 1) (Or.inr (ne_of_gt hu)))
      exact (h1.smul (by fun_prop)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine h.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : (0 : ℝ) < u := hu
  rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
    Complex.norm_exp, mul_comm]
  simp

lemma exp_neg_eq_mellinInv_Gamma {c y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hy : 0 < y) :
    Complex.exp (-(y : ℂ)) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((c : ℂ) + (t : ℂ) * I) := by
  have hconv := mellinConvergent_exp_neg hc
  have hvert : VerticalIntegrable (mellin (fun u : ℝ => Complex.exp (-(u : ℂ)))) c := by
    refine (verticalIntegrable_Gamma hc hc1).congr ?_
    filter_upwards with t
    exact (mellin_exp_neg_eq_Gamma (by simp; exact hc)).symm
  have hcont : ContinuousAt (fun u : ℝ => Complex.exp (-(u : ℂ))) y := by fun_prop
  have hinv := mellinInv_mellin_eq c (fun u : ℝ => Complex.exp (-(u : ℂ))) hy hconv hvert hcont
  rw [← hinv, mellinInv]
  have hint_eq : ∫ t : ℝ, (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) •
        mellin (fun u : ℝ => Complex.exp (-(u : ℂ))) ((c : ℂ) + (t : ℂ) * I) =
      ∫ t : ℝ, (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [smul_eq_mul, mellin_exp_neg_eq_Gamma (by simp; exact hc)]
  rw [hint_eq, Complex.real_smul]
  push_cast
  rfl

lemma dirichlet_exp_mellin_inversion {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha_le : ∀ n, ‖a n‖ ≤ 1)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∑' n : ℕ, (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ)) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (∑' n : ℕ, a n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))) *
          Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    a n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I))) *
      Complex.Gamma ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
  have hterm : ∀ n : ℕ, (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ)) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F n t := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, ha0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hdiv_pos : (0 : ℝ) < (n : ℝ) / x := div_pos hn_pos hx
      have hinv := exp_neg_eq_mellinInv_Gamma hc hc1 hdiv_pos
      have hcast_div : (((n : ℝ) / x : ℝ) : ℂ) = ((n : ℝ) : ℂ) / (x : ℂ) := by push_cast; rfl
      rw [← hcast_div, hinv]
      have hmul_int : (a n / (n : ℂ)) *
            ((1 / (2 * Real.pi : ℂ)) *
              ∫ t : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
                Complex.Gamma ((c : ℂ) + (t : ℂ) * I)) =
          (1 / (2 * Real.pi : ℂ)) *
            ∫ t : ℝ, (a n / (n : ℂ)) *
              ((((n : ℝ) / x : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
                Complex.Gamma ((c : ℂ) + (t : ℂ) * I)) := by
        rw [integral_const_mul]; ring
      rw [hmul_int]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      let s : ℂ := (c : ℂ) + (t : ℂ) * I
      have hdiv_cpow : (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (x : ℂ) ^ s := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv_pos.ne'),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          ← Complex.exp_add]
        congr 1
        rw [← Complex.ofReal_log hdiv_pos.le, Real.log_div hn_pos.ne' hx.ne',
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hx.le]
        push_cast; ring
      have hn_comb : (n : ℂ)⁻¹ * (n : ℂ) ^ (-s) = (n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)) := by
        have h1 : (n : ℂ)⁻¹ = (n : ℂ) ^ (-1 : ℂ) := by
          rw [Complex.cpow_neg_one]
        rw [h1, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0)]
        congr 1; dsimp [s]; ring
      dsimp [F]
      rw [hdiv_cpow]
      calc
        (a n / (n : ℂ)) * ((n : ℂ) ^ (-s) * (x : ℂ) ^ s * Complex.Gamma s)
          = a n * ((n : ℂ)⁻¹ * (n : ℂ) ^ (-s)) * Complex.Gamma s * (x : ℂ) ^ s := by
              rw [div_eq_mul_inv]; ring
        _ = a n * (n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)) * Complex.Gamma s * (x : ℂ) ^ s := by
              rw [hn_comb]
  have hnorm_F : ∀ (n : ℕ) (t : ℝ),
      ‖F n t‖ ≤ (if n = 0 then 0 else ((n : ℝ) ^ (1 + c))⁻¹) *
        x ^ c * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, ha0]
    · simp only [hn0, ite_false]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      dsimp [F]
      rw [norm_mul, norm_mul, norm_mul]
      have hn_cpow : ‖(n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I))‖ = ((n : ℝ) ^ (1 + c))⁻¹ := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hre : (-((1 + c : ℂ) + (t : ℂ) * I)).re = -(1 + c) := by simp
        rw [hre, Real.rpow_neg hn_pos.le]
      have hx_cpow : ‖(x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = x ^ c := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
      rw [hn_cpow, hx_cpow]
      have ha1 := ha_le n
      have hnn1 : 0 ≤ ((n : ℝ) ^ (1 + c))⁻¹ := by positivity
      have hnn2 : 0 ≤ ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ := norm_nonneg _
      have hnn3 : 0 ≤ x ^ c := Real.rpow_nonneg hx.le c
      calc
        ‖a n‖ * ((n : ℝ) ^ (1 + c))⁻¹ * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * x ^ c
          ≤ 1 * ((n : ℝ) ^ (1 + c))⁻¹ * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * x ^ c := by
              gcongr
        _ = ((n : ℝ) ^ (1 + c))⁻¹ * x ^ c * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ := by ring
  have hG_int : Integrable (fun t : ℝ => Complex.Gamma ((c : ℂ) + (t : ℂ) * I)) :=
    verticalIntegrable_Gamma hc hc1
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    have hcont : Continuous (F n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [F, ha0]; exact continuous_const
      · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
        have h1 : Continuous (fun t : ℝ => (n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I))) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)
        have h2 : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hx_ne)
        exact ((continuous_const.mul h1).mul (continuous_Gamma_vertical hc)).mul h2
    refine (hG_int.norm.const_mul ((if n = 0 then 0 else ((n : ℝ) ^ (1 + c))⁻¹) * x ^ c)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun t => hnorm_F n t)
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    let I_G : ℝ := ∫ t : ℝ, ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖
    have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + c))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hdom_sum : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + c))⁻¹ * (x ^ c * I_G)) :=
      hsum_nat.mul_right (x ^ c * I_G)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hdom_sum
    have h1 := integral_mono (hF_int n).norm
      (hG_int.norm.const_mul ((if n = 0 then 0 else ((n : ℝ) ^ (1 + c))⁻¹) * x ^ c))
      (fun t => hnorm_F n t)
    rw [integral_const_mul] at h1
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [ite_true, zero_mul] at h1
      have hI_nn : 0 ≤ I_G := integral_nonneg fun _ => norm_nonneg _
      have hnn : 0 ≤ ((0 : ℝ) ^ (1 + c))⁻¹ * (x ^ c * I_G) := by positivity
      linarith
    · simp only [hn0, ite_false] at h1
      linarith
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  simp_rw [hterm]
  rw [tsum_mul_left, hswap]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp [F]
  rw [tsum_mul_right, tsum_mul_right]

lemma smoothing_error_le_three {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha_le : ∀ n, ‖a n‖ ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / (n : ℂ) -
      ∑' n : ℕ, (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ))‖ ≤ 3 := by
  have hx_pos : 0 < x := by linarith
  let H := ⌊x⌋₊
  have hH_le : (H : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hH_gt : x < (H : ℝ) + 1 := Nat.lt_floor_add_one x
  have hsummable : Summable (fun n : ℕ => (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ))) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-1 / x)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx_pos))
    refine Summable.of_norm_bounded hgeom fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [ha0]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp]
      have hre : (-((n : ℝ) / x : ℂ)).re = -((n : ℝ) / x) := by simp
      rw [hre, ← Real.exp_nat_mul]
      have hexp_eq : Real.exp ((n : ℝ) * (-1 / x)) = Real.exp (-((n : ℝ) / x)) := by
        congr 1; ring
      rw [hexp_eq]
      have hdiv_le : ‖a n‖ / (n : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact (ha_le n).trans hn1
      calc
        ‖a n‖ / (n : ℝ) * Real.exp (-((n : ℝ) / x))
          ≤ 1 * Real.exp (-((n : ℝ) / x)) :=
            mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
        _ = Real.exp (-((n : ℝ) / x)) := one_mul _
  have hsplit_tsum : ∑' n : ℕ, (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ)) =
      (∑ n ∈ Finset.range (H + 1), (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ))) +
      (∑' k : ℕ, (a (k + (H + 1)) / ((k + (H + 1) : ℕ) : ℂ)) *
        Complex.exp (-(((k + (H + 1) : ℕ) : ℝ) / x : ℂ))) :=
    (hsummable.sum_add_tsum_nat_add (H + 1)).symm
  have hhead_eq : ∑ n ∈ Finset.range (H + 1), (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ)) =
      ∑ n ∈ Finset.Icc 1 H, (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ)) := by
    have hU : Finset.range (H + 1) = insert 0 (Finset.Icc 1 H) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 H := by simp
    rw [hU, Finset.sum_insert h0_not, ha0, zero_div, zero_mul, zero_add]
  have hpart1 : ‖∑ n ∈ Finset.Icc 1 H, a n / (n : ℂ) -
      ∑ n ∈ Finset.Icc 1 H, (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ))‖ ≤ 1 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ n ∈ Finset.Icc 1 H, ‖a n / (n : ℂ) - (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ))‖
        ≤ ∑ _n ∈ Finset.Icc 1 H, (1 / x) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hfac : a n / (n : ℂ) - (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ)) =
              (a n / (n : ℂ)) * ((1 - Real.exp (-((n : ℝ) / x)) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hfac, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real]
          have h1e_nn : 0 ≤ 1 - Real.exp (-((n : ℝ) / x)) := by
            have : Real.exp (-((n : ℝ) / x)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [div_nonneg hn_pos.le hx_pos.le])
            linarith
          have h1e_le : 1 - Real.exp (-((n : ℝ) / x)) ≤ (n : ℝ) / x := by
            have := Real.add_one_le_exp (-((n : ℝ) / x))
            linarith
          rw [Real.norm_of_nonneg h1e_nn]
          calc
            ‖a n‖ / (n : ℝ) * (1 - Real.exp (-((n : ℝ) / x)))
              ≤ 1 / (n : ℝ) * ((n : ℝ) / x) := by gcongr; exact ha_le n
            _ = 1 / x := by field_simp
      _ = (H : ℝ) * (1 / x) := by simp [Nat.card_Icc]
      _ ≤ x * (1 / x) := by gcongr
      _ = 1 := by field_simp
  have hpart2 : ‖∑' k : ℕ, (a (k + (H + 1)) / ((k + (H + 1) : ℕ) : ℂ)) *
      Complex.exp (-(((k + (H + 1) : ℕ) : ℝ) / x : ℂ))‖ ≤ 2 := by
    let r := Real.exp (-1 / x)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx_pos)
    have hgeom : Summable (fun k : ℕ => (1 / x) * Real.exp (-1) * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
    have hterm_le : ∀ k : ℕ,
        ‖(a (k + (H + 1)) / ((k + (H + 1) : ℕ) : ℂ)) *
          Complex.exp (-(((k + (H + 1) : ℕ) : ℝ) / x : ℂ))‖ ≤
          (1 / x) * Real.exp (-1) * r ^ k := by
      intro k
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp]
      have hre : (-(((k + (H + 1) : ℕ) : ℝ) / x : ℂ)).re = -(((k + (H + 1) : ℕ) : ℝ) / x) := by
        simp
      rw [hre]
      have hdenom : x ≤ ((k + (H + 1) : ℕ) : ℝ) := by
        have : (H : ℝ) + 1 ≤ ((k + (H + 1) : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have hdiv_le : ‖a (k + (H + 1))‖ / ((k + (H + 1) : ℕ) : ℝ) ≤ 1 / x := by
        calc
          ‖a (k + (H + 1))‖ / ((k + (H + 1) : ℕ) : ℝ)
            ≤ 1 / ((k + (H + 1) : ℕ) : ℝ) := by gcongr; exact ha_le _
          _ ≤ 1 / x := div_le_div_of_nonneg_left (by norm_num) hx_pos hdenom
      have hexp_le : Real.exp (-(((k + (H + 1) : ℕ) : ℝ) / x)) ≤ Real.exp (-1) * r ^ k := by
        dsimp [r]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (H : ℝ) + 1 > x := hH_gt
        have h2 : ((k + (H + 1) : ℕ) : ℝ) / x = (k : ℝ) / x + ((H : ℝ) + 1) / x := by
          push_cast; ring
        have h3 : (1 : ℝ) ≤ ((H : ℝ) + 1) / x := by rw [one_le_div hx_pos]; linarith
        have h4 : (k : ℝ) * (-1 / x) = -((k : ℝ) / x) := by ring
        linarith
      rw [mul_assoc]
      exact mul_le_mul hdiv_le hexp_le (Real.exp_pos _).le (by positivity)
    have hnorm_tsum := norm_tsum_le_tsum_norm (hsummable.comp_injective (add_left_injective (H + 1))).norm
    have htsum_le : ∑' k : ℕ, ‖(a (k + (H + 1)) / ((k + (H + 1) : ℕ) : ℂ)) *
          Complex.exp (-(((k + (H + 1) : ℕ) : ℝ) / x : ℂ))‖ ≤
        ∑' k : ℕ, (1 / x) * Real.exp (-1) * r ^ k :=
      (hsummable.comp_injective (add_left_injective (H + 1))).norm.tsum_le_tsum hterm_le hgeom
    have hgeom_val : ∑' k : ℕ, (1 / x) * Real.exp (-1) * r ^ k =
        (1 / x) * Real.exp (-1) * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    have h1r_ge : 1 / (2 * x) ≤ 1 - r := by
      have hu0 : 0 < 1 / x := by positivity
      have hu1 : 1 / x ≤ 1 := by rw [div_le_one hx_pos]; linarith
      have hexp_le_inv : r ≤ (1 + 1 / x)⁻¹ := by
        dsimp [r]
        have h1 : 1 + 1 / x ≤ Real.exp (1 / x) := by linarith [Real.add_one_le_exp (1 / x)]
        have hpos : 0 < 1 + 1 / x := by positivity
        have := inv_anti₀ hpos h1
        rwa [← Real.exp_neg, show -(1 / x) = -1 / x by ring] at this
      have hsub_ge : 1 - (1 + 1 / x)⁻¹ ≥ 1 / (2 * x) := by
        have hpos : 0 < 1 + 1 / x := by positivity
        have hid : 1 - (1 + 1 / x)⁻¹ = (1 / x) / (1 + 1 / x) := by field_simp; ring
        rw [hid]
        have hle2 : 1 + 1 / x ≤ 2 := by linarith
        calc
          1 / (2 * x) = (1 / x) / 2 := by ring
          _ ≤ (1 / x) / (1 + 1 / x) := div_le_div_of_nonneg_left hu0.le hpos hle2
      linarith
    have hfin : (1 / x) * Real.exp (-1) * (1 - r)⁻¹ ≤ 2 := by
      have hinv_le : (1 - r)⁻¹ ≤ 2 * x := by
        have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 * x)) h1r_ge
        simpa using this
      have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      calc
        (1 / x) * Real.exp (-1) * (1 - r)⁻¹
          ≤ (1 / x) * 1 * (2 * x) := by gcongr
        _ = 2 := by field_simp
    exact (hnorm_tsum.trans htsum_le).trans (hgeom_val.le.trans hfin)
  rw [hsplit_tsum, hhead_eq]
  have hsub_eq : (∑ n ∈ Finset.Icc 1 H, a n / (n : ℂ)) -
      ((∑ n ∈ Finset.Icc 1 H, (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ))) +
        ∑' k : ℕ, (a (k + (H + 1)) / ((k + (H + 1) : ℕ) : ℂ)) *
          Complex.exp (-(((k + (H + 1) : ℕ) : ℝ) / x : ℂ))) =
      (∑ n ∈ Finset.Icc 1 H, a n / (n : ℂ) -
        ∑ n ∈ Finset.Icc 1 H, (a n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ))) -
      (∑' k : ℕ, (a (k + (H + 1)) / ((k + (H + 1) : ℕ) : ℂ)) *
        Complex.exp (-(((k + (H + 1) : ℕ) : ℝ) / x : ℂ))) := by ring
  rw [hsub_eq]
  exact (norm_sub_le _ _).trans (by linarith)

end ExponentialMellinInversion

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
