import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart006
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart007
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart009
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart014
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart015
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart016
import Mathlib.Probability.Independence.InfinitePi

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.EulerProduct.RademacherJointLaplace -/
section HarperUnit88
open MeasureTheory

namespace RMF

variable {ι : Type*}

lemma local_poly_multi_eq {p : ℕ} (hp : p.Prime) (A : Finset ι) (q : ι → ℝ) (s : ι → ℂ)
    {σ : ℝ} (hs : ∀ a ∈ A, (s a).re = σ) :
    (∑ a ∈ A, q a * ‖(p : ℂ) ^ (-s a)‖ ^ 2)
        - 2 * (∑ a ∈ A, q a * (((p : ℂ) ^ (-s a)).re) ^ 2)
        + 2 * (∑ a ∈ A, q a * (((p : ℂ) ^ (-s a)).re)) ^ 2
      = (p : ℝ) ^ (-2 * σ)
        * (2 * (∑ a ∈ A, q a * Real.cos ((s a).im * Real.log p)) ^ 2
            - ∑ a ∈ A, q a * Real.cos (2 * ((s a).im * Real.log p))) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hsq : ((p : ℝ) ^ (-σ)) ^ 2 = (p : ℝ) ^ (-2 * σ) := by
    rw [rpow_neg_pow hp0]
    norm_num
  have hnorm : ∀ a ∈ A, ‖(p : ℂ) ^ (-s a)‖ ^ 2 = (p : ℝ) ^ (-2 * σ) := fun a ha => by
    rw [norm_prime_cpow_neg_sq hp, hs a ha]
  have hre : ∀ a ∈ A, ((p : ℂ) ^ (-s a)).re
      = (p : ℝ) ^ (-σ) * Real.cos ((s a).im * Real.log p) := fun a ha => by
    rw [re_natCast_cpow_neg hp.pos, hs a ha]
  
  have h1 : (∑ a ∈ A, q a * ‖(p : ℂ) ^ (-s a)‖ ^ 2)
      = (p : ℝ) ^ (-2 * σ) * ∑ a ∈ A, q a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [hnorm a ha]; ring
  have h2 : (∑ a ∈ A, q a * (((p : ℂ) ^ (-s a)).re) ^ 2)
      = (p : ℝ) ^ (-2 * σ) * ∑ a ∈ A, q a * Real.cos ((s a).im * Real.log p) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hre a ha, mul_pow, ← hsq]
    ring
  have h3 : (∑ a ∈ A, q a * (((p : ℂ) ^ (-s a)).re))
      = (p : ℝ) ^ (-σ) * ∑ a ∈ A, q a * Real.cos ((s a).im * Real.log p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [hre a ha]; ring
  
  have h4 : (∑ a ∈ A, q a)
      - 2 * (∑ a ∈ A, q a * Real.cos ((s a).im * Real.log p) ^ 2)
      + (∑ a ∈ A, q a * Real.cos (2 * ((s a).im * Real.log p))) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a _ => by rw [Real.cos_sq]; ring
  rw [h1, h2, h3, mul_pow, ← hsq]
  linear_combination ((p : ℝ) ^ (-σ)) ^ 2 * h4

lemma two_mul_sum_localLogAdd_eq (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ) (z : ℂ) :
    2 * ∑ a ∈ A, q a * localLogAdd (w a) z = -logExponent A q (fun a => -w a) z := by
  have h : ∀ a ∈ A, q a * localLogAdd (w a) z = -(q a * localLog (-w a) z) := fun a _ => by
    rw [localLogAdd_eq_neg_localLog]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, logExponent]
  ring

lemma abs_two_mul_sum_pairWeight_localLogAdd_le {l₁ l₂ θ d : ℝ} {w : Fin 3 → ℂ} {z : ℂ}
    (hz : ‖z‖ = 1) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hθ : θ < 1) (h0 : ‖w 0‖ ≤ θ)
    (h1 : ‖w 1‖ ≤ θ) (h2 : ‖w 2‖ ≤ θ) (h12 : ‖w 1 - w 2‖ ≤ θ * d) :
    |2 * ∑ a, pairWeight l₁ l₂ a * localLogAdd (w a) z|
      ≤ 2 * (l₁ / 2 + l₂ / 2 * d) * (θ / (1 - θ)) := by
  rw [two_mul_sum_localLogAdd_eq, abs_neg]
  have hd : ‖(-w 1) - (-w 2)‖ ≤ θ * d := by
    rw [neg_sub_neg, norm_sub_rev]
    exact h12
  have hn : ∀ a : Fin 3, ‖(-w a)‖ = ‖w a‖ := fun a => norm_neg _
  exact abs_logExponent_pairWeight_le hz hl₁ hl₂ hθ (by rw [hn]; exact h0)
    (by rw [hn]; exact h1) (by rw [hn]; exact h2) hd

lemma abs_two_mul_sum_localLogAdd_sub_taylorExponent_le_of_moments {A : Finset ι} {q : ι → ℝ}
    {w : ι → ℂ} {z : ℂ} {θ M : ℝ} (hz : ‖z‖ = 1) (hw : ∀ a ∈ A, ‖w a‖ ≤ θ) (hθ : θ < 1)
    (hθ0 : 0 ≤ θ)
    (hM : ∀ k : ℕ, 3 ≤ k → ‖∑ a ∈ A, (q a : ℂ) * w a ^ k‖ ≤ M * k * θ ^ k) :
    |(2 * ∑ a ∈ A, q a * localLogAdd (w a) z)
        - -taylorExponent A q (fun a => -w a) z| ≤ 2 * (M * θ ^ 3 / (1 - θ)) := by
  have hrefl : ∀ k : ℕ, 3 ≤ k →
      ‖∑ a ∈ A, (q a : ℂ) * (fun a => -w a) a ^ k‖ ≤ M * k * θ ^ k := by
    intro k hk
    have he : (∑ a ∈ A, (q a : ℂ) * (-w a) ^ k)
        = (-1) ^ k * ∑ a ∈ A, (q a : ℂ) * w a ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hn : ‖(∑ a ∈ A, (q a : ℂ) * (-w a) ^ k)‖ = ‖∑ a ∈ A, (q a : ℂ) * w a ^ k‖ := by
      rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [hn]
    exact hM k hk
  have hwn : ∀ a ∈ A, ‖(fun a => -w a) a‖ ≤ θ := fun a ha => by
    rw [norm_neg]
    exact hw a ha
  have h := abs_logExponent_sub_taylorExponent_le_of_moments (A := A) (q := q)
    (w := fun a => -w a) hz hwn hθ hθ0 hrefl
  rw [two_mul_sum_localLogAdd_eq,
    show -logExponent A q (fun a => -w a) z - -taylorExponent A q (fun a => -w a) z
      = -(logExponent A q (fun a => -w a) z - taylorExponent A q (fun a => -w a) z) by ring,
    abs_neg]
  exact h

lemma prod_norm_one_add_mul_rpow_eq_exp (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ) {z : ℂ}
    (hz : ‖z‖ = 1) (hw : ∀ a ∈ A, ‖w a‖ < 1) :
    (∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a))
      = Real.exp (2 * ∑ a ∈ A, q a * localLogAdd (w a) z) := by
  have hpos : ∀ a ∈ A, (0 : ℝ) < ‖1 + z * w a‖ := by
    intro a ha
    have h := (norm_one_sub_mul_bounds (w := -w a) (z := z) hz).1
    rw [mul_neg, sub_neg_eq_add, norm_neg] at h
    linarith [hw a ha]
  have hterm : ∀ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a)
      = Real.exp (Real.log ‖1 + z * w a‖ * (2 * q a)) := fun a ha =>
    Real.rpow_def_of_pos (hpos a ha) _
  rw [Finset.prod_congr rfl hterm, ← Real.exp_sum]
  simp only [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [localLogAdd]
  ring

lemma neg_taylorExponent_neg_one_eq (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ) :
    -taylorExponent A q (fun a => -w a) 1
      = 2 * (∑ a ∈ A, q a * (w a).re) - ∑ a ∈ A, q a * (w a ^ 2).re := by
  have hsum : (∑ a ∈ A, q a * localTaylorTwo (-w a) 1)
      = -(∑ a ∈ A, q a * (w a).re) + (∑ a ∈ A, q a * (w a ^ 2).re) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [localTaylorTwo]
    have h1 : ((1 : ℂ) * -w a).re = -(w a).re := by simp
    have h2 : (((1 : ℂ)) ^ 2 * (-w a) ^ 2).re = (w a ^ 2).re := by
      congr 1
      ring
    rw [h1, h2]
    ring
  rw [taylorExponent]
  linarith [hsum]

lemma neg_taylorExponent_neg_neg_one_eq (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ) :
    -taylorExponent A q (fun a => -w a) (-1)
      = -(2 * (∑ a ∈ A, q a * (w a).re)) - ∑ a ∈ A, q a * (w a ^ 2).re := by
  have hsum : (∑ a ∈ A, q a * localTaylorTwo (-w a) (-1))
      = (∑ a ∈ A, q a * (w a).re) + (∑ a ∈ A, q a * (w a ^ 2).re) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [localTaylorTwo]
    have h1 : (((-1 : ℂ)) * -w a).re = (w a).re := by simp
    have h2 : (((-1 : ℂ)) ^ 2 * (-w a) ^ 2).re = (w a ^ 2).re := by
      congr 1
      ring
    rw [h1, h2]
    ring
  rw [taylorExponent]
  linarith [hsum]

lemma neg_sum_re_sq_eq (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ) :
    -∑ a ∈ A, q a * (w a ^ 2).re
      = (∑ a ∈ A, q a * ‖w a‖ ^ 2) - 2 * ∑ a ∈ A, q a * (w a).re ^ 2 := by
  have hre2 : ∀ v : ℂ, (v ^ 2).re = v.re ^ 2 - v.im ^ 2 := fun v => by
    rw [pow_two, Complex.mul_re]
    ring
  have hn : ∀ v : ℂ, ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := fun v => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hre2, hn]
  ring

lemma pair_main_term_eq (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ) :
    1 + ((-taylorExponent A q (fun a => -w a) 1)
          + (-taylorExponent A q (fun a => -w a) (-1))) / 2
      + ((-taylorExponent A q (fun a => -w a) 1) ^ 2
          + (-taylorExponent A q (fun a => -w a) (-1)) ^ 2) / 4
      = (1 + (∑ a ∈ A, q a * ‖w a‖ ^ 2) - 2 * (∑ a ∈ A, q a * (w a).re ^ 2)
          + 2 * (∑ a ∈ A, q a * (w a).re) ^ 2)
        + (∑ a ∈ A, q a * (w a ^ 2).re) ^ 2 / 2 := by
  rw [neg_taylorExponent_neg_one_eq, neg_taylorExponent_neg_neg_one_eq]
  have hV := neg_sum_re_sq_eq A q w
  linear_combination hV

lemma abs_avg_exp_sub_taylor_le {Ep Em Tp Tm δ K : ℝ}
    (hEp : |Ep| ≤ K) (hEm : |Em| ≤ K) (hTp : |Tp| ≤ K) (hTm : |Tm| ≤ K)
    (hK : K ≤ 1) (hdp : |Ep - Tp| ≤ δ) (hdm : |Em - Tm| ≤ δ) :
    |(Real.exp Ep + Real.exp Em) / 2 - (1 + (Tp + Tm) / 2 + (Tp ^ 2 + Tm ^ 2) / 4)|
      ≤ K ^ 3 + δ * (1 + K) := by
  have hkey : ∀ E T : ℝ, |E| ≤ K → |T| ≤ K → |E - T| ≤ δ →
      |Real.exp E - (1 + T + T ^ 2 / 2)| ≤ K ^ 3 + δ * (1 + K) := by
    intro E T hE hT hd
    have h1 : |Real.exp E - (1 + E + E ^ 2 / 2)| ≤ |E| ^ 3 :=
      abs_exp_sub_taylor_le (le_trans hE hK)
    have h2 : |E| ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (abs_nonneg E) hE 3
    have hET : |(E + T) / 2| ≤ K := by
      rw [abs_div, abs_two]
      have h := abs_add_le E T
      linarith
    have h5 : |1 + (E + T) / 2| ≤ 1 + K := by
      have h := abs_add_le (1 : ℝ) ((E + T) / 2)
      rw [abs_one] at h
      linarith
    have h3 : (1 + E + E ^ 2 / 2) - (1 + T + T ^ 2 / 2) = (E - T) * (1 + (E + T) / 2) := by
      ring
    have h4 : |(1 + E + E ^ 2 / 2) - (1 + T + T ^ 2 / 2)| ≤ δ * (1 + K) := by
      rw [h3, abs_mul]
      exact mul_le_mul hd h5 (abs_nonneg _) (le_trans (abs_nonneg _) hd)
    have htri : |Real.exp E - (1 + T + T ^ 2 / 2)|
        ≤ |Real.exp E - (1 + E + E ^ 2 / 2)|
          + |(1 + E + E ^ 2 / 2) - (1 + T + T ^ 2 / 2)| := by
      have h := abs_add_le (Real.exp E - (1 + E + E ^ 2 / 2))
        ((1 + E + E ^ 2 / 2) - (1 + T + T ^ 2 / 2))
      have he : (Real.exp E - (1 + E + E ^ 2 / 2))
          + ((1 + E + E ^ 2 / 2) - (1 + T + T ^ 2 / 2))
          = Real.exp E - (1 + T + T ^ 2 / 2) := by ring
      rwa [he] at h
    linarith
  have hp := hkey Ep Tp hEp hTp hdp
  have hm := hkey Em Tm hEm hTm hdm
  have hid : (Real.exp Ep + Real.exp Em) / 2 - (1 + (Tp + Tm) / 2 + (Tp ^ 2 + Tm ^ 2) / 4)
      = ((Real.exp Ep - (1 + Tp + Tp ^ 2 / 2))
          + (Real.exp Em - (1 + Tm + Tm ^ 2 / 2))) / 2 := by
    ring
  rw [hid, abs_div, abs_two]
  have htri := abs_add_le (Real.exp Ep - (1 + Tp + Tp ^ 2 / 2))
    (Real.exp Em - (1 + Tm + Tm ^ 2 / 2))
  linarith

lemma integral_prod_norm_one_add_mul_rpow_eq_avg_exp (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ)
    (hw : ∀ a ∈ A, ‖w a‖ < 1) :
    (∫ z, ∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a) ∂rademacherLaw)
      = (Real.exp (2 * ∑ a ∈ A, q a * localLogAdd (w a) 1)
          + Real.exp (2 * ∑ a ∈ A, q a * localLogAdd (w a) (-1))) / 2 := by
  rw [integral_rademacherLaw_eq,
    prod_norm_one_add_mul_rpow_eq_exp A q w (by simp : ‖(1 : ℂ)‖ = 1) hw,
    prod_norm_one_add_mul_rpow_eq_exp A q w (by simp : ‖(-1 : ℂ)‖ = 1) hw, smul_eq_mul]
  ring

theorem abs_integral_prod_sub_main_term_le {A : Finset ι} {q : ι → ℝ} {w : ι → ℂ} {δ K : ℝ}
    (hw : ∀ a ∈ A, ‖w a‖ < 1) (hK : K ≤ 1)
    (hE : ∀ z : ℂ, ‖z‖ = 1 → |2 * ∑ a ∈ A, q a * localLogAdd (w a) z| ≤ K)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → |taylorExponent A q (fun a => -w a) z| ≤ K)
    (hd : ∀ z : ℂ, ‖z‖ = 1 → |(2 * ∑ a ∈ A, q a * localLogAdd (w a) z)
        - -taylorExponent A q (fun a => -w a) z| ≤ δ) :
    |(∫ z, ∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a) ∂rademacherLaw)
        - ((1 + (∑ a ∈ A, q a * ‖w a‖ ^ 2) - 2 * (∑ a ∈ A, q a * (w a).re ^ 2)
              + 2 * (∑ a ∈ A, q a * (w a).re) ^ 2)
            + (∑ a ∈ A, q a * (w a ^ 2).re) ^ 2 / 2)|
      ≤ K ^ 3 + δ * (1 + K) := by
  have h1 : ‖(1 : ℂ)‖ = 1 := by simp
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have h := abs_avg_exp_sub_taylor_le
    (Ep := 2 * ∑ a ∈ A, q a * localLogAdd (w a) 1)
    (Em := 2 * ∑ a ∈ A, q a * localLogAdd (w a) (-1))
    (Tp := -taylorExponent A q (fun a => -w a) 1)
    (Tm := -taylorExponent A q (fun a => -w a) (-1))
    (hE 1 h1) (hE (-1) hm1)
    (by rw [abs_neg]; exact hT 1 h1) (by rw [abs_neg]; exact hT (-1) hm1)
    hK (hd 1 h1) (hd (-1) hm1)
  rw [pair_main_term_eq] at h
  rw [integral_prod_norm_one_add_mul_rpow_eq_avg_exp A q w hw]
  exact h

lemma sum_re_eq_re_sum (A : Finset ι) (q : ι → ℝ) (v : ι → ℂ) :
    (∑ a ∈ A, q a * (v a).re) = (∑ a ∈ A, (q a : ℂ) * v a).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma abs_sum_pairWeight_re_sq_le {l₁ l₂ t d : ℝ} {w : Fin 3 → ℂ} (hl₁ : 0 ≤ l₁)
    (hl₂ : 0 ≤ l₂) (h0 : ‖w 0‖ ≤ t) (h1 : ‖w 1‖ ≤ t) (h2 : ‖w 2‖ ≤ t)
    (h12 : ‖w 1 - w 2‖ ≤ t * d) :
    |∑ a, pairWeight l₁ l₂ a * (w a ^ 2).re| ≤ (l₁ / 2 + l₂ / 2 * d) * 2 * t ^ 2 := by
  rw [sum_re_eq_re_sum]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  have h := norm_sum_pairWeight_pow_le hl₁ hl₂ h0 h1 h2 h12 (k := 2) (by norm_num)
  push_cast at h
  exact h

lemma abs_taylorExponent_pairWeight_neg_le {l₁ l₂ t d : ℝ} {w : Fin 3 → ℂ} {z : ℂ}
    (hz : ‖z‖ = 1) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (h0 : ‖w 0‖ ≤ t) (h1 : ‖w 1‖ ≤ t)
    (h2 : ‖w 2‖ ≤ t) (h12 : ‖w 1 - w 2‖ ≤ t * d) :
    |taylorExponent Finset.univ (pairWeight l₁ l₂) (fun a => -w a) z|
      ≤ 2 * ((l₁ / 2 + l₂ / 2 * d) * t) + (l₁ / 2 + l₂ / 2 * d) * 2 * t ^ 2 := by
  refine le_trans (abs_taylorExponent_le_moments hz) ?_
  have hn : ∀ a : Fin 3, ‖(-w a)‖ = ‖w a‖ := fun a => norm_neg _
  have hd : ‖(-w 1) - (-w 2)‖ ≤ t * d := by
    rw [neg_sub_neg, norm_sub_rev]
    exact h12
  have hk1 := norm_sum_pairWeight_pow_le (w := fun a => -w a) hl₁ hl₂
    (by rw [hn]; exact h0) (by rw [hn]; exact h1) (by rw [hn]; exact h2) hd (k := 1) le_rfl
  have hk2 := norm_sum_pairWeight_pow_le (w := fun a => -w a) hl₁ hl₂
    (by rw [hn]; exact h0) (by rw [hn]; exact h1) (by rw [hn]; exact h2) hd (k := 2)
    (by norm_num)
  push_cast at hk1 hk2
  simp only [pow_one] at hk1
  linarith

lemma taylor_crude_le_exponent_crude {M θ : ℝ} (hM0 : 0 ≤ M) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    2 * (M * θ) + M * 2 * θ ^ 2 ≤ 2 * M * (θ / (1 - θ)) := by
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  rw [show 2 * M * (θ / (1 - θ)) = 2 * M * θ / (1 - θ) by ring, le_div_iff₀ h1θ]
  nlinarith [mul_nonneg (mul_nonneg hM0 hθ0) (mul_nonneg hθ0 hθ0)]

lemma two_mul_div_one_sub_le_of_small {M θ θ₀ : ℝ} (hM0 : 0 ≤ M) (hθ0 : 0 ≤ θ)
    (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1) (hsmall : M * θ ≤ (1 - θ₀) / 8) :
    2 * M * (θ / (1 - θ)) ≤ 1 / 4 := by
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  have h1θ₀ : (0 : ℝ) < 1 - θ₀ := by linarith
  have hmono : θ / (1 - θ) ≤ θ / (1 - θ₀) := by
    rw [div_le_div_iff₀ h1θ h1θ₀]
    nlinarith
  have ha : 2 * M * (θ / (1 - θ)) ≤ 2 * M * (θ / (1 - θ₀)) :=
    mul_le_mul_of_nonneg_left hmono (by linarith)
  have hb : 2 * M * (θ / (1 - θ₀)) = 2 * (M * θ) / (1 - θ₀) := by ring
  rw [hb] at ha
  have hc : 2 * (M * θ) / (1 - θ₀) ≤ 1 / 4 := by
    rw [div_le_iff₀ h1θ₀]
    linarith
  linarith

lemma cube_absorb {M θ θ₀ V : ℝ} (hM0 : 0 ≤ M) (hθ0 : 0 ≤ θ) (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1)
    (hV : |V| ≤ M * 2 * θ ^ 2) (hsmall : M * θ ≤ (1 - θ₀) / 8) :
    (2 * M * (θ / (1 - θ))) ^ 3
        + 2 * (M * θ ^ 3 / (1 - θ)) * (1 + 2 * M * (θ / (1 - θ))) + V ^ 2 / 2
      ≤ (8 / (1 - θ₀) ^ 3 + 4 / (1 - θ₀) + 2) * ((1 + M) * θ) ^ 3 := by
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  have h1θ₀ : (0 : ℝ) < 1 - θ₀ := by linarith
  have hinv : (0 : ℝ) ≤ (1 - θ₀)⁻¹ := by positivity
  have hθ30 : (0 : ℝ) ≤ θ ^ 3 := pow_nonneg hθ0 3
  have hK4 : 2 * M * (θ / (1 - θ)) ≤ 1 / 4 :=
    two_mul_div_one_sub_le_of_small hM0 hθ0 hθθ₀ hθ₀ hsmall
  have hK0 : (0 : ℝ) ≤ 2 * M * (θ / (1 - θ)) := by positivity
  have hMcube : M ≤ (1 + M) ^ 3 := by nlinarith [mul_nonneg (mul_nonneg hM0 hM0) hM0, sq_nonneg M]
  have hMsq : M ^ 2 ≤ (1 + M) ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hM0 hM0) hM0, sq_nonneg M]
  have hmono : θ / (1 - θ) ≤ θ / (1 - θ₀) := by
    rw [div_le_div_iff₀ h1θ h1θ₀]
    nlinarith
  
  have hcube : (2 * M * (θ / (1 - θ))) ^ 3 ≤ 8 / (1 - θ₀) ^ 3 * ((1 + M) * θ) ^ 3 := by
    have hstep : 2 * M * (θ / (1 - θ)) ≤ 2 * (1 + M) * θ / (1 - θ₀) := by
      have ha : 2 * M * (θ / (1 - θ)) ≤ 2 * M * (θ / (1 - θ₀)) :=
        mul_le_mul_of_nonneg_left hmono (by linarith)
      have hb : 2 * M * (θ / (1 - θ₀)) = 2 * M * θ * (1 - θ₀)⁻¹ := by ring
      have hc : 2 * (1 + M) * θ / (1 - θ₀) = 2 * (1 + M) * θ * (1 - θ₀)⁻¹ := by ring
      have hd : 2 * M * θ ≤ 2 * (1 + M) * θ := by nlinarith
      have he := mul_le_mul_of_nonneg_right hd hinv
      rw [hb] at ha
      rw [hc]
      linarith
    have h1 := pow_le_pow_left₀ hK0 hstep 3
    have hne : (1 - θ₀) ≠ 0 := ne_of_gt h1θ₀
    have h2 : (2 * (1 + M) * θ / (1 - θ₀)) ^ 3 = 8 / (1 - θ₀) ^ 3 * ((1 + M) * θ) ^ 3 := by
      field_simp
      ring
    rw [h2] at h1
    exact h1
  
  have hδ : 2 * (M * θ ^ 3 / (1 - θ)) * (1 + 2 * M * (θ / (1 - θ)))
      ≤ 4 / (1 - θ₀) * ((1 + M) * θ) ^ 3 := by
    have hd0 : (0 : ℝ) ≤ 2 * (M * θ ^ 3 / (1 - θ)) := by positivity
    have hd1 : M * θ ^ 3 / (1 - θ) ≤ M * θ ^ 3 * (1 - θ₀)⁻¹ := by
      have h := mul_le_mul_of_nonneg_left hmono (mul_nonneg hM0 (pow_nonneg hθ0 2))
      have he : M * θ ^ 2 * (θ / (1 - θ)) = M * θ ^ 3 / (1 - θ) := by ring
      have hf : M * θ ^ 2 * (θ / (1 - θ₀)) = M * θ ^ 3 * (1 - θ₀)⁻¹ := by ring
      rw [he, hf] at h
      exact h
    have hstep : 2 * (M * θ ^ 3 / (1 - θ)) * (1 + 2 * M * (θ / (1 - θ)))
        ≤ 2 * (M * θ ^ 3 * (1 - θ₀)⁻¹) * (5 / 4) := by nlinarith
    have hnum : 2 * (M * θ ^ 3) * (5 / 4) ≤ 4 * ((1 + M) ^ 3 * θ ^ 3) := by
      nlinarith [mul_le_mul_of_nonneg_right hMcube hθ30]
    have hfin := mul_le_mul_of_nonneg_right hnum hinv
    have hg : 2 * (M * θ ^ 3 * (1 - θ₀)⁻¹) * (5 / 4) = 2 * (M * θ ^ 3) * (5 / 4) * (1 - θ₀)⁻¹ := by
      ring
    have hh : 4 * ((1 + M) ^ 3 * θ ^ 3) * (1 - θ₀)⁻¹ = 4 / (1 - θ₀) * ((1 + M) * θ) ^ 3 := by
      ring
    rw [hg] at hstep
    rw [hh] at hfin
    linarith
  
  have hVub : V ^ 2 / 2 ≤ 2 * ((1 + M) * θ) ^ 3 := by
    have hVsq : V ^ 2 ≤ (M * 2 * θ ^ 2) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg V) hV 2
      rwa [sq_abs] at h
    have h1 : (M * 2 * θ ^ 2) ^ 2 = 4 * (M ^ 2 * θ ^ 4) := by ring
    have h2 : θ ^ 4 ≤ θ ^ 3 := by nlinarith
    have h3 : M ^ 2 * θ ^ 4 ≤ (1 + M) ^ 3 * θ ^ 3 := by nlinarith [sq_nonneg M]
    have h4 : ((1 + M) * θ) ^ 3 = (1 + M) ^ 3 * θ ^ 3 := by ring
    rw [h1] at hVsq
    rw [h4]
    linarith
  have hsplit : (8 / (1 - θ₀) ^ 3 + 4 / (1 - θ₀) + 2) * ((1 + M) * θ) ^ 3
      = 8 / (1 - θ₀) ^ 3 * ((1 + M) * θ) ^ 3 + 4 / (1 - θ₀) * ((1 + M) * θ) ^ 3
        + 2 * ((1 + M) * θ) ^ 3 := by ring
  rw [hsplit]
  linarith

theorem abs_integral_prod_pairWeight_sub_main_term_le {l₁ l₂ θ θ₀ d : ℝ} {w : Fin 3 → ℂ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hd : 0 ≤ d) (hθ0 : 0 ≤ θ) (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1)
    (h0 : ‖w 0‖ ≤ θ) (h1 : ‖w 1‖ ≤ θ) (h2 : ‖w 2‖ ≤ θ) (h12 : ‖w 1 - w 2‖ ≤ θ * d)
    (hsmall : (l₁ / 2 + l₂ / 2 * d) * θ ≤ (1 - θ₀) / 8) :
    |(∫ z, ∏ a, ‖1 + z * w a‖ ^ (2 * pairWeight l₁ l₂ a) ∂rademacherLaw)
        - (1 + (∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
            - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
            + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2)|
      ≤ (8 / (1 - θ₀) ^ 3 + 4 / (1 - θ₀) + 2) * ((1 + (l₁ / 2 + l₂ / 2 * d)) * θ) ^ 3 := by
  set M : ℝ := l₁ / 2 + l₂ / 2 * d with hMdef
  have hM0 : (0 : ℝ) ≤ M := by rw [hMdef]; positivity
  have hθ1 : θ < 1 := lt_of_le_of_lt hθθ₀ hθ₀
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  set K : ℝ := 2 * M * (θ / (1 - θ)) with hKdef
  have hK4 : K ≤ 1 / 4 := two_mul_div_one_sub_le_of_small hM0 hθ0 hθθ₀ hθ₀ hsmall
  have hK1 : K ≤ 1 := by linarith
  have hwle : ∀ a ∈ (Finset.univ : Finset (Fin 3)), ‖w a‖ ≤ θ := by
    intro a _
    fin_cases a <;> assumption
  have hwlt : ∀ a ∈ (Finset.univ : Finset (Fin 3)), ‖w a‖ < 1 := by
    intro a ha
    have h := hwle a ha
    linarith
  have hEb : ∀ z : ℂ, ‖z‖ = 1 →
      |2 * ∑ a, pairWeight l₁ l₂ a * localLogAdd (w a) z| ≤ K := fun z hz =>
    abs_two_mul_sum_pairWeight_localLogAdd_le hz hl₁ hl₂ hθ1 h0 h1 h2 h12
  have hTb : ∀ z : ℂ, ‖z‖ = 1 →
      |taylorExponent Finset.univ (pairWeight l₁ l₂) (fun a => -w a) z| ≤ K := fun z hz =>
    le_trans (abs_taylorExponent_pairWeight_neg_le hz hl₁ hl₂ h0 h1 h2 h12)
      (taylor_crude_le_exponent_crude hM0 hθ0 hθ1)
  have hmom : ∀ k : ℕ, 3 ≤ k →
      ‖∑ a, (pairWeight l₁ l₂ a : ℂ) * w a ^ k‖ ≤ M * k * θ ^ k := fun k hk =>
    norm_sum_pairWeight_pow_le hl₁ hl₂ h0 h1 h2 h12 (by omega)
  set δ : ℝ := 2 * (M * θ ^ 3 / (1 - θ)) with hδdef
  have hδb : ∀ z : ℂ, ‖z‖ = 1 →
      |(2 * ∑ a, pairWeight l₁ l₂ a * localLogAdd (w a) z)
        - -taylorExponent Finset.univ (pairWeight l₁ l₂) (fun a => -w a) z| ≤ δ := fun z hz =>
    abs_two_mul_sum_localLogAdd_sub_taylorExponent_le_of_moments hz hwle hθ1 hθ0 hmom
  have h47 := abs_integral_prod_sub_main_term_le (A := (Finset.univ : Finset (Fin 3)))
    (q := pairWeight l₁ l₂) (w := w) hwlt hK1 hEb hTb hδb
  have hV := abs_sum_pairWeight_re_sq_le hl₁ hl₂ h0 h1 h2 h12
  have htri : |(∫ z, ∏ a, ‖1 + z * w a‖ ^ (2 * pairWeight l₁ l₂ a) ∂rademacherLaw)
        - (1 + (∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
            - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
            + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2)|
      ≤ (K ^ 3 + δ * (1 + K)) + (∑ a, pairWeight l₁ l₂ a * (w a ^ 2).re) ^ 2 / 2 := by
    set X := ∫ z, ∏ a, ‖1 + z * w a‖ ^ (2 * pairWeight l₁ l₂ a) ∂rademacherLaw with hX
    set Mn := 1 + (∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
      - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
      + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2 with hMn
    set V := (∑ a, pairWeight l₁ l₂ a * (w a ^ 2).re) ^ 2 / 2 with hVd
    have hh := abs_add_le (X - (Mn + V)) V
    have he : (X - (Mn + V)) + V = X - Mn := by ring
    rw [he] at hh
    have hVabs : |V| = V := abs_of_nonneg (by rw [hVd]; positivity)
    rw [hVabs] at hh
    linarith [h47]
  refine le_trans htri ?_
  exact cube_absorb hM0 hθ0 hθθ₀ hθ₀ hV hsmall

lemma abs_log_integral_prod_rademacherLaw_le_of_bound {A : Finset ι} {q : ι → ℝ} {w : ι → ℂ}
    {K : ℝ} (hw : ∀ a ∈ A, ‖w a‖ < 1)
    (hE : ∀ z : ℂ, ‖z‖ = 1 → |2 * ∑ a ∈ A, q a * localLogAdd (w a) z| ≤ K) :
    |Real.log (∫ z, ∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a) ∂rademacherLaw)| ≤ K := by
  have h1 : ‖(1 : ℂ)‖ = 1 := by simp
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have havg := integral_prod_norm_one_add_mul_rpow_eq_avg_exp A q w hw
  have hp := abs_le.1 (hE 1 h1)
  have hm := abs_le.1 (hE (-1) hm1)
  have hub : (∫ z, ∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a) ∂rademacherLaw) ≤ Real.exp K := by
    rw [havg]
    have ha := Real.exp_le_exp.2 hp.2
    have hb := Real.exp_le_exp.2 hm.2
    linarith
  have hlb : Real.exp (-K)
      ≤ (∫ z, ∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a) ∂rademacherLaw) := by
    rw [havg]
    have ha := Real.exp_le_exp.2 hp.1
    have hb := Real.exp_le_exp.2 hm.1
    linarith
  have hpos : (0 : ℝ) < ∫ z, ∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a) ∂rademacherLaw :=
    lt_of_lt_of_le (Real.exp_pos _) hlb
  rw [abs_le]
  constructor
  · have h := Real.log_le_log (Real.exp_pos (-K)) hlb
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log hpos hub
    rwa [Real.log_exp] at h

lemma abs_sum_pairWeight_le {l₁ l₂ B D : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) {g : Fin 3 → ℝ}
    (h0 : |g 0| ≤ B) (h12 : |g 1 - g 2| ≤ D) :
    |∑ a, pairWeight l₁ l₂ a * g a| ≤ l₁ / 2 * B + l₂ / 2 * D := by
  rw [sum_pairWeight_mul]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ l₁ / 2),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ l₂ / 2)]
  have ha : l₁ / 2 * |g 0| ≤ l₁ / 2 * B := mul_le_mul_of_nonneg_left h0 (by linarith)
  have hb : l₂ / 2 * |g 1 - g 2| ≤ l₂ / 2 * D := mul_le_mul_of_nonneg_left h12 (by linarith)
  linarith

lemma abs_sq_sub_sq_le {u v c b : ℝ} (hc : |u - v| ≤ c) (hu : |u| ≤ b) (hv : |v| ≤ b)
    (hb : 0 ≤ b) : |u ^ 2 - v ^ 2| ≤ c * (2 * b) := by
  have he : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
  rw [he, abs_mul]
  have hsum : |u + v| ≤ 2 * b := le_trans (abs_add_le u v) (by linarith)
  have hc0 : (0 : ℝ) ≤ |u - v| := abs_nonneg _
  have hs0 : (0 : ℝ) ≤ |u + v| := abs_nonneg _
  nlinarith

lemma pair_main_term_size_absorb (M t : ℝ) :
    2 * M * t ^ 2 + 2 * (2 * M * t ^ 2) + 2 * (M * t) ^ 2 ≤ 6 * ((1 + M) * t) ^ 2 := by
  nlinarith [sq_nonneg (M * t), sq_nonneg t, sq_nonneg (2 * M * t + 3 * t), sq_nonneg t]

lemma abs_pair_main_term_le {l₁ l₂ t d : ℝ} {w : Fin 3 → ℂ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hd : 0 ≤ d) (ht0 : 0 ≤ t) (h0 : ‖w 0‖ ≤ t) (h1 : ‖w 1‖ ≤ t) (h2 : ‖w 2‖ ≤ t)
    (h12 : ‖w 1 - w 2‖ ≤ t * d) :
    |(∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2) - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
        + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2|
      ≤ 6 * ((1 + (l₁ / 2 + l₂ / 2 * d)) * t) ^ 2 := by
  have htd0 : (0 : ℝ) ≤ t * d := mul_nonneg ht0 hd
  have hM0 : (0 : ℝ) ≤ l₁ / 2 + l₂ / 2 * d := by positivity
  
  have hn0 : |‖w 0‖ ^ 2| ≤ t ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hn12 : |‖w 1‖ ^ 2 - ‖w 2‖ ^ 2| ≤ t * d * (2 * t) :=
    abs_sq_sub_sq_le (le_trans (abs_norm_sub_norm_le _ _) h12)
      (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1)
      (by rw [abs_of_nonneg (norm_nonneg _)]; exact h2) ht0
  have hA := abs_sum_pairWeight_le (l₁ := l₁) (l₂ := l₂)
    (g := fun a => ‖w a‖ ^ 2) hl₁ hl₂ hn0 hn12
  
  have hre : ∀ a : Fin 3, |(w a).re| ≤ ‖w a‖ := fun a => Complex.abs_re_le_norm _
  have hr0 : |(w 0).re ^ 2| ≤ t ^ 2 := by
    rw [abs_of_nonneg (by positivity), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (hre 0) h0) 2
  have hrsub : |(w 1).re - (w 2).re| ≤ t * d := by
    have he : (w 1).re - (w 2).re = (w 1 - w 2).re := by simp
    rw [he]
    exact le_trans (Complex.abs_re_le_norm _) h12
  have hr12 : |(w 1).re ^ 2 - (w 2).re ^ 2| ≤ t * d * (2 * t) :=
    abs_sq_sub_sq_le hrsub (le_trans (hre 1) h1) (le_trans (hre 2) h2) ht0
  have hB := abs_sum_pairWeight_le (l₁ := l₁) (l₂ := l₂)
    (g := fun a => (w a).re ^ 2) hl₁ hl₂ hr0 hr12
  
  have hC : |∑ a, pairWeight l₁ l₂ a * (w a).re| ≤ (l₁ / 2 + l₂ / 2 * d) * t := by
    rw [sum_re_eq_re_sum]
    refine le_trans (Complex.abs_re_le_norm _) ?_
    simpa using norm_sum_pairWeight_pow_le hl₁ hl₂ h0 h1 h2 h12 (k := 1) le_rfl
  
  have hAle : |∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2|
      ≤ 2 * (l₁ / 2 + l₂ / 2 * d) * t ^ 2 := by nlinarith [hA]
  have hBle : |∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2|
      ≤ 2 * (l₁ / 2 + l₂ / 2 * d) * t ^ 2 := by nlinarith [hB]
  have hCsq : (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2
      ≤ ((l₁ / 2 + l₂ / 2 * d) * t) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hC 2
    rwa [sq_abs] at h
  have hCabs : |2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2|
      ≤ 2 * ((l₁ / 2 + l₂ / 2 * d) * t) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hBabs : |2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)|
      ≤ 2 * (2 * (l₁ / 2 + l₂ / 2 * d) * t ^ 2) := by
    rw [abs_mul, abs_two]
    linarith
  have htri := abs_add_le ((∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
      - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2))
    (2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2)
  have htri2 := abs_sub (∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
    (2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2))
  refine le_trans htri ?_
  refine le_trans (add_le_add htri2 le_rfl) ?_
  refine le_trans (add_le_add (add_le_add hAle hBabs) hCabs) ?_
  exact pair_main_term_size_absorb _ _

lemma abs_integral_prod_pairWeight_sub_one_add_le {l₁ l₂ θ θ₀ d : ℝ} {w : Fin 3 → ℂ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hd : 0 ≤ d) (hθ0 : 0 ≤ θ) (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1)
    (h0 : ‖w 0‖ ≤ θ) (h1 : ‖w 1‖ ≤ θ) (h2 : ‖w 2‖ ≤ θ) (h12 : ‖w 1 - w 2‖ ≤ θ * d)
    (hsmall : (l₁ / 2 + l₂ / 2 * d) * θ ≤ (1 - θ₀) / 8) :
    |(∫ z, ∏ a, ‖1 + z * w a‖ ^ (2 * pairWeight l₁ l₂ a) ∂rademacherLaw)
        - (1 + ((∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
            - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
            + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2))|
      ≤ (8 / (1 - θ₀) ^ 3 + 4 / (1 - θ₀) + 2) * ((1 + (l₁ / 2 + l₂ / 2 * d)) * θ) ^ 3 := by
  have h := abs_integral_prod_pairWeight_sub_main_term_le hl₁ hl₂ hd hθ0 hθθ₀ hθ₀ h0 h1 h2 h12
    hsmall
  have he : (1 + (∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
      - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
      + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2)
      = 1 + ((∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
          - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
          + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2) := by ring
  rwa [he] at h

lemma crude_le_of_le_theta {M t θ₀ x : ℝ} (hM0 : 0 ≤ M) (ht0 : 0 ≤ t) (htθ : t ≤ θ₀)
    (hθ₀ : θ₀ < 1) (hMtx : M * t ≤ x) :
    2 * M * (t / (1 - t)) ≤ 2 * x / (1 - θ₀) := by
  have ht1 : t < 1 := lt_of_le_of_lt htθ hθ₀
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have h1θ₀ : (0 : ℝ) < 1 - θ₀ := by linarith
  have hmono : t / (1 - t) ≤ t / (1 - θ₀) := by
    rw [div_le_div_iff₀ h1t h1θ₀]
    nlinarith
  have ha : 2 * M * (t / (1 - t)) ≤ 2 * M * (t / (1 - θ₀)) :=
    mul_le_mul_of_nonneg_left hmono (by linarith)
  have hb : 2 * M * (t / (1 - θ₀)) = 2 * (M * t) / (1 - θ₀) := by ring
  have hc : 2 * (M * t) / (1 - θ₀) ≤ 2 * x / (1 - θ₀) := by
    rw [div_le_div_iff₀ h1θ₀ h1θ₀]
    nlinarith
  rw [hb] at ha
  linarith

lemma abs_sub_one_le_half_of_fine {I P x Cf d₀ : ℝ} (hCf0 : 0 ≤ Cf) (hx0 : 0 ≤ x)
    (hxd : x ≤ d₀) (hd₀ : d₀ ≤ 1 / 8) (hCd : Cf * d₀ ≤ 1 / 4)
    (hIP : |I - (1 + P)| ≤ Cf * x ^ 3) (hP : |P| ≤ 6 * x ^ 2) :
    |I - 1| ≤ 1 / 2 := by
  have hx2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have htri : |I - 1| ≤ Cf * x ^ 3 + 6 * x ^ 2 := by
    have he : I - 1 = (I - (1 + P)) + P := by ring
    rw [he]
    exact le_trans (abs_add_le _ _) (add_le_add hIP hP)
  have hcube : Cf * x ^ 3 ≤ 1 / 4 * x ^ 2 := by
    have h1 : Cf * x ^ 3 = Cf * x * x ^ 2 := by ring
    have h2 : Cf * x ≤ Cf * d₀ := mul_le_mul_of_nonneg_left hxd hCf0
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_trans h2 hCd) hx2
  have hxle : x ≤ 1 / 8 := le_trans hxd hd₀
  have hx2le : x ^ 2 ≤ 1 / 64 := by nlinarith
  linarith

lemma crude_dominate {x d₀ θ₀ : ℝ} (hd₀0 : 0 < d₀) (hbig : d₀ < x) (hθ₀ : θ₀ < 1) :
    2 * x / (1 - θ₀) + 6 * x ^ 2 ≤ (2 / ((1 - θ₀) * d₀ ^ 2) + 6 / d₀) * x ^ 3 := by
  have h1θ₀ : (0 : ℝ) < 1 - θ₀ := by linarith
  have hx0 : (0 : ℝ) < x := lt_trans hd₀0 hbig
  have hxx : d₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hd₀0.le hbig.le 2
  have hA : 2 * x / (1 - θ₀) ≤ 2 / ((1 - θ₀) * d₀ ^ 2) * x ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h1θ₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxx
      (by positivity : (0 : ℝ) ≤ 2 * x * (1 - θ₀))]
  have hB : 6 * x ^ 2 ≤ 6 / d₀ * x ^ 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd₀0]
    nlinarith [sq_nonneg x]
  have hsplit : (2 / ((1 - θ₀) * d₀ ^ 2) + 6 / d₀) * x ^ 3
      = 2 / ((1 - θ₀) * d₀ ^ 2) * x ^ 3 + 6 / d₀ * x ^ 3 := by ring
  rw [hsplit]
  linarith

theorem exists_abs_log_local_pair_rademacherLaw {θ₀ : ℝ} (hθ₀0 : 0 ≤ θ₀) (hθ₀ : θ₀ < 1) :
    ∃ C > 0, ∀ (l₁ l₂ t d : ℝ) (w : Fin 3 → ℂ), 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ d → 0 ≤ t → t ≤ θ₀ →
      (∀ a, ‖w a‖ ≤ t) → ‖w 1 - w 2‖ ≤ t * d →
        |Real.log (∫ z, ∏ a, ‖1 + z * w a‖ ^ (2 * pairWeight l₁ l₂ a) ∂rademacherLaw)
            - ((∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
                - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
                + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2)|
          ≤ C * ((1 + (l₁ / 2 + l₂ / 2 * d)) * t) ^ 3 := by
  have h1θ₀ : (0 : ℝ) < 1 - θ₀ := by linarith
  obtain ⟨Cf, hCfdef⟩ : ∃ Cf : ℝ, Cf = 8 / (1 - θ₀) ^ 3 + 4 / (1 - θ₀) + 2 := ⟨_, rfl⟩
  have hCf0 : (0 : ℝ) < Cf := by rw [hCfdef]; positivity
  obtain ⟨d₀, hd₀def⟩ : ∃ d₀ : ℝ, d₀ = min ((1 - θ₀) / 8) (1 / (4 * (Cf + 1))) := ⟨_, rfl⟩
  have hd₀0 : (0 : ℝ) < d₀ := by
    rw [hd₀def]
    exact lt_min (by positivity) (by positivity)
  have hd₀8 : d₀ ≤ (1 - θ₀) / 8 := by rw [hd₀def]; exact min_le_left _ _
  have hd₀le : d₀ ≤ 1 / 8 := le_trans hd₀8 (by linarith)
  have hCd₀ : Cf * d₀ ≤ 1 / 4 := by
    have hd₀C : d₀ ≤ 1 / (4 * (Cf + 1)) := by rw [hd₀def]; exact min_le_right _ _
    have h1 : Cf * d₀ ≤ Cf * (1 / (4 * (Cf + 1))) := mul_le_mul_of_nonneg_left hd₀C hCf0.le
    have h2 : Cf * (1 / (4 * (Cf + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  obtain ⟨Ctail, hCtail⟩ : ∃ Ctail : ℝ, Ctail = 2 / ((1 - θ₀) * d₀ ^ 2) + 6 / d₀ := ⟨_, rfl⟩
  have hCtail0 : (0 : ℝ) ≤ Ctail := by rw [hCtail]; positivity
  refine ⟨2 * (6 + Cf) ^ 2 + Cf + Ctail, by positivity, ?_⟩
  intro l₁ l₂ t d w hl₁ hl₂ hd0 ht0 htθ hw h12
  have ht1 : t < 1 := lt_of_le_of_lt htθ hθ₀
  have hM0 : (0 : ℝ) ≤ l₁ / 2 + l₂ / 2 * d := by positivity
  have hx0 : (0 : ℝ) ≤ (1 + (l₁ / 2 + l₂ / 2 * d)) * t := by positivity
  have hMtx : (l₁ / 2 + l₂ / 2 * d) * t ≤ (1 + (l₁ / 2 + l₂ / 2 * d)) * t := by nlinarith
  have hwlt : ∀ a ∈ (Finset.univ : Finset (Fin 3)), ‖w a‖ < 1 := fun a _ =>
    lt_of_le_of_lt (hw a) ht1
  have hcrude0 : |Real.log (∫ z, ∏ a, ‖1 + z * w a‖ ^ (2 * pairWeight l₁ l₂ a)
      ∂rademacherLaw)| ≤ 2 * (l₁ / 2 + l₂ / 2 * d) * (t / (1 - t)) :=
    abs_log_integral_prod_rademacherLaw_le_of_bound hwlt fun z hz =>
      abs_two_mul_sum_pairWeight_localLogAdd_le hz hl₁ hl₂ ht1 (hw 0) (hw 1) (hw 2) h12
  have hP := abs_pair_main_term_le hl₁ hl₂ hd0 ht0 (hw 0) (hw 1) (hw 2) h12
  rcases le_or_gt ((1 + (l₁ / 2 + l₂ / 2 * d)) * t) d₀ with hfine | hbig
  · have hsmall : (l₁ / 2 + l₂ / 2 * d) * t ≤ (1 - θ₀) / 8 :=
      le_trans hMtx (le_trans hfine hd₀8)
    have hIP := abs_integral_prod_pairWeight_sub_one_add_le hl₁ hl₂ hd0 ht0 htθ hθ₀
      (hw 0) (hw 1) (hw 2) h12 hsmall
    rw [← hCfdef] at hIP
    have hhalf := abs_sub_one_le_half_of_fine hCf0.le hx0 hfine hd₀le hCd₀ hIP hP
    have hx1 : (1 + (l₁ / 2 + l₂ / 2 * d)) * t ≤ 1 := by
      linarith [le_trans hfine hd₀le]
    refine le_trans (abs_log_sub_poly_le hx0 hx1 hCf0.le hIP hP hhalf) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hsplit := abs_sub (Real.log (∫ z, ∏ a,
      ‖1 + z * w a‖ ^ (2 * pairWeight l₁ l₂ a) ∂rademacherLaw))
      ((∑ a, pairWeight l₁ l₂ a * ‖w a‖ ^ 2)
        - 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re ^ 2)
        + 2 * (∑ a, pairWeight l₁ l₂ a * (w a).re) ^ 2)
    have hcr := crude_le_of_le_theta hM0 ht0 htθ hθ₀ hMtx
    have hdom := crude_dominate hd₀0 hbig hθ₀
    rw [← hCtail] at hdom
    have hfin : Ctail * ((1 + (l₁ / 2 + l₂ / 2 * d)) * t) ^ 3
        ≤ (2 * (6 + Cf) ^ 2 + Cf + Ctail) * ((1 + (l₁ / 2 + l₂ / 2 * d)) * t) ^ 3 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (6 + Cf), hCf0.le]) (by positivity)
    linarith

lemma integral_prod_norm_one_add_mul_rpow_pos {A : Finset ι} {q : ι → ℝ} {w : ι → ℂ}
    (hw : ∀ a ∈ A, ‖w a‖ < 1) :
    0 < ∫ z, ∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a) ∂rademacherLaw := by
  rw [integral_prod_norm_one_add_mul_rpow_eq_avg_exp A q w hw]
  positivity

lemma pair_bracket_le_rpow {p : ℝ} (hp1 : 1 ≤ p) {l₁ l₂ Λ σ σ₁ δ K D : ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hD : 0 ≤ D) (hδ0 : 0 < δ) (hK0 : 0 < K)
    (hl₁Λ : l₁ ≤ Λ) (hl₂Λ : l₂ * D ≤ Λ) (hK : 1 + Λ / 2 + Λ / 2 / δ ≤ K)
    (hσ₁ : σ₁ ≤ σ - δ) :
    (1 + (l₁ / 2 + l₂ / 2 * (D * Real.log p))) * p ^ (-σ) ≤ K * p ^ (-σ₁) := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  have hrw : (1 + (l₁ / 2 + l₂ / 2 * (D * Real.log p)))
      = (1 + l₁ / 2) + l₂ * D / 2 * Real.log p := by ring
  rw [hrw]
  refine le_trans (add_mul_log_mul_rpow_neg_le hp1 (by linarith) (by positivity) hδ0) ?_
  have hcoeff : (1 + l₁ / 2) + l₂ * D / 2 / δ ≤ K := by
    have hb : l₂ * D / 2 / δ ≤ Λ / 2 / δ := by
      rw [div_le_div_iff_of_pos_right hδ0]
      linarith
    linarith
  have hexp : p ^ (-(σ - δ)) ≤ p ^ (-σ₁) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hpos1 : (0 : ℝ) ≤ p ^ (-(σ - δ)) := Real.rpow_nonneg hp0.le _
  calc ((1 + l₁ / 2) + l₂ * D / 2 / δ) * p ^ (-(σ - δ))
      ≤ K * p ^ (-(σ - δ)) := mul_le_mul_of_nonneg_right hcoeff hpos1
    _ ≤ K * p ^ (-σ₁) := mul_le_mul_of_nonneg_left hexp hK0.le

lemma rpow_neg_cube_eq {p σ₁ : ℝ} (hp0 : 0 < p) : (p ^ (-σ₁)) ^ 3 = p ^ (-3 * σ₁) := by
  rw [← Real.rpow_natCast (p ^ (-σ₁)) 3, ← Real.rpow_mul hp0.le]
  congr 1
  push_cast
  ring

theorem exists_prime_sum_bound_pair_family_rademacherLaw {σ₀ Λ : ℝ} (hσ₀ : 1 / 3 < σ₀)
    (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∀ (l₁ l₂ σ D : ℝ) (s : Fin 3 → ℂ) (y₀ y : ℕ), 0 ≤ l₁ → 0 ≤ l₂ → σ₀ ≤ σ → l₁ ≤ Λ →
      0 ≤ D → (∀ a, (s a).re = σ) → |(s 1).im - (s 2).im| ≤ D → l₂ * D ≤ Λ →
        |Real.log (∏ p ∈ primesIco y₀ y, ∫ z, ∏ a,
              ‖1 + z * (p : ℂ) ^ (-s a)‖ ^ (2 * pairWeight l₁ l₂ a)
              ∂rademacherLaw)
            - ∑ p ∈ primesIco y₀ y,
                ((∑ a, pairWeight l₁ l₂ a * ‖(p : ℂ) ^ (-s a)‖ ^ 2)
                  - 2 * (∑ a, pairWeight l₁ l₂ a * ((p : ℂ) ^ (-s a)).re ^ 2)
                  + 2 * (∑ a, pairWeight l₁ l₂ a * ((p : ℂ) ^ (-s a)).re) ^ 2)|
          ≤ C := by
  have hθ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_nonneg (by norm_num) _
  have hθ : (2 : ℝ) ^ (-σ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨C₁, hC₁, hloc⟩ := exists_abs_log_local_pair_rademacherLaw hθ0 hθ
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (σ₀ - 1 / 3) / 2 := ⟨_, rfl⟩
  have hδ0 : (0 : ℝ) < δ := by rw [hδdef]; linarith
  obtain ⟨σ₁, hσ₁def⟩ : ∃ σ₁ : ℝ, σ₁ = (σ₀ + 1 / 3) / 2 := ⟨_, rfl⟩
  have hσ₁1 : 1 / 3 < σ₁ := by rw [hσ₁def]; linarith
  have hσ₁δ : σ₀ - δ = σ₁ := by rw [hδdef, hσ₁def]; ring
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 1 + Λ / 2 + Λ / 2 / δ := ⟨_, rfl⟩
  have hK0 : (0 : ℝ) < K := by rw [hKdef]; positivity
  have hT0 : (0 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 * σ₁) :=
    tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine ⟨C₁ * K ^ 3 * (∑' n : ℕ, (n : ℝ) ^ (-3 * σ₁)) + 1, by positivity, ?_⟩
  intro l₁ l₂ σ D s y₀ y hl₁ hl₂ hσ hl₁Λ hD0 hre him hl₂Λ
  have hnorm : ∀ p ∈ primesIco y₀ y, ∀ a : Fin 3,
      ‖((p : ℂ)) ^ (-s a)‖ = (p : ℝ) ^ (-σ) := by
    intro p hp a
    rw [Complex.norm_natCast_cpow_of_pos (prime_of_mem_primesIco hp).pos,
      Complex.neg_re, hre a]
  have hle : ∀ p ∈ primesIco y₀ y, (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ₀) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (prime_of_mem_primesIco hp).two_le
    calc (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hincr : ∀ p ∈ primesIco y₀ y,
      ‖(p : ℂ) ^ (-s 1) - (p : ℂ) ^ (-s 2)‖
        ≤ (p : ℝ) ^ (-σ) * (D * Real.log p) := by
    intro p hp
    have hpp := prime_of_mem_primesIco hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
    have hlogp : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
    have hrp : (0 : ℝ) ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
    have h := norm_natCast_cpow_neg_sub_le hpp.pos
      (s₁ := s 1) (s₂ := s 2) (σ := σ)
      (hre 1) (hre 2)
    exact le_trans h (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right him hlogp) hrp)
  have hpos : ∀ p ∈ primesIco y₀ y, 0 < ∫ z, ∏ a,
      ‖1 + z * (p : ℂ) ^ (-s a)‖ ^ (2 * pairWeight l₁ l₂ a)
      ∂rademacherLaw := by
    intro p hp
    refine integral_prod_norm_one_add_mul_rpow_pos fun a _ => ?_
    rw [hnorm p hp a]
    exact lt_of_le_of_lt (hle p hp) hθ
  have hterm : ∀ p ∈ primesIco y₀ y,
      |Real.log (∫ z, ∏ a,
            ‖1 + z * (p : ℂ) ^ (-s a)‖ ^ (2 * pairWeight l₁ l₂ a)
            ∂rademacherLaw)
          - ((∑ a, pairWeight l₁ l₂ a * ‖(p : ℂ) ^ (-s a)‖ ^ 2)
              - 2 * (∑ a, pairWeight l₁ l₂ a
                  * ((p : ℂ) ^ (-s a)).re ^ 2)
              + 2 * (∑ a, pairWeight l₁ l₂ a
                  * ((p : ℂ) ^ (-s a)).re) ^ 2)|
        ≤ C₁ * K ^ 3 * (p : ℝ) ^ (-3 * σ₁) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (prime_of_mem_primesIco hp).one_lt.le
    have hp0 : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp1
    have ht0 : (0 : ℝ) ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg hp0.le _
    have hlog0 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg hp1
    have h := hloc l₁ l₂ ((p : ℝ) ^ (-σ)) (D * Real.log p)
      (fun a => (p : ℂ) ^ (-s a)) hl₁ hl₂ (mul_nonneg hD0 hlog0) ht0
      (hle p hp) (fun a => le_of_eq (hnorm p hp a)) (hincr p hp)
    refine le_trans h ?_
    have hxK : (1 + (l₁ / 2 + l₂ / 2 * (D * Real.log p))) * (p : ℝ) ^ (-σ)
        ≤ K * (p : ℝ) ^ (-σ₁) :=
      pair_bracket_le_rpow hp1 hl₁ hl₂ hD0 hδ0 hK0 hl₁Λ hl₂Λ (le_of_eq hKdef.symm)
        (by rw [← hσ₁δ]; linarith)
    have hx0 : (0 : ℝ) ≤ (1 + (l₁ / 2 + l₂ / 2 * (D * Real.log p)))
        * (p : ℝ) ^ (-σ) := by positivity
    have hcubed := pow_le_pow_left₀ hx0 hxK 3
    have hRHS : (K * (p : ℝ) ^ (-σ₁)) ^ 3 = K ^ 3 * (p : ℝ) ^ (-3 * σ₁) := by
      rw [mul_pow, rpow_neg_cube_eq hp0]
    calc C₁ * ((1 + (l₁ / 2 + l₂ / 2 * (D * Real.log p))) * (p : ℝ) ^ (-σ)) ^ 3
        ≤ C₁ * (K * (p : ℝ) ^ (-σ₁)) ^ 3 := mul_le_mul_of_nonneg_left hcubed hC₁.le
      _ = C₁ * K ^ 3 * (p : ℝ) ^ (-3 * σ₁) := by rw [hRHS]; ring
  have hmain := abs_log_prod_sub_sum_le hpos hterm
  refine le_trans hmain ?_
  have hsum : ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-3 * σ₁)
      ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 * σ₁) := sum_primesIco_rpow_le hσ₁1 le_rfl y₀ y
  have hC0 : (0 : ℝ) ≤ C₁ * K ^ 3 := by positivity
  nlinarith

lemma IsRademacherRMF.ae_abs_log_norm_randomEulerProductIco_le {Ω : Type*}
    [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) (y₀ y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∀ᵐ ω ∂μ, |Real.log ‖randomEulerProductIco f y₀ y s ω‖|
      ≤ Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹) := by
  have hLpos : (0 : ℝ) < ∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s)‖) := by
    refine Finset.prod_pos fun p hp => ?_
    have hw := norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    linarith
  have hinv : (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹)
      = (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s)‖))⁻¹ := Finset.prod_inv_distrib _
  have hUpos : (0 : ℝ) < ∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ := by
    rw [hinv]
    exact inv_pos.2 hLpos
  have hupper : (∏ p ∈ primesIco y₀ y, (1 + ‖(p : ℂ) ^ (-s)‖))
      ≤ ∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    have hw := norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    have h0 : (0 : ℝ) ≤ ‖(p : ℂ) ^ (-s)‖ := norm_nonneg _
    rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 - ‖(p : ℂ) ^ (-s)‖)]
    nlinarith
  have hApos : (0 : ℝ) < ∏ p ∈ primesIco y₀ y, (1 + ‖(p : ℂ) ^ (-s)‖) := by
    refine Finset.prod_pos fun p hp => ?_
    positivity
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one_primesIco hX norm_le_one_rademacherLaw y₀ y] with ω hω
  have hlo := le_norm_randomEulerProductIco_sqfree y₀ y hs hω
  have hup := norm_randomEulerProductIco_sqfree_le y₀ y s hω
  have hFpos : (0 : ℝ) < ‖randomEulerProductIco
      (fun ω => squarefreeExtension fun p => X p ω) y₀ y s ω‖ := lt_of_lt_of_le hLpos hlo
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_log hLpos hlo
    have h2 : Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s)‖))
        = -Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹) := by
      rw [hinv, Real.log_inv, neg_neg]
    rw [h2] at h1
    linarith
  · exact le_trans (Real.log_le_log hFpos hup) (Real.log_le_log hApos hupper)

lemma IsRademacherRMF.prod_norm_rpow_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ)
    (A : Finset ι) (q : ι → ℝ) (s : ι → ℂ) (y₀ y : ℕ) (hs : ∀ a ∈ A, 0 < (s a).re) :
    (fun ω => ∏ a ∈ A, ‖randomEulerProductIco f y₀ y (s a) ω‖ ^ (2 * q a))
      =ᵐ[μ] fun ω => Real.exp
        (∑ a ∈ A, 2 * q a * Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖) := by
  have hall : ∀ᵐ ω ∂μ, ∀ a ∈ A, randomEulerProductIco f y₀ y (s a) ω ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro a ha
    exact hf.ae_randomEulerProductIco_ne_zero y₀ y (hs a ha)
  filter_upwards [hall] with ω hω
  exact prod_rpow_eq_exp_sum fun a ha => norm_pos_iff.2 (hω a ha)

lemma IsRademacherRMF.integrable_prod_norm_rpow {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ)
    (A : Finset ι) (q : ι → ℝ) (s : ι → ℂ) (y₀ y : ℕ) {Q : ℝ}
    (hq : ∀ a ∈ A, |q a| ≤ Q) (hQ0 : 0 ≤ Q) (hs : ∀ a ∈ A, 0 < (s a).re) :
    Integrable (fun ω => ∏ a ∈ A, ‖randomEulerProductIco f y₀ y (s a) ω‖ ^ (2 * q a)) μ := by
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable
      (fun ω => ∏ a ∈ A, ‖randomEulerProductIco f y₀ y (s a) ω‖ ^ (2 * q a)) μ := by
    refine AEStronglyMeasurable.congr ?_ (hf.prod_norm_rpow_ae_eq A q s y₀ y hs).symm
    have hsum : AEMeasurable
        (fun ω => ∑ a ∈ A, 2 * q a * Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖) μ := by
      have hone : ∀ a ∈ A, AEMeasurable
          (fun ω => 2 * q a * Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖) μ := by
        intro a _
        exact (Real.measurable_log.comp_aemeasurable
          ((hf.aemeasurable_randomEulerProductIco y₀ y (s a)).norm)).const_mul (2 * q a)
      have h := Finset.aemeasurable_sum (μ := μ) A hone
      refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp
    exact (Real.measurable_exp.comp_aemeasurable hsum).aestronglyMeasurable
  have hall : ∀ᵐ ω ∂μ, ∀ a ∈ A, |Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖|
      ≤ Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s a)‖)⁻¹) := by
    rw [Filter.eventually_all_finset]
    intro a ha
    exact hf.ae_abs_log_norm_randomEulerProductIco_le y₀ y (hs a ha)
  refine (memLp_top_of_bound hmeas
    (Real.exp (2 * Q * ∑ a ∈ A,
      Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s a)‖)⁻¹))) ?_).integrable le_top
  filter_upwards [hall, hf.prod_norm_rpow_ae_eq A q s y₀ y hs] with ω h1 h2
  rw [Real.norm_eq_abs, h2, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have hL := h1 a ha
  have hM0 : (0 : ℝ)
      ≤ Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s a)‖)⁻¹) :=
    le_trans (abs_nonneg _) hL
  have hqa := hq a ha
  have h3 : q a * Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖
      ≤ Q * Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s a)‖)⁻¹) := by
    have h4 : q a * Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖
        ≤ |q a| * |Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖| := by
      calc q a * Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖
          ≤ |q a * Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖| := le_abs_self _
        _ = |q a| * |Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖| := abs_mul _ _
    have h5 : |q a| * |Real.log ‖randomEulerProductIco f y₀ y (s a) ω‖|
        ≤ Q * Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖(p : ℂ) ^ (-s a)‖)⁻¹) :=
      mul_le_mul hqa hL (abs_nonneg _) hQ0
    linarith
  linarith

noncomputable def pairAbscissaAt (σ h₀ h₁ h₂ : ℝ) : Fin 3 → ℂ :=
  ![(σ : ℂ) + (h₀ : ℂ) * Complex.I, (σ : ℂ) + (h₁ : ℂ) * Complex.I,
    (σ : ℂ) + (h₂ : ℂ) * Complex.I]

lemma pairAbscissaAt_re (σ h₀ h₁ h₂ : ℝ) (a : Fin 3) :
    (pairAbscissaAt σ h₀ h₁ h₂ a).re = σ := by
  fin_cases a <;> simp [pairAbscissaAt]

lemma pairAbscissaAt_im_zero (σ h₀ h₁ h₂ : ℝ) :
    (pairAbscissaAt σ h₀ h₁ h₂ 0).im = h₀ := by
  simp [pairAbscissaAt]

lemma pairAbscissaAt_im_one (σ h₀ h₁ h₂ : ℝ) :
    (pairAbscissaAt σ h₀ h₁ h₂ 1).im = h₁ := by
  simp [pairAbscissaAt]

lemma pairAbscissaAt_im_two (σ h₀ h₁ h₂ : ℝ) :
    (pairAbscissaAt σ h₀ h₁ h₂ 2).im = h₂ := by
  simp [pairAbscissaAt]

lemma pair_local_poly_eq_at {p : ℕ} (hp : p.Prime) (l₁ l₂ σ h₀ h₁ h₂ : ℝ) :
    ((∑ a, pairWeight l₁ l₂ a * ‖(p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)‖ ^ 2)
        - 2 * (∑ a, pairWeight l₁ l₂ a
            * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re ^ 2)
        + 2 * (∑ a, pairWeight l₁ l₂ a
            * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re) ^ 2)
      = (p : ℝ) ^ (-2 * σ)
        * (2 * (l₁ / 2 * Real.cos (h₀ * Real.log p)
              + l₂ / 2 * (Real.cos (h₁ * Real.log p) - Real.cos (h₂ * Real.log p))) ^ 2
            - (l₁ / 2 * Real.cos (2 * (h₀ * Real.log p))
                + l₂ / 2 * (Real.cos (2 * (h₁ * Real.log p))
                    - Real.cos (2 * (h₂ * Real.log p))))) := by
  rw [local_poly_multi_eq hp Finset.univ (pairWeight l₁ l₂) (pairAbscissaAt σ h₀ h₁ h₂)
    (fun a _ => pairAbscissaAt_re σ h₀ h₁ h₂ a)]
  apply congrArg (fun u : ℝ => (p : ℝ) ^ (-2 * σ) * u)
  rw [sum_pairWeight_mul, sum_pairWeight_mul, pairAbscissaAt_im_zero, pairAbscissaAt_im_one,
    pairAbscissaAt_im_two]

lemma base_sq_absorb {A c : ℝ} (hA : 0 ≤ A) (hc : c ^ 2 ≤ 1) :
    2 * A * (A - 1) * c ^ 2 ≤ 2 * A ^ 2 := by
  nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hc), mul_nonneg hA (sq_nonneg c)]

lemma sq_le_two_mul_of_abs_le {d T : ℝ} (h2 : |d| ≤ 2) (hT : |d| ≤ T) : d ^ 2 ≤ 2 * T := by
  nlinarith [sq_abs d, abs_nonneg d, mul_le_mul_of_nonneg_right h2 (abs_nonneg d)]

lemma pair_trig_at_le {A B c₀ d E T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc₀ : |c₀| ≤ 1)
    (hd2 : |d| ≤ 2) (hdT : |d| ≤ T) (hE : |E| ≤ 2 * T) (hT : 0 ≤ T) :
    2 * (A * c₀ + B * d) ^ 2 - (A * (2 * c₀ ^ 2 - 1) + B * E)
      ≤ 2 * A ^ 2 + A + (4 * B + 4 * A * B + 4 * B ^ 2) * T := by
  have hc₀sq : c₀ ^ 2 ≤ 1 := by
    have h := abs_le.1 hc₀
    nlinarith [h.1, h.2]
  have hcd : c₀ * d ≤ T := by
    have h : |c₀ * d| ≤ 1 * T := by
      rw [abs_mul]
      exact mul_le_mul hc₀ hdT (abs_nonneg d) zero_le_one
    rw [one_mul] at h
    exact le_trans (le_abs_self _) h
  have h1 : 2 * A * (A - 1) * c₀ ^ 2 ≤ 2 * A ^ 2 := base_sq_absorb hA hc₀sq
  have hAB : (0 : ℝ) ≤ 4 * A * B := mul_nonneg (mul_nonneg (by norm_num) hA) hB
  have h2 : 4 * A * B * (c₀ * d) ≤ 4 * A * B * T := mul_le_mul_of_nonneg_left hcd hAB
  have h3 : 2 * B ^ 2 * d ^ 2 ≤ 2 * B ^ 2 * (2 * T) :=
    mul_le_mul_of_nonneg_left (sq_le_two_mul_of_abs_le hd2 hdT) (by positivity)
  have h4 : B * -E ≤ B * (2 * T) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hE).1]) hB
  nlinarith [h1, h2, h3, h4, mul_nonneg hB hT]

lemma pair_main_term_pairAbscissaAt_le {p : ℕ} (hp : p.Prime) {l₁ l₂ σ h₀ h₁ h₂ : ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    ((∑ a, pairWeight l₁ l₂ a * ‖(p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)‖ ^ 2)
        - 2 * (∑ a, pairWeight l₁ l₂ a
            * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re ^ 2)
        + 2 * (∑ a, pairWeight l₁ l₂ a
            * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re) ^ 2)
      ≤ (l₁ ^ 2 / 2 + l₁ / 2) * (p : ℝ) ^ (-2 * σ)
        + (2 * l₂ + l₁ * l₂ + l₂ ^ 2) * |h₁ - h₂|
          * ((p : ℝ) ^ (-2 * σ) * Real.log p) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpR : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp1
  have hlog0 : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hpow : (0 : ℝ) ≤ (p : ℝ) ^ (-2 * σ) := Real.rpow_nonneg hpR.le _
  have hT : (0 : ℝ) ≤ |h₁ - h₂| * Real.log (p : ℝ) := mul_nonneg (abs_nonneg _) hlog0
  have hd2 : |Real.cos (h₁ * Real.log (p : ℝ)) - Real.cos (h₂ * Real.log (p : ℝ))| ≤ 2 :=
    le_trans (abs_sub _ _) (by
      linarith [Real.abs_cos_le_one (h₁ * Real.log (p : ℝ)),
        Real.abs_cos_le_one (h₂ * Real.log (p : ℝ))])
  have hdT : |Real.cos (h₁ * Real.log (p : ℝ)) - Real.cos (h₂ * Real.log (p : ℝ))|
      ≤ |h₁ - h₂| * Real.log (p : ℝ) := by
    refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
    rw [show h₁ * Real.log (p : ℝ) - h₂ * Real.log (p : ℝ) = (h₁ - h₂) * Real.log (p : ℝ) by
      ring, abs_mul, abs_of_nonneg hlog0]
  have hE : |Real.cos (2 * (h₁ * Real.log (p : ℝ))) - Real.cos (2 * (h₂ * Real.log (p : ℝ)))|
      ≤ 2 * (|h₁ - h₂| * Real.log (p : ℝ)) := by
    refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
    rw [show 2 * (h₁ * Real.log (p : ℝ)) - 2 * (h₂ * Real.log (p : ℝ))
        = (h₁ - h₂) * (2 * Real.log (p : ℝ)) by ring, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log (p : ℝ))]
    exact le_of_eq (by ring)
  rw [pair_local_poly_eq_at hp l₁ l₂ σ h₀ h₁ h₂, Real.cos_two_mul (h₀ * Real.log (p : ℝ))]
  have hkey := pair_trig_at_le (A := l₁ / 2) (B := l₂ / 2)
    (c₀ := Real.cos (h₀ * Real.log (p : ℝ)))
    (d := Real.cos (h₁ * Real.log (p : ℝ)) - Real.cos (h₂ * Real.log (p : ℝ)))
    (E := Real.cos (2 * (h₁ * Real.log (p : ℝ))) - Real.cos (2 * (h₂ * Real.log (p : ℝ))))
    (T := |h₁ - h₂| * Real.log (p : ℝ)) (by linarith) (by linarith)
    (Real.abs_cos_le_one _) hd2 hdT hE hT
  nlinarith [mul_le_mul_of_nonneg_left hkey hpow]

theorem sum_pair_main_term_pairAbscissaAt_le {l₁ l₂ σ h₀ h₁ h₂ : ℝ} (hl₁ : 0 ≤ l₁)
    (hl₂ : 0 ≤ l₂) (y₀ y : ℕ) :
    (∑ p ∈ primesIco y₀ y,
        ((∑ a, pairWeight l₁ l₂ a * ‖(p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)‖ ^ 2)
          - 2 * (∑ a, pairWeight l₁ l₂ a
              * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re ^ 2)
          + 2 * (∑ a, pairWeight l₁ l₂ a
              * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re) ^ 2))
      ≤ (l₁ ^ 2 / 2 + l₁ / 2) * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
        + (2 * l₂ + l₁ * l₂ + l₂ ^ 2) * |h₁ - h₂|
          * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) := by
  refine le_trans (Finset.sum_le_sum fun p hp =>
    pair_main_term_pairAbscissaAt_le (prime_of_mem_primesIco hp) hl₁ hl₂) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem IsRademacherRMF.integral_prod_norm_randomEulerProductIco_rpow_pair_at {Ω : Type*}
    [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ)
    (l₁ l₂ σ h₀ h₁ h₂ : ℝ) (hσ : 0 < σ) :
    (∫ ω, ∏ a, ‖randomEulerProductIco f y₀ y₁ (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
        ^ (2 * pairWeight l₁ l₂ a) ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ∏ a, ‖1 + z * (p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)‖
            ^ (2 * pairWeight l₁ l₂ a) ∂rademacherLaw :=
  hf.integral_prod_norm_randomEulerProductIco_rpow y₀ y₁ Finset.univ
    (fun a _ => by rw [pairAbscissaAt_re]; exact hσ)

theorem exists_pair_prime_sum_bound_at_rademacherLaw {σ₀ Λ : ℝ} (hσ₀ : 1 / 3 < σ₀)
    (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∀ (l₁ l₂ σ h₀ h₁ h₂ : ℝ) (y₀ y : ℕ), 0 ≤ l₁ → 0 ≤ l₂ → σ₀ ≤ σ → l₁ ≤ Λ →
      l₂ * |h₁ - h₂| ≤ Λ →
        |Real.log (∏ p ∈ primesIco y₀ y, ∫ z, ∏ a,
              ‖1 + z * (p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)‖ ^ (2 * pairWeight l₁ l₂ a)
              ∂rademacherLaw)
            - ∑ p ∈ primesIco y₀ y,
                ((∑ a, pairWeight l₁ l₂ a * ‖(p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)‖ ^ 2)
                  - 2 * (∑ a, pairWeight l₁ l₂ a
                      * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re ^ 2)
                  + 2 * (∑ a, pairWeight l₁ l₂ a
                      * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re) ^ 2)|
          ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_prime_sum_bound_pair_family_rademacherLaw hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro l₁ l₂ σ h₀ h₁ h₂ y₀ y hl₁ hl₂ hσ hl₁Λ hl₂Λ
  exact h l₁ l₂ σ (|h₁ - h₂|) (pairAbscissaAt σ h₀ h₁ h₂) y₀ y hl₁ hl₂ hσ hl₁Λ
    (abs_nonneg _) (pairAbscissaAt_re σ h₀ h₁ h₂)
    (le_of_eq (by rw [pairAbscissaAt_im_one, pairAbscissaAt_im_two])) hl₂Λ

theorem IsRademacherRMF.exists_log_joint_moment_pair_le_at {Ω : Type*} [MeasurableSpace Ω]
    {σ₀ Λ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (l₁ l₂ σ h₀ h₁ h₂ : ℝ) (y₀ y : ℕ), 0 ≤ l₁ → 0 ≤ l₂ → σ₀ ≤ σ → l₁ ≤ Λ →
        l₂ * |h₁ - h₂| ≤ Λ →
          Real.log (∫ ω, ∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
                ^ (2 * pairWeight l₁ l₂ a) ∂μ)
            ≤ (l₁ ^ 2 / 2 + l₁ / 2) * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
              + (2 * l₂ + l₁ * l₂ + l₂ ^ 2) * |h₁ - h₂|
                * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p)
              + C := by
  obtain ⟨C, hC, hbound⟩ := exists_pair_prime_sum_bound_at_rademacherLaw (σ₀ := σ₀) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf l₁ l₂ σ h₀ h₁ h₂ y₀ y hl₁ hl₂ hσ hl₁Λ hl₂Λ
  rw [hf.integral_prod_norm_randomEulerProductIco_rpow_pair_at y₀ y l₁ l₂ σ h₀ h₁ h₂
    (by linarith)]
  have h1 := abs_le.1 (hbound l₁ l₂ σ h₀ h₁ h₂ y₀ y hl₁ hl₂ hσ hl₁Λ hl₂Λ)
  have h2 := sum_pair_main_term_pairAbscissaAt_le (l₁ := l₁) (l₂ := l₂) (σ := σ)
    (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) hl₁ hl₂ y₀ y
  linarith [h1.2]

theorem IsRademacherRMF.integral_prod_norm_pair_pos_at {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ) {σ₀ : ℝ}
    (hσ₀ : 1 / 3 < σ₀) (l₁ l₂ σ h₀ h₁ h₂ : ℝ) (y₀ y : ℕ) (hσ : σ₀ ≤ σ) :
    (0 : ℝ) < ∫ ω, ∏ a,
      ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖ ^ (2 * pairWeight l₁ l₂ a)
        ∂μ := by
  rw [hf.integral_prod_norm_randomEulerProductIco_rpow_pair_at y₀ y l₁ l₂ σ h₀ h₁ h₂
    (by linarith)]
  refine Finset.prod_pos fun p hp => ?_
  have hpp := prime_of_mem_primesIco hp
  refine integral_prod_norm_one_add_mul_rpow_pos fun a _ => ?_
  rw [Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re, pairAbscissaAt_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)

theorem IsRademacherRMF.exists_measure_le_exp_pair_at {Ω : Type*} [MeasurableSpace Ω]
    {σ₀ Λ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (l₁ l₂ σ h₀ h₁ h₂ V₁ V₂ : ℝ) (y₀ y : ℕ) (E : Set Ω),
        0 ≤ l₁ → 0 ≤ l₂ → σ₀ ≤ σ → l₁ ≤ Λ → l₂ * |h₁ - h₂| ≤ Λ → MeasurableSet E →
        (∀ ω ∈ E, V₁ ≤ Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 0) ω‖) →
        (∀ ω ∈ E, V₂ ≤ Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 1) ω‖
            - Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 2) ω‖) →
          μ.real E ≤ Real.exp ((l₁ ^ 2 / 2 + l₁ / 2)
              * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
            + (2 * l₂ + l₁ * l₂ + l₂ ^ 2) * |h₁ - h₂|
              * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p)
            + C - (l₁ * V₁ + l₂ * V₂)) := by
  obtain ⟨C, hC, hbound⟩ :=
    IsRademacherRMF.exists_log_joint_moment_pair_le_at (Ω := Ω) (σ₀ := σ₀) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf l₁ l₂ σ h₀ h₁ h₂ V₁ V₂ y₀ y E hl₁ hl₂ hσ hl₁Λ hl₂Λ hE hE₁ hE₂
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  have hre : ∀ a ∈ (Finset.univ : Finset (Fin 3)), 0 < (pairAbscissaAt σ h₀ h₁ h₂ a).re := by
    intro a _
    rw [pairAbscissaAt_re]
    linarith
  have hq : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
      |pairWeight l₁ l₂ a| ≤ l₁ / 2 + l₂ / 2 := fun a _ => abs_pairWeight_le hl₁ hl₂ a
  have hint := hf.integrable_prod_norm_rpow Finset.univ (pairWeight l₁ l₂)
    (pairAbscissaAt σ h₀ h₁ h₂) y₀ y hq (by linarith) hre
  have hIpos := hf.integral_prod_norm_pair_pos_at hσ₀ l₁ l₂ σ h₀ h₁ h₂ y₀ y hσ
  have hW : ∀ ω ∈ E, l₁ * V₁ + l₂ * V₂
      ≤ ∑ a, 2 * pairWeight l₁ l₂ a
        * Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖ := by
    intro ω hω
    rw [sum_two_mul_pairWeight_mul]
    have hA := mul_le_mul_of_nonneg_left (hE₁ ω hω) hl₁
    have hB := mul_le_mul_of_nonneg_left (hE₂ ω hω) hl₂
    linarith
  have hge : ∀ᵐ ω ∂(μ.restrict E), Real.exp (l₁ * V₁ + l₂ * V₂)
      ≤ ∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
        ^ (2 * pairWeight l₁ l₂ a) := by
    filter_upwards [ae_restrict_of_ae (hf.prod_norm_rpow_ae_eq Finset.univ
      (pairWeight l₁ l₂) (pairAbscissaAt σ h₀ h₁ h₂) y₀ y hre), ae_restrict_mem hE] with ω h1 h2
    rw [h1]
    exact Real.exp_le_exp.2 (hW ω h2)
  have h1 : μ.real E * Real.exp (l₁ * V₁ + l₂ * V₂)
      ≤ ∫ ω in E, (∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
          ^ (2 * pairWeight l₁ l₂ a)) ∂μ := by
    have hc : (∫ _ω in E, Real.exp (l₁ * V₁ + l₂ * V₂) ∂μ)
        = μ.real E * Real.exp (l₁ * V₁ + l₂ * V₂) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hc]
    exact integral_mono_ae (integrableOn_const (by simp [measure_ne_top]))
      hint.integrableOn hge
  have h2 : (∫ ω in E, (∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
          ^ (2 * pairWeight l₁ l₂ a)) ∂μ)
      ≤ ∫ ω, ∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
          ^ (2 * pairWeight l₁ l₂ a) ∂μ := by
    refine setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω => ?_)
    exact Finset.prod_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _
  have h3 : (∫ ω, ∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
        ^ (2 * pairWeight l₁ l₂ a) ∂μ)
      ≤ Real.exp ((l₁ ^ 2 / 2 + l₁ / 2) * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
        + (2 * l₂ + l₁ * l₂ + l₂ ^ 2) * |h₁ - h₂|
          * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) + C) := by
    have h := hbound f μ hf l₁ l₂ σ h₀ h₁ h₂ y₀ y hl₁ hl₂ hσ hl₁Λ hl₂Λ
    have h4 := Real.exp_le_exp.2 h
    rwa [Real.exp_log hIpos] at h4
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  linarith

end RMF
end HarperUnit88

/- Source: RMF.Reduction.RoughLinearForm -/
section HarperUnit89
open MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

lemma compMultExtension_congr {v w : ℕ → ℂ} {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, v p = w p) :
    compMultExtension v n = compMultExtension w n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [compMultExtension]
  · rw [compMultExtension_apply_of_ne_zero v hn, compMultExtension_apply_of_ne_zero w hn]
    refine Finsupp.prod_congr fun p hp => ?_
    rw [h p (by rwa [← Nat.support_factorization])]

noncomputable def unitize (v : ℕ → ℂ) (q : ℕ) : ℂ := if ‖v q‖ = 1 then v q else 1

lemma norm_unitize (v : ℕ → ℂ) (q : ℕ) : ‖unitize v q‖ = 1 := by
  rw [unitize]
  split
  · assumption
  · simp

lemma measurable_unitize (q : ℕ) : Measurable fun v : ℕ → ℂ => unitize v q := by
  refine Measurable.ite ?_ (measurable_pi_apply q) measurable_const
  exact measurableSet_eq_fun ((measurable_pi_apply q).norm) measurable_const

lemma norm_compMultExtension_unitize {v : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) :
    ‖compMultExtension (unitize v) n‖ = 1 := by
  rw [compMultExtension_apply_of_ne_zero _ hn, Finsupp.prod]
  rw [norm_prod]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [norm_pow, norm_unitize, one_pow]

lemma squarefreeExtension_congr {v w : ℕ → ℂ} {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, v p = w p) :
    squarefreeExtension v n = squarefreeExtension w n := by
  by_cases hsf : Squarefree n
  · rw [squarefreeExtension_apply_of_squarefree v hsf,
      squarefreeExtension_apply_of_squarefree w hsf]
    exact Finset.prod_congr rfl h
  · rw [squarefreeExtension_apply_of_not_squarefree v hsf,
      squarefreeExtension_apply_of_not_squarefree w hsf]

lemma norm_squarefreeExtension_unitize_le (v : ℕ → ℂ) (n : ℕ) :
    ‖squarefreeExtension (unitize v) n‖ ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [squarefreeExtension_apply_of_squarefree _ hsf, norm_prod]
    exact le_of_eq (Finset.prod_eq_one fun p _ => norm_unitize v p)
  · rw [squarefreeExtension_apply_of_not_squarefree _ hsf, norm_zero]
    norm_num

lemma measurable_compMultExtension_unitize (k : ℕ) :
    Measurable fun v : ℕ → ℂ => compMultExtension (unitize v) k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [compMultExtension]
  · have : (fun v : ℕ → ℂ => compMultExtension (unitize v) k)
        = fun v => (k.factorization).prod fun p e => (unitize v p) ^ e := by
      funext v
      exact compMultExtension_apply_of_ne_zero _ hk
    rw [this]
    simp only [Finsupp.prod]
    exact Finset.measurable_prod _ fun p _ => (measurable_unitize p).pow_const _

lemma measurable_squarefreeExtension_unitize (k : ℕ) :
    Measurable fun v : ℕ → ℂ => squarefreeExtension (unitize v) k := by
  by_cases hsf : Squarefree k
  · have : (fun v : ℕ → ℂ => squarefreeExtension (unitize v) k)
        = fun v => ∏ p ∈ k.primeFactors, unitize v p := by
      funext v
      exact squarefreeExtension_apply_of_squarefree _ hsf
    rw [this]
    exact Finset.measurable_prod _ fun p _ => measurable_unitize p
  · have : (fun v : ℕ → ℂ => squarefreeExtension (unitize v) k) = fun _ => 0 := by
      funext v
      exact squarefreeExtension_apply_of_not_squarefree _ hsf
    rw [this]
    exact measurable_const

structure IsCoeffExtension (ext : (ℕ → ℂ) → ArithmeticFunction ℂ) : Prop where
  
  congr_primeFactors : ∀ {v w : ℕ → ℂ} {n : ℕ},
    (∀ p ∈ n.primeFactors, v p = w p) → ext v n = ext w n
  
  norm_unitize_le : ∀ (v : ℕ → ℂ) (n : ℕ), ‖ext (unitize v) n‖ ≤ 1
  
  measurable_unitize_apply : ∀ k : ℕ, Measurable fun v : ℕ → ℂ => ext (unitize v) k

lemma isCoeffExtension_compMultExtension : IsCoeffExtension compMultExtension where
  congr_primeFactors h := compMultExtension_congr h
  norm_unitize_le v n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [compMultExtension]
    · exact le_of_eq (norm_compMultExtension_unitize hn)
  measurable_unitize_apply := measurable_compMultExtension_unitize

lemma isCoeffExtension_squarefreeExtension : IsCoeffExtension squarefreeExtension where
  congr_primeFactors h := squarefreeExtension_congr h
  norm_unitize_le := norm_squarefreeExtension_unitize_le
  measurable_unitize_apply := measurable_squarefreeExtension_unitize

noncomputable def roughCoeffOf (ext : (ℕ → ℂ) → ArithmeticFunction ℂ) (x : ℝ) (v : ℕ → ℂ)
    (p : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊x / p⌋₊, ext (unitize v) k

lemma norm_roughCoeffOf_le {ext : (ℕ → ℂ) → ArithmeticFunction ℂ}
    (hext : IsCoeffExtension ext) {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 1 ≤ p) (v : ℕ → ℂ) :
    ‖roughCoeffOf ext x v p‖ ≤ (⌊x⌋₊ : ℝ) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hdiv : x / p ≤ x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ =>
    hext.norm_unitize_le v k) ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  have hmono : ⌊x / p⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hdiv
  have hcast : ((⌊x / p⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    simp only [Nat.add_sub_cancel]
    exact_mod_cast hmono
  exact hcast

lemma measurable_roughCoeffOf {ext : (ℕ → ℂ) → ArithmeticFunction ℂ}
    (hext : IsCoeffExtension ext) (x : ℝ) (p : ℕ) :
    Measurable fun v : ℕ → ℂ => roughCoeffOf ext x v p :=
  Finset.measurable_sum _ fun k _ => hext.measurable_unitize_apply k

open scoped Classical in

noncomputable def primeRestrict (S : Finset Nat.Primes) (u : S → ℂ) (q : ℕ) : ℂ :=
  if h : ∃ i : S, ((i : Nat.Primes) : ℕ) = q then u h.choose else 0

lemma primeRestrict_apply_of_mem {S : Finset Nat.Primes} {i : Nat.Primes} (hi : i ∈ S)
    (u : S → ℂ) : primeRestrict S u (i : ℕ) = u ⟨i, hi⟩ := by
  have h : ∃ j : S, ((j : Nat.Primes) : ℕ) = (i : ℕ) := ⟨⟨i, hi⟩, rfl⟩
  rw [primeRestrict, dif_pos h]
  congr 1
  have hval : ((h.choose : Nat.Primes) : ℕ) = (i : ℕ) := h.choose_spec
  exact Subtype.ext (Subtype.ext hval)

lemma primeRestrict_apply_of_notMem {S : Finset Nat.Primes} {q : ℕ}
    (hq : ∀ i : Nat.Primes, i ∈ S → (i : ℕ) ≠ q) (u : S → ℂ) :
    primeRestrict S u q = 0 := by
  rw [primeRestrict, dif_neg]
  rintro ⟨i, hi⟩
  exact hq (i : Nat.Primes) i.2 hi

lemma measurable_primeRestrict (S : Finset Nat.Primes) : Measurable (primeRestrict S) := by
  refine measurable_pi_lambda fun q => ?_
  by_cases h : ∃ i : S, ((i : Nat.Primes) : ℕ) = q
  · simp only [primeRestrict, dif_pos h]
    exact measurable_pi_apply _
  · simp only [primeRestrict, dif_neg h]
    exact measurable_const

theorem indepFun_primeRestrict {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) (S T : Finset Nat.Primes) (hST : Disjoint S T) :
    IndepFun (fun ω => primeRestrict S fun i : S => X ((i : Nat.Primes) : ℕ) ω)
      (fun ω => primeRestrict T fun i : T => X ((i : Nat.Primes) : ℕ) ω) μ := by
  have hmeas : ∀ i : Nat.Primes, Measurable (X (i : ℕ)) := fun i => hX.measurable (i : ℕ) i.2
  exact (hX.iIndep.indepFun_finset S T hST hmeas).comp (measurable_primeRestrict S)
    (measurable_primeRestrict T)

noncomputable def smallPrimes (y : ℕ) : Finset Nat.Primes :=
  (Finset.Icc 1 y).subtype fun n => Nat.Prime n

noncomputable def largePrimes (y N : ℕ) : Finset Nat.Primes :=
  (Finset.Ioc y N).subtype fun n => Nat.Prime n

lemma mem_smallPrimes {y : ℕ} {i : Nat.Primes} : i ∈ smallPrimes y ↔ (i : ℕ) ≤ y := by
  constructor
  · intro hi
    exact (Finset.mem_Icc.1 (Finset.mem_subtype.1 hi)).2
  · intro hi
    exact Finset.mem_subtype.2 (Finset.mem_Icc.2 ⟨i.2.one_lt.le, hi⟩)

lemma mem_largePrimes {y N : ℕ} {i : Nat.Primes} :
    i ∈ largePrimes y N ↔ y < (i : ℕ) ∧ (i : ℕ) ≤ N := by
  constructor
  · intro hi
    exact Finset.mem_Ioc.1 (Finset.mem_subtype.1 hi)
  · intro hi
    exact Finset.mem_subtype.2 (Finset.mem_Ioc.2 hi)

lemma disjoint_smallPrimes_largePrimes (y N : ℕ) :
    Disjoint (smallPrimes y) (largePrimes y N) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  exact absurd (mem_largePrimes.1 hi').1 (not_lt.2 (mem_smallPrimes.1 hi))

lemma ae_norm_X_eq_one {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    {p : ℕ} (hp : p.Prime) : ∀ᵐ ω ∂μ, ‖X p ω‖ = 1 := by
  have hmeasP : Measurable fun z : ℂ => ‖z‖ = 1 :=
    measurableSet_setOf.1 (measurable_norm (measurableSet_singleton 1))
  exact ((hX.hasLaw p hp).ae_iff hmeasP).2 hν

theorem ae_roughCoeffOf_eq {ext : (ℕ → ℂ) → ArithmeticFunction ℂ}
    (hext : IsCoeffExtension ext) {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    {x : ℝ} {y : ℕ} (hx : 1 ≤ x) (hxy : ⌊x⌋₊ < (y + 1) ^ 2) :
    ∀ᵐ ω ∂μ, ∀ p : ℕ, p.Prime → y < p →
      roughCoeffOf ext x (primeRestrict (smallPrimes y) fun i : smallPrimes y =>
          X ((i : Nat.Primes) : ℕ) ω) p
        = randomSum (fun ω => ext fun q => X q ω) (x / p) ω := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxlt : x < ((y : ℝ) + 1) ^ 2 := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (((y + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hxy
    push_cast at h2
    linarith
  have hall : ∀ q ∈ Finset.Icc 1 y, ∀ᵐ ω ∂μ, q.Prime → ‖X q ω‖ = 1 := by
    intro q _
    by_cases hq : q.Prime
    · filter_upwards [ae_norm_X_eq_one hX hν hq] with ω h _ using h
    · exact Filter.Eventually.of_forall fun ω h => absurd h hq
  filter_upwards [(Filter.eventually_all_finset _).2 hall] with ω hω
  intro p hp hpy
  have hpR : ((y : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast hpy
  have hp0 : (0 : ℝ) < p := by linarith [Nat.cast_nonneg (α := ℝ) y]
  
  have hk_le : ∀ k ∈ Finset.Icc 1 ⌊x / (p : ℕ)⌋₊, k ≤ y := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    have hkR : (k : ℝ) ≤ x / p := le_trans (by exact_mod_cast hk2) (Nat.floor_le (by positivity))
    rw [le_div_iff₀ hp0] at hkR
    have : (k : ℝ) < (y : ℝ) + 1 := by nlinarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  rw [roughCoeffOf, randomSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
  refine hext.congr_primeFactors fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqk : q ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
  have hqy : q ≤ y := le_trans hqk (hk_le k hk)
  have hqmem : (⟨q, hqp⟩ : Nat.Primes) ∈ smallPrimes y := mem_smallPrimes.2 hqy
  have hnorm : ‖X q ω‖ = 1 :=
    hω q (Finset.mem_Icc.2 ⟨hqp.one_lt.le, hqy⟩) hqp
  have hres : primeRestrict (smallPrimes y)
      (fun i : smallPrimes y => X ((i : Nat.Primes) : ℕ) ω) q = X q ω :=
    primeRestrict_apply_of_mem (i := (⟨q, hqp⟩ : Nat.Primes)) hqmem _
  rw [unitize, hres, if_pos hnorm]

noncomputable def largePrimeSet (y N : ℕ) : Finset ℕ := {p ∈ Finset.Ioc y N | p.Prime}

lemma mem_largePrimeSet {y N p : ℕ} : p ∈ largePrimeSet y N ↔ (y < p ∧ p ≤ N) ∧ p.Prime := by
  rw [largePrimeSet, Finset.mem_filter, Finset.mem_Ioc]

omit [MeasurableSpace Ω] in

lemma primeRestrict_largePrimes_eqOf {ext : (ℕ → ℂ) → ArithmeticFunction ℂ}
    (happ : ∀ (v : ℕ → ℂ) (p : ℕ), p.Prime → ext v p = v p)
    {X : ℕ → Ω → ℂ} (y N : ℕ) (ω : Ω) :
    (primeRestrict (largePrimes y N) fun i : largePrimes y N => X ((i : Nat.Primes) : ℕ) ω)
      = fun n => if n ∈ largePrimeSet y N then ext (fun q => X q ω) n else 0 := by
  funext n
  by_cases hn : n ∈ largePrimeSet y N
  · obtain ⟨⟨hy, hN⟩, hp⟩ := mem_largePrimeSet.1 hn
    rw [if_pos hn, happ _ _ hp]
    exact primeRestrict_apply_of_mem (i := (⟨n, hp⟩ : Nat.Primes)) (mem_largePrimes.2 ⟨hy, hN⟩) _
  · rw [if_neg hn]
    refine primeRestrict_apply_of_notMem (fun i hi hin => hn ?_) _
    obtain ⟨hy, hN⟩ := mem_largePrimes.1 hi
    exact mem_largePrimeSet.2 ⟨⟨hin ▸ hy, hin ▸ hN⟩, hin ▸ i.2⟩

theorem khintchine_roughOf {ext : (ℕ → ℂ) → ArithmeticFunction ℂ}
    (hext : IsCoeffExtension ext) {X : ℕ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℂ} (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (hf : IsOrthonormalAtPrimes (fun ω => ext fun p => X p ω) μ)
    (hmul : ∀ ω : Ω, (ext fun q => X q ω).IsMultiplicative)
    (happ : ∀ (v : ℕ → ℂ) (p : ℕ), p.Prime → ext v p = v p)
    {x : ℝ} {y : ℕ} (hx : 1 ≤ x)
    (hxy : ⌊x⌋₊ < (y + 1) ^ 2)
    (hc : ∀ p : ℕ, 0 < p → Measure.map (fun z : ℂ => flipSign y p * z) ν = ν)
    (hsign : ∀ (v : ℕ → ℂ) (n : ℕ), n ≠ 0 → n < (y + 1) ^ 2 →
      ext (fun p => flipSign y p * v p) n
        = (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1) * ext v n)
    (hbd : ∀ Y : ℕ → Ω → ℂ, IsIIDPrimeValues Y ν μ →
      IsBoundedRMF (fun ω => ext fun p => Y p ω) μ)
    (hmeasExt : ∀ n : ℕ, Measurable fun v : Nat.Primes → ℂ => ext (primeExtend v) n)
    (hcongrP : ∀ {v w : ℕ → ℂ}, (∀ p, p.Prime → v p = w p) → ext v = ext w)
    {K : ℝ} (hK0 : 0 < K)
    (hfour : ∀ v : ℕ → ℂ, (∫ ω, ‖primeLinearForm
        (fun ω => ext fun q => X q ω) (largePrimeSet y ⌊x⌋₊) v ω‖ ^ (4 : ℝ) ∂μ)
      ≤ K * (∑ p ∈ largePrimeSet y ⌊x⌋₊, ‖v p‖ ^ 2) ^ 2)
    {q : ℝ} (hq23 : 2 / 3 ≤ q) (hq1 : q ≤ 1) :
    K ^ (-(1 - q)) * ∫ ω, (∑ p ∈ largePrimeSet y ⌊x⌋₊,
        ‖randomSum (fun ω => ext fun q => X q ω) (x / p) ω‖ ^ 2) ^ q ∂μ
      ≤ ∫ ω, ‖randomSum (fun ω => ext fun q => X q ω) x ω‖ ^ (2 * q) ∂μ := by
  set f : Ω → ArithmeticFunction ℂ := fun ω => ext fun q => X q ω with hfdef
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hq0 : (1 : ℝ) ≤ 2 * q := by linarith
  set s : Finset ℕ := largePrimeSet y ⌊x⌋₊ with hsdef
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_largePrimeSet.1 hp).2
  
  set W : Ω → (ℕ → ℂ) := fun ω =>
    primeRestrict (smallPrimes y) fun i : smallPrimes y => X ((i : Nat.Primes) : ℕ) ω with hWdef
  have hW : Measurable W :=
    (measurable_primeRestrict _).comp
      (measurable_pi_lambda fun i => hX.measurable ((i : Nat.Primes) : ℕ)
        (i : Nat.Primes).2)
  have hZ : (fun ω n => if n ∈ s then f ω n else 0)
      = fun ω => primeRestrict (largePrimes y ⌊x⌋₊)
          fun i : largePrimes y ⌊x⌋₊ => X ((i : Nat.Primes) : ℕ) ω := by
    funext ω
    rw [primeRestrict_largePrimes_eqOf happ]
  have hind : ProbabilityTheory.IndepFun W (fun ω n => if n ∈ s then f ω n else 0) μ := by
    rw [hZ]
    exact indepFun_primeRestrict hX _ _ (disjoint_smallPrimes_largePrimes y ⌊x⌋₊)
  
  have hkh := khintchine_lower_indep hf hs hW (C := roughCoeffOf ext x)
    (fun p => measurable_roughCoeffOf hext x p) hK0
    (fun v => hfour (roughCoeffOf ext x v))
    (B := (⌊x⌋₊ : ℝ))
    (fun v p hp => norm_roughCoeffOf_le hext hx0 (hs p hp).one_lt.le v) hind hq23 hq1
  
  have hae := ae_roughCoeffOf_eq hext hX hν hx hxy
  have hL : (∫ ω, (∑ p ∈ s, ‖roughCoeffOf ext x (W ω) p‖ ^ 2) ^ q ∂μ)
      = ∫ ω, (∑ p ∈ s, ‖randomSum f (x / p) ω‖ ^ 2) ^ q ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    refine congrArg (· ^ q) (Finset.sum_congr rfl fun p hp => ?_)
    obtain ⟨⟨hy, _⟩, hprime⟩ := mem_largePrimeSet.1 hp
    rw [hω p hprime hy]
  have hR : (∫ ω, ‖∑ p ∈ s, roughCoeffOf ext x (W ω) p * f ω p‖ ^ (2 * q) ∂μ)
      ≤ ∫ ω, ‖randomSum f x ω‖ ^ (2 * q) ∂μ := by
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (integral_rough_leOf hX hc hsign hbd hmeasExt hcongrP hxy hq0)
    filter_upwards [hae] with ω hω
    have hsum : (∑ p ∈ s, roughCoeffOf ext x (W ω) p * f ω p)
        = ∑ p ∈ s, f ω p * randomSum f (x / p) ω := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨⟨hy, _⟩, hprime⟩ := mem_largePrimeSet.1 hp
      rw [hω p hprime hy, mul_comm]
    have hset : s = {p ∈ Finset.Icc 1 ⌊x⌋₊ | p.Prime ∧ y < p} := by
      ext p
      rw [hsdef, mem_largePrimeSet, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hy, hN⟩, hp⟩
        exact ⟨⟨hp.one_lt.le, hN⟩, hp, hy⟩
      · rintro ⟨⟨_, hN⟩, hp, hy⟩
        exact ⟨⟨hy, hN⟩, hp⟩
    rw [hsum, hset,
      ← randomSum_sub_smoothPartial_eq (f := f) hx hxy
        (hmul ω)]
  rw [hL] at hkh
  exact le_trans hkh hR

omit [MeasurableSpace Ω] in

lemma flipSign_eq_one_or_neg_one (y p : ℕ) : flipSign y p = 1 ∨ flipSign y p = -1 := by
  rw [flipSign]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [MeasurableSpace Ω] in

lemma squarefreeExtension_congr_primes {v w : ℕ → ℂ} (h : ∀ p, p.Prime → v p = w p) :
    squarefreeExtension v = squarefreeExtension w := by
  ext n
  exact squarefreeExtension_congr fun p hp => h p (Nat.prime_of_mem_primeFactors hp)

omit [MeasurableSpace Ω] in

lemma measurable_squarefreeExtension_primeExtend (n : ℕ) :
    Measurable fun v : Nat.Primes → ℂ => squarefreeExtension (primeExtend v) n := by
  by_cases hsf : Squarefree n
  · have heq : (fun v : Nat.Primes → ℂ => squarefreeExtension (primeExtend v) n)
        = fun v => ∏ p ∈ n.primeFactors, primeExtend v p := by
      funext v
      exact squarefreeExtension_apply_of_squarefree _ hsf
    rw [heq]
    exact Finset.measurable_prod _ fun p _ => measurable_primeExtend p
  · have heq : (fun v : Nat.Primes → ℂ => squarefreeExtension (primeExtend v) n) = fun _ => 0 := by
      funext v
      exact squarefreeExtension_apply_of_not_squarefree _ hsf
    rw [heq]
    exact measurable_const

theorem khintchine_rough_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsRademacherPrimeValues X μ) {x : ℝ} {y : ℕ} (hx : 1 ≤ x)
    (hxy : ⌊x⌋₊ < (y + 1) ^ 2) {K : ℝ} (hK0 : 0 < K)
    (hfour : ∀ v : ℕ → ℂ, (∫ ω, ‖primeLinearForm
        (fun ω => squarefreeExtension fun q => X q ω) (largePrimeSet y ⌊x⌋₊) v ω‖ ^ (4 : ℝ) ∂μ)
      ≤ K * (∑ p ∈ largePrimeSet y ⌊x⌋₊, ‖v p‖ ^ 2) ^ 2)
    {q : ℝ} (hq23 : 2 / 3 ≤ q) (hq1 : q ≤ 1) :
    K ^ (-(1 - q)) * ∫ ω, (∑ p ∈ largePrimeSet y ⌊x⌋₊,
        ‖randomSum (fun ω => squarefreeExtension fun q => X q ω) (x / p) ω‖ ^ 2) ^ q ∂μ
      ≤ ∫ ω, ‖randomSum (fun ω => squarefreeExtension fun q => X q ω) x ω‖ ^ (2 * q) ∂μ :=
  khintchine_roughOf isCoeffExtension_squarefreeExtension hX norm_eq_one_rademacherLaw
    (IsRademacherRMF.isOrthonormalAtPrimes hX.isRademacherRMF)
    (fun ω => isMultiplicative_squarefreeExtension fun q => X q ω)
    (fun v _ hp => squarefreeExtension_apply_prime v hp) hx hxy
    (fun p _ => map_mul_left_rademacherLaw (flipSign_eq_one_or_neg_one y p))
    (fun _ _ hn hn2 => squarefreeExtension_flipSign hn hn2)
    (fun _ hY => IsRademacherRMF.isBoundedRMF (IsRademacherPrimeValues.isRademacherRMF hY))
    measurable_squarefreeExtension_primeExtend
    (fun h => squarefreeExtension_congr_primes h)
    hK0 hfour hq23 hq1

theorem khintchine_rough {X : ℕ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsSteinhausPrimeValues X μ) {x : ℝ} {y : ℕ} (hx : 1 ≤ x)
    (hxy : ⌊x⌋₊ < (y + 1) ^ 2) {K : ℝ} (hK0 : 0 < K)
    (hfour : ∀ v : ℕ → ℂ, (∫ ω, ‖primeLinearForm
        (fun ω => compMultExtension fun q => X q ω) (largePrimeSet y ⌊x⌋₊) v ω‖ ^ (4 : ℝ) ∂μ)
      ≤ K * (∑ p ∈ largePrimeSet y ⌊x⌋₊, ‖v p‖ ^ 2) ^ 2)
    {q : ℝ} (hq23 : 2 / 3 ≤ q) (hq1 : q ≤ 1) :
    K ^ (-(1 - q)) * ∫ ω, (∑ p ∈ largePrimeSet y ⌊x⌋₊,
        ‖randomSum (fun ω => compMultExtension fun q => X q ω) (x / p) ω‖ ^ 2) ^ q ∂μ
      ≤ ∫ ω, ‖randomSum (fun ω => compMultExtension fun q => X q ω) x ω‖ ^ (2 * q) ∂μ :=
  khintchine_roughOf isCoeffExtension_compMultExtension hX norm_eq_one_steinhausLaw
    (IsSteinhausRMF.isOrthonormalAtPrimes hX.isSteinhausRMF)
    (fun ω => isMultiplicative_compMultExtension fun q => X q ω)
    (fun v _ hp => compMultExtension_apply_prime v hp) hx hxy
    (fun p _ => map_mul_left_steinhausLaw (norm_flipSign y p))
    (fun _ _ hn hn2 => compMultExtension_flipSign hn hn2)
    (fun _ hY => IsSteinhausRMF.isBoundedRMF (IsSteinhausPrimeValues.isSteinhausRMF hY))
    measurable_compMultExtension_primeExtend (fun h => compMultExtension_congr_primes h)
    hK0 hfour hq23 hq1

end RMF
end HarperUnit89

/- Source: RMF.EulerProduct.TwoPointExplicit -/
section HarperUnit90
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {ι : Type*}

noncomputable def taylorProdConst (Q n : ℝ) : ℝ :=
  1 + 2 * Q * n + (2 * Q * n) ^ 3 + 9 / 4 * (Q * n) ^ 2
    + (Real.exp (Q * n) + (1 + Q * n / 2 + (Q * n) ^ 2 / 8 + Q * n / 8)) * (2 * Q * n) ^ 3

noncomputable def logTwoPointSubConst : ℝ := 0.56

lemma logTwoPointSubConst_pos : 0 < logTwoPointSubConst := by
  rw [logTwoPointSubConst]
  norm_num

theorem abs_log_local_two_point_sub_le :
    ∀ (w₁ w₂ : ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ 0.136 → ‖w₁‖ ≤ δ → ‖w₂‖ ≤ δ →
      |Real.log (∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw)
          - ‖w₁ + w₂‖ ^ 2| ≤ logTwoPointSubConst * δ ^ 3 := by
  intro w₁ w₂ δ hδ0 hδ h₁ h₂
  rw [logTwoPointSubConst]
  exact abs_log_local_two_point_sub_le_closed hδ0 hδ h₁ h₂

theorem abs_log_localTwoPointMoment_sub_le :
    ∀ (p : ℕ), p.Prime → ∀ σ t x y : ℝ, 400 ≤ x → x ≤ (p : ℝ) → (p : ℝ) ≤ y →
      -(1 / Real.log y) ≤ σ →
      |Real.log (localTwoPointMoment p σ t)
          - (2 + 2 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ logTwoPointSubConst * (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
  have h := abs_log_local_two_point_sub_le
  refine fun p hp σ t x y hx hxp hpy hσ => ?_
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  obtain ⟨h₁, h₂, hsmall⟩ := norm_weights_eq (t := t) hp hx hxp hpy hσ
  have key := h _ _ _ (Real.rpow_nonneg hp0.le _) hsmall h₁.le h₂.le
  rw [norm_sq_add_prime_cpow_neg ⟨p, hp⟩ (by simp : (((1 / 2 + σ : ℝ) : ℂ)).re = 1 / 2 + σ)]
    at key
  have hcube : ((p : ℝ) ^ (-(1 / 2 + σ))) ^ 3 = (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 + σ))) 3, ← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  rwa [hcube] at key

noncomputable def twoPointMomentConst : ℝ :=
  logTwoPointSubConst * (Real.exp 3 * (8 * Real.log 4))

lemma twoPointMomentConst_pos : 0 < twoPointMomentConst := by
  have h := logTwoPointSubConst_pos
  have hlog : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  rw [twoPointMomentConst]
  positivity

theorem abs_log_prod_localTwoPointMoment_le :
    ∀ σ t x y : ℝ, 400 ≤ x → x ≤ y → -(1 / Real.log y) ≤ σ →
      |Real.log (∏ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, localTwoPointMoment p σ t)
          - ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
              (2 + 2 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ twoPointMomentConst / (Real.sqrt x * Real.log x) := by
  have hloc := abs_log_localTwoPointMoment_sub_le
  have hC₁ : 0 < logTwoPointSubConst := logTwoPointSubConst_pos
  rw [twoPointMomentConst]
  set C₁ : ℝ := logTwoPointSubConst with hC₁def
  refine fun σ t x y hx hxy hσ => ?_
  have hy0 : (0 : ℝ) ≤ y := by linarith
  
  have hrange : ∀ q ∈ {q ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ | Nat.Prime q},
      Nat.Prime q ∧ x ≤ (q : ℝ) ∧ (q : ℝ) ≤ y := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    refine ⟨hq.2, ?_, ?_⟩
    · have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq.1.1
      linarith
    · exact le_trans (by exact_mod_cast hq.1.2) (Nat.floor_le hy0)
  refine le_trans (abs_log_prod_sub_sum_le (C := C₁)
    (b := fun q => (q : ℝ) ^ (-(3 / 2) - 3 * σ)) (fun q hq => ?_) (fun q hq => ?_)) ?_
  · obtain ⟨hqp, hxq, hqy⟩ := hrange q hq
    exact localTwoPointMoment_pos hqp hx hxq hqy hσ
  · obtain ⟨hqp, hxq, hqy⟩ := hrange q hq
    exact hloc q hqp σ t x y hx hxq hqy hσ
  · calc C₁ * ∑ q ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime q, (q : ℝ) ^ (-(3 / 2) - 3 * σ)
        ≤ C₁ * (Real.exp 3 * (8 * Real.log 4 / (Real.sqrt x * Real.log x))) :=
          mul_le_mul_of_nonneg_left (sum_prime_Ioc_rpow_cube_le' (by linarith) hxy hσ) hC₁.le
      _ = C₁ * (Real.exp 3 * (8 * Real.log 4)) / (Real.sqrt x * Real.log x) := by ring

theorem abs_log_integral_two_point_le {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ σ t x y : ℝ, 400 ≤ x → x ≤ y → -(1 / Real.log y) ≤ σ →
      |Real.log (∫ ω,
            ‖randomEulerProductIco f (⌊x⌋₊ + 1) (⌊y⌋₊ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
              * ‖randomEulerProductIco f (⌊x⌋₊ + 1) (⌊y⌋₊ + 1)
                  (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
          - ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
              (2 + 2 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ twoPointMomentConst / (Real.sqrt x * Real.log x) := by
  have h := abs_log_prod_localTwoPointMoment_le
  refine fun f μ hf σ t x y hx hxy hσ => ?_
  have hre : (0 : ℝ) < 1 / 2 + σ := half_add_pos hx hxy hσ
  have hre₁ : 0 < (((1 / 2 + σ : ℝ) : ℂ)).re := by simpa using hre
  have hre₂ : 0 < ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using hre
  rw [hf.integral_norm_randomEulerProductIco_sq_mul_sq _ _ hre₁ hre₂,
    ← filter_prime_Ioc_eq_primesIco]
  simpa only [localTwoPointMoment] using h σ t x y hx hxy hσ

noncomputable def twoPointTailConst : ℝ := twoPointMomentConst / (Real.sqrt 400 * Real.log 400)

lemma one_le_sqrt_mul_log_four_hundred : 1 ≤ Real.sqrt 400 * Real.log 400 := by
  have hs : Real.sqrt 400 = 20 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl : 1 ≤ Real.log 400 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  rw [hs]
  linarith

lemma twoPointTailConst_pos : 0 < twoPointTailConst :=
  div_pos twoPointMomentConst_pos (by linarith [one_le_sqrt_mul_log_four_hundred])

noncomputable def twoPointTailConstAt (y : ℝ) : ℝ :=
  twoPointMomentConst / (Real.sqrt y * Real.log y)

lemma sqrt_mul_log_mono_of {x y : ℝ} (hy : 400 ≤ y) (hxy : y ≤ x) :
    Real.sqrt y * Real.log y ≤ Real.sqrt x * Real.log x :=
  mul_le_mul (Real.sqrt_le_sqrt hxy) (Real.log_le_log (by linarith) hxy)
    (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)

lemma one_le_sqrt_mul_log_of {y : ℝ} (hy : 400 ≤ y) : 1 ≤ Real.sqrt y * Real.log y :=
  le_trans one_le_sqrt_mul_log_four_hundred (sqrt_mul_log_mono_of le_rfl hy)

lemma twoPointTailConstAt_pos {y : ℝ} (hy : 400 ≤ y) : 0 < twoPointTailConstAt y :=
  div_pos twoPointMomentConst_pos (by linarith [one_le_sqrt_mul_log_of hy])

lemma twoPointMomentConst_div_le_tailAt {x y : ℝ} (hy : 400 ≤ y) (hxy : y ≤ x) :
    twoPointMomentConst / (Real.sqrt x * Real.log x) ≤ twoPointTailConstAt y :=
  div_le_div_of_nonneg_left twoPointMomentConst_pos.le
    (by linarith [one_le_sqrt_mul_log_of hy]) (sqrt_mul_log_mono_of hy hxy)

end RMF
end HarperUnit90

/- Source: RMF.Reduction.CoordinateModel -/
section HarperUnit91
open MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

theorem isIIDPrimeValues_primeExtend (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    IsIIDPrimeValues (fun n v => primeExtend v n) ν
      (Measure.infinitePi fun _ : Nat.Primes => ν) := by
  have hcoord : ∀ {p : ℕ} (hp : p.Prime),
      (fun v : Nat.Primes → ℂ => primeExtend v p) = fun v => v ⟨p, hp⟩ :=
    fun hp => funext fun v => primeExtend_apply v hp
  refine ⟨fun p _ => measurable_primeExtend p, ?_, fun p hp => ?_⟩
  · have hfun : (fun (p : Nat.Primes) (v : Nat.Primes → ℂ) => primeExtend v p)
        = fun p v => v p :=
      funext fun p => hcoord p.2
    change iIndepFun (fun (p : Nat.Primes) (v : Nat.Primes → ℂ) => primeExtend v p) _
    rw [hfun]
    exact iIndepFun_infinitePi (P := fun _ : Nat.Primes => ν) (X := fun _ (z : ℂ) => z)
      fun _ => measurable_id
  · show HasLaw (fun v : Nat.Primes → ℂ => primeExtend v p) ν _
    rw [hcoord hp]
    exact ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩

theorem IsIIDPrimeValues.hasLaw_infinitePi {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) :
    HasLaw (fun ω (p : Nat.Primes) => X p ω) (Measure.infinitePi fun _ : Nat.Primes => ν) μ :=
  hX.iIndep.hasLaw_infinitePi (fun p => hX.hasLaw p p.2)
    (measurable_pi_lambda (fun p : Nat.Primes => hX.measurable p p.2)).aemeasurable

theorem IsIIDPrimeValues.integral_comp_primeExtend {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ψ : (ℕ → ℂ) → E}
    (hΨ : ∀ {v w : ℕ → ℂ}, (∀ p, p.Prime → v p = w p) → Ψ v = Ψ w)
    (hΨm : AEStronglyMeasurable (fun v => Ψ (primeExtend v))
      (Measure.infinitePi fun _ : Nat.Primes => ν)) :
    ∫ ω, Ψ (fun n => X n ω) ∂μ
      = ∫ v, Ψ (primeExtend v) ∂(Measure.infinitePi fun _ : Nat.Primes => ν) := by
  have hω : ∀ ω, Ψ (fun n => X n ω) = Ψ (primeExtend fun p : Nat.Primes => X p ω) := fun ω =>
    hΨ (v := fun n => X n ω) (w := primeExtend fun p : Nat.Primes => X p ω)
      fun p hp => (primeExtend_apply (fun p : Nat.Primes => X p ω) hp).symm
  calc ∫ ω, Ψ (fun n => X n ω) ∂μ = ∫ ω, Ψ (primeExtend fun p : Nat.Primes => X p ω) ∂μ :=
        integral_congr_ae (.of_forall hω)
    _ = ∫ v, Ψ (primeExtend v) ∂(Measure.infinitePi fun _ : Nat.Primes => ν) :=
        hX.hasLaw_infinitePi.integral_comp hΨm

theorem IsIIDPrimeValues.integral_rpow_normalisedSum_compMultExtension_eq
    {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (x r : ℝ) :
    ∫ ω, ‖normalisedSum (fun ω => compMultExtension fun p => X p ω) x ω‖ ^ r ∂μ
      = ∫ v, ‖normalisedSum (fun v => compMultExtension (primeExtend v)) x v‖ ^ r
          ∂(Measure.infinitePi fun _ : Nat.Primes => ν) := by
  have hm : Measurable fun v : Nat.Primes → ℂ =>
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, compMultExtension (primeExtend v) n) / (Real.sqrt x : ℂ)‖ ^ r :=
    ((Finset.measurable_sum _ fun n _ => measurable_compMultExtension_primeExtend n).div_const
      (Real.sqrt x : ℂ)).norm.pow_const r
  exact hX.integral_comp_primeExtend
    (Ψ := fun g => ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, compMultExtension g n) / (Real.sqrt x : ℂ)‖ ^ r)
    (fun h => congrArg
      (fun F : ArithmeticFunction ℂ => ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n) / (Real.sqrt x : ℂ)‖ ^ r)
      (compMultExtension_congr_primes h))
    hm.aestronglyMeasurable

theorem IsIIDPrimeValues.integral_rpow_normalisedSum_squarefreeExtension_eq
    {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (x r : ℝ) :
    ∫ ω, ‖normalisedSum (fun ω => squarefreeExtension fun p => X p ω) x ω‖ ^ r ∂μ
      = ∫ v, ‖normalisedSum (fun v => squarefreeExtension (primeExtend v)) x v‖ ^ r
          ∂(Measure.infinitePi fun _ : Nat.Primes => ν) := by
  have hm : Measurable fun v : Nat.Primes → ℂ =>
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, squarefreeExtension (primeExtend v) n) / (Real.sqrt x : ℂ)‖ ^ r :=
    ((Finset.measurable_sum _ fun n _ => measurable_squarefreeExtension_primeExtend n).div_const
      (Real.sqrt x : ℂ)).norm.pow_const r
  exact hX.integral_comp_primeExtend
    (Ψ := fun g => ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, squarefreeExtension g n) / (Real.sqrt x : ℂ)‖ ^ r)
    (fun h => congrArg
      (fun F : ArithmeticFunction ℂ => ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n) / (Real.sqrt x : ℂ)‖ ^ r)
      (squarefreeExtension_congr_primes h))
    hm.aestronglyMeasurable

end RMF
end HarperUnit91

/- Source: RMF.EulerProduct.RademacherTwoPoint -/
section HarperUnit92
open MeasureTheory

namespace RMF

lemma integral_normSq_one_add_pair_rademacherLaw {a₁ a₂ : ℂ} (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) :
    (∫ z, ‖1 + z * a₁‖ ^ 2 * ‖1 + z * a₂‖ ^ 2 ∂rademacherLaw)
      = (1 + ‖a₁‖ ^ 2) * (1 + ‖a₂‖ ^ 2) + 4 * a₁.re * a₂.re := by
  rw [← integral_exp_two_localLogAdd_pair_rademacherLaw h₁ h₂]
  exact (integral_congr_ae (exp_two_localLogAdd_pair_ae_eq h₁ h₂)).symm

theorem integral_norm_randomEulerProductIco_sq_mul_sq_sqfree {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ)
    (y₀ y₁ : ℕ) (s₁ s₂ : ℂ) :
    (∫ ω, ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s₁ ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s₂ ω‖ ^ 2
        ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ‖1 + z * (p : ℂ) ^ (-s₁)‖ ^ 2 * ‖1 + z * (p : ℂ) ^ (-s₂)‖ ^ 2 ∂ν := by
  have hae : ∀ ω : Ω,
      ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s₁ ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s₂ ω‖ ^ 2
        = ∏ p ∈ primesIco y₀ y₁, ‖1 + X p ω * (p : ℂ) ^ (-s₁)‖ ^ 2
            * ‖1 + X p ω * (p : ℂ) ^ (-s₂)‖ ^ 2 := by
    intro ω
    rw [randomEulerProductIco_sqfree_eq, randomEulerProductIco_sqfree_eq,
      norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hmeas : ∀ p ∈ primesIco y₀ y₁, AEStronglyMeasurable
      (fun z : ℂ => ‖1 + z * (p : ℂ) ^ (-s₁)‖ ^ 2 * ‖1 + z * (p : ℂ) ^ (-s₂)‖ ^ 2) ν := by
    intro p _
    fun_prop
  rw [integral_congr_ae (Filter.Eventually.of_forall hae),
    hX.integral_prod (fun _ hp => prime_of_mem_primesIco hp)
      (fun p z => ‖1 + z * (p : ℂ) ^ (-s₁)‖ ^ 2 * ‖1 + z * (p : ℂ) ^ (-s₂)‖ ^ 2) hmeas]

theorem IsRademacherRMF.integral_norm_randomEulerProductIco_sq_mul_sq {Ω : Type*}
    [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ)
    (y₀ y₁ : ℕ) (s₁ s₂ : ℂ) :
    (∫ ω, ‖randomEulerProductIco f y₀ y₁ s₁ ω‖ ^ 2
        * ‖randomEulerProductIco f y₀ y₁ s₂ ω‖ ^ 2 ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ‖1 + z * (p : ℂ) ^ (-s₁)‖ ^ 2 * ‖1 + z * (p : ℂ) ^ (-s₂)‖ ^ 2 ∂rademacherLaw := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact integral_norm_randomEulerProductIco_sq_mul_sq_sqfree hX y₀ y₁ s₁ s₂

lemma integral_normSq_one_add_pair_rademacherLaw_pos {a₁ a₂ : ℂ} (h₁ : ‖a₁‖ < 1) (h₂ : ‖a₂‖ < 1) :
    0 < ∫ z, ‖1 + z * a₁‖ ^ 2 * ‖1 + z * a₂‖ ^ 2 ∂rademacherLaw := by
  rw [integral_normSq_one_add_pair_rademacherLaw h₁ h₂]
  have hn₁ : (0 : ℝ) ≤ ‖a₁‖ := norm_nonneg _
  have hn₂ : (0 : ℝ) ≤ ‖a₂‖ := norm_nonneg _
  have hcross : -(‖a₁‖ * ‖a₂‖) ≤ a₁.re * a₂.re := by
    have hle : |a₁.re * a₂.re| ≤ ‖a₁‖ * ‖a₂‖ := by
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_re_le_norm a₁) (Complex.abs_re_le_norm a₂)
        (abs_nonneg _) hn₁
    linarith [(abs_le.1 hle).1]
  have hab : (0 : ℝ) < 1 - ‖a₁‖ * ‖a₂‖ := by nlinarith
  nlinarith [hcross, sq_nonneg (‖a₁‖ - ‖a₂‖), mul_pos hab hab]

lemma IsRademacherRMF.integral_normSq_mul_normSq_Ico_pos {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    0 < ∫ ω, ‖randomEulerProductIco f y₀ y₁ s₁ ω‖ ^ 2
        * ‖randomEulerProductIco f y₀ y₁ s₂ ω‖ ^ 2 ∂μ := by
  rw [hf.integral_norm_randomEulerProductIco_sq_mul_sq y₀ y₁ s₁ s₂]
  exact Finset.prod_pos fun p hp => integral_normSq_one_add_pair_rademacherLaw_pos
    (norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs₁)
    (norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs₂)

private lemma abs_log_one_add_local_pair_sub_le {n c₁ c₂ : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ 0.0185)
    (hc₁l : -1 ≤ c₁) (hc₁u : c₁ ≤ 1) (hc₂l : -1 ≤ c₂) (hc₂u : c₂ ≤ 1) :
    |Real.log (1 + ((2 + 2 * c₁ + 2 * c₂) * n + n ^ 2)) - (2 + 2 * c₁ + 2 * c₂) * n|
      ≤ 99 * n ^ 2 := by
  have hlo : -(2 * n) ≤ (2 + 2 * c₁ + 2 * c₂) * n + n ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + c₁) hn0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + c₂) hn0, sq_nonneg n]
  have hhi : (2 + 2 * c₁ + 2 * c₂) * n + n ^ 2 ≤ 7 * n := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c₁) hn0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c₂) hn0,
      mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ 0.0185 - n)]
  have hu : |(2 + 2 * c₁ + 2 * c₂) * n + n ^ 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hlog := abs_le.1 (abs_log_one_add_sub_le hu)
  have hu2 : ((2 + 2 * c₁ + 2 * c₂) * n + n ^ 2) ^ 2 ≤ 49 * n ^ 2 := by nlinarith [hlo, hhi]
  rw [abs_le]
  constructor <;> nlinarith [hlog.1, hlog.2, hu2, sq_nonneg n]

noncomputable def localTwoPointMomentAddAt (p : ℕ) (s₁ s₂ : ℂ) : ℝ :=
  ∫ z, ‖1 + z * (p : ℂ) ^ (-s₁)‖ ^ 2 * ‖1 + z * (p : ℂ) ^ (-s₂)‖ ^ 2 ∂rademacherLaw

theorem localTwoPointMomentAddAt_eq {p : ℕ} (hp : p.Prime) {σ x y : ℝ} {s₁ s₂ : ℂ}
    (hx : 400 ≤ x) (hxp : x ≤ (p : ℝ)) (hpy : (p : ℝ) ≤ y) (hσ : -(1 / Real.log y) ≤ σ)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ) :
    localTwoPointMomentAddAt p s₁ s₂
      = (1 + (p : ℝ) ^ (-1 - 2 * σ)) ^ 2
        + 2 * ((p : ℝ) ^ (-1 - 2 * σ)
            * (Real.cos ((s₁.im - s₂.im) * Real.log (p : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log (p : ℝ)))) := by
  obtain ⟨-, -, hsmall⟩ := norm_weights_eq (t := (0 : ℝ)) hp hx hxp hpy hσ
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hρ0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(1 / 2 + σ)) := Real.rpow_nonneg hp0.le _
  have hsq : ((p : ℝ) ^ (-(1 / 2 + σ))) ^ 2 = (p : ℝ) ^ (-1 - 2 * σ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 + σ))) 2, ← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  have hnorm : ∀ u : ℂ, u.re = 1 / 2 + σ → ‖(p : ℂ) ^ (-u)‖ = (p : ℝ) ^ (-(1 / 2 + σ)) := by
    intro u hu
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, hu]
  have hre₁' : ((p : ℂ) ^ (-s₁)).re
      = (p : ℝ) ^ (-(1 / 2 + σ)) * Real.cos (s₁.im * Real.log (p : ℝ)) := by
    rw [re_natCast_cpow_neg hp.pos, hre₁]
  have hre₂' : ((p : ℂ) ^ (-s₂)).re
      = (p : ℝ) ^ (-(1 / 2 + σ)) * Real.cos (s₂.im * Real.log (p : ℝ)) := by
    rw [re_natCast_cpow_neg hp.pos, hre₂]
  rw [localTwoPointMomentAddAt,
    integral_normSq_one_add_pair_rademacherLaw (by rw [hnorm s₁ hre₁]; linarith)
      (by rw [hnorm s₂ hre₂]; linarith),
    hnorm s₁ hre₁, hnorm s₂ hre₂, hre₁', hre₂',
    show (s₁.im - s₂.im) * Real.log (p : ℝ)
        = s₁.im * Real.log (p : ℝ) - s₂.im * Real.log (p : ℝ) by ring,
    show (s₁.im + s₂.im) * Real.log (p : ℝ)
        = s₁.im * Real.log (p : ℝ) + s₂.im * Real.log (p : ℝ) by ring,
    Real.cos_sub, Real.cos_add, ← hsq]
  ring

lemma localTwoPointMomentAddAt_pos {p : ℕ} (hp : p.Prime) {σ x y : ℝ} {s₁ s₂ : ℂ}
    (hx : 400 ≤ x) (hxp : x ≤ (p : ℝ)) (hpy : (p : ℝ) ≤ y) (hσ : -(1 / Real.log y) ≤ σ)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ) :
    0 < localTwoPointMomentAddAt p s₁ s₂ := by
  obtain ⟨-, -, hsmall⟩ := norm_weights_eq (t := (0 : ℝ)) hp hx hxp hpy hσ
  have hnorm : ∀ u : ℂ, u.re = 1 / 2 + σ → ‖(p : ℂ) ^ (-u)‖ = (p : ℝ) ^ (-(1 / 2 + σ)) := by
    intro u hu
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, hu]
  exact integral_normSq_one_add_pair_rademacherLaw_pos
    (by rw [hnorm s₁ hre₁]; linarith) (by rw [hnorm s₂ hre₂]; linarith)

theorem exists_abs_log_localTwoPointMomentAddAt_sub_le :
    ∃ C > 0, ∀ (p : ℕ), p.Prime → ∀ (σ x y : ℝ) (s₁ s₂ : ℂ), 400 ≤ x → x ≤ (p : ℝ) →
      (p : ℝ) ≤ y → -(1 / Real.log y) ≤ σ → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
      |Real.log (localTwoPointMomentAddAt p s₁ s₂)
          - (2 + 2 * Real.cos ((s₁.im - s₂.im) * Real.log (p : ℝ))
              + 2 * Real.cos ((s₁.im + s₂.im) * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ C * (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
  refine ⟨100, by norm_num, fun p hp σ x y s₁ s₂ hx hxp hpy hσ hre₁ hre₂ => ?_⟩
  obtain ⟨-, -, hsmall⟩ := norm_weights_eq (t := (0 : ℝ)) hp hx hxp hpy hσ
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hρ0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(1 / 2 + σ)) := Real.rpow_nonneg hp0.le _
  have hsq : ((p : ℝ) ^ (-(1 / 2 + σ))) ^ 2 = (p : ℝ) ^ (-1 - 2 * σ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 + σ))) 2, ← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  have hcube : ((p : ℝ) ^ (-(1 / 2 + σ))) ^ 3 = (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 + σ))) 3, ← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  have hn0 : (0 : ℝ) ≤ (p : ℝ) ^ (-1 - 2 * σ) := by rw [← hsq]; positivity
  have hn : (p : ℝ) ^ (-1 - 2 * σ) ≤ 0.0185 := by
    rw [← hsq]
    nlinarith [hsmall, hρ0]
  have hc₁ := abs_le.1 (Real.abs_cos_le_one ((s₁.im - s₂.im) * Real.log (p : ℝ)))
  have hc₂ := abs_le.1 (Real.abs_cos_le_one ((s₁.im + s₂.im) * Real.log (p : ℝ)))
  have hA : localTwoPointMomentAddAt p s₁ s₂
      = 1 + ((2 + 2 * Real.cos ((s₁.im - s₂.im) * Real.log (p : ℝ))
              + 2 * Real.cos ((s₁.im + s₂.im) * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)
          + ((p : ℝ) ^ (-1 - 2 * σ)) ^ 2) := by
    rw [localTwoPointMomentAddAt_eq hp hx hxp hpy hσ hre₁ hre₂]
    ring
  have hquart : ((p : ℝ) ^ (-1 - 2 * σ)) ^ 2 ≤ (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
    rw [← hcube, ← hsq]
    nlinarith [mul_nonneg (pow_nonneg hρ0 3)
      (by linarith : (0 : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 / 2 + σ)))]
  have hL0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(3 / 2) - 3 * σ) := Real.rpow_nonneg hp0.le _
  rw [hA]
  refine le_trans (abs_log_one_add_local_pair_sub_le hn0 hn hc₁.1 hc₁.2 hc₂.1 hc₂.2) ?_
  linarith

theorem exists_abs_log_prod_localTwoPointMomentAddAt_le :
    ∃ C > 0, ∀ (σ x y : ℝ) (s₁ s₂ : ℂ), 400 ≤ x → x ≤ y → -(1 / Real.log y) ≤ σ →
      s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
      |Real.log (∏ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, localTwoPointMomentAddAt p s₁ s₂)
          - ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
              (2 + 2 * Real.cos ((s₁.im - s₂.im) * Real.log (p : ℝ))
                  + 2 * Real.cos ((s₁.im + s₂.im) * Real.log (p : ℝ)))
                * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ C / (Real.sqrt x * Real.log x) := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_abs_log_localTwoPointMomentAddAt_sub_le
  refine ⟨C₁ * (Real.exp 3 * (8 * Real.log 4)), by positivity,
    fun σ x y s₁ s₂ hx hxy hσ hre₁ hre₂ => ?_⟩
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hrange : ∀ q ∈ {q ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ | Nat.Prime q},
      Nat.Prime q ∧ x ≤ (q : ℝ) ∧ (q : ℝ) ≤ y := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    refine ⟨hq.2, ?_, ?_⟩
    · have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq.1.1
      linarith
    · exact le_trans (by exact_mod_cast hq.1.2) (Nat.floor_le hy0)
  refine le_trans (abs_log_prod_sub_sum_le (C := C₁)
    (b := fun q => (q : ℝ) ^ (-(3 / 2) - 3 * σ)) (fun q hq => ?_) (fun q hq => ?_)) ?_
  · obtain ⟨hqp, hxq, hqy⟩ := hrange q hq
    exact localTwoPointMomentAddAt_pos hqp hx hxq hqy hσ hre₁ hre₂
  · obtain ⟨hqp, hxq, hqy⟩ := hrange q hq
    exact hloc q hqp σ x y s₁ s₂ hx hxq hqy hσ hre₁ hre₂
  · calc C₁ * ∑ q ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime q, (q : ℝ) ^ (-(3 / 2) - 3 * σ)
        ≤ C₁ * (Real.exp 3 * (8 * Real.log 4 / (Real.sqrt x * Real.log x))) :=
          mul_le_mul_of_nonneg_left (sum_prime_Ioc_rpow_cube_le' (by linarith) hxy hσ) hC₁.le
      _ = C₁ * (Real.exp 3 * (8 * Real.log 4)) / (Real.sqrt x * Real.log x) := by ring

theorem exists_abs_log_integral_two_point_le_rademacher_at {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (σ x y : ℝ) (s₁ s₂ : ℂ), 400 ≤ x → x ≤ y → -(1 / Real.log y) ≤ σ →
      s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
      |Real.log (∫ ω, ‖randomEulerProductIco f (⌊x⌋₊ + 1) (⌊y⌋₊ + 1) s₁ ω‖ ^ 2
              * ‖randomEulerProductIco f (⌊x⌋₊ + 1) (⌊y⌋₊ + 1) s₂ ω‖ ^ 2 ∂μ)
          - ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
              (2 + 2 * Real.cos ((s₁.im - s₂.im) * Real.log (p : ℝ))
                  + 2 * Real.cos ((s₁.im + s₂.im) * Real.log (p : ℝ)))
                * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ C / (Real.sqrt x * Real.log x) := by
  obtain ⟨C, hC, h⟩ := exists_abs_log_prod_localTwoPointMomentAddAt_le
  refine ⟨C, hC, fun f μ hf σ x y s₁ s₂ hx hxy hσ hre₁ hre₂ => ?_⟩
  rw [hf.integral_norm_randomEulerProductIco_sq_mul_sq, ← filter_prime_Ioc_eq_primesIco]
  simpa only [localTwoPointMomentAddAt] using h σ x y s₁ s₂ hx hxy hσ hre₁ hre₂

end RMF
end HarperUnit92
