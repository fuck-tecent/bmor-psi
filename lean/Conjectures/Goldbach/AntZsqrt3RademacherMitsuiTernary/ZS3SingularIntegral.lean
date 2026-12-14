import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5SingularIntegral

/-!
# ZS3SingularIntegral: box kernel and truncated singular integral (port of QGold5SingularIntegral)

Namespace `ZS3Mitsui`.

## REUSED from the template (namespace `QGold5Mitsui`), NOT redeclared here

The whole 1D analysis of the template is field free and box free (it only mentions `e1`,
`Finset.Icc (-(L : ℤ)) (L : ℤ)` for an arbitrary `L : ℕ`, and interval integrals; checked by
reading every statement and proof). Downstream files (ZS3MajorArcs) must write
`QGold5Mitsui.name` or repeat the selective line
`open QGold5Mitsui (dirichletSum singularIntegral1D ...)`; the selective `open` in this file does
not propagate. Never open `QGold5Mitsui` wholesale (it would clash with `boxKernel`,
`singularIntegral2D`, `e2`, `primeBox`, `boxHalfWidth`, `qnorm`, ...).

Template declarations to use directly:
* `QGold5Mitsui.dirichletSum (L : ℕ) (β : ℝ) : ℂ :=
    ∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e1 (β * (u : ℝ))`
* `QGold5Mitsui.singularIntegral1D (L : ℕ) (r : ℤ) (δ : ℝ) : ℂ :=
    ∫ β in (-δ)..δ, (dirichletSum L β) ^ 3 * e1 (-(β * (r : ℝ)))`
* `QGold5Mitsui.continuous_e1_mul_const (c : ℝ) : Continuous (fun β : ℝ => e1 (β * c))`
* `QGold5Mitsui.continuous_dirichletSum (L : ℕ) : Continuous (dirichletSum L)`
* `QGold5Mitsui.dirichletSum_neg (L : ℕ) (β : ℝ) : dirichletSum L (-β) = dirichletSum L β`
* `QGold5Mitsui.star_dirichletSum (L : ℕ) (β : ℝ) : star (dirichletSum L β) = dirichletSum L β`
* `QGold5Mitsui.singularIntegral1D_im_eq_zero (L : ℕ) (r : ℤ) (δ : ℝ) :
    (singularIntegral1D L r δ).im = 0`
* `QGold5Mitsui.norm_e1_sub_one_eq (t : ℝ) : ‖e1 t - 1‖ = 2 * |Real.sin (Real.pi * t)|`
* `QGold5Mitsui.norm_e1_sub_one_le (t : ℝ) : ‖e1 t - 1‖ ≤ 2 * Real.pi * |t|`
* `QGold5Mitsui.jordan_sin_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x`
* `QGold5Mitsui.four_mul_abs_le_norm_e1_sub_one {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    4 * |β| ≤ ‖e1 β - 1‖`
* `QGold5Mitsui.norm_dirichletSum_le {L : ℕ} {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : |β| ≤ 1 / 2) :
    ‖dirichletSum L β‖ ≤ 1 / (2 * |β|)`
* `QGold5Mitsui.singularIntegral1D_half_eq_card (L : ℕ) (r : ℤ)` (value at δ = 1/2 as a count)
* `QGold5Mitsui.singularIntegral1D_half_lower {L : ℕ} {r : ℤ} (hL : 4 ≤ L) (hr0 : 0 ≤ r)
    (hr2 : r ≤ 2) : (L : ℝ) ^ 2 / 4 ≤ (singularIntegral1D L r (1 / 2)).re`
* `QGold5Mitsui.singularIntegral1D_tail_bound {L : ℕ} {r : ℤ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) :
    ‖singularIntegral1D L r (1 / 2) - singularIntegral1D L r δ‖ ≤ 1 / (8 * δ ^ 2)`
* `QGold5Mitsui.singularIntegral1D_lower {L : ℕ} {r : ℤ} {δ : ℝ} (hL : 4 ≤ L) (hr0 : 0 ≤ r)
    (hr2 : r ≤ 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (L : ℝ) ^ 2 / 4 - 1 / (8 * δ ^ 2) ≤ (singularIntegral1D L r δ).re`
together with `QGold5Mitsui.e1` and its lemmas (see the header of ZS3Torus).
No private template lemma was needed, so nothing was copied.

## DECLARED HERE (type `ZS3`; `e2`, `primeBox`, `boxHalfWidth` are the ZS3Torus ones,
`boxHalfWidth z = ⌊sqrt (qnorm z) / 100⌋₊`)

Same names and verbatim statements as the template (only the type `QGold` -> `ZS3`):
* `boxKernel (z : ZS3) (β1 β2 : ℝ) : ℂ := ∑ x ∈ primeBox z, e2 β1 β2 x`
* `singularIntegral2D (z : ZS3) (δ : ℝ) : ℂ :=
    ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, (boxKernel z β1 β2) ^ 3 * e2 (-β1) (-β2) z`
* `continuous_boxKernel (z : ZS3) : Continuous (fun p : ℝ × ℝ => boxKernel z p.1 p.2)`
* `norm_boxKernel_le (z : ZS3) (β1 β2 : ℝ) : ‖boxKernel z β1 β2‖ ≤ ((primeBox z).card : ℝ)`
* `boxKernel_eq_mul (z : ZS3) (β1 β2 : ℝ) :
    boxKernel z β1 β2 =
      (e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β1) *
      (e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β2)`
* `boxKernel_cube_mul_e2 (z : ZS3) (β1 β2 : ℝ) :
    (boxKernel z β1 β2) ^ 3 * e2 (-β1) (-β2) z =
      ((dirichletSum (boxHalfWidth z) β1) ^ 3 * e1 (-(β1 * ((z.re % 3 : ℤ) : ℝ)))) *
      ((dirichletSum (boxHalfWidth z) β2) ^ 3 * e1 (-(β2 * ((z.im % 3 : ℤ) : ℝ))))`
* `singularIntegral2D_eq_mul (z : ZS3) (δ : ℝ) :
    singularIntegral2D z δ =
      singularIntegral1D (boxHalfWidth z) (z.re % 3) δ *
      singularIntegral1D (boxHalfWidth z) (z.im % 3) δ`

CHANGED CONSTANTS (same name):
* `singularIntegral2D_lower_bound {z : ZS3} {δ : ℝ}
    (hN : 160000 ≤ qnorm z) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_large : 1 / (8 * δ ^ 2) ≤ (boxHalfWidth z : ℝ) ^ 2 / 8) :
    (qnorm z : ℝ) ^ 2 / (64 * (200 : ℝ) ^ 4) ≤ (singularIntegral2D z δ).re ∧
    (singularIntegral2D z δ).im = 0`
  (template: `40000 ≤ qnorm z` and `64 * 80 ^ 4`).

NEW (helpers extracted from the proof, for ZS3MajorArcs):
* `sqrt_qnorm_div_two_hundred_le_boxHalfWidth {z : ZS3} (hN : 160000 ≤ qnorm z) :
    Real.sqrt (qnorm z : ℝ) / 200 ≤ (boxHalfWidth z : ℝ)`
* `four_le_boxHalfWidth {z : ZS3} (hN : 160000 ≤ qnorm z) : 4 ≤ boxHalfWidth z`
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory
open QGold5Mitsui (e1 e1_zero e1_add e1_neg norm_e1 e1_int
  dirichletSum singularIntegral1D singularIntegral1D_im_eq_zero singularIntegral1D_lower)

/-! ### Section 1: 2D box kernel and its factorisation -/

/-- 2D box exponential kernel over `primeBox z`. -/
noncomputable def boxKernel (z : ZS3) (β1 β2 : ℝ) : ℂ :=
  ∑ x ∈ primeBox z, e2 β1 β2 x

/-- 2D truncated singular integral over `[-δ, δ]^2`. -/
noncomputable def singularIntegral2D (z : ZS3) (δ : ℝ) : ℂ :=
  ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
    (boxKernel z β1 β2) ^ 3 * e2 (-β1) (-β2) z

lemma continuous_boxKernel (z : ZS3) : Continuous (fun p : ℝ × ℝ => boxKernel z p.1 p.2) := by
  unfold boxKernel e2 e1
  fun_prop

lemma norm_boxKernel_le (z : ZS3) (β1 β2 : ℝ) :
    ‖boxKernel z β1 β2‖ ≤ ((primeBox z).card : ℝ) := by
  unfold boxKernel
  calc ‖∑ x ∈ primeBox z, e2 β1 β2 x‖
      ≤ ∑ x ∈ primeBox z, ‖e2 β1 β2 x‖ := norm_sum_le _ _
    _ = ∑ _x ∈ primeBox z, (1 : ℝ) := Finset.sum_congr rfl fun x _ => norm_e2 β1 β2 x
    _ = ((primeBox z).card : ℝ) := by simp

lemma boxKernel_eq_mul (z : ZS3) (β1 β2 : ℝ) :
    boxKernel z β1 β2 =
      (e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β1) *
      (e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β2) := by
  set L : ℤ := (boxHalfWidth z : ℤ)
  set aC : ℤ := z.re / 3
  set bC : ℤ := z.im / 3
  unfold boxKernel primeBox
  rw [Finset.sum_image]
  · have hshift : ∀ (c : ℤ) (β : ℝ),
        ∑ u ∈ Finset.Icc (c - L) (c + L), e1 (β * (u : ℝ)) =
          e1 (β * (c : ℝ)) * dirichletSum (boxHalfWidth z) β := by
      intro c β
      unfold QGold5Mitsui.dirichletSum
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => u - c) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro u1 _ u2 _ h; omega
      · intro v hv
        simp only [Finset.mem_Icc] at hv
        exact ⟨c + v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u _
        rw [← e1_add]; congr 1; push_cast; ring
    have hsep : ∀ p : ℤ × ℤ, e2 β1 β2 (⟨p.1, p.2⟩ : ZS3) =
        e1 (β1 * (p.1 : ℝ)) * e1 (β2 * (p.2 : ℝ)) := by
      intro p; unfold e2; rw [e1_add]
    simp_rw [hsep]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hshift aC β1, hshift bC β2]
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

lemma boxKernel_cube_mul_e2 (z : ZS3) (β1 β2 : ℝ) :
    (boxKernel z β1 β2) ^ 3 * e2 (-β1) (-β2) z =
      ((dirichletSum (boxHalfWidth z) β1) ^ 3 * e1 (-(β1 * ((z.re % 3 : ℤ) : ℝ)))) *
      ((dirichletSum (boxHalfWidth z) β2) ^ 3 * e1 (-(β2 * ((z.im % 3 : ℤ) : ℝ)))) := by
  rw [boxKernel_eq_mul]
  have he2 : e2 (-β1) (-β2) z = e1 (-(β1 * (z.re : ℝ))) * e1 (-(β2 * (z.im : ℝ))) := by
    unfold e2; rw [← e1_add]; congr 1; ring
  have h1 : e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) ^ 3 * e1 (-(β1 * (z.re : ℝ))) =
      e1 (-(β1 * ((z.re % 3 : ℤ) : ℝ))) := by
    rw [pow_three, ← e1_add, ← e1_add, ← e1_add]
    congr 1
    have hm : (3 : ℝ) * ((z.re / 3 : ℤ) : ℝ) + ((z.re % 3 : ℤ) : ℝ) = (z.re : ℝ) := by
      exact_mod_cast Int.mul_ediv_add_emod z.re 3
    linear_combination β1 * hm
  have h2 : e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) ^ 3 * e1 (-(β2 * (z.im : ℝ))) =
      e1 (-(β2 * ((z.im % 3 : ℤ) : ℝ))) := by
    rw [pow_three, ← e1_add, ← e1_add, ← e1_add]
    congr 1
    have hm : (3 : ℝ) * ((z.im / 3 : ℤ) : ℝ) + ((z.im % 3 : ℤ) : ℝ) = (z.im : ℝ) := by
      exact_mod_cast Int.mul_ediv_add_emod z.im 3
    linear_combination β2 * hm
  rw [he2]
  calc ((e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β1) *
        (e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β2)) ^ 3 *
        (e1 (-(β1 * (z.re : ℝ))) * e1 (-(β2 * (z.im : ℝ))))
      = ((dirichletSum (boxHalfWidth z) β1) ^ 3 *
          (e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) ^ 3 * e1 (-(β1 * (z.re : ℝ))))) *
        ((dirichletSum (boxHalfWidth z) β2) ^ 3 *
          (e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) ^ 3 * e1 (-(β2 * (z.im : ℝ))))) := by ring
    _ = ((dirichletSum (boxHalfWidth z) β1) ^ 3 * e1 (-(β1 * ((z.re % 3 : ℤ) : ℝ)))) *
        ((dirichletSum (boxHalfWidth z) β2) ^ 3 * e1 (-(β2 * ((z.im % 3 : ℤ) : ℝ)))) := by
        rw [h1, h2]

lemma singularIntegral2D_eq_mul (z : ZS3) (δ : ℝ) :
    singularIntegral2D z δ =
      singularIntegral1D (boxHalfWidth z) (z.re % 3) δ *
      singularIntegral1D (boxHalfWidth z) (z.im % 3) δ := by
  unfold singularIntegral2D QGold5Mitsui.singularIntegral1D
  simp_rw [boxKernel_cube_mul_e2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

/-! ### Section 2: size of the box half-width for `160000 ≤ qnorm z` -/

lemma sqrt_qnorm_div_two_hundred_le_boxHalfWidth {z : ZS3} (hN : 160000 ≤ qnorm z) :
    Real.sqrt (qnorm z : ℝ) / 200 ≤ (boxHalfWidth z : ℝ) := by
  have hM400 : (400 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := by
    have : Real.sqrt (160000 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hN)
    rwa [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  unfold boxHalfWidth
  have hlt := Nat.lt_floor_add_one (Real.sqrt (qnorm z : ℝ) / 100)
  linarith

lemma four_le_boxHalfWidth {z : ZS3} (hN : 160000 ≤ qnorm z) : 4 ≤ boxHalfWidth z := by
  have hM400 : (400 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := by
    have : Real.sqrt (160000 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hN)
    rwa [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  unfold boxHalfWidth
  exact Nat.le_floor (by push_cast; linarith)

/-! ### Section 3: 2D singular integral main theorem -/

theorem singularIntegral2D_lower_bound {z : ZS3} {δ : ℝ}
    (hN : 160000 ≤ qnorm z) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_large : 1 / (8 * δ ^ 2) ≤ (boxHalfWidth z : ℝ) ^ 2 / 8) :
    (qnorm z : ℝ) ^ 2 / (64 * (200 : ℝ) ^ 4) ≤ (singularIntegral2D z δ).re ∧
    (singularIntegral2D z δ).im = 0 := by
  have hL_ge := sqrt_qnorm_div_two_hundred_le_boxHalfWidth hN
  have hL4 : 4 ≤ boxHalfWidth z := four_le_boxHalfWidth hN
  have hr1_0 : 0 ≤ z.re % 3 := Int.emod_nonneg z.re (by decide)
  have hr1_2 : z.re % 3 ≤ 2 := by
    have := Int.emod_lt_of_pos z.re (by decide : (0 : ℤ) < 3); omega
  have hr2_0 : 0 ≤ z.im % 3 := Int.emod_nonneg z.im (by decide)
  have hr2_2 : z.im % 3 ≤ 2 := by
    have := Int.emod_lt_of_pos z.im (by decide : (0 : ℤ) < 3); omega
  have h1 := singularIntegral1D_lower hL4 hr1_0 hr1_2 hδ0 hδ1
  have h2 := singularIntegral1D_lower hL4 hr2_0 hr2_2 hδ0 hδ1
  have him1 := singularIntegral1D_im_eq_zero (boxHalfWidth z) (z.re % 3) δ
  have him2 := singularIntegral1D_im_eq_zero (boxHalfWidth z) (z.im % 3) δ
  rw [singularIntegral2D_eq_mul]
  constructor
  · rw [Complex.mul_re, him1, him2, mul_zero, sub_zero]
    have h1' : (boxHalfWidth z : ℝ) ^ 2 / 8 ≤
        (singularIntegral1D (boxHalfWidth z) (z.re % 3) δ).re := by
      linarith
    have h2' : (boxHalfWidth z : ℝ) ^ 2 / 8 ≤
        (singularIntegral1D (boxHalfWidth z) (z.im % 3) δ).re := by
      linarith
    have hL2 : (qnorm z : ℝ) / (200 : ℝ) ^ 2 ≤ (boxHalfWidth z : ℝ) ^ 2 := by
      have hsq : (Real.sqrt (qnorm z : ℝ) / 200) ^ 2 ≤ (boxHalfWidth z : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL_ge 2
      rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hprod : ((boxHalfWidth z : ℝ) ^ 2 / 8) * ((boxHalfWidth z : ℝ) ^ 2 / 8) ≤
        (singularIntegral1D (boxHalfWidth z) (z.re % 3) δ).re *
        (singularIntegral1D (boxHalfWidth z) (z.im % 3) δ).re :=
      mul_le_mul h1' h2' (by positivity)
        (by linarith [show (0 : ℝ) ≤ (boxHalfWidth z : ℝ) ^ 2 / 8 by positivity])
    have hL4_pow : (qnorm z : ℝ) ^ 2 / (64 * (200 : ℝ) ^ 4) ≤
        ((boxHalfWidth z : ℝ) ^ 2 / 8) * ((boxHalfWidth z : ℝ) ^ 2 / 8) := by
      have hmul := mul_le_mul hL2 hL2 (by positivity) (by positivity)
      nlinarith
    exact hL4_pow.trans hprod
  · rw [Complex.mul_im, him1, him2]; ring

end ZS3Mitsui
