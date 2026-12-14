import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Lattice
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Characters
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1b
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL2
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Smooth
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Smooth

/-!
# ZS3Siegel1a: analytic continuation of `qLFunction χ a 0` to `Re s > 0` (`χ ≠ 1`)

Port of Section 1 of the template file QGold5Siegel1 (HECKE_DESIGN 3.5, first half). Namespace
`ZS3Mitsui`. Depends on Mathlib, ZS3Arithmetic, ZS3Lattice, ZS3Characters, ZS3HeckeL1b,
ZS3HeckeL2, ZS3Smooth and the template module QGold5Smooth (for the field free
`QGold5Mitsui.qStep`, `QGold5Mitsui.qEta`, `QGold5Mitsui.qEta_sum_three`,
`QGold5Mitsui.summable_int_pair_sq_rpow`, ...). Section 2 of the template (Landau) is the file
ZS3Siegel1b.

## PUBLIC DECLARATIONS (exact statements)

There is exactly one public declaration, with the name and statement of HECKE_DESIGN 3.5
(NO deviation from the blueprint):

```
theorem exists_qLFunction_analytic_pos_re {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ eta = 1) (a : Bool) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → Lext s = qLFunction χ a 0 s
```

## PRIVATE DECLARATIONS (not visible downstream; listed for orientation)

* `emb_linear_lower_bound {d : ZS3} (hd : d ≠ 0) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∀ x y : ℝ, c_d * (1 + x ^ 2 + y ^ 2) ≤
      1 + (emb1 d * (x + y * Real.sqrt 3)) ^ 2 + (sg * (emb2 d * (x - y * Real.sqrt 3))) ^ 2`
* `summable_qKernel_shift` (summability of the kernel over a shifted lattice, for `1 < Re s`).
* `kernel_lattice_sum_analytic {d : ZS3} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1)
    (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        Summable (fun z : ZS3 => qCharEval χ z * qKernel s (emb1 z) (sg * emb2 z)) ∧
        A s = ∑' z : ZS3, qCharEval χ z * qKernel s (emb1 z) (sg * emb2 z)`
  (the statement of the blueprint recipe, step 1).

## DIFFERENCES FROM THE TEMPLATE (QGold5Siegel1 Section 1)

* The 590 line template proof is factored into the sign-parametrised lemma
  `kernel_lattice_sum_analytic` (telescoping over the residue classes mod `d`, second
  differences along lines) and the evaluation in the main theorem.
* Basis `x + y * sqrt 3`, `x - y * sqrt 3`; `phi - phiBar = sqrt 5` became `2 * sqrt 3`;
  `Kvec = (emb1 d) ^ 2 * 4 + (emb2 d) ^ 2 * 4`; kernel constant `20` became `30`
  (`qKernel_support_bounds`, `qKernel_line_second_diff` of ZS3Smooth).
* The sign `sg` enters through the second argument `sg * emb2 z` of the kernel; the second
  difference lemma is called with direction vectors `(emb1 d, sg * emb2 d)` and
  `(emb1 d * sqrt 3, -(sg * emb2 d * sqrt 3))`.
* Main theorem: `Lext s = 1 + A₊ s + τ * A₋ s` with `τ = -1` if `a = true` and `τ = 1`
  otherwise, where `A₊`, `A₋` are the two quadrant sums (`sg = 1`, `sg = -1`). For `1 < Re s`
  the sum is fibred over `qnorm` and the orbits `etaZpow k * y`, `y ∈ qRepNormSet n`,
  `k ∈ {-1, 0, 1}`; on an element with `0 < emb1 z` exactly one kernel is nonzero and its
  weight is `sgnPow a z`.
* The hypothesis is still `χ ≠ 1` (the telescoping needs the vanishing of the complete
  character sum); the character `(1, true, 0)` is NOT covered here.
-/

namespace ZS3Mitsui

open Complex Real Filter Topology Set Finset MeasureTheory
open scoped BigOperators
open QGold5Mitsui (qStep qEta qStep_of_le_zero qStep_of_one_le qEta_eq_zero_of_le
  qEta_eq_zero_of_ge qEta_sum_three summable_int_pair_sq_rpow)

noncomputable section

/-!
### Section 1: lower bound for the pair of linear forms and summability of the kernel
-/

private lemma emb_linear_lower_bound {d : ZS3} (hd : d ≠ 0) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∀ x y : ℝ,
      c_d * (1 + x ^ 2 + y ^ 2) ≤
        1 + (emb1 d * (x + y * Real.sqrt 3)) ^ 2 +
          (sg * (emb2 d * (x - y * Real.sqrt 3))) ^ 2 := by
  have he1d : emb1 d ≠ 0 := emb1_ne_zero hd
  have he2d : emb2 d ≠ 0 := emb2_ne_zero hd
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  let A : ℝ := 1 / |emb1 d| + 1 / |emb2 d|
  have hA : 0 < A := by dsimp [A]; positivity
  let K : ℝ := max 1 (10 * A ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1 / K, by positivity, fun x y => ?_⟩
  rw [mul_pow sg, hsg2, one_mul]
  set u := emb1 d * (x + y * Real.sqrt 3)
  set v := emb2 d * (x - y * Real.sqrt 3)
  have hu_eq : x + y * Real.sqrt 3 = u / emb1 d := by dsimp [u]; field_simp [he1d]
  have hv_eq : x - y * Real.sqrt 3 = v / emb2 d := by dsimp [v]; field_simp [he2d]
  have h23pos : 0 < 2 * Real.sqrt 3 := by linarith only [sqrt3_pos]
  have hy_eq : y = (u / emb1 d - v / emb2 d) / (2 * Real.sqrt 3) := by
    have h1 : y * (2 * Real.sqrt 3) = u / emb1 d - v / emb2 d := by linarith only [hu_eq, hv_eq]
    exact (eq_div_iff h23pos.ne').mpr h1
  have hsq_ge2 : (2 : ℝ) ≤ 2 * Real.sqrt 3 := by linarith only [one_lt_sqrt3]
  have hsqrt_le2 : Real.sqrt 3 ≤ 2 := sqrt3_lt_two.le
  have hy_abs : |y| ≤ (|u| / |emb1 d| + |v| / |emb2 d|) / 2 := by
    rw [hy_eq, abs_div, abs_of_pos h23pos]
    calc |u / emb1 d - v / emb2 d| / (2 * Real.sqrt 3)
        ≤ (|u / emb1 d| + |v / emb2 d|) / (2 * Real.sqrt 3) :=
          div_le_div_of_nonneg_right (abs_sub _ _) h23pos.le
      _ ≤ (|u| / |emb1 d| + |v| / |emb2 d|) / 2 := by
          rw [abs_div, abs_div]
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq_ge2
  have hx_abs : |x| ≤ 2 * (|u| / |emb1 d| + |v| / |emb2 d|) := by
    have hx_eq : x = u / emb1 d - y * Real.sqrt 3 := by linarith only [hu_eq]
    rw [hx_eq]
    have h1 : |u / emb1 d - y * Real.sqrt 3| ≤ |u / emb1 d| + |y * Real.sqrt 3| := abs_sub _ _
    have h2 : |u / emb1 d| = |u| / |emb1 d| := abs_div u (emb1 d)
    have h3 : |y * Real.sqrt 3| = |y| * Real.sqrt 3 := by rw [abs_mul, abs_of_pos sqrt3_pos]
    have h4 : |y| * Real.sqrt 3 ≤ ((|u| / |emb1 d| + |v| / |emb2 d|) / 2) * 2 :=
      mul_le_mul hy_abs hsqrt_le2 sqrt3_pos.le (by positivity)
    have h5 : 0 ≤ |v| / |emb2 d| := by positivity
    linarith only [h1, h2, h3, h4, h5]
  have hsum_le : |u| / |emb1 d| + |v| / |emb2 d| ≤ A * Real.sqrt (u ^ 2 + v ^ 2) := by
    have hu_le : |u| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg v])
    have hv_le : |v| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg u])
    calc |u| / |emb1 d| + |v| / |emb2 d|
        ≤ Real.sqrt (u ^ 2 + v ^ 2) / |emb1 d| + Real.sqrt (u ^ 2 + v ^ 2) / |emb2 d| :=
          (add_le_add (div_le_div_of_nonneg_right hu_le (abs_nonneg _))
            (div_le_div_of_nonneg_right hv_le (abs_nonneg _)))
      _ = A * Real.sqrt (u ^ 2 + v ^ 2) := by dsimp [A]; ring
  have hxy_sq : x ^ 2 + y ^ 2 ≤ 10 * A ^ 2 * (u ^ 2 + v ^ 2) := by
    have hx2 : x ^ 2 ≤ 4 * (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg x)
        (hx_abs.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))) 2
      rw [sq_abs] at h1
      linarith only [h1, show (2 * (A * Real.sqrt (u ^ 2 + v ^ 2))) ^ 2 =
        4 * (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 by ring]
    have hy2 : y ^ 2 ≤ (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg y)
        (hy_abs.trans ((div_le_self (by positivity) (by norm_num)).trans hsum_le)) 2
      rwa [sq_abs] at h1
    have hsqA : (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 = A ^ 2 * (u ^ 2 + v ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsqA] at hx2 hy2
    have hnn : 0 ≤ A ^ 2 * (u ^ 2 + v ^ 2) := by positivity
    linarith only [hx2, hy2, hnn]
  rw [one_div, inv_mul_le_iff₀ hK]
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 10 * A ^ 2 ≤ K := le_max_right _ _
  have h2 : 10 * A ^ 2 * (u ^ 2 + v ^ 2) ≤ K * (u ^ 2 + v ^ 2) :=
    mul_le_mul_of_nonneg_right hK2 (by positivity)
  linarith only [hK1, hxy_sq, h2]

private lemma summable_qKernel_shift {d : ZS3} {sg c_d : ℝ} (hc_d_pos : 0 < c_d)
    (hlin : ∀ x y : ℝ, c_d * (1 + x ^ 2 + y ^ 2) ≤
      1 + (emb1 d * (x + y * Real.sqrt 3)) ^ 2 + (sg * (emb2 d * (x - y * Real.sqrt 3))) ^ 2)
    {s : ℂ} (hs : 1 < s.re) (c1 c2 : ℝ) :
    Summable (fun ab : ℤ × ℤ =>
      qKernel s (emb1 d * (((ab.1 : ℝ) + c1) + ((ab.2 : ℝ) + c2) * Real.sqrt 3))
        (sg * (emb2 d * (((ab.1 : ℝ) + c1) - ((ab.2 : ℝ) + c2) * Real.sqrt 3)))) := by
  have hs0 : 0 < s.re := by linarith only [hs]
  let M : ℝ := |c1| + |c2| + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg c1, abs_nonneg c2]
  have hs1 : 0 < s.re - 1 := by linarith only [hs]
  have hdom := (summable_int_pair_sq_rpow hs1).mul_left
    ((30 : ℝ) ^ s.re * (5 * M ^ 2 / c_d) ^ s.re)
  refine Summable.of_norm_bounded hdom fun ab => ?_
  set u := emb1 d * (((ab.1 : ℝ) + c1) + ((ab.2 : ℝ) + c2) * Real.sqrt 3)
  set v := sg * (emb2 d * (((ab.1 : ℝ) + c1) - ((ab.2 : ℝ) + c2) * Real.sqrt 3))
  by_cases h0 : qKernel s u v = 0
  · rw [h0, norm_zero]; positivity
  have hsupp := qKernel_support_bounds h0
  rcases hsupp with ⟨hu, hv, _huv, _, _, _, _, hQ30⟩
  have hnorm : ‖qKernel s u v‖ ≤ (u * v) ^ (-s.re) := norm_qKernel_le hu hv
  have hga : (ab.1 : ℝ) ^ 2 ≤ 2 * ((ab.1 : ℝ) + c1) ^ 2 + 2 * M ^ 2 := by
    have h1 : |(ab.1 : ℝ)| ≤ |(ab.1 : ℝ) + c1| + M := by
      have habs := abs_sub_abs_le_abs_sub (ab.1 : ℝ) ((ab.1 : ℝ) + c1)
      rw [show (ab.1 : ℝ) - ((ab.1 : ℝ) + c1) = -c1 by ring, abs_neg] at habs
      have h2 : |c1| ≤ M := by dsimp [M]; linarith only [abs_nonneg c2]
      linarith only [habs, h2]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith only [h2, sq_nonneg (|(ab.1 : ℝ) + c1| - M), sq_abs ((ab.1 : ℝ) + c1)]
  have hgb : (ab.2 : ℝ) ^ 2 ≤ 2 * ((ab.2 : ℝ) + c2) ^ 2 + 2 * M ^ 2 := by
    have h1 : |(ab.2 : ℝ)| ≤ |(ab.2 : ℝ) + c2| + M := by
      have habs := abs_sub_abs_le_abs_sub (ab.2 : ℝ) ((ab.2 : ℝ) + c2)
      rw [show (ab.2 : ℝ) - ((ab.2 : ℝ) + c2) = -c2 by ring, abs_neg] at habs
      have h2 : |c2| ≤ M := by dsimp [M]; linarith only [abs_nonneg c1]
      linarith only [habs, h2]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith only [h2, sq_nonneg (|(ab.2 : ℝ) + c2| - M), sq_abs ((ab.2 : ℝ) + c2)]
  have hM2 : 1 ≤ M ^ 2 := by nlinarith only [hM1]
  have h12 : 1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 ≤
      5 * M ^ 2 * (1 + ((ab.1 : ℝ) + c1) ^ 2 + ((ab.2 : ℝ) + c2) ^ 2) := by
    have hx2 : 0 ≤ ((ab.1 : ℝ) + c1) ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ ((ab.2 : ℝ) + c2) ^ 2 := sq_nonneg _
    have h1 : 2 * ((ab.1 : ℝ) + c1) ^ 2 ≤ 5 * M ^ 2 * ((ab.1 : ℝ) + c1) ^ 2 := by
      nlinarith only [hM2, hx2]
    have h2 : 2 * ((ab.2 : ℝ) + c2) ^ 2 ≤ 5 * M ^ 2 * ((ab.2 : ℝ) + c2) ^ 2 := by
      nlinarith only [hM2, hy2]
    linarith only [hga, hgb, hM2, h1, h2]
  have hlin' : c_d * (1 + ((ab.1 : ℝ) + c1) ^ 2 + ((ab.2 : ℝ) + c2) ^ 2) ≤ 1 + u ^ 2 + v ^ 2 :=
    hlin ((ab.1 : ℝ) + c1) ((ab.2 : ℝ) + c2)
  have hlb : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / (30 * (5 * M ^ 2 / c_d)) ≤ u * v := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hlin' (by positivity : 0 ≤ 5 * M ^ 2)
    have h2 : 1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 ≤
        (5 * M ^ 2 / c_d) * (1 + u ^ 2 + v ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_d_pos]
      nlinarith only [h12, h1, hc_d_pos]
    have h3 := mul_le_mul_of_nonneg_left hQ30 (by positivity : 0 ≤ 5 * M ^ 2 / c_d)
    linarith only [h2, h3]
  calc ‖qKernel s u v‖
      ≤ (u * v) ^ (-s.re) := hnorm
    _ ≤ ((1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / (30 * (5 * M ^ 2 / c_d))) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlb (by linarith only [hs0])
    _ = (30 : ℝ) ^ s.re * (5 * M ^ 2 / c_d) ^ s.re *
          (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-((s.re - 1) + 1)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          Real.mul_rpow (by norm_num) (by positivity), show -((s.re - 1) + 1) = -s.re by ring]
        ring

/-!
### Section 2: the sign-parametrised quadrant sum and its continuation to `Re s > 0`
-/

set_option maxHeartbeats 800000 in
/-- The sum of `χ(z) K_s(emb1 z, sg * emb2 z)` over the lattice, continued to `Re s > 0` by
second-order telescoping over the residue classes mod `d` (`sg = 1`: elements of positive norm
and positive first embedding; `sg = -1`: negative norm and positive first embedding). -/
private lemma kernel_lattice_sum_analytic {d : ZS3} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1)
    (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        Summable (fun z : ZS3 => qCharEval χ z * qKernel s (emb1 z) (sg * emb2 z)) ∧
        A s = ∑' z : ZS3, qCharEval χ z * qKernel s (emb1 z) (sg * emb2 z) := by
  letI : Fintype (QMod d) := fintypeQMod hd
  choose rep hrep using fun r : QMod d => qModMk_surjective d r
  have he1d : emb1 d ≠ 0 := emb1_ne_zero hd
  have he2d : emb2 d ≠ 0 := emb2_ne_zero hd
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  have hsq3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  let α₂ : QMod d → ℝ := fun r =>
    (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) / (2 * Real.sqrt 3)
  let α₁ : QMod d → ℝ := fun r => emb1 (rep r) / emb1 d - α₂ r * Real.sqrt 3
  have hα_emb1 : ∀ r : QMod d, emb1 d * (α₁ r + α₂ r * Real.sqrt 3) = emb1 (rep r) := fun r => by
    dsimp [α₁]; field_simp [he1d]; ring
  have hα_emb2 : ∀ r : QMod d, emb2 d * (α₁ r - α₂ r * Real.sqrt 3) = emb2 (rep r) := fun r => by
    have hstep : α₁ r - α₂ r * Real.sqrt 3 = emb2 (rep r) / emb2 d := by
      have h2 : α₂ r * (2 * Real.sqrt 3) = emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d := by
        dsimp [α₂]
        exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsq3)
      dsimp [α₁]
      linarith only [h2]
    rw [hstep, mul_div_cancel₀ _ he2d]
  let H : ℂ → ℝ → ℝ → ℂ := fun s x y =>
    qKernel s (emb1 d * (x + y * Real.sqrt 3)) (sg * (emb2 d * (x - y * Real.sqrt 3)))
  have hH_lattice : ∀ (s : ℂ) (a b : ℤ) (r : QMod d),
      H s ((a : ℝ) + α₁ r) ((b : ℝ) + α₂ r) =
        qKernel s (emb1 (d * ⟨a, b⟩ + rep r)) (sg * emb2 (d * ⟨a, b⟩ + rep r)) := by
    intro s a b r
    dsimp only [H]
    congr 1
    · rw [emb1_add, emb1_mul, ← hα_emb1 r]; simp only [emb1]; ring
    · rw [emb2_add, emb2_mul, ← hα_emb2 r]; simp only [emb2]; ring
  let Rterm : ℤ × ℤ → ℂ → ℂ := fun ab s =>
    ∑ r : QMod d, χ r *
      ((H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
        (α₂ r : ℂ) *
          (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) +
       (H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
        (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))))
  obtain ⟨c_d, hc_d_pos, hlin⟩ := emb_linear_lower_bound hd sg hsg
  let Mα : ℝ := 1 + ∑ r : QMod d, (|α₁ r| + |α₂ r|)
  have hMα_ge1 : 1 ≤ Mα := by
    have : 0 ≤ ∑ r : QMod d, (|α₁ r| + |α₂ r|) :=
      Finset.sum_nonneg fun r _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp [Mα]; linarith only [this]
  have hα_le : ∀ r : QMod d, |α₁ r| ≤ Mα ∧ |α₂ r| ≤ Mα := fun r => by
    have hle : |α₁ r| + |α₂ r| ≤ ∑ r' : QMod d, (|α₁ r'| + |α₂ r'|) :=
      Finset.single_le_sum (f := fun r' : QMod d => |α₁ r'| + |α₂ r'|)
        (fun r' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ r)
    constructor <;> dsimp [Mα] <;> linarith only [hle, abs_nonneg (α₁ r), abs_nonneg (α₂ r)]
  have hshift_geom : ∀ (a b : ℤ) (x y : ℝ), |x - (a : ℝ)| ≤ Mα + 1 → |y - (b : ℝ)| ≤ Mα + 1 →
      1 + (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 5 * (Mα + 1) ^ 2 * (1 + x ^ 2 + y ^ 2) := by
    intro a b x y hx hy
    have ha : (a : ℝ) ^ 2 ≤ 2 * x ^ 2 + 2 * (Mα + 1) ^ 2 := by
      have h1 : |(a : ℝ)| ≤ |x| + (Mα + 1) := by
        have := abs_sub_abs_le_abs_sub (a : ℝ) x
        rw [abs_sub_comm] at this
        linarith only [this, hx]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      nlinarith only [h2, sq_nonneg (|x| - (Mα + 1)), sq_abs x]
    have hb : (b : ℝ) ^ 2 ≤ 2 * y ^ 2 + 2 * (Mα + 1) ^ 2 := by
      have h1 : |(b : ℝ)| ≤ |y| + (Mα + 1) := by
        have := abs_sub_abs_le_abs_sub (b : ℝ) y
        rw [abs_sub_comm] at this
        linarith only [this, hy]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      nlinarith only [h2, sq_nonneg (|y| - (Mα + 1)), sq_abs y]
    have hM2 : 1 ≤ (Mα + 1) ^ 2 := by nlinarith only [hMα_ge1]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h1 : 2 * x ^ 2 ≤ 5 * (Mα + 1) ^ 2 * x ^ 2 := by nlinarith only [hM2, hx2]
    have h2 : 2 * y ^ 2 ≤ 5 * (Mα + 1) ^ 2 * y ^ 2 := by nlinarith only [hM2, hy2]
    linarith only [ha, hb, hM2, h1, h2]
  let Kgeo : ℝ := 5 * (Mα + 1) ^ 2 / c_d
  have hKgeo_pos : 0 < Kgeo := by dsimp [Kgeo]; positivity
  let Kvec : ℝ := (emb1 d) ^ 2 * 4 + (emb2 d) ^ 2 * 4
  have hKvec_nn : 0 ≤ Kvec := by dsimp [Kvec]; positivity
  have hRterm_le : ∀ (ab : ℤ × ℤ) (s : ℂ), 0 < s.re →
      ‖Rterm ab s‖ ≤
        (Fintype.card (QMod d) : ℝ) * (2 * Mα * (Mα + 1)) *
          (10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (30 : ℝ) ^ (s.re + 1) * Kvec) *
          Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1) := by
    intro ab s hs
    dsimp only [Rterm]
    calc ‖∑ r : QMod d, _‖
        ≤ ∑ r : QMod d, ‖χ r * _‖ := norm_sum_le _ _
      _ ≤ ∑ _r : QMod d, (2 * Mα * (Mα + 1)) *
            (10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (30 : ℝ) ^ (s.re + 1) * Kvec) *
            (Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (norm_qChar_le_one hd χ r)).trans ?_
          set M_ab : ℝ := Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1)
          have hM_bound : ∀ x y : ℝ, |x - (ab.1 : ℝ)| ≤ Mα + 1 → |y - (ab.2 : ℝ)| ≤ Mα + 1 →
              (1 + (emb1 d * (x + y * Real.sqrt 3)) ^ 2 +
                (sg * (emb2 d * (x - y * Real.sqrt 3))) ^ 2) ^ (-s.re - 1) ≤ M_ab := by
            intro x y hx hy
            have h1 := hshift_geom ab.1 ab.2 x y hx hy
            have h2 := hlin x y
            have h3 : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / Kgeo ≤
                1 + (emb1 d * (x + y * Real.sqrt 3)) ^ 2 +
                  (sg * (emb2 d * (x - y * Real.sqrt 3))) ^ 2 := by
              rw [div_le_iff₀ hKgeo_pos]
              dsimp [Kgeo]
              rw [mul_div_assoc', le_div_iff₀ hc_d_pos]
              have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5 * (Mα + 1) ^ 2)
              have hcomm : 5 * (Mα + 1) ^ 2 * (c_d * (1 + x ^ 2 + y ^ 2)) =
                  c_d * (5 * (Mα + 1) ^ 2 * (1 + x ^ 2 + y ^ 2)) := by ring
              have h1c := mul_le_mul_of_nonneg_left h1 hc_d_pos.le
              linarith only [h1c, hmul, hcomm]
            have hbase_pos : 0 < (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / Kgeo := by positivity
            have h4 := Real.rpow_le_rpow_of_nonpos hbase_pos h3
              (show -s.re - 1 ≤ 0 by linarith only [hs])
            refine h4.trans_eq ?_
            dsimp [M_ab]
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow hKgeo_pos.le, ← Real.rpow_neg hKgeo_pos.le,
              show -(-s.re - 1) = s.re + 1 by ring, mul_comm]
          have hy_diff := qKernel_line_second_diff hs
            (emb1 d * (((ab.1 : ℝ) + α₁ r) + (ab.2 : ℝ) * Real.sqrt 3))
            (sg * (emb2 d * (((ab.1 : ℝ) + α₁ r) - (ab.2 : ℝ) * Real.sqrt 3)))
            (emb1 d * Real.sqrt 3) (-(sg * emb2 d * Real.sqrt 3)) (α₂ r)
          rcases hy_diff with ⟨Cy, _, hCy_eq, hy_bnd⟩
          have hy_norm : ‖H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
              H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
              (α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
                H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))‖ ≤
              Mα * (Mα + 1) *
                (10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (30 : ℝ) ^ (s.re + 1) * Kvec) * M_ab := by
            have hby := hy_bnd M_ab fun t ht1 ht2 => by
              have ht_abs : |t| ≤ Mα + 1 := by
                have h1 : -(Mα + 1) ≤ min 0 (min 1 (α₂ r)) :=
                  le_min (by linarith only [hMα_ge1]) (le_min (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).2).1]))
                have h2 : max 0 (max 1 (α₂ r)) ≤ Mα + 1 :=
                  max_le (by linarith only [hMα_ge1]) (max_le (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).2).2]))
                rw [abs_le]; constructor <;> linarith only [h1, h2, ht1, ht2]
              convert hM_bound ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + t)
                (by rw [add_sub_cancel_left]; linarith only [(hα_le r).1])
                (by rw [add_sub_cancel_left]; exact ht_abs) using 2 <;> ring
            have hconv : ‖H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
                H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
                (α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
                  H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))‖ ≤
                |α₂ r| * (|α₂ r| + 1) * Cy * M_ab := by
              convert hby using 3 <;> dsimp [H] <;> congr 1 <;> ring
            refine hconv.trans ?_
            rw [hCy_eq]
            have hkv : (emb1 d * Real.sqrt 3) ^ 2 + (-(sg * emb2 d * Real.sqrt 3)) ^ 2 ≤ Kvec := by
              have e : (emb1 d * Real.sqrt 3) ^ 2 + (-(sg * emb2 d * Real.sqrt 3)) ^ 2 =
                  emb1 d ^ 2 * Real.sqrt 3 ^ 2 + sg ^ 2 * (emb2 d ^ 2 * Real.sqrt 3 ^ 2) := by
                ring
              rw [e, sqrt3_sq, hsg2]
              dsimp [Kvec]; nlinarith only [sq_nonneg (emb1 d), sq_nonneg (emb2 d)]
            have ha2 : |α₂ r| * (|α₂ r| + 1) ≤ Mα * (Mα + 1) :=
              mul_le_mul (hα_le r).2 (by linarith only [(hα_le r).2]) (by positivity)
                (by linarith only [hMα_ge1])
            gcongr
          have hx_diff := qKernel_line_second_diff hs
            (emb1 d * ((ab.1 : ℝ) + (ab.2 : ℝ) * Real.sqrt 3))
            (sg * (emb2 d * ((ab.1 : ℝ) - (ab.2 : ℝ) * Real.sqrt 3)))
            (emb1 d) (sg * emb2 d) (α₁ r)
          rcases hx_diff with ⟨Cx, _, hCx_eq, hx_bnd⟩
          have hx_norm : ‖H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
              (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))‖ ≤
              Mα * (Mα + 1) *
                (10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (30 : ℝ) ^ (s.re + 1) * Kvec) * M_ab := by
            have hbx := hx_bnd M_ab fun t ht1 ht2 => by
              have ht_abs : |t| ≤ Mα + 1 := by
                have h1 : -(Mα + 1) ≤ min 0 (min 1 (α₁ r)) :=
                  le_min (by linarith only [hMα_ge1]) (le_min (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).1).1]))
                have h2 : max 0 (max 1 (α₁ r)) ≤ Mα + 1 :=
                  max_le (by linarith only [hMα_ge1]) (max_le (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).1).2]))
                rw [abs_le]; constructor <;> linarith only [h1, h2, ht1, ht2]
              convert hM_bound ((ab.1 : ℝ) + t) (ab.2 : ℝ)
                (by rw [add_sub_cancel_left]; exact ht_abs)
                (by rw [sub_self, abs_zero]; linarith only [hMα_ge1]) using 2 <;> ring
            have hconv : ‖H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
                (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))‖ ≤
                |α₁ r| * (|α₁ r| + 1) * Cx * M_ab := by
              convert hbx using 3 <;> dsimp [H] <;> congr 1 <;> ring
            refine hconv.trans ?_
            rw [hCx_eq]
            have hkv : emb1 d ^ 2 + (sg * emb2 d) ^ 2 ≤ Kvec := by
              rw [mul_pow, hsg2, one_mul]
              dsimp [Kvec]; nlinarith only [sq_nonneg (emb1 d), sq_nonneg (emb2 d)]
            have ha1 : |α₁ r| * (|α₁ r| + 1) ≤ Mα * (Mα + 1) :=
              mul_le_mul (hα_le r).1 (by linarith only [(hα_le r).1]) (by positivity)
                (by linarith only [hMα_ge1])
            gcongr
          exact (norm_add_le _ _).trans (by linarith only [hy_norm, hx_norm])
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Step 1: the series of the `Rterm` is holomorphic on `{s : ℂ | 0 < s.re}`
  have htail_diff : DifferentiableOn ℂ (fun s => ∑' ab : ℤ × ℤ, Rterm ab s) {s : ℂ | 0 < s.re} := by
    have hRterm_diff : ∀ ab : ℤ × ℤ, Differentiable ℂ (Rterm ab) := by
      intro ab; dsimp only [Rterm]
      refine Differentiable.fun_sum fun r _ => (differentiable_const _).mul ?_
      have hH_d : ∀ x y : ℝ, Differentiable ℂ (fun s => H s x y) :=
        fun x y => qKernel_differentiable _ _
      exact (((hH_d _ _).sub (hH_d _ _)).sub
          ((differentiable_const _).mul ((hH_d _ _).sub (hH_d _ _)))).add
        (((hH_d _ _).sub (hH_d _ _)).sub
          ((differentiable_const _).mul ((hH_d _ _).sub (hH_d _ _))))
    intro s₀ hs₀
    change 0 < s₀.re at hs₀
    set ρ : ℝ := s₀.re / 2
    have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hs₀]
    set R0 : ℝ := ‖s₀‖ + 1
    have hR0 : 0 < R0 := by dsimp [R0]; positivity
    let U : Set ℂ := {s : ℂ | ρ < s.re ∧ ‖s‖ < R0}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hs₀_U : s₀ ∈ U := ⟨by dsimp [ρ]; linarith only [hs₀], by dsimp [R0]; linarith only⟩
    let C_U : ℝ := (Fintype.card (QMod d) : ℝ) * (2 * Mα * (Mα + 1)) *
        (10 ^ 7 * (1 + R0 + R0 ^ 2) * (30 : ℝ) ^ (R0 + 1) * Kvec) *
        (max 1 Kgeo) ^ (R0 + 1)
    have hu_summ : Summable (fun ab : ℤ × ℤ =>
        C_U * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1))) :=
      (summable_int_pair_sq_rpow hρ).mul_left C_U
    have hterm_le : ∀ (ab : ℤ × ℤ) (s : ℂ), s ∈ U →
        ‖Rterm ab s‖ ≤ C_U * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1)) := by
      intro ab s ⟨hsρ, hsR⟩
      have hs0 : 0 < s.re := hρ.trans hsρ
      have hsre_le : s.re ≤ R0 := (Complex.re_le_norm s).trans hsR.le
      have hb := hRterm_le ab s hs0
      refine hb.trans ?_
      have h1 : 1 + ‖s‖ + ‖s‖ ^ 2 ≤ 1 + R0 + R0 ^ 2 := by
        have : ‖s‖ ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (norm_nonneg s) hsR.le 2
        linarith only [hsR, this]
      have h2 : (30 : ℝ) ^ (s.re + 1) ≤ (30 : ℝ) ^ (R0 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsre_le])
      have h3 : Kgeo ^ (s.re + 1) ≤ (max 1 Kgeo) ^ (R0 + 1) := by
        calc Kgeo ^ (s.re + 1) ≤ (max 1 Kgeo) ^ (s.re + 1) :=
              Real.rpow_le_rpow hKgeo_pos.le (le_max_right _ _) (by linarith only [hs0])
          _ ≤ (max 1 Kgeo) ^ (R0 + 1) :=
              Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith only [hsre_le])
      have h4 : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1) ≤
          (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le
          (by linarith only [sq_nonneg (ab.1 : ℝ), sq_nonneg (ab.2 : ℝ)])
          (by linarith only [hsρ])
      dsimp only [C_U]
      gcongr
    have hdiffU := differentiableOn_tsum_of_summable_norm hu_summ
      (fun ab => (hRterm_diff ab).differentiableOn) hU_open hterm_le
    exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_U)).differentiableWithinAt
  -- Step 2: for `1 < s.re` the series is the lattice sum of `χ(z) K_s(emb1 z, sg * emb2 z)`
  refine ⟨fun s => ∑' ab : ℤ × ℤ, Rterm ab s, htail_diff, fun s hs => ?_⟩
  have hH_summ_shift : ∀ (c1 c2 : ℝ),
      Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c1) ((ab.2 : ℝ) + c2)) :=
    fun c1 c2 => summable_qKernel_shift hc_d_pos hlin hs c1 c2
  have htele : ∑' ab : ℤ × ℤ, Rterm ab s =
      ∑' ab : ℤ × ℤ, ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) := by
    have hsumm_r : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
        χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) := fun r =>
      (hH_summ_shift (α₁ r) (α₂ r)).mul_left (χ r)
    have hsumm_x1 : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
        χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
          H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) :=
      fun r => (((hH_summ_shift (α₁ r) 1).sub
        (by simpa using hH_summ_shift (α₁ r) 0)).mul_left _).mul_left _
    have hsumm_y1 : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
        χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) :=
      fun r => by
        have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift 1 0
        have h2 : Summable (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift 0 0
        exact ((h1.sub h2).mul_left _).mul_left _
    have hshift_zero_b : ∀ (c : ℝ),
        ∑' ab : ℤ × ℤ, (H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1) -
          H s ((ab.1 : ℝ) + c) (ab.2 : ℝ)) = 0 := by
      intro c
      have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1)) := by
        simpa using hH_summ_shift c 1
      have h2 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) (ab.2 : ℝ)) := by
        simpa using hH_summ_shift c 0
      rw [h1.tsum_sub h2]
      let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))
      have heq : ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1) =
          ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + c) (ab.2 : ℝ) := by
        have := e.tsum_eq (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) (ab.2 : ℝ))
        simpa [e, Int.cast_add, Int.cast_one] using this
      rw [heq, sub_self]
    have hshift_zero_a :
        ∑' ab : ℤ × ℤ, (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)) = 0 := by
      have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ)) := by
        simpa using hH_summ_shift 1 0
      have h2 : Summable (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ)) := by
        simpa using hH_summ_shift 0 0
      rw [h1.tsum_sub h2]
      let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
      have heq : ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) =
          ∑' ab : ℤ × ℤ, H s (ab.1 : ℝ) (ab.2 : ℝ) := by
        have := e.tsum_eq (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ))
        simpa [e, Int.cast_add, Int.cast_one] using this
      rw [heq, sub_self]
    have hRterm_simp : ∀ ab : ℤ × ℤ,
        Rterm ab s =
          (∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) -
          (∑ r : QMod d, χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
            H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) -
          (∑ r : QMod d, χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) -
            H s (ab.1 : ℝ) (ab.2 : ℝ)))) := by
      intro ab
      dsimp only [Rterm]
      have hsum0 : ∑ r : QMod d, χ r * H s (ab.1 : ℝ) (ab.2 : ℝ) = 0 := by
        rw [← Finset.sum_mul, sum_qChar_apply_eq_zero_of_ne_one hχ, zero_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hrew : ∑ r : QMod d, (χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
            χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
              H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) -
            χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) =
          (∑ r : QMod d, (χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
            χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
              H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) -
            χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) -
              H s (ab.1 : ℝ) (ab.2 : ℝ))))) -
            ∑ r : QMod d, χ r * H s (ab.1 : ℝ) (ab.2 : ℝ) := by rw [hsum0, sub_zero]
      rw [hrew, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hRterm_simp]
    have hS1 : Summable (fun ab : ℤ × ℤ =>
        ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) :=
      summable_sum fun r _ => hsumm_r r
    have hS2 : Summable (fun ab : ℤ × ℤ => ∑ r : QMod d,
        χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
          H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) :=
      summable_sum fun r _ => hsumm_x1 r
    have hS3 : Summable (fun ab : ℤ × ℤ => ∑ r : QMod d,
        χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) :=
      summable_sum fun r _ => hsumm_y1 r
    rw [(hS1.sub hS2).tsum_sub hS3, hS1.tsum_sub hS2]
    have hz2 : ∑' ab : ℤ × ℤ, ∑ r : QMod d,
        χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
          H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) = 0 := by
      rw [Summable.tsum_finsetSum fun r _ => hsumm_x1 r]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [tsum_mul_left, tsum_mul_left, hshift_zero_b (α₁ r), mul_zero, mul_zero]
    have hz3 : ∑' ab : ℤ × ℤ, ∑ r : QMod d,
        χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))) = 0 := by
      rw [Summable.tsum_finsetSum fun r _ => hsumm_y1 r]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [tsum_mul_left, tsum_mul_left, hshift_zero_a, mul_zero, mul_zero]
    rw [hz2, hz3, sub_zero, sub_zero]
  let Fz : ZS3 → ℂ := fun z => qCharEval χ z * qKernel s (emb1 z) (sg * emb2 z)
  have hFz_eq : ∀ (ab : ℤ × ℤ) (r : QMod d),
      χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) = Fz (d * ⟨ab.1, ab.2⟩ + rep r) := by
    intro ab r
    dsimp only [Fz]
    rw [hH_lattice s ab.1 ab.2 r]
    congr 1
    unfold qCharEval
    have hmk : qModMk d (d * ⟨ab.1, ab.2⟩ + rep r) = r := by
      rw [map_add, map_mul, (qModMk_eq_zero_iff).mpr (dvd_refl d), zero_mul, zero_add, hrep r]
    rw [hmk]
  have hbij_surj : Function.Surjective
      (fun p : (ℤ × ℤ) × QMod d => d * (⟨p.1.1, p.1.2⟩ : ZS3) + rep p.2) := by
    intro z
    let r := qModMk d z
    have hdvd : d ∣ z - rep r := qModMk_eq_iff.mp (hrep r).symm
    rcases hdvd with ⟨w, hw⟩
    refine ⟨((w.re, w.im), r), ?_⟩
    dsimp only
    have hw' : (⟨w.re, w.im⟩ : ZS3) = w := rfl
    rw [hw']; linear_combination -hw
  have hbij_inj : Function.Injective
      (fun p : (ℤ × ℤ) × QMod d => d * (⟨p.1.1, p.1.2⟩ : ZS3) + rep p.2) := by
    intro p1 p2 heq
    dsimp only at heq
    have hr : p1.2 = p2.2 := by
      have h1 := congrArg (qModMk d) heq
      simp only [map_add, map_mul, (qModMk_eq_zero_iff).mpr (dvd_refl d), zero_mul, zero_add,
        hrep] at h1
      exact h1
    have hw : (⟨p1.1.1, p1.1.2⟩ : ZS3) = ⟨p2.1.1, p2.1.2⟩ := by
      rw [hr] at heq
      exact mul_left_cancel₀ hd (add_right_cancel heq)
    exact Prod.ext (Prod.ext (congrArg Zsqrtd.re hw) (congrArg Zsqrtd.im hw)) hr
  let eQ : (ℤ × ℤ) × QMod d ≃ ZS3 := Equiv.ofBijective _ ⟨hbij_inj, hbij_surj⟩
  have hsumm_r_norm : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ => ‖Fz (eQ (ab, r))‖) := fun r => by
    have h1 := ((hH_summ_shift (α₁ r) (α₂ r)).mul_left (χ r)).norm
    refine h1.congr fun ab => ?_
    dsimp only [eQ, Equiv.ofBijective_apply]
    rw [hFz_eq ab r]
    rfl
  have hsumm_prod_norm : Summable (fun p : (ℤ × ℤ) × QMod d => ‖Fz (eQ p)‖) := by
    have hcomm : Summable
        (fun p : QMod d × (ℤ × ℤ) => ‖Fz (eQ (Equiv.prodComm (QMod d) (ℤ × ℤ) p))‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun r => hsumm_r_norm r, (hasSum_fintype _).summable⟩
    exact ((Equiv.prodComm (QMod d) (ℤ × ℤ)).summable_iff (f := fun p => ‖Fz (eQ p)‖)).mp hcomm
  have hsumm_prod : Summable (fun p : (ℤ × ℤ) × QMod d => Fz (eQ p)) :=
    Summable.of_norm hsumm_prod_norm
  have hFz_summ : Summable Fz := (eQ.summable_iff).mp hsumm_prod
  refine ⟨hFz_summ, ?_⟩
  change ∑' ab : ℤ × ℤ, Rterm ab s = ∑' z : ZS3, Fz z
  rw [htele]
  have hcongr : ∑' ab : ℤ × ℤ, ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) =
      ∑' ab : ℤ × ℤ, ∑' r : QMod d, Fz (eQ (ab, r)) := by
    refine tsum_congr fun ab => ?_
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [eQ, Equiv.ofBijective_apply]
    exact hFz_eq ab r
  rw [hcongr, ← hsumm_prod.tsum_prod, eQ.tsum_eq Fz]

/-!
### Section 3: analytic continuation of `qLFunction χ a 0` to `Re s > 0`
-/

set_option maxHeartbeats 800000 in
/-- **Analytic continuation to `Re(s) > 0`** of `qLFunction χ a 0` for every nonprincipal
character `χ` with `χ(eta) = 1` and either sign index `a`. -/
theorem exists_qLFunction_analytic_pos_re {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ eta = 1) (a : Bool) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → Lext s = qLFunction χ a 0 s := by
  obtain ⟨Ap, hAp_diff, hAp⟩ := kernel_lattice_sum_analytic hd hχ 1 (Or.inl rfl)
  obtain ⟨Am, hAm_diff, hAm⟩ := kernel_lattice_sum_analytic hd hχ (-1) (Or.inr rfl)
  let τ : ℂ := if a = true then -1 else 1
  let Lext : ℂ → ℂ := fun s => 1 + Ap s + τ * Am s
  have hLext_diff : DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} :=
    ((differentiableOn_const (1 : ℂ)).add hAp_diff).add ((differentiableOn_const τ).mul hAm_diff)
  -- Agreement of `Lext` and `qLFunction χ a 0` on `Re(s) > 1`
  have hLext_eq_gt1 : ∀ s : ℂ, 1 < s.re → Lext s = qLFunction χ a 0 s := by
    intro s hs
    rw [qLFunction_eq_LSeries hd χ a 0 hs]
    obtain ⟨hsummP, hApeq⟩ := hAp s hs
    obtain ⟨hsummM, hAmeq⟩ := hAm s hs
    let Fz : ZS3 → ℂ := fun z =>
      qCharEval χ z * qKernel s (emb1 z) (1 * emb2 z) +
        τ * (qCharEval χ z * qKernel s (emb1 z) (-1 * emb2 z))
    have hFz_summ : Summable Fz := hsummP.add (hsummM.mul_left τ)
    have hLext_Fz : Lext s = 1 + ∑' z : ZS3, Fz z := by
      dsimp only [Lext, Fz]
      rw [hsummP.tsum_add (hsummM.mul_left τ), tsum_mul_left, ← hApeq, ← hAmeq]
      ring
    have hFz_not : ∀ z : ZS3, ¬ 0 < emb1 z → Fz z = 0 := by
      intro z hn
      dsimp only [Fz]
      rw [qKernel_of_not_pos (fun h => hn h.1), qKernel_of_not_pos (fun h => hn h.1)]
      ring
    have hFz_pos : ∀ z : ZS3, 0 < emb1 z → Fz z =
        ((qStep ((qnorm z : ℝ) - 1) * qEta (theta z) : ℝ) : ℂ) *
          (qCharEval χ z * sgnPow a z) * (qnorm z : ℂ) ^ (-s) := by
      intro z h1
      have hz : z ≠ 0 := by
        rintro rfl
        rw [emb1_zero] at h1
        exact lt_irrefl _ h1
      have hth := theta_of_emb1_pos h1
      have hqn := qnorm_eq_abs_emb z
      rw [abs_of_pos h1] at hqn
      rcases lt_or_gt_of_ne (emb2_ne_zero hz) with h2 | h2
      · have hk1 : qKernel s (emb1 z) (emb2 z) = 0 :=
          qKernel_of_not_pos fun h => absurd h.2 (not_lt.mpr h2.le)
        have hsgn : sgnPow a z = τ := by
          have hn : sgnN z = -1 :=
            (sgnN_eq_neg_one_iff z).mpr ((norm_neg_iff_emb2_neg h1).mpr h2)
          cases a
          · simp [τ]
          · simp [τ, hn]
        rw [abs_of_neg h2] at hqn hth
        dsimp only [Fz]
        rw [one_mul, neg_one_mul, hk1, qKernel_of_pos h1 (neg_pos.mpr h2), ← hqn, ← hth, hsgn,
          Complex.ofReal_natCast]
        ring
      · have hk2 : qKernel s (emb1 z) (-emb2 z) = 0 :=
          qKernel_of_not_pos fun h => absurd h.2 (not_lt.mpr (by linarith only [h2]))
        have hsgn : sgnPow a z = 1 := sgnPow_of_isTP a ((isTP_iff_emb z).mpr ⟨h1, h2⟩)
        rw [abs_of_pos h2] at hqn hth
        dsimp only [Fz]
        rw [one_mul, neg_one_mul, hk2, qKernel_of_pos h1 h2, ← hqn, ← hth, hsgn,
          Complex.ofReal_natCast]
        ring
    have hFz_eval : ∀ (y : ZS3) (_hy : IsRep y) (k : ℤ),
        Fz (etaZpow k * y) =
          ((qStep ((qnorm y : ℝ) - 1) * qEta (theta y + (k : ℝ)) : ℝ) : ℂ) *
            psiChar χ a 0 y * (qnorm y : ℂ) ^ (-s) := by
      intro y hy k
      have h1 : 0 < emb1 (etaZpow k * y) := by
        rw [emb1_mul, emb1_etaZpow]
        exact mul_pos (zpow_pos etaR_pos k) hy.emb1_pos
      have hek : qCharEval χ (etaZpow k) = 1 := by
        have hpos : 0 < emb1 (etaZpow k) := by
          rw [emb1_etaZpow]; exact zpow_pos etaR_pos k
        have h2 := psiChar_etaZpow hd χ false 0 k
        rw [psiChar_zero_of_eta_one hd heps false hpos, sgnPow_false, mul_one] at h2
        exact h2
      rw [hFz_pos _ h1, qnorm_etaZpow_mul, theta_etaZpow_mul k hy.ne_zero, qCharEval_mul, hek,
        one_mul, sgnPow_mul, sgnPow_of_isTP a (isTP_etaZpow k), one_mul,
        psiChar_zero_of_eta_one hd heps a hy.emb1_pos, add_comm (k : ℝ) (theta y)]
    have hunit_back : ∀ (k : ℤ) (z : ZS3), z = etaZpow (-k) * (etaZpow k * z) := by
      intro k z
      rw [← mul_assoc, etaZpow_neg_mul, one_mul]
    have hFz_tsum_eq : 1 + ∑' z : ZS3, Fz z = LSeries (qDirCoeff χ a 0) s := by
      have hsig : Summable (fun p : Σ n : ℕ, {z : ZS3 // qnorm z = n} => Fz p.2.1) :=
        (Equiv.sigmaFiberEquiv qnorm).summable_iff.mpr hFz_summ
      rw [← (Equiv.sigmaFiberEquiv qnorm).tsum_eq Fz]
      change 1 + ∑' p : Σ n : ℕ, {z : ZS3 // qnorm z = n}, Fz p.2.1 = _
      rw [hsig.tsum_sigma' (fun _ => hsig.comp_injective sigma_mk_injective)]
      have hfiber : ∀ n : ℕ, ∑' z : {z : ZS3 // qnorm z = n}, Fz z.1 =
          if n ≤ 1 then 0 else LSeries.term (qDirCoeff χ a 0) s n := by
        intro n
        by_cases hn0 : n = 0
        · subst hn0; simp only [Nat.zero_le, ↓reduceIte]
          rw [tsum_congr (g := fun _ => (0 : ℂ)) fun ⟨z, hz⟩ => hFz_not z fun hpos => by
            have hz0 : z = 0 := (qnorm_eq_zero_iff z).mp hz
            rw [hz0, emb1_zero] at hpos
            exact lt_irrefl _ hpos, tsum_zero]
        by_cases hn1 : n = 1
        · subst hn1; simp only [le_refl, ↓reduceIte]
          rw [tsum_congr (g := fun _ => (0 : ℂ)) fun ⟨z, hz⟩ => by
            by_cases hpos : 0 < emb1 z
            · have hz0 : z ≠ 0 := fun h0 => by
                rw [h0, qnorm_zero] at hz; exact absurd hz (by norm_num)
              obtain ⟨k, hy, _⟩ := exists_unique_etaZpow_isRep hz0 hpos
              have hny : qnorm (etaZpow k * z) = 1 := by rw [qnorm_etaZpow_mul, hz]
              calc Fz z = Fz (etaZpow (-k) * (etaZpow k * z)) := congrArg Fz (hunit_back k z)
                _ = 0 := by
                  rw [hFz_eval _ hy (-k), hny, Nat.cast_one, sub_self,
                    qStep_of_le_zero le_rfl, zero_mul, Complex.ofReal_zero, zero_mul, zero_mul]
            · exact hFz_not z hpos, tsum_zero]
        have hge2 : 2 ≤ n := by omega
        have hn_not : ¬ n ≤ 1 := by omega
        rw [ite_eq_right hn_not]
        let Kset : Finset ℤ := {-1, 0, 1}
        let img : Finset ZS3 := (qRepNormSet n ×ˢ Kset).image (fun p => etaZpow p.2 * p.1)
        have hsupp : ∀ z : {z : ZS3 // qnorm z = n}, z.1 ∉ img → Fz z.1 = 0 := by
          intro ⟨z, hz⟩ hnot
          by_cases hpos : 0 < emb1 z
          · have hz0 : z ≠ 0 := fun h0 => by
              rw [h0, qnorm_zero] at hz; exact hn0 hz.symm
            obtain ⟨k0, hy, _⟩ := exists_unique_etaZpow_isRep hz0 hpos
            set y := etaZpow k0 * z
            set k := -k0
            have hzeq : z = etaZpow k * y := hunit_back k0 z
            have hny : qnorm y = n := by
              dsimp [y]; rw [qnorm_etaZpow_mul, hz]
            have hk_not : k ∉ Kset := fun hk => hnot (Finset.mem_image.mpr
              ⟨(y, k), Finset.mem_product.mpr ⟨mem_qRepNormSet.mpr ⟨hy, hny⟩, hk⟩, hzeq.symm⟩)
            have hk_out : k ≤ -2 ∨ 2 ≤ k := by
              dsimp [Kset] at hk_not
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
              omega
            obtain ⟨ht0, ht1⟩ := (isRep_iff_theta.mp hy).2
            have heta0 : qEta (theta y + (k : ℝ)) = 0 := by
              rcases hk_out with hk1 | hk2
              · have hkR : (k : ℝ) ≤ -2 := by exact_mod_cast hk1
                exact qEta_eq_zero_of_le (by linarith only [ht1, hkR])
              · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                exact qEta_eq_zero_of_ge (by linarith only [ht0, hkR])
            calc Fz z = Fz (etaZpow k * y) := congrArg Fz hzeq
              _ = 0 := by
                rw [hFz_eval y hy k, heta0, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
          · exact hFz_not z hpos
        let S : Finset {z : ZS3 // qnorm z = n} :=
          (qRepNormSet n ×ˢ Kset).attach.image fun p =>
            ⟨etaZpow p.1.2 * p.1.1, by
              have h1 := (mem_qRepNormSet.mp (Finset.mem_product.mp p.2).1).2
              rw [qnorm_etaZpow_mul, h1]⟩
        rw [tsum_eq_sum (s := S) fun z hz => hsupp z fun himg => hz (by
          rcases Finset.mem_image.mp himg with ⟨p, hp, hpz⟩
          exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, Subtype.ext hpz⟩)]
        have hinj : ∀ (p1 p2 : {p // p ∈ qRepNormSet n ×ˢ Kset}),
            (⟨etaZpow p1.1.2 * p1.1.1, by
              have h1 := (mem_qRepNormSet.mp (Finset.mem_product.mp p1.2).1).2
              rw [qnorm_etaZpow_mul, h1]⟩ : {z : ZS3 // qnorm z = n}) =
            ⟨etaZpow p2.1.2 * p2.1.1, by
              have h1 := (mem_qRepNormSet.mp (Finset.mem_product.mp p2.2).1).2
              rw [qnorm_etaZpow_mul, h1]⟩ → p1 = p2 := by
          intro p1 p2 heq
          have hv : etaZpow p1.1.2 * p1.1.1 = etaZpow p2.1.2 * p2.1.1 := congrArg Subtype.val heq
          have hy1 := (mem_qRepNormSet.mp (Finset.mem_product.mp p1.2).1).1
          have hy2 := (mem_qRepNormSet.mp (Finset.mem_product.mp p2.2).1).1
          have hne : etaZpow p1.1.2 * p1.1.1 ≠ 0 :=
            mul_ne_zero (isTP_etaZpow p1.1.2).ne_zero hy1.ne_zero
          have hpos : 0 < emb1 (etaZpow p1.1.2 * p1.1.1) := by
            rw [emb1_mul, emb1_etaZpow]
            exact mul_pos (zpow_pos etaR_pos _) hy1.emb1_pos
          obtain ⟨k0, _, huniq⟩ := exists_unique_etaZpow_isRep hne hpos
          have heq1 : etaZpow (-p1.1.2) * (etaZpow p1.1.2 * p1.1.1) = p1.1.1 :=
            (hunit_back p1.1.2 p1.1.1).symm
          have heq2 : etaZpow (-p2.1.2) * (etaZpow p1.1.2 * p1.1.1) = p2.1.1 := by
            rw [hv]; exact (hunit_back p2.1.2 p2.1.1).symm
          have hk1 : -p1.1.2 = k0 := huniq (-p1.1.2) (by dsimp only; rw [heq1]; exact hy1)
          have hk2 : -p2.1.2 = k0 := huniq (-p2.1.2) (by dsimp only; rw [heq2]; exact hy2)
          have hkeq : p1.1.2 = p2.1.2 := by omega
          rw [hkeq] at hv
          have hyeq : p1.1.1 = p2.1.1 := mul_left_cancel₀ (isTP_etaZpow p2.1.2).ne_zero hv
          exact Subtype.ext (Prod.ext hyeq hkeq)
        dsimp only [S]
        rw [Finset.sum_image (fun a _ b _ h => hinj a b h),
          Finset.sum_attach (qRepNormSet n ×ˢ Kset) (fun p => Fz (etaZpow p.2 * p.1)),
          Finset.sum_product]
        rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
        unfold qDirCoeff
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        rcases mem_qRepNormSet.mp hy with ⟨hy_rep, hyn⟩
        have hstep1 : qStep ((qnorm y : ℝ) - 1) = 1 := by
          have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge2
          exact qStep_of_one_le (by rw [hyn]; linarith only [h2r])
        have hrew : ∀ k ∈ Kset, Fz (etaZpow k * y) =
            ((qEta (theta y + (k : ℝ)) : ℝ) : ℂ) * (psiChar χ a 0 y * (n : ℂ) ^ (-s)) :=
          fun k _ => by
            rw [hFz_eval y hy_rep k, hstep1, one_mul, hyn]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← Complex.ofReal_sum]
        have hKval : ∑ k ∈ Kset, qEta (theta y + (k : ℝ)) = 1 := by
          dsimp [Kset]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          obtain ⟨ht0, ht1⟩ := (isRep_iff_theta.mp hy_rep).2
          have h3 := qEta_sum_three ht0 ht1
          convert h3 using 1; push_cast; ring
        rw [hKval, Complex.ofReal_one, one_mul]
      simp_rw [hfiber]
      have hterm_summ : Summable (LSeries.term (qDirCoeff χ a 0) s) :=
        LSeriesSummable_qDirCoeff hd χ a 0 hs
      rw [LSeries, ← Summable.sum_add_tsum_nat_add 2 hterm_summ]
      have hhead2 : ∑ i ∈ Finset.range 2, LSeries.term (qDirCoeff χ a 0) s i = 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [LSeries.term, qDirCoeff_one]
      rw [hhead2]
      refine congrArg ((1 : ℂ) + ·) ?_
      have hsumm_if : Summable
          (fun n : ℕ => if n ≤ 1 then (0 : ℂ) else LSeries.term (qDirCoeff χ a 0) s n) :=
        hterm_summ.congr_cofinite (Filter.eventually_cofinite.mpr
          ((Set.finite_le_nat 1).subset fun n hn => by
            by_contra hgt
            have hgt' : ¬ n ≤ 1 := hgt
            exact hn (by simp [hgt'])))
      rw [← Summable.sum_add_tsum_nat_add 2 hsumm_if]
      have h02 : ∑ i ∈ Finset.range 2,
          (if i ≤ 1 then (0 : ℂ) else LSeries.term (qDirCoeff χ a 0) s i) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
      rw [h02, zero_add]
      refine tsum_congr fun k => ?_
      have hnot : ¬ k + 2 ≤ 1 := by omega
      simp [hnot]
    rw [hLext_Fz, hFz_tsum_eq]
  -- Identity principle on `{1/2 < s.re}`
  refine ⟨Lext, hLext_diff, fun s hs => ?_⟩
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have han1 : AnalyticOnNhd ℂ Lext {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    (hLext_diff.mono fun z hz => by
      change (1 / 2 : ℝ) < z.re at hz; change 0 < z.re; linarith only [hz]).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (qLFunction χ a 0) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    fun z hz => qLFunction_analyticAt_half hd (Or.inl hχ) heps hz
  have hev : Lext =ᶠ[𝓝 (2 : ℂ)] qLFunction χ a 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with z hz
    exact hLext_eq_gt1 z hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | (1 / 2 : ℝ) < z.re}) hev hs

end

end ZS3Mitsui
