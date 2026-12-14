import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Lattice
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared

/-!
# ZS3BoxGeom: scaled box geometry and the hyperbolic area lemma for Z[sqrt 3]

Port of Sections 1-2 of the template QGold5SiegelWalfisz (Section 3, the theorem
`box_siegel_walfisz`, goes to ZS3SiegelWalfisz, which consumes this file).
Namespace `ZS3Mitsui`. Blueprint: HECKE_DESIGN 3.9.

## FINAL NUMERALS (consumed by ZS3SiegelWalfisz) -- all identical to the template
* threshold of every lemma here: `10000 ≤ qnorm z` (the interface threshold of
  `BoxSiegelWalfiszProp`; NOT `1000000`, see the deviation note below);
* scaled box: `M ^ 2 * (N / 100) ≤ qnorm x ≤ M ^ 2 * (N / 2)`, `-1 ≤ theta x < 2`;
* Lipschitz domain `[N / 250, N] × [-1, 2]`, constants `400 / sqrt N` (in `r`) and
  `100 * sqrt N` (in `θ`);
* grid: `Nlo = N / 200`, `Nhi = N / 2 + 1`, `θGrid j = -1 + 3 * j / R`,
  `δ_box = 1100 * sqrt N / R`, hypothesis `2 ≤ R`, `R ≤ sqrt N / 50`;
* area constant (density of lattice points per unit `dN dθ`, the inverse of the Jacobian
  `2 * sqrt 3 / log etaR`): `Real.log etaR / (2 * Real.sqrt 3)`.

## Public declarations (exact statements)
Section 1.
* `def hypEmb1 (r θ : ℝ) : ℝ := Real.sqrt r * etaR ^ θ`
* `def hypEmb2 (r θ : ℝ) : ℝ := Real.sqrt r * etaR ^ (-θ)`
* `def hypU (r θ : ℝ) : ℝ := (hypEmb1 r θ + hypEmb2 r θ) / 2`
* `def hypV (r θ : ℝ) : ℝ := (hypEmb1 r θ - hypEmb2 r θ) / (2 * Real.sqrt 3)`
  (template: `phi ^ (2 * θ)`, and the `phi`, `phiBar` combination for `hypU`).
* `hypEmb1_mul_hypEmb2 (hr : 0 ≤ r) (θ : ℝ) : hypEmb1 r θ * hypEmb2 r θ = r`   (NEW)
* `hypEmb_of_isTP (htp : IsTP x) {M : ℕ} (hM : 1 ≤ M) :
    hypEmb1 ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = emb1 x / (M : ℝ) ∧
    hypEmb2 ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = emb2 x / (M : ℝ)`
* `hypUV_of_isTP (htp : IsTP x) {M : ℕ} (hM : 1 ≤ M) :
    hypU ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = (x.re : ℝ) / (M : ℝ) ∧
    hypV ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = (x.im : ℝ) / (M : ℝ)`
* `abs_etaR_rpow_sub_le (ha1 : -2 ≤ a) (ha2 : a ≤ 2) (hb1 : -2 ≤ b) (hb2 : b ≤ 2) :
    |etaR ^ a - etaR ^ b| ≤ 21 * |a - b|`   (public here; template: private, `phi`, 16 on [-4, 4])
* `hypEmb_lipschitz (hN : 0 < N) (hr1_lo : N / 250 ≤ r1) (hr2_lo : N / 250 ≤ r2)
    (hr2_hi : r2 ≤ N) (hθ1_lo : -1 ≤ θ1) (hθ1_hi : θ1 ≤ 2) (hθ2_lo : -1 ≤ θ2) (hθ2_hi : θ2 ≤ 2) :
    |hypEmb1 r1 θ1 - hypEmb1 r2 θ2| ≤ 120 / sqrt N * |r1 - r2| + 21 * sqrt N * |θ1 - θ2| ∧
    |hypEmb2 r1 θ1 - hypEmb2 r2 θ2| ≤ 120 / sqrt N * |r1 - r2| + 21 * sqrt N * |θ1 - θ2|`  (NEW,
  the sharper intermediate form; in the template it is inline with 128 and 32)
* `hypUV_lipschitz (hN : 0 < N) (hr1_lo : N / 250 ≤ r1) (hr1_hi : r1 ≤ N)
    (hr2_lo : N / 250 ≤ r2) (hr2_hi : r2 ≤ N) (hθ1_lo : -1 ≤ θ1) (hθ1_hi : θ1 ≤ 2)
    (hθ2_lo : -1 ≤ θ2) (hθ2_hi : θ2 ≤ 2) :
    |hypU r1 θ1 - hypU r2 θ2| ≤ 400 / sqrt N * |r1 - r2| + 100 * sqrt N * |θ1 - θ2| ∧
    |hypV r1 θ1 - hypV r2 θ2| ≤ 400 / sqrt N * |r1 - r2| + 100 * sqrt N * |θ1 - θ2|`
  (verbatim the template statement; what the proof gives is 120 and 21).
* `scaled_primeBox_emb_bounds (hz : IsPrimary z) (hN : 10000 ≤ qnorm z) {M : ℕ} (hM : 1 ≤ M)
    (hx1 hx2 hy1 hy2 : as below) : with `S = sqrt (qnorm z)`,
    (1 / 4) * S ≤ emb1 x / M ∧ emb1 x / M ≤ (4 / 3) * S ∧
    (1 / 40) * S ≤ emb2 x / M ∧ emb2 x / M ≤ (2 / 5) * S ∧
    (qnorm z : ℝ) / 100 ≤ (emb1 x / M) * (emb2 x / M) ∧
    (emb1 x / M) * (emb2 x / M) ≤ (qnorm z : ℝ) / 2`   (NEW; the four embedding bounds are the
  ones of `emb_bounds_of_mem_primeBox` in ZS3Torus, the template has 1/5, 1, 1/20, 1/2 inline)
* `scaled_primeBox_hyperbolic_bounds (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {M : ℕ} (hM : 1 ≤ M)
    (hx1 : (M : ℝ) * ((z.re / 3 - (boxHalfWidth z : ℤ) : ℤ) : ℝ) ≤ (x.re : ℝ))
    (hx2 : (x.re : ℝ) ≤ (M : ℝ) * ((z.re / 3 + (boxHalfWidth z : ℤ) : ℤ) : ℝ))
    (hy1 : (M : ℝ) * ((z.im / 3 - (boxHalfWidth z : ℤ) : ℤ) : ℝ) ≤ (x.im : ℝ))
    (hy2 : (x.im : ℝ) ≤ (M : ℝ) * ((z.im / 3 + (boxHalfWidth z : ℤ) : ℤ) : ℝ)) :
    IsTP x ∧ (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 100) ≤ (qnorm x : ℝ) ∧
    (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 2) ∧ -1 ≤ theta x ∧ theta x < 2`
  (verbatim the template statement, for the box of half-width `⌊sqrt N / 100⌋₊`).
* `qnorm_bounds_of_mem_primeBox_sharp (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hx : x ∈ primeBox z) : IsTP x ∧ (qnorm z : ℝ) / 100 ≤ (qnorm x : ℝ) ∧
    (qnorm x : ℝ) ≤ (qnorm z : ℝ) / 2 ∧ -1 ≤ theta x ∧ theta x < 2`   (NEW, the case `M = 1`)

Section 2.
* `card_int_Icc_real_bounds (a b : ℝ) (hab : a ≤ b) :
    b - a - 2 ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ∧ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 2`
* `def realBox (a1 a2 b1 b2 : ℝ) : Finset ZS3 := rectBox ⌈a1⌉ ⌊a2⌋ ⌈b1⌉ ⌊b2⌋`, `mem_realBox`,
  `card_realBox` (all four are private in the template, public here).
* `area_S_int_ext_bounds (hz : IsPrimary z) (hN : 10000 ≤ qnorm z) {u1 u2 v1 v2 : ℤ}
    (hu1 : z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1) (hu12 : u1 ≤ u2)
    (hu2 : u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ))
    (hv1 : z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1) (hv12 : v1 ≤ v2)
    (hv2 : v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ))
    {R : ℕ} (hR : 2 ≤ R) (hR_le : (R : ℝ) ≤ Real.sqrt (qnorm z : ℝ) / 50) :`
  with the template's `let` chain verbatim (`N := qnorm z`, `Nlo := N / 200`,
  `Nhi := N / 2 + 1`, `nGrid i := ⌊Nlo + (i / R) * (Nhi - Nlo)⌋₊`, `θGrid j := -1 + 3 * j / R`,
  `δ_box := 1100 * sqrt N / R`, `uC p := hypU (nGrid p.1) (θGrid p.2)`, `vC` likewise with
  `hypV`, `S_int` / `S_ext` the cells whose centre lies in the rectangle shrunk / enlarged by
  `δ_box`, `cellArea p := (nGrid (p.1 + 1) - nGrid p.1) * (θGrid (p.2 + 1) - θGrid p.2)`):
    `(u2 - u1) * (v2 - v1) - 4 * δ_box * ((u2 - u1) + (v2 - v1)) ≤ c * ∑ p ∈ S_int, cellArea p`,
    `c * ∑ p ∈ S_int, cellArea p ≤ (u2 - u1) * (v2 - v1)`,
    `(u2 - u1) * (v2 - v1) ≤ c * ∑ p ∈ S_ext, cellArea p`,
    `c * ∑ p ∈ S_ext, cellArea p ≤ ((u2 - u1) + 4 * δ_box) * ((v2 - v1) + 4 * δ_box)`,
  where `c` is written literally as `(Real.log etaR / (2 * Real.sqrt 3))`
  (template: `(2 * Real.log phi / Real.sqrt 5)`). PUBLIC here (private in the template).

## Deviations from the blueprint (HECKE_DESIGN 3.9) and from RECONCILE
* The blueprint proposed the threshold `boxN0 = 1000000` for the geometry. It is not needed:
  with the box `⌊sqrt N / 100⌋₊` the bounds `N / 100 ≤ N(x) / M ^ 2 ≤ N / 2` already hold for
  `10000 ≤ qnorm z`. The single-embedding bounds at this threshold are only
  `1/4, 4/3, 1/40, 2/5` (product `≥ N / 160`, which is all ZS3Torus states), but the product is
  bounded through `emb1 z * emb2 z = N` and `emb1 z + emb2 z < (etaR + 1) * sqrt N`:
  `N(x) / M ^ 2 ≥ N / 9 - d * (19 / 12) * sqrt N ≥ 0.024 * N` and
  `≤ N / 9 + 0.0871 * N + 0.0031 * N ≤ 0.21 * N`, where `d ≤ (11 / 200) * sqrt N` is the
  displacement of each embedding. Hence every lemma here has the hypothesis
  `10000 ≤ qnorm z`, and ZS3SiegelWalfisz needs NO separate treatment of the range
  `10000 ≤ qnorm z < 1000000`.
* No named `boxN0`: the numeral `10000` is written literally.
* The Lipschitz lemma `abs_etaR_rpow_sub_le` for `etaR ^ t` has constant `21` (blueprint: any bound up to 20
  was suggested; `etaR ^ 2 ≤ 15` and `log etaR ≤ log 4 ≤ 7 / 5` give 21). Only the final
  numerals `400`, `100` are consumed downstream.
* The area lemma calls `card_sector_congruence_approx_sharp` (constants `40, 10`, as in the
  template) at `d = 1`, NOT the weakened `80, 20` form, so that the template's per-cell error
  `80 * M * sqrt N + 20` (two sector counts) is kept verbatim; the error disappears in the
  limit `M → ∞` and does not occur in any statement of this file.
-/

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

namespace ZS3Mitsui

noncomputable section

/-! ### Section 1: Scaled Box Geometry and Hyperbolic Coordinates -/

/-- Inverse hyperbolic coordinate map `(r, θ) ↦ (emb1, emb2) ↦ (re, im)` on `r ≥ 0`. -/
def hypEmb1 (r θ : ℝ) : ℝ := Real.sqrt r * etaR ^ θ
def hypEmb2 (r θ : ℝ) : ℝ := Real.sqrt r * etaR ^ (-θ)
def hypU (r θ : ℝ) : ℝ := (hypEmb1 r θ + hypEmb2 r θ) / 2
def hypV (r θ : ℝ) : ℝ := (hypEmb1 r θ - hypEmb2 r θ) / (2 * Real.sqrt 3)

lemma hypEmb1_mul_hypEmb2 {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : hypEmb1 r θ * hypEmb2 r θ = r := by
  dsimp only [hypEmb1, hypEmb2]
  have h1 : etaR ^ θ * etaR ^ (-θ) = 1 := by
    rw [← Real.rpow_add etaR_pos, add_neg_cancel, Real.rpow_zero]
  have h2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
  calc Real.sqrt r * etaR ^ θ * (Real.sqrt r * etaR ^ (-θ))
      = (Real.sqrt r * Real.sqrt r) * (etaR ^ θ * etaR ^ (-θ)) := by ring
    _ = r := by rw [h1, h2, mul_one]

lemma hypEmb_of_isTP {x : ZS3} (htp : IsTP x) {M : ℕ} (hM : 1 ≤ M) :
    hypEmb1 ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = emb1 x / (M : ℝ) ∧
    hypEmb2 ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = emb2 x / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1 : 0 < emb1 x := htp.emb1_pos
  have h2 : 0 < emb2 x := htp.emb2_pos
  have hprod : emb1 x * emb2 x = (qnorm x : ℝ) := htp.norm_eq_qnorm.symm
  have hrat : emb1 x / emb2 x = etaR ^ (2 * theta x) := emb1_div_emb2_eq_etaR_rpow htp
  have hpow2 : (etaR ^ theta x) ^ 2 = emb1 x / emb2 x := by
    rw [hrat, ← Real.rpow_natCast (etaR ^ theta x) 2, ← Real.rpow_mul etaR_pos.le]
    congr 1; push_cast; ring
  have hsqrt : Real.sqrt ((qnorm x : ℝ) / (M : ℝ) ^ 2) = Real.sqrt (qnorm x : ℝ) / (M : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hMpos.le]
  have he1 : Real.sqrt (qnorm x : ℝ) * etaR ^ theta x = emb1 x := by
    have hsq : (Real.sqrt (qnorm x : ℝ) * etaR ^ theta x) ^ 2 = (emb1 x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hpow2, ← hprod]
      field_simp [h2.ne']
    have hnn : 0 ≤ Real.sqrt (qnorm x : ℝ) * etaR ^ theta x :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg etaR_pos.le _)
    nlinarith only [hsq, hnn, h1]
  have he2 : Real.sqrt (qnorm x : ℝ) * etaR ^ (-theta x) = emb2 x := by
    have hsq : (Real.sqrt (qnorm x : ℝ) * etaR ^ (-theta x)) ^ 2 = (emb2 x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.rpow_neg etaR_pos.le, inv_pow, hpow2,
        inv_div, ← hprod]
      field_simp [h1.ne']
    have hnn : 0 ≤ Real.sqrt (qnorm x : ℝ) * etaR ^ (-theta x) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg etaR_pos.le _)
    nlinarith only [hsq, hnn, h2]
  constructor
  · dsimp only [hypEmb1]; rw [hsqrt, div_mul_eq_mul_div, he1]
  · dsimp only [hypEmb2]; rw [hsqrt, div_mul_eq_mul_div, he2]

lemma hypUV_of_isTP {x : ZS3} (htp : IsTP x) {M : ℕ} (hM : 1 ≤ M) :
    hypU ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = (x.re : ℝ) / (M : ℝ) ∧
    hypV ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = (x.im : ℝ) / (M : ℝ) := by
  obtain ⟨he1, he2⟩ := hypEmb_of_isTP htp hM
  constructor
  · dsimp only [hypU]; rw [he1, he2, re_eq_emb_comb]; ring
  · dsimp only [hypV]; rw [he1, he2, im_eq_emb_sub]; ring

private lemma etaR_rpow_two_le : etaR ^ (2 : ℝ) ≤ 15 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, etaR_sq]
  linarith only [etaR_lt_four]

private lemma log_etaR_le : Real.log etaR ≤ 7 / 5 := by
  have h1 : Real.log etaR ≤ Real.log 4 := Real.log_le_log etaR_pos etaR_lt_four.le
  have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h3 := Real.log_two_lt_d9
  linarith only [h1, h2, h3]

/-- Elementary Lipschitz bound for `etaR ^ t` on `[-2, 2]`. -/
lemma abs_etaR_rpow_sub_le {a b : ℝ} (ha1 : -2 ≤ a) (ha2 : a ≤ 2) (hb1 : -2 ≤ b) (hb2 : b ≤ 2) :
    |etaR ^ a - etaR ^ b| ≤ 21 * |a - b| := by
  have heta_eq : ∀ t : ℝ, etaR ^ t = Real.exp (t * Real.log etaR) := fun t => by
    rw [Real.rpow_def_of_pos etaR_pos, mul_comm]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => etaR ^ u) (etaR ^ t * Real.log etaR) t :=
    fun t => by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (u * Real.log etaR))
          (Real.exp (t * Real.log etaR) * (1 * Real.log etaR)) t :=
        ((hasDerivAt_id t).mul_const (Real.log etaR)).exp
      have hfn : (fun u : ℝ => etaR ^ u) = (fun u : ℝ => Real.exp (u * Real.log etaR)) :=
        funext heta_eq
      rw [hfn, heta_eq t]
      simpa only [one_mul] using h1
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ => etaR ^ t)
    (s := Set.Icc (-2 : ℝ) 2) (C := 21)
    (fun t _ => (hderiv t).differentiableAt)
    (fun t ht => by
      rw [(hderiv t).deriv, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg etaR_pos.le _) log_etaR_pos.le)]
      have h1 : etaR ^ t ≤ etaR ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le ht.2
      calc etaR ^ t * Real.log etaR ≤ 15 * (7 / 5) :=
            mul_le_mul (h1.trans etaR_rpow_two_le) log_etaR_le log_etaR_pos.le (by norm_num)
        _ = 21 := by norm_num)
    (convex_Icc (-2 : ℝ) 2) ⟨hb1, hb2⟩ ⟨ha1, ha2⟩
  simpa only [Real.norm_eq_abs] using hlip

/-- Lipschitz bound for the two embeddings on `[N / 250, N] × [-1, 2]`. -/
lemma hypEmb_lipschitz {N : ℝ} (hN : 0 < N) {r1 r2 θ1 θ2 : ℝ}
    (hr1_lo : N / 250 ≤ r1) (hr2_lo : N / 250 ≤ r2) (hr2_hi : r2 ≤ N)
    (hθ1_lo : -1 ≤ θ1) (hθ1_hi : θ1 ≤ 2) (hθ2_lo : -1 ≤ θ2) (hθ2_hi : θ2 ≤ 2) :
    |hypEmb1 r1 θ1 - hypEmb1 r2 θ2| ≤
      120 / Real.sqrt N * |r1 - r2| + 21 * Real.sqrt N * |θ1 - θ2| ∧
    |hypEmb2 r1 θ1 - hypEmb2 r2 θ2| ≤
      120 / Real.sqrt N * |r1 - r2| + 21 * Real.sqrt N * |θ1 - θ2| := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hr1_pos : 0 < r1 := by linarith only [hr1_lo, hN]
  have hr2_pos : 0 < r2 := by linarith only [hr2_lo, hN]
  have hsq_ge : ∀ r : ℝ, N / 250 ≤ r → Real.sqrt N / 16 ≤ Real.sqrt r := fun r hr => by
    have hrpos : 0 < r := by linarith only [hr, hN]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have hsq : Real.sqrt N ^ 2 ≤ (16 * Real.sqrt r) ^ 2 := by
      rw [Real.sq_sqrt hN.le, mul_pow, Real.sq_sqrt hrpos.le]
      have h16 : (16 : ℝ) ^ 2 = 256 := by norm_num
      linarith only [hr, h16, hN]
    nlinarith only [hsq, hsqN, Real.sqrt_nonneg r]
  have hsq_r1_ge := hsq_ge r1 hr1_lo
  have hsq_r2_ge := hsq_ge r2 hr2_lo
  have hsq_r2_le : Real.sqrt r2 ≤ Real.sqrt N := Real.sqrt_le_sqrt hr2_hi
  have hsq_diff : |Real.sqrt r1 - Real.sqrt r2| ≤ 8 / Real.sqrt N * |r1 - r2| := by
    have hsum_pos : 0 < Real.sqrt r1 + Real.sqrt r2 := by positivity
    have hsum_ge : Real.sqrt N / 8 ≤ Real.sqrt r1 + Real.sqrt r2 := by
      linarith only [hsq_r1_ge, hsq_r2_ge]
    have hmul : (Real.sqrt r1 - Real.sqrt r2) * (Real.sqrt r1 + Real.sqrt r2) = r1 - r2 := by
      have h1 := Real.sq_sqrt hr1_pos.le; have h2 := Real.sq_sqrt hr2_pos.le
      nlinarith only [h1, h2]
    have heq : |Real.sqrt r1 - Real.sqrt r2| = |r1 - r2| / (Real.sqrt r1 + Real.sqrt r2) := by
      rw [eq_div_iff hsum_pos.ne', ← abs_of_pos hsum_pos, ← abs_mul, hmul]
    rw [heq]
    calc |r1 - r2| / (Real.sqrt r1 + Real.sqrt r2)
        ≤ |r1 - r2| / (Real.sqrt N / 8) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum_ge
      _ = 8 / Real.sqrt N * |r1 - r2| := by ring
  -- generic estimate for `sqrt r * etaR ^ t` with `t ∈ [-2, 2]`
  have hgen : ∀ t1 t2 : ℝ, -2 ≤ t1 → t1 ≤ 2 → -2 ≤ t2 → t2 ≤ 2 → |t1 - t2| = |θ1 - θ2| →
      |Real.sqrt r1 * etaR ^ t1 - Real.sqrt r2 * etaR ^ t2| ≤
        120 / Real.sqrt N * |r1 - r2| + 21 * Real.sqrt N * |θ1 - θ2| := by
    intro t1 t2 ht1a ht1b ht2a ht2b habs
    have hsplit : Real.sqrt r1 * etaR ^ t1 - Real.sqrt r2 * etaR ^ t2 =
        (Real.sqrt r1 - Real.sqrt r2) * etaR ^ t1 +
        Real.sqrt r2 * (etaR ^ t1 - etaR ^ t2) := by ring
    rw [hsplit]
    have hpow_le : etaR ^ t1 ≤ 15 :=
      (Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le ht1b).trans etaR_rpow_two_le
    have hA : |(Real.sqrt r1 - Real.sqrt r2) * etaR ^ t1| ≤ 120 / Real.sqrt N * |r1 - r2| := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos etaR_pos _)]
      calc |Real.sqrt r1 - Real.sqrt r2| * etaR ^ t1
          ≤ (8 / Real.sqrt N * |r1 - r2|) * 15 :=
            mul_le_mul hsq_diff hpow_le (Real.rpow_nonneg etaR_pos.le _) (by positivity)
        _ = 120 / Real.sqrt N * |r1 - r2| := by ring
    have hB : |Real.sqrt r2 * (etaR ^ t1 - etaR ^ t2)| ≤ 21 * Real.sqrt N * |θ1 - θ2| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hlip := abs_etaR_rpow_sub_le ht1a ht1b ht2a ht2b
      rw [habs] at hlip
      calc Real.sqrt r2 * |etaR ^ t1 - etaR ^ t2|
          ≤ Real.sqrt N * (21 * |θ1 - θ2|) := mul_le_mul hsq_r2_le hlip (abs_nonneg _) hsqN.le
        _ = 21 * Real.sqrt N * |θ1 - θ2| := by ring
    exact (abs_add_le _ _).trans (add_le_add hA hB)
  constructor
  · dsimp only [hypEmb1]
    exact hgen θ1 θ2 (by linarith only [hθ1_lo]) hθ1_hi (by linarith only [hθ2_lo]) hθ2_hi rfl
  · dsimp only [hypEmb2]
    exact hgen (-θ1) (-θ2) (by linarith only [hθ1_hi]) (by linarith only [hθ1_lo])
      (by linarith only [hθ2_hi]) (by linarith only [hθ2_lo])
      (by rw [show -θ1 - -θ2 = -(θ1 - θ2) by ring, abs_neg])

/-- Uniform Lipschitz bound for `hypU, hypV` on `[N / 250, N] × [-1, 2]`. -/
lemma hypUV_lipschitz {N : ℝ} (hN : 0 < N) {r1 r2 θ1 θ2 : ℝ}
    (hr1_lo : N / 250 ≤ r1) (hr1_hi : r1 ≤ N) (hr2_lo : N / 250 ≤ r2) (hr2_hi : r2 ≤ N)
    (hθ1_lo : -1 ≤ θ1) (hθ1_hi : θ1 ≤ 2) (hθ2_lo : -1 ≤ θ2) (hθ2_hi : θ2 ≤ 2) :
    |hypU r1 θ1 - hypU r2 θ2| ≤ 400 / Real.sqrt N * |r1 - r2| + 100 * Real.sqrt N * |θ1 - θ2| ∧
    |hypV r1 θ1 - hypV r2 θ2| ≤ 400 / Real.sqrt N * |r1 - r2| + 100 * Real.sqrt N * |θ1 - θ2| := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  obtain ⟨he1_diff, he2_diff⟩ :=
    hypEmb_lipschitz hN hr1_lo hr2_lo hr2_hi hθ1_lo hθ1_hi hθ2_lo hθ2_hi
  have hnn1 : 0 ≤ (1 : ℝ) / Real.sqrt N * |r1 - r2| := by positivity
  have hnn2 : 0 ≤ Real.sqrt N * |θ1 - θ2| := by positivity
  have h120 : 120 / Real.sqrt N * |r1 - r2| = 120 * ((1 : ℝ) / Real.sqrt N * |r1 - r2|) := by ring
  have h400 : 400 / Real.sqrt N * |r1 - r2| = 400 * ((1 : ℝ) / Real.sqrt N * |r1 - r2|) := by ring
  constructor
  · dsimp only [hypU]
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (div_le_self (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
    have hrew : hypEmb1 r1 θ1 + hypEmb2 r1 θ1 - (hypEmb1 r2 θ2 + hypEmb2 r2 θ2) =
        (hypEmb1 r1 θ1 - hypEmb1 r2 θ2) + (hypEmb2 r1 θ1 - hypEmb2 r2 θ2) := by ring
    rw [hrew]
    have h1 := abs_add_le (hypEmb1 r1 θ1 - hypEmb1 r2 θ2) (hypEmb2 r1 θ1 - hypEmb2 r2 θ2)
    linarith only [h1, he1_diff, he2_diff, hnn1, hnn2, h120, h400]
  · dsimp only [hypV]
    have h2s3 : (1 : ℝ) ≤ 2 * Real.sqrt 3 := by linarith only [one_lt_sqrt3]
    rw [← sub_div, abs_div, abs_of_pos (by linarith only [h2s3] : (0 : ℝ) < 2 * Real.sqrt 3)]
    refine (div_le_self (abs_nonneg _) h2s3).trans ?_
    have hrew : hypEmb1 r1 θ1 - hypEmb2 r1 θ1 - (hypEmb1 r2 θ2 - hypEmb2 r2 θ2) =
        (hypEmb1 r1 θ1 - hypEmb1 r2 θ2) + -(hypEmb2 r1 θ1 - hypEmb2 r2 θ2) := by ring
    rw [hrew]
    have h1 := abs_add_le (hypEmb1 r1 θ1 - hypEmb1 r2 θ2) (-(hypEmb2 r1 θ1 - hypEmb2 r2 θ2))
    rw [abs_neg] at h1
    linarith only [h1, he1_diff, he2_diff, hnn1, hnn2, h120, h400]

private lemma int_div_three_err' (a : ℤ) : |((a / 3 : ℤ) : ℝ) - (a : ℝ) / 3| ≤ 1 := by
  have hmod := Int.mul_ediv_add_emod a 3
  have hr0 : 0 ≤ Int.emod a 3 := Int.emod_nonneg a (by decide)
  have hr3 : Int.emod a 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hreal : 3 * ((a / 3 : ℤ) : ℝ) + ((Int.emod a 3 : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast hmod
  have hr0' : (0 : ℝ) ≤ ((Int.emod a 3 : ℤ) : ℝ) := by exact_mod_cast hr0
  have hr3' : ((Int.emod a 3 : ℤ) : ℝ) < 3 := by exact_mod_cast hr3
  rw [abs_le]; constructor <;> linarith only [hreal, hr0', hr3']

/-- Displacement of one scaled coordinate from the centre `c / 3`. -/
private lemma scaled_coord_disp {c a : ℤ} {L M : ℕ} {W : ℝ} (hM : 1 ≤ M) (hL : (L : ℝ) ≤ W)
    (h1 : (M : ℝ) * ((c / 3 - (L : ℤ) : ℤ) : ℝ) ≤ (a : ℝ))
    (h2 : (a : ℝ) ≤ (M : ℝ) * ((c / 3 + (L : ℤ) : ℤ) : ℝ)) :
    |(a : ℝ) / (M : ℝ) - (c : ℝ) / 3| ≤ W + 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have ha1 : ((c / 3 : ℤ) : ℝ) - (L : ℝ) ≤ (a : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]; push_cast at h1; linarith only [h1]
  have ha2 : (a : ℝ) / (M : ℝ) ≤ ((c / 3 : ℤ) : ℝ) + (L : ℝ) := by
    rw [div_le_iff₀ hMpos]; push_cast at h2; linarith only [h2]
  have h3 := abs_le.mp (int_div_three_err' c)
  rw [abs_le]; constructor <;> linarith only [ha1, ha2, h3.1, h3.2, hL]

/-- Embedding bounds for a point whose scaled coordinates `x / M` lie in the real box around
`z / 3` of half-width `boxHalfWidth z`, together with the two-sided bound on the product. -/
lemma scaled_primeBox_emb_bounds {z x : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {M : ℕ} (hM : 1 ≤ M)
    (hx1 : (M : ℝ) * ((z.re / 3 - (boxHalfWidth z : ℤ) : ℤ) : ℝ) ≤ (x.re : ℝ))
    (hx2 : (x.re : ℝ) ≤ (M : ℝ) * ((z.re / 3 + (boxHalfWidth z : ℤ) : ℤ) : ℝ))
    (hy1 : (M : ℝ) * ((z.im / 3 - (boxHalfWidth z : ℤ) : ℤ) : ℝ) ≤ (x.im : ℝ))
    (hy2 : (x.im : ℝ) ≤ (M : ℝ) * ((z.im / 3 + (boxHalfWidth z : ℤ) : ℤ) : ℝ)) :
    (1 / 4 : ℝ) * Real.sqrt (qnorm z : ℝ) ≤ emb1 x / (M : ℝ) ∧
    emb1 x / (M : ℝ) ≤ (4 / 3 : ℝ) * Real.sqrt (qnorm z : ℝ) ∧
    (1 / 40 : ℝ) * Real.sqrt (qnorm z : ℝ) ≤ emb2 x / (M : ℝ) ∧
    emb2 x / (M : ℝ) ≤ (2 / 5 : ℝ) * Real.sqrt (qnorm z : ℝ) ∧
    (qnorm z : ℝ) / 100 ≤ (emb1 x / (M : ℝ)) * (emb2 x / (M : ℝ)) ∧
    (emb1 x / (M : ℝ)) * (emb2 x / (M : ℝ)) ≤ (qnorm z : ℝ) / 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set S : ℝ := Real.sqrt (qnorm z : ℝ) with hS_def
  have hS100 : (100 : ℝ) ≤ S := by
    have h1 : (10000 : ℝ) ≤ (qnorm z : ℝ) := by exact_mod_cast hN
    have h2 : Real.sqrt (10000 : ℝ) ≤ S := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (10000 : ℝ) = 100 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [h2, h3]
  have hSpos : 0 < S := by linarith only [hS100]
  have hS2 : S * S = (qnorm z : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  obtain ⟨h2lo, h2hi, h1lo, h1hi⟩ := hz.emb_bounds
  rw [← hS_def] at h2lo h2hi h1lo h1hi
  have hL_le : (boxHalfWidth z : ℝ) ≤ S / 100 := boxHalfWidth_le z
  have hda : |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| ≤ S / 100 + 1 :=
    scaled_coord_disp hM hL_le hx1 hx2
  have hdb : |(x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3| ≤ S / 100 + 1 :=
    scaled_coord_disp hM hL_le hy1 hy2
  have hs3 : Real.sqrt 3 < 7 / 4 := sqrt3_lt
  have hs3pos : 0 < Real.sqrt 3 := sqrt3_pos
  have heta_lt : etaR < 15 / 4 := by unfold etaR; linarith only [hs3]
  have he1_diff : |emb1 x / (M : ℝ) - emb1 z / 3| ≤ (11 / 4 : ℝ) * (S / 100 + 1) := by
    have heq : emb1 x / (M : ℝ) - emb1 z / 3 =
        ((x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3) +
          ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3 := by
      simp only [emb1]; ring
    rw [heq]
    calc |((x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3) +
          ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3|
        ≤ |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| +
          |((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3| := abs_add_le _ _
      _ = |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| +
          |(x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3| * Real.sqrt 3 := by
          rw [abs_mul, abs_of_pos hs3pos]
      _ ≤ (S / 100 + 1) + (S / 100 + 1) * (7 / 4) := by
          nlinarith only [hda, hdb, hs3, hs3pos,
            abs_nonneg ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3)]
      _ = (11 / 4) * (S / 100 + 1) := by ring
  have he2_diff : |emb2 x / (M : ℝ) - emb2 z / 3| ≤ (11 / 4 : ℝ) * (S / 100 + 1) := by
    have heq : emb2 x / (M : ℝ) - emb2 z / 3 =
        ((x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3) +
          -(((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3) := by
      simp only [emb2]; ring
    rw [heq]
    calc |((x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3) +
          -(((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3)|
        ≤ |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| +
          |-(((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3)| := abs_add_le _ _
      _ = |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| +
          |(x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3| * Real.sqrt 3 := by
          rw [abs_neg, abs_mul, abs_of_pos hs3pos]
      _ ≤ (S / 100 + 1) + (S / 100 + 1) * (7 / 4) := by
          nlinarith only [hda, hdb, hs3, hs3pos,
            abs_nonneg ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3)]
      _ = (11 / 4) * (S / 100 + 1) := by ring
  -- the displacement `d` of each embedding is at most `(11 / 200) * S`
  set d : ℝ := (11 / 4 : ℝ) * (S / 100 + 1) with hd_def
  have hd_nn : 0 ≤ d := by rw [hd_def]; positivity
  have hd_le : d ≤ (11 / 200 : ℝ) * S := by rw [hd_def]; linarith only [hS100]
  rcases abs_le.mp he1_diff with ⟨h1a, h1b⟩
  rcases abs_le.mp he2_diff with ⟨h2a, h2b⟩
  have h2lo' : (4 / 15 : ℝ) * S < emb2 z := by
    have hdiv : S / (15 / 4 : ℝ) < S / etaR := div_lt_div_of_pos_left hSpos etaR_pos heta_lt
    have hrew : S / (15 / 4 : ℝ) = (4 / 15 : ℝ) * S := by ring
    linarith only [hdiv, h2lo, hrew]
  have h1hi' : emb1 z < (15 / 4 : ℝ) * S := by nlinarith only [h1hi, heta_lt, hSpos]
  set a : ℝ := emb1 x / (M : ℝ) with ha_def
  set b : ℝ := emb2 x / (M : ℝ) with hb_def
  have he1_lo : (1 / 4 : ℝ) * S ≤ a := by linarith only [h1a, h1lo, hd_le, hSpos]
  have he1_hi : a ≤ (4 / 3 : ℝ) * S := by linarith only [h1b, h1hi', hd_le, hSpos]
  have he2_lo : (1 / 40 : ℝ) * S ≤ b := by linarith only [h2a, h2lo', hd_le, hSpos]
  have he2_hi : b ≤ (2 / 5 : ℝ) * S := by linarith only [h2b, h2hi, hd_le, hSpos]
  -- product bounds through `emb1 z * emb2 z = N`
  have hzprod : emb1 z * emb2 z = S * S := by rw [hS2]; exact hz.isTP.norm_eq_qnorm.symm
  have hsum_le : emb1 z / 3 + emb2 z / 3 ≤ (19 / 12 : ℝ) * S := by
    linarith only [h1hi', h2hi]
  have hsum_nn : 0 ≤ emb1 z / 3 + emb2 z / 3 := by linarith only [h1lo, h2lo', hSpos]
  have hdsum : d * (emb1 z / 3 + emb2 z / 3) ≤ (209 / 2400 : ℝ) * (S * S) := by
    have h := mul_le_mul hd_le hsum_le hsum_nn (by positivity : (0 : ℝ) ≤ (11 / 200 : ℝ) * S)
    linarith only [h, show (11 / 200 : ℝ) * S * ((19 / 12 : ℝ) * S) =
      (209 / 2400 : ℝ) * (S * S) by ring]
  have hdd : d * d ≤ (121 / 40000 : ℝ) * (S * S) := by
    have h := mul_le_mul hd_le hd_le hd_nn (by positivity : (0 : ℝ) ≤ (11 / 200 : ℝ) * S)
    linarith only [h, show (11 / 200 : ℝ) * S * ((11 / 200 : ℝ) * S) =
      (121 / 40000 : ℝ) * (S * S) by ring]
  have hSS : 0 < S * S := mul_pos hSpos hSpos
  have hA_lo : 0 ≤ emb1 z / 3 - d := by linarith only [h1lo, hd_le, hSpos]
  have hB_lo : 0 ≤ emb2 z / 3 - d := by linarith only [h2lo', hd_le, hSpos]
  have hb_nn : 0 ≤ b := by linarith only [he2_lo, hSpos]
  have ha_nn : 0 ≤ a := by linarith only [he1_lo, hSpos]
  have hprod_lo : (qnorm z : ℝ) / 100 ≤ a * b := by
    have h := mul_le_mul (by linarith only [h1a] : emb1 z / 3 - d ≤ a)
      (by linarith only [h2a] : emb2 z / 3 - d ≤ b) hB_lo ha_nn
    have hexp : (emb1 z / 3 - d) * (emb2 z / 3 - d) =
        emb1 z * emb2 z / 9 - d * (emb1 z / 3 + emb2 z / 3) + d * d := by ring
    have hdd_nn : 0 ≤ d * d := mul_nonneg hd_nn hd_nn
    rw [← hS2]
    linarith only [h, hexp, hzprod, hdsum, hdd_nn, hSS]
  have hprod_hi : a * b ≤ (qnorm z : ℝ) / 2 := by
    have h := mul_le_mul (by linarith only [h1b] : a ≤ emb1 z / 3 + d)
      (by linarith only [h2b] : b ≤ emb2 z / 3 + d) hb_nn
      (by linarith only [hA_lo, hd_nn] : (0 : ℝ) ≤ emb1 z / 3 + d)
    have hexp : (emb1 z / 3 + d) * (emb2 z / 3 + d) =
        emb1 z * emb2 z / 9 + d * (emb1 z / 3 + emb2 z / 3) + d * d := by ring
    rw [← hS2]
    linarith only [h, hexp, hzprod, hdsum, hdd, hSS]
  exact ⟨he1_lo, he1_hi, he2_lo, he2_hi, hprod_lo, hprod_hi⟩

/-- Any point `x : ZS3` whose scaled coordinates `x / M` lie inside `primeBox z` is totally
positive with `M^2 * (qnorm z / 100) ≤ qnorm x ≤ M^2 * (qnorm z / 2)` and `-1 ≤ theta x < 2`. -/
lemma scaled_primeBox_hyperbolic_bounds {z x : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {M : ℕ} (hM : 1 ≤ M)
    (hx1 : (M : ℝ) * ((z.re / 3 - (boxHalfWidth z : ℤ) : ℤ) : ℝ) ≤ (x.re : ℝ))
    (hx2 : (x.re : ℝ) ≤ (M : ℝ) * ((z.re / 3 + (boxHalfWidth z : ℤ) : ℤ) : ℝ))
    (hy1 : (M : ℝ) * ((z.im / 3 - (boxHalfWidth z : ℤ) : ℤ) : ℝ) ≤ (x.im : ℝ))
    (hy2 : (x.im : ℝ) ≤ (M : ℝ) * ((z.im / 3 + (boxHalfWidth z : ℤ) : ℤ) : ℝ)) :
    IsTP x ∧
    (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 100) ≤ (qnorm x : ℝ) ∧
    (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 2) ∧
    -1 ≤ theta x ∧ theta x < 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨he1_lo, he1_hi, he2_lo, he2_hi, hprod_lo, hprod_hi⟩ :=
    scaled_primeBox_emb_bounds hz hN hM hx1 hx2 hy1 hy2
  set S : ℝ := Real.sqrt (qnorm z : ℝ)
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
  have htp : IsTP x := by
    rw [isTP_iff_emb]
    exact ⟨by have : 0 < emb1 x / (M : ℝ) := by linarith only [he1_lo, hSpos]
              exact (div_pos_iff_of_pos_right hMpos).mp this,
           by have : 0 < emb2 x / (M : ℝ) := by linarith only [he2_lo, hSpos]
              exact (div_pos_iff_of_pos_right hMpos).mp this⟩
  have hprod_eq : (emb1 x / (M : ℝ)) * (emb2 x / (M : ℝ)) = (qnorm x : ℝ) / (M : ℝ) ^ 2 := by
    rw [div_mul_div_comm, ← sq, htp.norm_eq_qnorm.symm]
  have hqn_lo : (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 100) ≤ (qnorm x : ℝ) := by
    rw [hprod_eq] at hprod_lo
    have := (le_div_iff₀ (sq_pos_of_pos hMpos)).mp hprod_lo; linarith only [this]
  have hqn_hi : (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 2) := by
    rw [hprod_eq] at hprod_hi
    have := (div_le_iff₀ (sq_pos_of_pos hMpos)).mp hprod_hi; linarith only [this]
  have heta2_gt : (9 : ℝ) < etaR ^ 2 := by nlinarith only [three_lt_etaR]
  have heta4_gt : (81 : ℝ) < etaR ^ 4 := by
    have : etaR ^ 4 = (etaR ^ 2) ^ 2 := by ring
    rw [this]; nlinarith only [heta2_gt]
  have hrat_eq : emb1 x / emb2 x = (emb1 x / (M : ℝ)) / (emb2 x / (M : ℝ)) := by
    field_simp [hMpos.ne']
  have hb_pos : 0 < emb2 x / (M : ℝ) := by linarith only [he2_lo, hSpos]
  have hth_lo : -1 ≤ theta x := by
    rw [theta_of_isTP htp, le_div_iff₀ two_log_etaR_pos]
    have h1 : etaR ^ (-2 : ℝ) ≤ emb1 x / emb2 x := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg etaR_pos.le,
        Real.rpow_natCast, hrat_eq]
      have hlo_div : (5 / 8 : ℝ) ≤ (emb1 x / (M : ℝ)) / (emb2 x / (M : ℝ)) := by
        rw [le_div_iff₀ hb_pos]; linarith only [he1_lo, he2_hi, hSpos]
      have hinv : (etaR ^ 2)⁻¹ ≤ 5 / 8 := by
        rw [inv_le_comm₀ (pow_pos etaR_pos 2) (by norm_num)]; linarith only [heta2_gt]
      exact hinv.trans hlo_div
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos etaR_pos _) h1
    rw [Real.log_rpow etaR_pos] at hlog; linarith only [hlog]
  have hth_hi : theta x < 2 := by
    rw [theta_of_isTP htp, div_lt_iff₀ two_log_etaR_pos]
    have h1 : emb1 x / emb2 x < etaR ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hrat_eq]
      have hhi_div : (emb1 x / (M : ℝ)) / (emb2 x / (M : ℝ)) ≤ 160 / 3 := by
        rw [div_le_iff₀ hb_pos]; linarith only [he1_hi, he2_lo, hSpos]
      linarith only [hhi_div, heta4_gt]
    have hlog := Real.log_lt_log (div_pos htp.emb1_pos htp.emb2_pos) h1
    rw [Real.log_rpow etaR_pos] at hlog; linarith only [hlog]
  exact ⟨htp, hqn_lo, hqn_hi, hth_lo, hth_hi⟩

/-- The case `M = 1`: sharp norm and angle bounds for the points of `primeBox z`. -/
lemma qnorm_bounds_of_mem_primeBox_sharp {z x : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hx : x ∈ primeBox z) :
    IsTP x ∧ (qnorm z : ℝ) / 100 ≤ (qnorm x : ℝ) ∧ (qnorm x : ℝ) ≤ (qnorm z : ℝ) / 2 ∧
    -1 ≤ theta x ∧ theta x < 2 := by
  rcases mem_primeBox.mp hx with ⟨h1, h2, h3, h4⟩
  have h := scaled_primeBox_hyperbolic_bounds hz hN (M := 1) (x := x) le_rfl
    (by rw [Nat.cast_one, one_mul]; exact_mod_cast h1)
    (by rw [Nat.cast_one, one_mul]; exact_mod_cast h2)
    (by rw [Nat.cast_one, one_mul]; exact_mod_cast h3)
    (by rw [Nat.cast_one, one_mul]; exact_mod_cast h4)
  simpa only [Nat.cast_one, one_pow, one_mul] using h

/-! ### Section 2: Lattice Box Cardinality & Scaling-by-`M` Area Lemma -/

lemma card_int_Icc_real_bounds (a b : ℝ) (hab : a ≤ b) :
    (b - a - 2 ≤ (((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℕ) : ℝ)) ∧
    ((((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℕ) : ℝ) ≤ b - a + 2) := by
  rw [Int.card_Icc]
  have ha1 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have ha2 : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hb1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hb2 : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
  by_cases hnonneg : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
  · have hto : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
      have h1 : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg hnonneg
      exact_mod_cast h1
    rw [hto]
    constructor <;> linarith only [ha1, ha2, hb1, hb2]
  · push Not at hnonneg
    have hto : (⌊b⌋ + 1 - ⌈a⌉).toNat = 0 := Int.toNat_eq_zero.mpr hnonneg.le
    rw [hto, Nat.cast_zero]
    have hle : (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) ≤ 0 := by exact_mod_cast hnonneg.le
    constructor <;> linarith only [ha1, ha2, hb1, hb2, hle, hab]

/-- Real-box lattice finset `{x : ZS3 | a1 ≤ x.re ≤ a2 ∧ b1 ≤ x.im ≤ b2}`. -/
def realBox (a1 a2 b1 b2 : ℝ) : Finset ZS3 :=
  rectBox ⌈a1⌉ ⌊a2⌋ ⌈b1⌉ ⌊b2⌋

lemma mem_realBox {a1 a2 b1 b2 : ℝ} {x : ZS3} :
    x ∈ realBox a1 a2 b1 b2 ↔
      a1 ≤ (x.re : ℝ) ∧ (x.re : ℝ) ≤ a2 ∧ b1 ≤ (x.im : ℝ) ∧ (x.im : ℝ) ≤ b2 := by
  rw [realBox, mem_rectBox]
  simp only [Int.ceil_le, Int.le_floor]

lemma card_realBox (a1 a2 b1 b2 : ℝ) :
    (realBox a1 a2 b1 b2).card = (Finset.Icc ⌈a1⌉ ⌊a2⌋).card * (Finset.Icc ⌈b1⌉ ⌊b2⌋).card := by
  unfold realBox rectBox
  rw [Finset.card_image_of_injective _ (fun p1 p2 h => by
    exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)),
    Finset.card_product]

set_option maxHeartbeats 800000 in
/-- **Scaling-by-`M` Hyperbolic Area Identity**: relates the sum `L_int` / `L_ext` of cell
areas `(nGrid (i+1) - nGrid i) * (θGrid (j+1) - θGrid j)` to `(u2 - u1) * (v2 - v1)` with
error `O(N / R)` using `card_sector_congruence_approx` at `d = 1` as `M → ∞`. -/
lemma area_S_int_ext_bounds {z : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {u1 u2 v1 v2 : ℤ}
    (hu1 : z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1) (hu12 : u1 ≤ u2) (hu2 : u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ))
    (hv1 : z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1) (hv12 : v1 ≤ v2) (hv2 : v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ))
    {R : ℕ} (hR : 2 ≤ R) (hR_le : (R : ℝ) ≤ Real.sqrt (qnorm z : ℝ) / 50) :
    let N : ℕ := qnorm z
    let Nlo : ℕ := N / 200
    let Nhi : ℕ := N / 2 + 1
    let nGrid : ℕ → ℕ := fun i => ⌊(Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))⌋₊
    let θGrid : ℕ → ℝ := fun j => -1 + 3 * (j : ℝ) / (R : ℝ)
    let δ_box : ℝ := 1100 * Real.sqrt (N : ℝ) / (R : ℝ)
    let uC : ℕ × ℕ → ℝ := fun p => hypU (nGrid p.1 : ℝ) (θGrid p.2)
    let vC : ℕ × ℕ → ℝ := fun p => hypV (nGrid p.1 : ℝ) (θGrid p.2)
    let S_int : Finset (ℕ × ℕ) := (Finset.range R ×ˢ Finset.range R).filter fun p =>
      (u1 : ℝ) + δ_box ≤ uC p ∧ uC p ≤ (u2 : ℝ) - δ_box ∧
      (v1 : ℝ) + δ_box ≤ vC p ∧ vC p ≤ (v2 : ℝ) - δ_box
    let S_ext : Finset (ℕ × ℕ) := (Finset.range R ×ˢ Finset.range R).filter fun p =>
      (u1 : ℝ) - δ_box ≤ uC p ∧ uC p ≤ (u2 : ℝ) + δ_box ∧
      (v1 : ℝ) - δ_box ≤ vC p ∧ vC p ≤ (v2 : ℝ) + δ_box
    let cellArea : ℕ × ℕ → ℝ := fun p => ((nGrid (p.1 + 1) : ℝ) - (nGrid p.1 : ℝ)) * (θGrid (p.2 + 1) - θGrid p.2)
    ((u2 - u1 : ℝ) * (v2 - v1 : ℝ) - 4 * δ_box * ((u2 - u1 : ℝ) + (v2 - v1 : ℝ)) ≤
      (Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_int, cellArea p) ∧
    ((Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_int, cellArea p ≤ (u2 - u1 : ℝ) * (v2 - v1 : ℝ)) ∧
    ((u2 - u1 : ℝ) * (v2 - v1 : ℝ) ≤ (Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_ext, cellArea p) ∧
    ((Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_ext, cellArea p ≤
      ((u2 - u1 : ℝ) + 4 * δ_box) * ((v2 - v1 : ℝ) + 4 * δ_box)) := by
  intro N Nlo Nhi nGrid θGrid δ_box uC vC S_int S_ext cellArea
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hδpos : 0 < δ_box := by dsimp only [δ_box]; positivity
  have hNlo_ge : (N : ℝ) / 250 ≤ (Nlo : ℝ) := by
    have h1 : N / 250 ≤ Nlo := by dsimp [Nlo]; omega
    have h2 : (N : ℝ) / 250 ≤ (N / 250 : ℕ) + 1 := by
      have := Nat.div_add_mod N 250
      have hmod : N % 250 < 250 := Nat.mod_lt N (by norm_num)
      have h1r : (250 : ℝ) * ((N / 250 : ℕ) : ℝ) + ((N % 250 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast this
      have hmr : ((N % 250 : ℕ) : ℝ) < 250 := by exact_mod_cast hmod
      linarith only [h1r, hmr]
    have h3 : (N / 250 : ℕ) + 1 ≤ Nlo := by dsimp [Nlo]; omega
    have h3r : ((N / 250 : ℕ) : ℝ) + 1 ≤ (Nlo : ℝ) := by exact_mod_cast h3
    linarith only [h2, h3r]
  have hNlo_lt : (Nlo : ℝ) < (N : ℝ) / 100 := by
    have : Nlo ≤ N / 200 := le_rfl
    have h1 : (200 : ℝ) * (Nlo : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 200
    linarith only [h1, hNpos]
  have hNhi_gt : (N : ℝ) / 2 < (Nhi : ℝ) := by
    dsimp [Nhi]; push_cast
    have h1 := Nat.div_add_mod N 2
    have hmod : N % 2 < 2 := Nat.mod_lt N (by norm_num)
    have h1r : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
    have hmr : ((N % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmod
    linarith only [h1r, hmr]
  have hNhi_le : (Nhi : ℝ) ≤ (N : ℝ) := by
    have : Nhi ≤ N := by dsimp [Nhi]; omega
    exact_mod_cast this
  have hNlo_le_Nhi : (Nlo : ℝ) ≤ (Nhi : ℝ) := by linarith only [hNlo_lt, hNhi_gt, hNpos]
  have hnGrid_0 : nGrid 0 = Nlo := by dsimp [nGrid]; simp
  have hnGrid_R : nGrid R = Nhi := by
    dsimp [nGrid]; rw [div_self hRpos.ne', one_mul, add_sub_cancel, Nat.floor_natCast]
  have hnGrid_mono : ∀ i ≤ R, nGrid i ≤ nGrid (i + 1) := fun i _ => by
    dsimp [nGrid]
    refine Nat.floor_mono ?_
    have hle : ((i : ℝ) / (R : ℝ)) ≤ (((i + 1 : ℕ) : ℝ) / (R : ℝ)) :=
      div_le_div_of_nonneg_right (by push_cast; linarith only) hRpos.le
    nlinarith only [hle, hNlo_le_Nhi]
  have hnGrid_bounds : ∀ i ≤ R, (N : ℝ) / 250 ≤ (nGrid i : ℝ) ∧ (nGrid i : ℝ) ≤ (N : ℝ) := fun i hi => by
    constructor
    · have h1 : Nlo ≤ nGrid i := by
        dsimp [nGrid]
        refine Nat.le_floor ?_
        have hnn : 0 ≤ ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ)) := mul_nonneg (by positivity) (by linarith only [hNlo_le_Nhi])
        linarith only [hnn]
      exact hNlo_ge.trans (by exact_mod_cast h1)
    · have h1 : nGrid i ≤ Nhi := by
        dsimp [nGrid]
        refine Nat.floor_le_of_le ?_
        have hle : (i : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hi)
        nlinarith only [hle, hNlo_le_Nhi]
      exact (show (nGrid i : ℝ) ≤ (Nhi : ℝ) by exact_mod_cast h1).trans hNhi_le
  have hnGrid_step : ∀ i < R, (nGrid (i + 1) : ℝ) - (nGrid i : ℝ) ≤ 2 * (N : ℝ) / (R : ℝ) := fun i _ => by
    dsimp [nGrid]
    have hhi := Nat.floor_le (a := (Nlo : ℝ) + (((i + 1 : ℕ) : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) (by
      have : 0 ≤ (Nhi : ℝ) - (Nlo : ℝ) := by linarith only [hNlo_le_Nhi]
      positivity)
    have hlo := Nat.sub_one_lt_floor ((Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ)))
    have hdiff : ((Nlo : ℝ) + (((i + 1 : ℕ) : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) -
        ((Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) = ((Nhi : ℝ) - (Nlo : ℝ)) / (R : ℝ) := by
      push_cast; ring
    have h1_le : (1 : ℝ) ≤ (N : ℝ) / (R : ℝ) := by
      rw [one_le_div hRpos]
      have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_left hNpos.le]; nlinarith only [hNpos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
      linarith only [hR_le, hsq_le, hsqN]
    have hsub_le : ((Nhi : ℝ) - (Nlo : ℝ)) / (R : ℝ) ≤ (N : ℝ) / (R : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hNhi_le, Nat.cast_nonneg (α := ℝ) Nlo]) hRpos.le
    linarith only [hhi, hlo, hdiff, h1_le, hsub_le, show 2 * (N : ℝ) / (R : ℝ) = 2 * ((N : ℝ) / (R : ℝ)) by ring]
  have hθ_bounds : ∀ j ≤ R, -1 ≤ θGrid j ∧ θGrid j ≤ 2 := fun j hj => by
    dsimp [θGrid]
    have h1 : (0 : ℝ) ≤ (j : ℝ) / (R : ℝ) := by positivity
    have h2 : (j : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hj)
    have h3 : 3 * (j : ℝ) / (R : ℝ) = 3 * ((j : ℝ) / (R : ℝ)) := by ring
    constructor <;> linarith only [h1, h2, h3]
  have hθ_step : ∀ j : ℕ, θGrid (j + 1) - θGrid j = 3 / (R : ℝ) := fun j => by
    dsimp [θGrid]; push_cast; ring
  -- Scaled cell C_M p
  let cellM : ℕ → ℕ × ℕ → Finset ZS3 := fun M p =>
    qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1)) \
    qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))
  -- Cell membership characterization
  have hmem_cellM : ∀ (M : ℕ), 1 ≤ M → ∀ p ∈ Finset.range R ×ˢ Finset.range R, ∀ x : ZS3,
      x ∈ cellM M p ↔ IsTP x ∧
        (M : ℝ) ^ 2 * (nGrid p.1 : ℝ) < (qnorm x : ℝ) ∧
        (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ) ∧
        θGrid p.2 ≤ theta x ∧ theta x < θGrid (p.2 + 1) := by
    intro M hM p hp x
    have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hθa : -2 ≤ θGrid p.2 := by linarith only [(hθ_bounds p.2 hj.le).1]
    have hθb := (hθ_bounds (p.2 + 1) hj).2
    dsimp only [cellM]
    rw [Finset.mem_sdiff, mem_qSector (by positivity) hθa hθb, mem_qSector (by positivity) hθa hθb]
    constructor
    · rintro ⟨⟨htp, hle, hta, htb⟩, hnot⟩
      refine ⟨htp, ?_, hle, hta, htb⟩
      by_contra h; push Not at h; exact hnot ⟨htp, h, hta, htb⟩
    · rintro ⟨htp, hgt, hle, hta, htb⟩
      exact ⟨⟨htp, hle, hta, htb⟩, fun h => by linarith only [hgt, h.2.1]⟩
  -- Pairwise disjointness of cellM M on range R ×ˢ range R
  have hdisj_cellM : ∀ (M : ℕ), 1 ≤ M →
      Set.PairwiseDisjoint ((Finset.range R ×ˢ Finset.range R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (cellM M) := by
    intro M hM p1 hp1 p2 hp2 hne
    have hp1' : p1 ∈ Finset.range R ×ˢ Finset.range R := Finset.mem_coe.mp hp1
    have hp2' : p2 ∈ Finset.range R ×ˢ Finset.range R := Finset.mem_coe.mp hp2
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨_, hgt1, hle1, hta1, htb1⟩ := (hmem_cellM M hM p1 hp1' x).mp hx1
    obtain ⟨_, hgt2, hle2, hta2, htb2⟩ := (hmem_cellM M hM p2 hp2' x).mp hx2
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      positivity
    have hi1 : p1.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp1').1
    have hi2 : p2.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp2').1
    have hj1 : p1.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp1').2
    have hj2 : p2.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp2').2
    have heq1 : p1.1 = p2.1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hmon : nGrid (p1.1 + 1) ≤ nGrid p2.1 := by
          have : ∀ a b : ℕ, a ≤ b → b ≤ R → nGrid a ≤ nGrid b := fun a b hab hb => by
            dsimp [nGrid]; refine Nat.floor_mono ?_
            have : (a : ℝ) / (R : ℝ) ≤ (b : ℝ) / (R : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hab) hRpos.le
            nlinarith only [this, hNlo_le_Nhi]
          exact this (p1.1 + 1) p2.1 (by omega) hi2.le
        have hmonR : (nGrid (p1.1 + 1) : ℝ) ≤ (nGrid p2.1 : ℝ) := by exact_mod_cast hmon
        nlinarith only [hle1, hgt2, hmonR, hM2]
      · have hmon : nGrid (p2.1 + 1) ≤ nGrid p1.1 := by
          dsimp [nGrid]; refine Nat.floor_mono ?_
          have : ((p2.1 + 1 : ℕ) : ℝ) / (R : ℝ) ≤ (p1.1 : ℝ) / (R : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : p2.1 + 1 ≤ p1.1)) hRpos.le
          nlinarith only [this, hNlo_le_Nhi]
        have hmonR : (nGrid (p2.1 + 1) : ℝ) ≤ (nGrid p1.1 : ℝ) := by exact_mod_cast hmon
        nlinarith only [hle2, hgt1, hmonR, hM2]
    have heq2 : p1.2 = p2.2 := by
      by_contra hne2
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · have : θGrid (p1.2 + 1) ≤ θGrid p2.2 := by
          dsimp [θGrid]
          have : ((p1.2 + 1 : ℕ) : ℝ) ≤ (p2.2 : ℝ) := by exact_mod_cast (by omega : p1.2 + 1 ≤ p2.2)
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3)) hRpos.le
          linarith only [this]
        linarith only [htb1, hta2, this]
      · have : θGrid (p2.2 + 1) ≤ θGrid p1.2 := by
          dsimp [θGrid]
          have : ((p2.2 + 1 : ℕ) : ℝ) ≤ (p1.2 : ℝ) := by exact_mod_cast (by omega : p2.2 + 1 ≤ p1.2)
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3)) hRpos.le
          linarith only [this]
        linarith only [htb2, hta1, this]
    exact hne (Prod.ext heq1 heq2)
  -- Oscillation inside each cellM M p is ≤ δ_box
  have hcell_osc : ∀ (M : ℕ), 1 ≤ M → ∀ p ∈ Finset.range R ×ˢ Finset.range R, ∀ x ∈ cellM M p,
      |(x.re : ℝ) / (M : ℝ) - uC p| ≤ δ_box ∧ |(x.im : ℝ) / (M : ℝ) - vC p| ≤ δ_box := by
    intro M hM p hp x hx
    have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    obtain ⟨htp, hgt, hle, hta, htb⟩ := (hmem_cellM M hM p hp x).mp hx
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      positivity
    set r : ℝ := (qnorm x : ℝ) / (M : ℝ) ^ 2
    have hr_lo : (nGrid p.1 : ℝ) < r := (lt_div_iff₀ hM2).mpr (by linarith only [hgt])
    have hr_hi : r ≤ (nGrid (p.1 + 1) : ℝ) := (div_le_iff₀ hM2).mpr (by linarith only [hle])
    obtain ⟨hgi_lo, hgi_hi⟩ := hnGrid_bounds p.1 hi.le
    obtain ⟨hgi1_lo, hgi1_hi⟩ := hnGrid_bounds (p.1 + 1) hi
    obtain ⟨hθj_lo, hθj_hi⟩ := hθ_bounds p.2 hj.le
    obtain ⟨hθj1_lo, hθj1_hi⟩ := hθ_bounds (p.2 + 1) hj
    have hlip := hypUV_lipschitz hNpos (by linarith only [hgi_lo, hr_lo]) (hr_hi.trans hgi1_hi)
      hgi_lo hgi_hi (hθj_lo.trans hta) (htb.le.trans hθj1_hi) hθj_lo hθj_hi
    obtain ⟨hu_eq, hv_eq⟩ := hypUV_of_isTP htp hM
    rw [← hu_eq, ← hv_eq]
    have hdr : |r - (nGrid p.1 : ℝ)| ≤ 2 * (N : ℝ) / (R : ℝ) := by
      rw [abs_of_nonneg (by linarith only [hr_lo])]
      exact (by linarith only [hr_hi] : r - (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) - (nGrid p.1 : ℝ)).trans (hnGrid_step p.1 hi)
    have hdθ : |theta x - θGrid p.2| ≤ 3 / (R : ℝ) := by
      rw [abs_of_nonneg (by linarith only [hta])]
      linarith only [htb, hθ_step p.2]
    have hcomb : 400 / Real.sqrt (N : ℝ) * |r - (nGrid p.1 : ℝ)| + 100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2| ≤ δ_box := by
      have h1 : 400 / Real.sqrt (N : ℝ) * |r - (nGrid p.1 : ℝ)| ≤ 800 * Real.sqrt (N : ℝ) / (R : ℝ) := by
        calc 400 / Real.sqrt (N : ℝ) * |r - (nGrid p.1 : ℝ)|
            ≤ 400 / Real.sqrt (N : ℝ) * (2 * (N : ℝ) / (R : ℝ)) := mul_le_mul_of_nonneg_left hdr (by positivity)
          _ = 800 * ((N : ℝ) / Real.sqrt (N : ℝ)) / (R : ℝ) := by ring
          _ = 800 * Real.sqrt (N : ℝ) / (R : ℝ) := by rw [Real.div_sqrt]
      have h2 : 100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2| ≤ 300 * Real.sqrt (N : ℝ) / (R : ℝ) := by
        calc 100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2|
            ≤ 100 * Real.sqrt (N : ℝ) * (3 / (R : ℝ)) := mul_le_mul_of_nonneg_left hdθ (by positivity)
          _ = 300 * Real.sqrt (N : ℝ) / (R : ℝ) := by ring
      dsimp only [δ_box]
      linarith only [h1, h2, show 1100 * Real.sqrt (N : ℝ) / (R : ℝ) =
        800 * Real.sqrt (N : ℝ) / (R : ℝ) + 300 * Real.sqrt (N : ℝ) / (R : ℝ) by ring]
    exact ⟨hlip.1.trans hcomb, hlip.2.trans hcomb⟩
  -- Every x ∈ realBox (M * u1) (M * u2) (M * v1) (M * v2) belongs to some cellM M p
  have hcover : ∀ (M : ℕ), 1 ≤ M → ∀ x ∈ realBox ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ))
      ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ)),
      ∃ p ∈ Finset.range R ×ˢ Finset.range R, x ∈ cellM M p := by
    intro M hM x hx
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hMpos
    rcases mem_realBox.mp hx with ⟨hx1, hx2, hy1, hy2⟩
    have hsc := scaled_primeBox_hyperbolic_bounds hz hN hM
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hu1) hMpos.le).trans hx1)
      (hx2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu2) hMpos.le))
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hv1) hMpos.le).trans hy1)
      (hy2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv2) hMpos.le))
    rcases hsc with ⟨htp, hqn_lo, hqn_hi, hth_lo, hth_hi⟩
    have hr_gt0 : (M : ℝ) ^ 2 * (nGrid 0 : ℝ) < (qnorm x : ℝ) := by
      rw [hnGrid_0]; nlinarith only [hNlo_lt, hqn_lo, hM2]
    have hr_leR : (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * (nGrid R : ℝ) := by
      rw [hnGrid_R]; nlinarith only [hNhi_gt, hqn_hi, hM2]
    -- Find unique i < R with M^2 * nGrid i < qnorm x ≤ M^2 * nGrid (i + 1)
    have hex_i : ∃ i < R, (M : ℝ) ^ 2 * (nGrid i : ℝ) < (qnorm x : ℝ) ∧
        (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * (nGrid (i + 1) : ℝ) := by
      let T := (Finset.range (R + 1)).filter (fun k => (M : ℝ) ^ 2 * (nGrid k : ℝ) < (qnorm x : ℝ))
      have h0T : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_gt0⟩
      let i := T.max' ⟨0, h0T⟩
      have hiT : i ∈ T := Finset.max'_mem T ⟨0, h0T⟩
      rcases Finset.mem_filter.mp hiT with ⟨hi_rng, hi_lt⟩
      have hi_ltR : i < R := by
        have hleR : i ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
        by_contra hge
        have heq : i = R := by omega
        rw [heq] at hi_lt; linarith only [hi_lt, hr_leR]
      refine ⟨i, hi_ltR, hi_lt, ?_⟩
      by_contra hnot; push Not at hnot
      have hmem1 : i + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
      have hle := Finset.le_max' T (i + 1) hmem1
      omega
    -- Find unique j < R with θGrid j ≤ theta x < θGrid (j + 1)
    have hex_j : ∃ j < R, θGrid j ≤ theta x ∧ theta x < θGrid (j + 1) := by
      let j : ℕ := ⌊(theta x + 1) * (R : ℝ) / 3⌋₊
      have hj_lt : j < R := by
        have h1 : (theta x + 1) * (R : ℝ) / 3 < (R : ℝ) := by
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith only [hth_hi, hRpos]
        exact (Nat.floor_lt (by
          have : 0 ≤ theta x + 1 := by linarith only [hth_lo]
          positivity)).mpr h1
      refine ⟨j, hj_lt, ?_, ?_⟩
      · dsimp only [θGrid, j]
        have hfl := Nat.floor_le (a := (theta x + 1) * (R : ℝ) / 3) (by
          have : 0 ≤ theta x + 1 := by linarith only [hth_lo]
          positivity)
        have h1 : 3 * (⌊(theta x + 1) * (R : ℝ) / 3⌋₊ : ℝ) / (R : ℝ) ≤ theta x + 1 := by
          rw [div_le_iff₀ hRpos]; linarith only [hfl]
        linarith only [h1]
      · dsimp only [θGrid, j]
        have hfl := Nat.lt_floor_add_one ((theta x + 1) * (R : ℝ) / 3)
        push_cast
        have h1 : theta x + 1 < 3 * ((⌊(theta x + 1) * (R : ℝ) / 3⌋₊ : ℝ) + 1) / (R : ℝ) := by
          rw [lt_div_iff₀ hRpos]; linarith only [hfl]
        linarith only [h1]
    rcases hex_i with ⟨i, hi, hi1, hi2⟩
    rcases hex_j with ⟨j, hj, hj1, hj2⟩
    refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, ?_⟩
    exact (hmem_cellM M hM (i, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩) x).mpr
      ⟨htp, hi1, hi2, hj1, hj2⟩
  -- Asymptotic cardinality of ⋃_{p ∈ S} cellM M p for any S ⊆ range R ×ˢ range R
  have hcard_union_approx : ∀ (S : Finset (ℕ × ℕ)), S ⊆ Finset.range R ×ˢ Finset.range R →
      ∀ (M : ℕ), 1 ≤ M →
        |(((S.biUnion (cellM M)).card : ℕ) : ℝ) -
          (M : ℝ) ^ 2 * ((Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S, cellArea p)| ≤
          (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) := by
    intro S hS M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hdisjS : Set.PairwiseDisjoint (S : Set (ℕ × ℕ)) (cellM M) :=
      (hdisj_cellM M hM).subset (by exact_mod_cast hS)
    rw [Finset.card_biUnion hdisjS, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcell_bnd : ∀ p ∈ S,
        |((cellM M p).card : ℝ) - (M : ℝ) ^ 2 * ((Real.log etaR / (2 * Real.sqrt 3)) * cellArea p)| ≤
          80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20 := by
      intro p hp
      have hp' := hS hp
      have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp').1
      have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp').2
      have hθa1 := (hθ_bounds p.2 hj.le).1
      have hθa : -2 ≤ θGrid p.2 := by linarith only [hθa1]
      have hθb := (hθ_bounds (p.2 + 1) hj).2
      have hθab : θGrid p.2 ≤ θGrid (p.2 + 1) := by
        have : (0 : ℝ) ≤ 3 / (R : ℝ) := by positivity
        linarith only [hθ_step p.2, this]
      have hsub : qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1)) ⊆
          qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1)) := by
        intro x hx
        rw [mem_qSector (by positivity) hθa hθb] at hx ⊢
        have hmon : (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) := by exact_mod_cast hnGrid_mono p.1 hi.le
        exact ⟨hx.1, hx.2.1.trans (mul_le_mul_of_nonneg_left hmon (sq_nonneg _)), hx.2.2⟩
      have hcard_diff : ((cellM M p).card : ℝ) =
          ((qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
          ((qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) := by
        dsimp only [cellM]
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      have hfilt1 : ∀ X : ℝ, ((qSector X (θGrid p.2) (θGrid (p.2 + 1))).filter (fun y => (1 : ZS3) ∣ y - 0)) =
          qSector X (θGrid p.2) (θGrid (p.2 + 1)) := fun X => by
        ext y; simp
      have ha1 := card_sector_congruence_approx_sharp (X := (M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (by positivity)
        one_ne_zero 0 hθa1 hθab hθb
      have ha2 := card_sector_congruence_approx_sharp (X := (M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (by positivity)
        one_ne_zero 0 hθa1 hθab hθb
      rw [hfilt1, qnorm_one, Nat.cast_one, div_one] at ha1 ha2
      have hsq1 : Real.sqrt ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) ≤ (M : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMpos.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnGrid_bounds (p.1 + 1) hi).2) hMpos.le
      have hsq2 : Real.sqrt ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) ≤ (M : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMpos.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnGrid_bounds p.1 hi.le).2) hMpos.le
      rw [hcard_diff]
      have hrew : ((qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
            ((qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
            (M : ℝ) ^ 2 * ((Real.log etaR / (2 * Real.sqrt 3)) * cellArea p) =
          (((qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
            (Real.log etaR / (2 * Real.sqrt 3)) * (θGrid (p.2 + 1) - θGrid p.2) * ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ))) -
          (((qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
            (Real.log etaR / (2 * Real.sqrt 3)) * (θGrid (p.2 + 1) - θGrid p.2) * ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ))) := by
        dsimp only [cellArea]; ring
      rw [hrew]
      have htri := abs_sub
        (((qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
          (Real.log etaR / (2 * Real.sqrt 3)) * (θGrid (p.2 + 1) - θGrid p.2) * ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)))
        (((qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
          (Real.log etaR / (2 * Real.sqrt 3)) * (θGrid (p.2 + 1) - θGrid p.2) * ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)))
      linarith only [htri, ha1, ha2, hsq1, hsq2]
    have hcardS : (S.card : ℝ) ≤ (R : ℝ) ^ 2 := by
      have h1 : S.card ≤ (Finset.range R ×ˢ Finset.range R).card := Finset.card_le_card hS
      rw [Finset.card_product, Finset.card_range] at h1
      have h1r : (S.card : ℝ) ≤ (R : ℝ) * (R : ℝ) := by exact_mod_cast h1
      linarith only [h1r, show (R : ℝ) * (R : ℝ) = (R : ℝ) ^ 2 by ring]
    calc |∑ p ∈ S, (((cellM M p).card : ℝ) - (M : ℝ) ^ 2 * ((Real.log etaR / (2 * Real.sqrt 3)) * cellArea p))|
        ≤ ∑ p ∈ S, |((cellM M p).card : ℝ) - (M : ℝ) ^ 2 * ((Real.log etaR / (2 * Real.sqrt 3)) * cellArea p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S, (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) := Finset.sum_le_sum hcell_bnd
      _ = (S.card : ℝ) * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) :=
          mul_le_mul_of_nonneg_right hcardS (by positivity)
  have hS_int_sub : S_int ⊆ Finset.range R ×ˢ Finset.range R := Finset.filter_subset _ _
  have hS_ext_sub : S_ext ⊆ Finset.range R ×ˢ Finset.range R := Finset.filter_subset _ _
  -- Helper to pass M → ∞ via le_of_forall_pos_le_add
  have hlim_le : ∀ {A B K1 K2 : ℝ}, 0 ≤ K1 → 0 ≤ K2 →
      (∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ 2 * A ≤ (M : ℝ) ^ 2 * B + K1 * (M : ℝ) + K2) → A ≤ B := by
    intro A B K1 K2 hK1 hK2 hM_all
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let M : ℕ := ⌈(K1 + K2 + 1) / ε⌉₊ + 1
    have hM1 : 1 ≤ M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hM_big : (K1 + K2 + 1) / ε ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith only [Nat.le_ceil ((K1 + K2 + 1) / ε)]
    have h1 := hM_all M hM1
    have h2 : K1 * (M : ℝ) + K2 ≤ ε * (M : ℝ) ^ 2 := by
      have h3 : K1 * (M : ℝ) + K2 ≤ (K1 + K2 + 1) * (M : ℝ) := by nlinarith only [hK1, hK2, hMge1]
      have h4 : K1 + K2 + 1 ≤ ε * (M : ℝ) := by linarith only [(div_le_iff₀ hε).mp hM_big]
      have h5 : (K1 + K2 + 1) * (M : ℝ) ≤ (ε * (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_right h4 hMpos.le
      linarith only [h3, h5, show (ε * (M : ℝ)) * (M : ℝ) = ε * (M : ℝ) ^ 2 by ring]
    have h6 : (M : ℝ) ^ 2 * A ≤ (M : ℝ) ^ 2 * (B + ε) := by linarith only [h1, h2]
    exact le_of_mul_le_mul_left h6 (sq_pos_of_pos hMpos)
  have hu12r : (u1 : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hu12
  have hv12r : (v1 : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast hv12
  have hL_int_nn : 0 ≤ (Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_int, cellArea p := by
    have h1 : 0 ≤ Real.log etaR / (2 * Real.sqrt 3) :=
      div_nonneg log_etaR_pos.le (by positivity)
    refine mul_nonneg h1 (Finset.sum_nonneg fun p hp => ?_)
    have hp' := hS_int_sub hp
    have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp').1
    have hmon : (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) := by exact_mod_cast hnGrid_mono p.1 hi.le
    dsimp only [cellArea]; rw [hθ_step p.2]; exact mul_nonneg (by linarith only [hmon]) (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Lower bound on L_int
    by_cases hthin : (u2 : ℝ) - (u1 : ℝ) ≤ 4 * δ_box ∨ (v2 : ℝ) - (v1 : ℝ) ≤ 4 * δ_box
    · rcases hthin with hu_t | hv_t
      · have h1 : ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) ≤ 4 * δ_box * ((v2 : ℝ) - (v1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hu_t (by linarith only [hv12r])
        have h2 : 0 ≤ 4 * δ_box * ((u2 : ℝ) - (u1 : ℝ)) := mul_nonneg (by positivity) (by linarith only [hu12r])
        linarith only [h1, h2, hL_int_nn]
      · have h1 : ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) ≤ ((u2 : ℝ) - (u1 : ℝ)) * (4 * δ_box) :=
          mul_le_mul_of_nonneg_left hv_t (by linarith only [hu12r])
        have h2 : 0 ≤ 4 * δ_box * ((v2 : ℝ) - (v1 : ℝ)) := mul_nonneg (by positivity) (by linarith only [hv12r])
        linarith only [h1, h2, hL_int_nn]
    · push Not at hthin
      rcases hthin with ⟨hu_wide, hv_wide⟩
      have hsq_le : ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) -
          4 * δ_box * (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ))) ≤
          ((u2 : ℝ) - (u1 : ℝ) - 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) - 4 * δ_box) := by
        nlinarith only [sq_nonneg δ_box]
      refine hsq_le.trans ?_
      refine hlim_le (K1 := 2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) + (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)))
        (K2 := 4 + (R : ℝ) ^ 2 * 20) (by
          have : 0 ≤ (u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ) := by linarith only [hu12r, hv12r]
          positivity) (by positivity) fun M hM => ?_
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      let B_in := realBox ((M : ℝ) * ((u1 : ℝ) + 2 * δ_box)) ((M : ℝ) * ((u2 : ℝ) - 2 * δ_box))
        ((M : ℝ) * ((v1 : ℝ) + 2 * δ_box)) ((M : ℝ) * ((v2 : ℝ) - 2 * δ_box))
      have hB_sub : B_in ⊆ S_int.biUnion (cellM M) := by
        intro x hx
        rcases mem_realBox.mp hx with ⟨hx1, hx2, hy1, hy2⟩
        have hxin : x ∈ realBox ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ)) :=
          mem_realBox.mpr ⟨by nlinarith only [hx1, hδpos, hMpos], by nlinarith only [hx2, hδpos, hMpos],
            by nlinarith only [hy1, hδpos, hMpos], by nlinarith only [hy2, hδpos, hMpos]⟩
        obtain ⟨p, hp, hxp⟩ := hcover M hM x hxin
        obtain ⟨hox, hoy⟩ := hcell_osc M hM p hp x hxp
        rcases abs_le.mp hox with ⟨hox1, hox2⟩
        rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
        have hx1' : (u1 : ℝ) + 2 * δ_box ≤ (x.re : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith only [hx1])
        have hx2' : (x.re : ℝ) / (M : ℝ) ≤ (u2 : ℝ) - 2 * δ_box := (div_le_iff₀ hMpos).mpr (by linarith only [hx2])
        have hy1' : (v1 : ℝ) + 2 * δ_box ≤ (x.im : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith only [hy1])
        have hy2' : (x.im : ℝ) / (M : ℝ) ≤ (v2 : ℝ) - 2 * δ_box := (div_le_iff₀ hMpos).mpr (by linarith only [hy2])
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by linarith only [hx1', hox2],
          by linarith only [hx2', hox1], by linarith only [hy1', hoy2], by linarith only [hy2', hoy1]⟩, hxp⟩
      have hcard_le : (B_in.card : ℝ) ≤ ((S_int.biUnion (cellM M)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hB_sub
      have hU := card_int_Icc_real_bounds ((M : ℝ) * ((u1 : ℝ) + 2 * δ_box)) ((M : ℝ) * ((u2 : ℝ) - 2 * δ_box))
        (by nlinarith only [hu_wide, hMpos])
      have hV := card_int_Icc_real_bounds ((M : ℝ) * ((v1 : ℝ) + 2 * δ_box)) ((M : ℝ) * ((v2 : ℝ) - 2 * δ_box))
        (by nlinarith only [hv_wide, hMpos])
      have hB_card : (B_in.card : ℝ) = (((Finset.Icc ⌈(M : ℝ) * ((u1 : ℝ) + 2 * δ_box)⌉
          ⌊(M : ℝ) * ((u2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) *
          (((Finset.Icc ⌈(M : ℝ) * ((v1 : ℝ) + 2 * δ_box)⌉
          ⌊(M : ℝ) * ((v2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) := by
        dsimp only [B_in]; rw [card_realBox, Nat.cast_mul]
      have hB_lo : (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ) - 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) - 4 * δ_box)) -
          2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) ≤ (B_in.card : ℝ) := by
        set aM := (M : ℝ) * ((u2 : ℝ) - (u1 : ℝ) - 4 * δ_box)
        set bM := (M : ℝ) * ((v2 : ℝ) - (v1 : ℝ) - 4 * δ_box)
        have haM : 0 ≤ aM := by dsimp [aM]; nlinarith only [hu_wide, hMpos]
        have hbM : 0 ≤ bM := by dsimp [bM]; nlinarith only [hv_wide, hMpos]
        have hU1 : aM - 2 ≤ (((Finset.Icc ⌈(M : ℝ) * ((u1 : ℝ) + 2 * δ_box)⌉
            ⌊(M : ℝ) * ((u2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) := by
          dsimp [aM]; linarith only [hU.1]
        have hV1 : bM - 2 ≤ (((Finset.Icc ⌈(M : ℝ) * ((v1 : ℝ) + 2 * δ_box)⌉
            ⌊(M : ℝ) * ((v2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) := by
          dsimp [bM]; linarith only [hV.1]
        have hprod : aM * bM - 2 * (aM + bM) ≤ (B_in.card : ℝ) := by
          rw [hB_card]
          by_cases ha2 : 2 ≤ aM
          · by_cases hb2 : 2 ≤ bM
            · have hmul := mul_le_mul hU1 hV1 (by linarith only [hb2]) (Nat.cast_nonneg _)
              nlinarith only [hmul]
            · have hnn : 0 ≤ (((Finset.Icc ⌈(M : ℝ) * ((u1 : ℝ) + 2 * δ_box)⌉
                ⌊(M : ℝ) * ((u2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) *
                (((Finset.Icc ⌈(M : ℝ) * ((v1 : ℝ) + 2 * δ_box)⌉
                ⌊(M : ℝ) * ((v2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) :=
                mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              nlinarith only [haM, hbM, hb2, hnn]
          · have hnn : 0 ≤ (((Finset.Icc ⌈(M : ℝ) * ((u1 : ℝ) + 2 * δ_box)⌉
              ⌊(M : ℝ) * ((u2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) *
              (((Finset.Icc ⌈(M : ℝ) * ((v1 : ℝ) + 2 * δ_box)⌉
              ⌊(M : ℝ) * ((v2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith only [haM, hbM, ha2, hnn]
        have hab_le : aM + bM ≤ ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) := by
          dsimp [aM, bM]; nlinarith only [hδpos, hMpos]
        have hab_eq : aM * bM = (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ) - 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) - 4 * δ_box)) := by
          dsimp [aM, bM]; ring
        linarith only [hprod, hab_le, hab_eq]
      have happrox := (abs_le.mp (hcard_union_approx S_int hS_int_sub M hM)).2
      linarith only [hB_lo, hcard_le, happrox,
        show (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) =
          (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)) * (M : ℝ) + (R : ℝ) ^ 2 * 20 by ring]
  · -- 2. Upper bound on L_int
    refine hlim_le (K1 := 2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) + (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)))
      (K2 := 4 + (R : ℝ) ^ 2 * 20) (by
        have : 0 ≤ (u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ) := by linarith only [hu12r, hv12r]
        positivity) (by positivity) fun M hM => ?_
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let B_mid := realBox ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ))
    have hsub : S_int.biUnion (cellM M) ⊆ B_mid := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_rng, h1, h2, h3, h4⟩
      obtain ⟨hox, hoy⟩ := hcell_osc M hM p hp_rng x hxp
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      exact mem_realBox.mpr ⟨by rw [mul_comm]; exact (le_div_iff₀ hMpos).mp (by linarith only [h1, hox1]),
        by rw [mul_comm]; exact (div_le_iff₀ hMpos).mp (by linarith only [h2, hox2]),
        by rw [mul_comm]; exact (le_div_iff₀ hMpos).mp (by linarith only [h3, hoy1]),
        by rw [mul_comm]; exact (div_le_iff₀ hMpos).mp (by linarith only [h4, hoy2])⟩
    have hcard_le : ((S_int.biUnion (cellM M)).card : ℝ) ≤ (B_mid.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hU := card_int_Icc_real_bounds ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) (by nlinarith only [hu12r, hMpos])
    have hV := card_int_Icc_real_bounds ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ)) (by nlinarith only [hv12r, hMpos])
    have hB_hi : (B_mid.card : ℝ) ≤ (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) +
        2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) + 4 := by
      dsimp only [B_mid]; rw [card_realBox, Nat.cast_mul]
      have hmul := mul_le_mul hU.2 hV.2 (Nat.cast_nonneg _) (by nlinarith only [hu12r, hMpos])
      linarith only [hmul, show ((M : ℝ) * (u2 : ℝ) - (M : ℝ) * (u1 : ℝ) + 2) *
        ((M : ℝ) * (v2 : ℝ) - (M : ℝ) * (v1 : ℝ) + 2) =
        (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) +
        2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) + 4 by ring]
    have happrox := (abs_le.mp (hcard_union_approx S_int hS_int_sub M hM)).1
    linarith only [happrox, hcard_le, hB_hi,
      show (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) =
        (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)) * (M : ℝ) + (R : ℝ) ^ 2 * 20 by ring]
  · -- 3. Lower bound on L_ext
    refine hlim_le (K1 := 2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) + (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)))
      (K2 := 4 + (R : ℝ) ^ 2 * 20) (by
        have : 0 ≤ (u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ) := by linarith only [hu12r, hv12r]
        positivity) (by positivity) fun M hM => ?_
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let B_mid := realBox ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ))
    have hsub : B_mid ⊆ S_ext.biUnion (cellM M) := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := hcover M hM x hx
      rcases mem_realBox.mp hx with ⟨hx1, hx2, hy1, hy2⟩
      obtain ⟨hox, hoy⟩ := hcell_osc M hM p hp x hxp
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      have hx1' : (u1 : ℝ) ≤ (x.re : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith only [hx1])
      have hx2' : (x.re : ℝ) / (M : ℝ) ≤ (u2 : ℝ) := (div_le_iff₀ hMpos).mpr (by linarith only [hx2])
      have hy1' : (v1 : ℝ) ≤ (x.im : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith only [hy1])
      have hy2' : (x.im : ℝ) / (M : ℝ) ≤ (v2 : ℝ) := (div_le_iff₀ hMpos).mpr (by linarith only [hy2])
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by linarith only [hx1', hox2],
        by linarith only [hx2', hox1], by linarith only [hy1', hoy2], by linarith only [hy2', hoy1]⟩, hxp⟩
    have hcard_le : (B_mid.card : ℝ) ≤ ((S_ext.biUnion (cellM M)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hU := card_int_Icc_real_bounds ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) (by nlinarith only [hu12r, hMpos])
    have hV := card_int_Icc_real_bounds ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ)) (by nlinarith only [hv12r, hMpos])
    have hB_lo : (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) -
        2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) ≤ (B_mid.card : ℝ) := by
      dsimp only [B_mid]; rw [card_realBox, Nat.cast_mul]
      set aM := (M : ℝ) * ((u2 : ℝ) - (u1 : ℝ))
      set bM := (M : ℝ) * ((v2 : ℝ) - (v1 : ℝ))
      have haM : 0 ≤ aM := by dsimp [aM]; nlinarith only [hu12r, hMpos]
      have hbM : 0 ≤ bM := by dsimp [bM]; nlinarith only [hv12r, hMpos]
      have hU1 : aM - 2 ≤ (((Finset.Icc ⌈(M : ℝ) * (u1 : ℝ)⌉ ⌊(M : ℝ) * (u2 : ℝ)⌋).card : ℕ) : ℝ) := by
        dsimp [aM]; linarith only [hU.1]
      have hV1 : bM - 2 ≤ (((Finset.Icc ⌈(M : ℝ) * (v1 : ℝ)⌉ ⌊(M : ℝ) * (v2 : ℝ)⌋).card : ℕ) : ℝ) := by
        dsimp [bM]; linarith only [hV.1]
      have hprod : aM * bM - 2 * (aM + bM) ≤ (((Finset.Icc ⌈(M : ℝ) * (u1 : ℝ)⌉ ⌊(M : ℝ) * (u2 : ℝ)⌋).card : ℕ) : ℝ) *
          (((Finset.Icc ⌈(M : ℝ) * (v1 : ℝ)⌉ ⌊(M : ℝ) * (v2 : ℝ)⌋).card : ℕ) : ℝ) := by
        by_cases ha2 : 2 ≤ aM
        · by_cases hb2 : 2 ≤ bM
          · have hmul := mul_le_mul hU1 hV1 (by linarith only [hb2]) (Nat.cast_nonneg _)
            nlinarith only [hmul]
          · have hnn : 0 ≤ (((Finset.Icc ⌈(M : ℝ) * (u1 : ℝ)⌉ ⌊(M : ℝ) * (u2 : ℝ)⌋).card : ℕ) : ℝ) *
              (((Finset.Icc ⌈(M : ℝ) * (v1 : ℝ)⌉ ⌊(M : ℝ) * (v2 : ℝ)⌋).card : ℕ) : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith only [haM, hbM, hb2, hnn]
        · have hnn : 0 ≤ (((Finset.Icc ⌈(M : ℝ) * (u1 : ℝ)⌉ ⌊(M : ℝ) * (u2 : ℝ)⌋).card : ℕ) : ℝ) *
            (((Finset.Icc ⌈(M : ℝ) * (v1 : ℝ)⌉ ⌊(M : ℝ) * (v2 : ℝ)⌋).card : ℕ) : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          nlinarith only [haM, hbM, ha2, hnn]
      linarith only [hprod, show aM * bM - 2 * (aM + bM) =
        (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) -
        2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) by dsimp [aM, bM]; ring]
    have happrox := (abs_le.mp (hcard_union_approx S_ext hS_ext_sub M hM)).2
    linarith only [hB_lo, hcard_le, happrox,
      show (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) =
        (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)) * (M : ℝ) + (R : ℝ) ^ 2 * 20 by ring]
  · -- 4. Upper bound on L_ext
    refine hlim_le (K1 := 2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) + ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) +
        (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)))
      (K2 := 4 + (R : ℝ) ^ 2 * 20) (by
        have : 0 ≤ ((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) + ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box) := by
          linarith only [hu12r, hv12r, hδpos]
        positivity)
      (by positivity) fun M hM => ?_
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let B_out := realBox ((M : ℝ) * ((u1 : ℝ) - 2 * δ_box)) ((M : ℝ) * ((u2 : ℝ) + 2 * δ_box))
      ((M : ℝ) * ((v1 : ℝ) - 2 * δ_box)) ((M : ℝ) * ((v2 : ℝ) + 2 * δ_box))
    have hsub : S_ext.biUnion (cellM M) ⊆ B_out := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_rng, h1, h2, h3, h4⟩
      obtain ⟨hox, hoy⟩ := hcell_osc M hM p hp_rng x hxp
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      exact mem_realBox.mpr ⟨by rw [mul_comm]; exact (le_div_iff₀ hMpos).mp (by linarith only [h1, hox1]),
        by rw [mul_comm]; exact (div_le_iff₀ hMpos).mp (by linarith only [h2, hox2]),
        by rw [mul_comm]; exact (le_div_iff₀ hMpos).mp (by linarith only [h3, hoy1]),
        by rw [mul_comm]; exact (div_le_iff₀ hMpos).mp (by linarith only [h4, hoy2])⟩
    have hcard_le : ((S_ext.biUnion (cellM M)).card : ℝ) ≤ (B_out.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hU := card_int_Icc_real_bounds ((M : ℝ) * ((u1 : ℝ) - 2 * δ_box)) ((M : ℝ) * ((u2 : ℝ) + 2 * δ_box))
      (by nlinarith only [hu12r, hδpos, hMpos])
    have hV := card_int_Icc_real_bounds ((M : ℝ) * ((v1 : ℝ) - 2 * δ_box)) ((M : ℝ) * ((v2 : ℝ) + 2 * δ_box))
      (by nlinarith only [hv12r, hδpos, hMpos])
    have hB_hi : (B_out.card : ℝ) ≤ (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) +
        2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) + ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) * (M : ℝ) + 4 := by
      dsimp only [B_out]; rw [card_realBox, Nat.cast_mul]
      have hmul := mul_le_mul hU.2 hV.2 (Nat.cast_nonneg _) (by nlinarith only [hu12r, hδpos, hMpos])
      linarith only [hmul, show ((M : ℝ) * ((u2 : ℝ) + 2 * δ_box) - (M : ℝ) * ((u1 : ℝ) - 2 * δ_box) + 2) *
        ((M : ℝ) * ((v2 : ℝ) + 2 * δ_box) - (M : ℝ) * ((v1 : ℝ) - 2 * δ_box) + 2) =
        (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) +
        2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) + ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) * (M : ℝ) + 4 by ring]
    have happrox := (abs_le.mp (hcard_union_approx S_ext hS_ext_sub M hM)).1
    linarith only [happrox, hcard_le, hB_hi,
      show (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) =
        (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)) * (M : ℝ) + (R : ℝ) ^ 2 * 20 by ring]

end

end ZS3Mitsui
