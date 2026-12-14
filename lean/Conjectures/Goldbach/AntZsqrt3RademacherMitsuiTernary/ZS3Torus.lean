import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Torus

/-!
# ZS3Torus: prime box, 2D Fourier characters, Parseval (port of QGold5Torus to Z[sqrt 3])

Namespace `ZS3Mitsui`. Every public declaration of the template QGold5Torus has an analogue here
under the same name, except where listed below.

## INTERFACE DIFFERENCES FROM THE TEMPLATE (QGold5Torus) -- read before porting

REUSED from the template, NOT redefined here (they live in namespace `QGold5Mitsui`; this file
only has `open QGold5Mitsui (...)` for them, and an `open` does not propagate to other files):
* `e1`, `e1_zero`, `e1_add`, `e1_neg`, `norm_e1`, `e1_int`, `integral_e1_int`,
  `intervalIntegrable_finset_sum_01`, `integral_finset_sum_01`.
  Downstream files must write `QGold5Mitsui.e1` etc., or repeat the line
  `open QGold5Mitsui (e1 e1_zero e1_add e1_neg norm_e1 e1_int integral_e1_int
  intervalIntegrable_finset_sum_01 integral_finset_sum_01)`.
  `e2` IS redefined here for `ZS3` (same formula `e1 (t1 * x.re + t2 * x.im)`), so do not open
  `QGold5Mitsui.e2`.

Renamed:
* `integral_e2_qgold` -> `integral_e2_zs3`.

Changed constants (same names):
* `boxHalfWidth z = ⌊sqrt (qnorm z) / 100⌋₊` (template: `/ 40`). `primeBox`, `mem_primeBox`,
  `card_primeBox` are verbatim otherwise.
* `emb_bounds_of_mem_primeBox`: `1/4 * M ≤ emb1 x ≤ 4/3 * M`, `1/40 * M ≤ emb2 x ≤ 2/5 * M`
  with `M = sqrt (qnorm z)` (template: 1/5, 1, 1/20, 1/2).
* `qnorm_bounds_of_mem_primeBox`: `qnorm z / 160 ≤ qnorm x ≤ qnorm z`
  (template: `/ 100` and `/ 2`).
* `unit_shift_of_mem_primeBox`: `∃ k, (-1 ≤ k ∧ k ≤ 1) ∧ IsPrimary (etaZpow k * x)`
  (`etaZpow` in place of `epsZpow`; range unchanged).
* `card_qPrimaryBall_le`: statement unchanged, `(8 * (Nat.sqrt X + 1) + 1) ^ 2` (not sharp here).

Unchanged statements (threshold `10000 ≤ qnorm z` everywhere): `isTP_of_mem_primeBox`,
`qnorm_le_of_mem_primeBox`, `e2_zero`, `e2_add`, `e2_neg_freq`, `norm_e2`, `primeExpSum`,
`continuous_primeExpSum`, `circle_integral_eq_weighted_rep`, `parseval_primeExpSum`,
`card_nonprime_lambda_pos_in_primeBox` (constant 600), `exists_tp_primes_of_circle_lower`
(constant 200).

New:
* `boxHalfWidth_le : (boxHalfWidth z : ℝ) ≤ sqrt (qnorm z) / 100`.
* `card_qRepBall_le_sharp : (qRepBall X).card ≤ (4 * (Nat.sqrt X + 1) + 1) ^ 2`,
  `card_qRepBall_le : (qRepBall X).card ≤ (8 * (Nat.sqrt X + 1) + 1) ^ 2`.
* `card_primeBox_le : 10000 ≤ qnorm z → ((primeBox z).card : ℝ) ≤ sqrt (qnorm z) ^ 2 / 250`.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory
open QGold5Mitsui (e1 e1_zero e1_add e1_neg norm_e1 e1_int integral_e1_int
  intervalIntegrable_finset_sum_01 integral_finset_sum_01)

/-! ### Section 1: The centered prime box `primeBox z` in `(re, im)` coordinates -/

noncomputable def boxHalfWidth (z : ZS3) : ℕ :=
  ⌊Real.sqrt (qnorm z : ℝ) / 100⌋₊

lemma boxHalfWidth_le (z : ZS3) : (boxHalfWidth z : ℝ) ≤ Real.sqrt (qnorm z : ℝ) / 100 :=
  Nat.floor_le (by positivity)

noncomputable def primeBox (z : ZS3) : Finset ZS3 :=
  let L : ℤ := (boxHalfWidth z : ℤ)
  let aC : ℤ := z.re / 3
  let bC : ℤ := z.im / 3
  ((Finset.Icc (aC - L) (aC + L)) ×ˢ (Finset.Icc (bC - L) (bC + L))).image
    (fun p => (⟨p.1, p.2⟩ : ZS3))

lemma mem_primeBox {z x : ZS3} :
    x ∈ primeBox z ↔
      z.re / 3 - (boxHalfWidth z : ℤ) ≤ x.re ∧
      x.re ≤ z.re / 3 + (boxHalfWidth z : ℤ) ∧
      z.im / 3 - (boxHalfWidth z : ℤ) ≤ x.im ∧
      x.im ≤ z.im / 3 + (boxHalfWidth z : ℤ) := by
  simp only [primeBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x.re, x.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by cases x; rfl⟩

lemma card_primeBox (z : ZS3) :
    (primeBox z).card = (2 * boxHalfWidth z + 1) ^ 2 := by
  unfold primeBox
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product]
    have hcard (c : ℤ) (L : ℕ) : (Finset.Icc (c - (L : ℤ)) (c + (L : ℤ))).card = 2 * L + 1 := by
      rw [Int.card_Icc]; omega
    rw [hcard, hcard, sq]
  · intro p q h
    have h1 := congrArg Zsqrtd.re h
    have h2 := congrArg Zsqrtd.im h
    exact Prod.ext h1 h2

private lemma sqrt_qnorm_ge_hundred {z : ZS3} (hN : 10000 ≤ qnorm z) :
    (100 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := by
  have h1 : (10000 : ℝ) ≤ (qnorm z : ℝ) := by exact_mod_cast hN
  have h2 : Real.sqrt (10000 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := Real.sqrt_le_sqrt h1
  have h3 : Real.sqrt (10000 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma int_div_three_err (a : ℤ) : |((a / 3 : ℤ) : ℝ) - (a : ℝ) / 3| ≤ 1 := by
  have hmod := Int.mul_ediv_add_emod a 3
  have hr0 : 0 ≤ Int.emod a 3 := Int.emod_nonneg a (by decide)
  have hr3 : Int.emod a 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hreal : 3 * ((a / 3 : ℤ) : ℝ) + ((Int.emod a 3 : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast hmod
  have hr0' : (0 : ℝ) ≤ ((Int.emod a 3 : ℤ) : ℝ) := by exact_mod_cast hr0
  have hr3' : ((Int.emod a 3 : ℤ) : ℝ) < 3 := by exact_mod_cast hr3
  rw [abs_le]; constructor <;> linarith

private lemma coord_disp {c a : ℤ} {L : ℕ} {W : ℝ} (hL : (L : ℝ) ≤ W)
    (h1 : c / 3 - (L : ℤ) ≤ a) (h2 : a ≤ c / 3 + (L : ℤ)) :
    |(a : ℝ) - (c : ℝ) / 3| ≤ W + 1 := by
  have h1' : ((c / 3 : ℤ) : ℝ) - (L : ℝ) ≤ (a : ℝ) := by
    have h : ((c / 3 - (L : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
    push_cast at h; exact h
  have h2' : (a : ℝ) ≤ ((c / 3 : ℤ) : ℝ) + (L : ℝ) := by
    have h : (a : ℝ) ≤ ((c / 3 + (L : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h; exact h
  have h3 := abs_le.mp (int_div_three_err c)
  rw [abs_le]; constructor <;> linarith [h3.1, h3.2]

lemma emb_bounds_of_mem_primeBox {z x : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hx : x ∈ primeBox z) :
    (1 / 4 : ℝ) * Real.sqrt (qnorm z : ℝ) ≤ emb1 x ∧
    emb1 x ≤ (4 / 3 : ℝ) * Real.sqrt (qnorm z : ℝ) ∧
    (1 / 40 : ℝ) * Real.sqrt (qnorm z : ℝ) ≤ emb2 x ∧
    emb2 x ≤ (2 / 5 : ℝ) * Real.sqrt (qnorm z : ℝ) := by
  have hM100 := sqrt_qnorm_ge_hundred hN
  have hLle := boxHalfWidth_le z
  obtain ⟨h2lo, h2hi, h1lo, h1hi⟩ := hz.emb_bounds
  set M : ℝ := Real.sqrt (qnorm z : ℝ)
  have hMpos : 0 < M := by linarith
  rcases mem_primeBox.mp hx with ⟨ha1, ha2, hb1, hb2⟩
  have hda : |(x.re : ℝ) - (z.re : ℝ) / 3| ≤ M / 100 + 1 := coord_disp hLle ha1 ha2
  have hdb : |(x.im : ℝ) - (z.im : ℝ) / 3| ≤ M / 100 + 1 := coord_disp hLle hb1 hb2
  have hs0 := sqrt3_pos
  have hs1 := sqrt3_lt
  have hW : M / 100 + 1 ≤ M / 50 := by linarith
  -- the displacement of the imaginary coordinate, scaled by sqrt 3
  have hdbs : |((x.im : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3| ≤ (7 / 4 : ℝ) * (M / 50) := by
    rw [abs_mul, abs_of_pos hs0]
    nlinarith [abs_nonneg ((x.im : ℝ) - (z.im : ℝ) / 3)]
  have he1_eq : emb1 x - emb1 z / 3 =
      ((x.re : ℝ) - (z.re : ℝ) / 3) + ((x.im : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3 := by
    simp only [emb1]; ring
  have he2_eq : emb2 x - emb2 z / 3 =
      ((x.re : ℝ) - (z.re : ℝ) / 3) - ((x.im : ℝ) - (z.im : ℝ) / 3) * Real.sqrt 3 := by
    simp only [emb2]; ring
  rcases abs_le.mp hda with ⟨ha_lo, ha_hi⟩
  rcases abs_le.mp hdbs with ⟨hb_lo, hb_hi⟩
  have hetalt : etaR < 15 / 4 := by unfold etaR; linarith
  have h2lo' : (4 / 15 : ℝ) * M < emb2 z := by
    have hdiv : M / (15 / 4 : ℝ) < M / etaR :=
      div_lt_div_of_pos_left hMpos etaR_pos hetalt
    have he : M / (15 / 4 : ℝ) = (4 / 15 : ℝ) * M := by ring
    linarith
  have h1hi' : emb1 z < (15 / 4 : ℝ) * M := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma isTP_of_mem_primeBox {z x : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hx : x ∈ primeBox z) : IsTP x := by
  obtain ⟨h1lo, _, h2lo, _⟩ := emb_bounds_of_mem_primeBox hz hN hx
  have hMpos : 0 < Real.sqrt (qnorm z : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
  rw [isTP_iff_emb]
  exact ⟨by linarith, by linarith⟩

lemma qnorm_bounds_of_mem_primeBox {z x : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hx : x ∈ primeBox z) :
    (qnorm z : ℝ) / 160 ≤ (qnorm x : ℝ) ∧ (qnorm x : ℝ) ≤ (qnorm z : ℝ) := by
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := emb_bounds_of_mem_primeBox hz hN hx
  have htp : IsTP x := isTP_of_mem_primeBox hz hN hx
  rw [htp.norm_eq_qnorm]
  have hsq : Real.sqrt (qnorm z : ℝ) * Real.sqrt (qnorm z : ℝ) = (qnorm z : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hMpos : 0 < Real.sqrt (qnorm z : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
  have h1pos := htp.emb1_pos
  have h2pos := htp.emb2_pos
  constructor
  · have h := mul_le_mul h1lo h2lo (by positivity) h1pos.le
    nlinarith
  · have h := mul_le_mul h1hi h2hi h2pos.le (by positivity)
    nlinarith

lemma qnorm_le_of_mem_primeBox {z x : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hx : x ∈ primeBox z) : qnorm x ≤ qnorm z := by
  have h := (qnorm_bounds_of_mem_primeBox hz hN hx).2
  exact_mod_cast h

lemma unit_shift_of_mem_primeBox {z x : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hx : x ∈ primeBox z) :
    ∃ k : ℤ, (-1 ≤ k ∧ k ≤ 1) ∧ IsPrimary (etaZpow k * x) := by
  have htp : IsTP x := isTP_of_mem_primeBox hz hN hx
  rcases exists_unique_etaZpow_isPrimary htp with ⟨k, hk, _⟩
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := emb_bounds_of_mem_primeBox hz hN hx
  have hMpos : 0 < Real.sqrt (qnorm z : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
  have h1pos := htp.emb1_pos
  have h2pos := htp.emb2_pos
  have hrat1 : emb1 x ≤ (160 / 3 : ℝ) * emb2 x := by linarith
  have hrat2 : emb2 x ≤ (8 / 5 : ℝ) * emb1 x := by linarith
  have hc9 : (9 : ℝ) < etaR ^ (2 : ℤ) := by
    have h3 := three_lt_etaR
    have : etaR ^ (2 : ℤ) = etaR * etaR := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]; ring
    rw [this]; nlinarith
  obtain ⟨_, hP1, hP2⟩ := (isPrimary_iff_tp _).mp hk
  rw [emb1_mul, emb2_mul, emb1_etaZpow, emb2_etaZpow] at hP1 hP2
  have hab : etaR ^ (-k) * etaR ^ k = 1 := by
    rw [← zpow_add₀ etaR_pos.ne', neg_add_cancel, zpow_zero]
  have ha : 0 < etaR ^ (-k) := zpow_pos etaR_pos _
  have hb : 0 < etaR ^ k := zpow_pos etaR_pos _
  refine ⟨k, ⟨?_, ?_⟩, hk⟩
  · by_contra hlt
    push Not at hlt
    have hk_le : k ≤ -2 := by omega
    have hpow : etaR ^ (2 : ℤ) ≤ etaR ^ (-k) :=
      zpow_le_zpow_right₀ one_lt_etaR.le (by omega)
    have ha9 : 9 < etaR ^ (-k) := lt_of_lt_of_le hc9 hpow
    -- etaR^(-k) * emb2 x ≤ etaR^k * emb1 x; multiply by etaR^(-k)
    have h2 := mul_le_mul_of_nonneg_left hP1 ha.le
    have hc : etaR ^ (-k) * (etaR ^ k * emb1 x) = emb1 x := by
      rw [← mul_assoc, hab, one_mul]
    rw [hc] at h2
    have h81 : 9 * (9 * emb2 x) ≤ etaR ^ (-k) * (etaR ^ (-k) * emb2 x) := by
      have hi : 9 * emb2 x ≤ etaR ^ (-k) * emb2 x :=
        mul_le_mul_of_nonneg_right ha9.le h2pos.le
      have hj : 9 * (etaR ^ (-k) * emb2 x) ≤ etaR ^ (-k) * (etaR ^ (-k) * emb2 x) :=
        mul_le_mul_of_nonneg_right ha9.le (mul_pos ha h2pos).le
      linarith
    linarith
  · by_contra hlt
    push Not at hlt
    have hk_ge : 2 ≤ k := by omega
    have hpow : etaR ^ (2 : ℤ) ≤ etaR ^ k :=
      zpow_le_zpow_right₀ one_lt_etaR.le hk_ge
    have hcc : (etaR ^ 2 : ℝ) = etaR ^ (2 : ℤ) := by norm_cast
    rw [hcc] at hP2
    set c : ℝ := etaR ^ (2 : ℤ)
    have hcpos : 0 < c := by linarith
    -- etaR^k * emb1 x < c * (etaR^(-k) * emb2 x); multiply by etaR^k
    have h2 := mul_lt_mul_of_pos_left hP2 hb
    have hc : etaR ^ k * (c * (etaR ^ (-k) * emb2 x)) = c * emb2 x := by
      have : etaR ^ k * (c * (etaR ^ (-k) * emb2 x)) =
          (etaR ^ (-k) * etaR ^ k) * (c * emb2 x) := by ring
      rw [this, hab, one_mul]
    rw [hc] at h2
    have hcc2 : c * (c * emb1 x) ≤ etaR ^ k * (etaR ^ k * emb1 x) := by
      have hi : c * emb1 x ≤ etaR ^ k * emb1 x :=
        mul_le_mul_of_nonneg_right hpow h1pos.le
      have hj : c * (etaR ^ k * emb1 x) ≤ etaR ^ k * (etaR ^ k * emb1 x) :=
        mul_le_mul_of_nonneg_right hpow (mul_pos hb h1pos).le
      have hi' := mul_le_mul_of_nonneg_left hi hcpos.le
      linarith
    have h3 : c * (c * emb1 x) < c * emb2 x := lt_of_le_of_lt hcc2 h2
    have h4 : c * emb1 x < emb2 x := lt_of_mul_lt_mul_left h3 hcpos.le
    have h5 : 9 * emb1 x < c * emb1 x := mul_lt_mul_of_pos_right hc9 h1pos
    linarith

/-! ### Section 2: 2D Fourier characters, orthogonality, and Parseval -/

noncomputable def e2 (t1 t2 : ℝ) (x : ZS3) : ℂ :=
  e1 (t1 * (x.re : ℝ) + t2 * (x.im : ℝ))

lemma e2_zero (t1 t2 : ℝ) : e2 t1 t2 0 = 1 := by simp [e2, e1_zero]

lemma e2_add (t1 t2 : ℝ) (x y : ZS3) :
    e2 t1 t2 (x + y) = e2 t1 t2 x * e2 t1 t2 y := by
  unfold e2
  rw [← e1_add]
  congr 1
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
  ring

lemma e2_neg_freq (t1 t2 : ℝ) (x : ZS3) :
    e2 (-t1) (-t2) x = star (e2 t1 t2 x) := by
  unfold e2
  rw [← e1_neg]
  congr 1; ring

lemma norm_e2 (t1 t2 : ℝ) (x : ZS3) : ‖e2 t1 t2 x‖ = 1 := norm_e1 _

lemma integral_e2_zs3 (x : ZS3) :
    ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, e2 t1 t2 x = if x = 0 then 1 else 0 := by
  have hsep : ∀ t1 t2 : ℝ, e2 t1 t2 x = e1 (t1 * (x.re : ℝ)) * e1 (t2 * (x.im : ℝ)) := by
    intro t1 t2; unfold e2; rw [e1_add]
  simp_rw [hsep, intervalIntegral.integral_const_mul, integral_e1_int]
  rw [intervalIntegral.integral_mul_const, integral_e1_int]
  by_cases hx : x = 0
  · subst hx; simp
  · rw [if_neg hx]
    by_cases hre : x.re = 0
    · have him : x.im ≠ 0 := fun h => hx (Zsqrtd.ext (by simpa using hre) (by simpa using h))
      simp [hre, him]
    · simp [hre]

noncomputable def primeExpSum (z : ZS3) (t1 t2 : ℝ) : ℂ :=
  ∑ x ∈ primeBox z, (qLambda x : ℂ) * e2 t1 t2 x

lemma continuous_primeExpSum (z : ZS3) :
    Continuous (fun p : ℝ × ℝ => primeExpSum z p.1 p.2) := by
  unfold primeExpSum e2 e1
  fun_prop

private lemma continuous_e1_mul (a : ℝ) : Continuous (fun t : ℝ => e1 (t * a)) := by
  unfold e1
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_id.mul continuous_const)))).mul
      continuous_const)

private lemma intervalIntegrable_const_mul_e2_t2 (c : ℂ) (t1 : ℝ) (u : ZS3) :
    IntervalIntegrable (fun t2 : ℝ => c * e2 t1 t2 u) volume 0 1 := by
  have h : (fun t2 : ℝ => c * e2 t1 t2 u) =
      fun t2 : ℝ => (c * e1 (t1 * (u.re : ℝ))) * e1 (t2 * (u.im : ℝ)) := by
    ext t2; unfold e2; rw [e1_add]; ring
  rw [h]
  exact ((continuous_const.mul (continuous_e1_mul (u.im : ℝ))).intervalIntegrable 0 1)

private lemma intervalIntegrable_const_mul_e2_outer (c : ℂ) (u : ZS3) :
    IntervalIntegrable (fun t1 : ℝ => ∫ t2 in (0 : ℝ)..1, c * e2 t1 t2 u) volume 0 1 := by
  have h : (fun t1 : ℝ => ∫ t2 in (0 : ℝ)..1, c * e2 t1 t2 u) =
      fun t1 : ℝ => (c * (∫ t2 in (0 : ℝ)..1, e1 (t2 * (u.im : ℝ)))) * e1 (t1 * (u.re : ℝ)) := by
    ext t1
    have hsep : (fun t2 : ℝ => c * e2 t1 t2 u) =
        fun t2 : ℝ => (c * e1 (t1 * (u.re : ℝ))) * e1 (t2 * (u.im : ℝ)) := by
      ext t2; unfold e2; rw [e1_add]; ring
    rw [hsep, intervalIntegral.integral_const_mul]
    ring
  rw [h]
  exact ((continuous_const.mul (continuous_e1_mul (u.re : ℝ))).intervalIntegrable 0 1)

lemma circle_integral_eq_weighted_rep (z : ZS3) :
    ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
      (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z =
    ∑ x ∈ primeBox z, ∑ y ∈ primeBox z, ∑ w ∈ primeBox z,
      if x + y + w = z then ((qLambda x * qLambda y * qLambda w : ℝ) : ℂ) else 0 := by
  have hexpand : ∀ t1 t2 : ℝ,
      (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z =
      ∑ x ∈ primeBox z, ∑ y ∈ primeBox z, ∑ w ∈ primeBox z,
        ((qLambda x * qLambda y * qLambda w : ℝ) : ℂ) * e2 t1 t2 (x + y + w - z) := by
    intro t1 t2
    unfold primeExpSum
    rw [pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun w _ => ?_
    have he : e2 t1 t2 x * e2 t1 t2 y * e2 t1 t2 w * e2 (-t1) (-t2) z =
        e2 t1 t2 (x + y + w - z) := by
      have hneg : e2 (-t1) (-t2) z = e2 t1 t2 (-z) := by
        unfold e2; congr 1
        simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Int.cast_neg]; ring
      rw [hneg, ← e2_add, ← e2_add, ← e2_add, sub_eq_add_neg]
    push_cast
    rw [← he]; ring
  simp_rw [hexpand]
  have hswap1 : ∀ t1 : ℝ,
      ∫ t2 in (0 : ℝ)..1, ∑ x ∈ primeBox z, ∑ y ∈ primeBox z, ∑ w ∈ primeBox z,
        ((qLambda x * qLambda y * qLambda w : ℝ) : ℂ) * e2 t1 t2 (x + y + w - z) =
      ∑ x ∈ primeBox z, ∑ y ∈ primeBox z, ∑ w ∈ primeBox z,
        ∫ t2 in (0 : ℝ)..1, ((qLambda x * qLambda y * qLambda w : ℝ) : ℂ) *
          e2 t1 t2 (x + y + w - z) := by
    intro t1
    rw [integral_finset_sum_01]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finset_sum_01]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_finset_sum_01]
        intro w _; exact intervalIntegrable_const_mul_e2_t2 _ t1 _
      · intro y _
        exact intervalIntegrable_finset_sum_01 (primeBox z) _ fun w _ => intervalIntegrable_const_mul_e2_t2 _ t1 _
    · intro x _
      exact intervalIntegrable_finset_sum_01 (primeBox z) _ fun y _ =>
        intervalIntegrable_finset_sum_01 (primeBox z) _ fun w _ => intervalIntegrable_const_mul_e2_t2 _ t1 _
  simp_rw [hswap1]
  rw [integral_finset_sum_01]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finset_sum_01]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_finset_sum_01]
      · refine Finset.sum_congr rfl fun w _ => ?_
        simp_rw [intervalIntegral.integral_const_mul]
        rw [integral_e2_zs3]
        by_cases h : x + y + w = z
        · have h0 : x + y + w - z = 0 := sub_eq_zero.mpr h
          simp [h, h0]
        · have h0 : x + y + w - z ≠ 0 := sub_ne_zero.mpr h
          simp [h, h0]
      · intro w _; exact intervalIntegrable_const_mul_e2_outer _ _
    · intro y _
      exact intervalIntegrable_finset_sum_01 (primeBox z) _ fun w _ => intervalIntegrable_const_mul_e2_outer _ _
  · intro x _
    exact intervalIntegrable_finset_sum_01 (primeBox z) _ fun y _ =>
      intervalIntegrable_finset_sum_01 (primeBox z) _ fun w _ => intervalIntegrable_const_mul_e2_outer _ _

lemma parseval_primeExpSum (z : ZS3) :
    ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ‖primeExpSum z t1 t2‖ ^ 2 =
      ∑ x ∈ primeBox z, (qLambda x) ^ 2 := by
  have hnorm_sq : ∀ t1 t2 : ℝ,
      ((‖primeExpSum z t1 t2‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ primeBox z, ∑ y ∈ primeBox z,
        ((qLambda x * qLambda y : ℝ) : ℂ) * e2 t1 t2 (x - y) := by
    intro t1 t2
    have hmul : primeExpSum z t1 t2 * star (primeExpSum z t1 t2) =
        ∑ x ∈ primeBox z, ∑ y ∈ primeBox z,
          ((qLambda x * qLambda y : ℝ) : ℂ) * e2 t1 t2 (x - y) := by
      unfold primeExpSum
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← e2_neg_freq]
      have hneg : e2 (-t1) (-t2) y = e2 t1 t2 (-y) := by
        unfold e2; congr 1
        simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Int.cast_neg]; ring
      rw [hneg]
      have he : e2 t1 t2 x * e2 t1 t2 (-y) = e2 t1 t2 (x - y) := by
        rw [← e2_add, sub_eq_add_neg]
      push_cast
      rw [← he]; ring
    have hns : ((‖primeExpSum z t1 t2‖ ^ 2 : ℝ) : ℂ) =
        primeExpSum z t1 t2 * star (primeExpSum z t1 t2) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact hns.trans hmul
  have hC : ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ((‖primeExpSum z t1 t2‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x ∈ primeBox z, (qLambda x) ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm_sq]
    have hsw : ∀ t1 : ℝ,
        ∫ t2 in (0 : ℝ)..1, ∑ x ∈ primeBox z, ∑ y ∈ primeBox z,
          ((qLambda x * qLambda y : ℝ) : ℂ) * e2 t1 t2 (x - y) =
        ∑ x ∈ primeBox z, ∑ y ∈ primeBox z, ∫ t2 in (0 : ℝ)..1,
          ((qLambda x * qLambda y : ℝ) : ℂ) * e2 t1 t2 (x - y) := by
      intro t1
      rw [integral_finset_sum_01]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_finset_sum_01]
        intro y _; exact intervalIntegrable_const_mul_e2_t2 _ t1 _
      · intro x _; exact intervalIntegrable_finset_sum_01 (primeBox z) _ fun y _ => intervalIntegrable_const_mul_e2_t2 _ t1 _
    simp_rw [hsw]
    rw [integral_finset_sum_01]
    · push_cast
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [integral_finset_sum_01]
      · trans ∑ y ∈ primeBox z, if y = x then ((qLambda x : ℂ) ^ 2) else 0
        · refine Finset.sum_congr rfl fun y _ => ?_
          simp_rw [intervalIntegral.integral_const_mul]
          rw [integral_e2_zs3]
          by_cases h : y = x
          · subst h; simp [sq]
          · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            simp [h, hne]
        · simp [hx]
      · intro y _; exact intervalIntegrable_const_mul_e2_outer _ _
    · intro x _; exact intervalIntegrable_finset_sum_01 (primeBox z) _ fun y _ => intervalIntegrable_const_mul_e2_outer _ _
  have hre := congrArg Complex.re hC
  have hpull1 : ∀ t1 : ℝ,
      (∫ t2 in (0 : ℝ)..1, ((‖primeExpSum z t1 t2‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ t2 in (0 : ℝ)..1, ‖primeExpSum z t1 t2‖ ^ 2 : ℝ) : ℂ) := by
    intro t1
    exact intervalIntegral.integral_ofReal
  simp_rw [hpull1] at hre
  rw [intervalIntegral.integral_ofReal] at hre
  simpa only [Complex.ofReal_re] using hre


/-! ### Section 3: Negligibility of prime powers (`k ≥ 2`) in `primeBox z` -/

lemma card_qRepBall_le_sharp (X : ℕ) :
    (qRepBall X).card ≤ (4 * (Nat.sqrt X + 1) + 1) ^ 2 := by
  have hsub : qRepBall X ⊆ qRepBox X := Finset.filter_subset _ _
  calc (qRepBall X).card ≤ (qRepBox X).card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc (-(2 * ((Nat.sqrt X : ℤ) + 1))) (2 * ((Nat.sqrt X : ℤ) + 1))) ×ˢ
          (Finset.Icc (-(2 * ((Nat.sqrt X : ℤ) + 1))) (2 * ((Nat.sqrt X : ℤ) + 1)))).card :=
        Finset.card_image_le
    _ = (4 * (Nat.sqrt X + 1) + 1) ^ 2 := by
        rw [Finset.card_product, Int.card_Icc, sq]
        have h : (2 * ((Nat.sqrt X : ℤ) + 1) + 1 - -(2 * ((Nat.sqrt X : ℤ) + 1))).toNat =
            4 * (Nat.sqrt X + 1) + 1 := by omega
        rw [h]

lemma card_qRepBall_le (X : ℕ) :
    (qRepBall X).card ≤ (8 * (Nat.sqrt X + 1) + 1) ^ 2 :=
  (card_qRepBall_le_sharp X).trans (Nat.pow_le_pow_left (by omega) 2)

lemma card_qPrimaryBall_le (X : ℕ) :
    (qPrimaryBall X).card ≤ (8 * (Nat.sqrt X + 1) + 1) ^ 2 :=
  (Finset.card_le_card (qPrimaryBall_subset_qRepBall X)).trans (card_qRepBall_le X)

lemma card_nonprime_lambda_pos_in_primeBox {z : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z) :
    (((primeBox z).filter (fun x => qLambda x ≠ 0 ∧ ¬ Prime x)).card : ℝ) ≤
      600 * Real.sqrt (qnorm z : ℝ) * (Real.log (qnorm z : ℝ) + 1) := by
  set S := (primeBox z).filter (fun x => qLambda x ≠ 0 ∧ ¬ Prime x)
  set M_nat := Nat.sqrt (qnorm z)
  set K_max := Nat.log 2 (qnorm z) + 1
  -- Map each x ∈ S to (k_unit, p_prim, k_exp) with k_unit ∈ {-1,0,1}, p_prim ∈ qRepBall M_nat, k_exp ∈ [2, K_max]
  let T : Finset (ℤ × ZS3 × ℕ) :=
    (Finset.Icc (-1 : ℤ) 1) ×ˢ ((qRepBall M_nat) ×ˢ (Finset.Icc 2 K_max))
  let f : ℤ × ZS3 × ℕ → ZS3 := fun t => etaZpow (-t.1) * toRep (t.2.1 ^ t.2.2)
  have hsub : S ⊆ T.image f := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, hlam, hnp⟩
    have htp : IsTP x := isTP_of_mem_primeBox hz hN hxB
    have hx_le : qnorm x ≤ qnorm z := qnorm_le_of_mem_primeBox hz hN hxB
    rcases unit_shift_of_mem_primeBox hz hN hxB with ⟨ku, ⟨hku1, hku2⟩, hku_prim⟩
    have hex : ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) x := by
      by_contra hno
      unfold qLambda at hlam
      rw [dite_cond_eq_false (eq_false hno)] at hlam
      exact hlam rfl
    rcases hex with ⟨p, k, hp_prim, hp, hk1, hass⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      rw [pow_one] at hass
      exact hnp (hass.prime_iff.mp hp)
    have hqnorm_eq : qnorm p ^ k = qnorm x := by
      rw [← qnorm_pow, qnorm_eq_of_associated hass]
    have hp4 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp
    have hp_sq_le : qnorm p ^ 2 ≤ qnorm z := by
      calc qnorm p ^ 2 ≤ qnorm p ^ k := Nat.pow_le_pow_right (by omega) hk2
        _ = qnorm x := hqnorm_eq
        _ ≤ qnorm z := hx_le
    have hp_le_M : qnorm p ≤ M_nat := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq_le)
    have hk_le : k ≤ K_max := by
      have h2k : 2 ^ k ≤ qnorm z := by
        calc 2 ^ k ≤ qnorm p ^ k := Nat.pow_le_pow_left (by omega) k
          _ = qnorm x := hqnorm_eq
          _ ≤ qnorm z := hx_le
      have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2k
      omega
    have hprim_eq : toRep (p ^ k) = etaZpow ku * x := by
      have hass2 : Associated (p ^ k) (etaZpow ku * x) :=
        hass.trans ⟨(isUnit_etaZpow ku).unit, by rw [mul_comm]; rfl⟩
      rw [← toRep_eq_of_isPrimary hku_prim, toRep_eq_iff_associated]
      exact hass2
    have hfx : f (ku, p, k) = x := by
      dsimp [f]
      rw [hprim_eq, ← mul_assoc, ← etaZpow_add, neg_add_cancel, etaZpow_zero, one_mul]
    rw [Finset.mem_image]
    refine ⟨(ku, p, k), ?_, hfx⟩
    simp only [T, Finset.mem_product, Finset.mem_Icc, mem_qRepBall]
    exact ⟨⟨hku1, hku2⟩, ⟨hp_prim, hp_le_M⟩, ⟨hk2, hk_le⟩⟩
  have hcard_S : S.card ≤ T.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_T : T.card = 3 * (qRepBall M_nat).card * (K_max - 1) := by
    simp only [T, Finset.card_product, Int.card_Icc, Nat.card_Icc]
    have hK2 : 2 ≤ K_max := by
      have : 2 ^ 1 ≤ qnorm z := by omega
      have := Nat.le_log_of_pow_le (by decide : 1 < 2) this
      dsimp [K_max]; omega
    have h1 : (1 + 1 - (-1 : ℤ)).toNat = 3 := by decide
    have h2 : K_max + 1 - 2 = K_max - 1 := by omega
    rw [h1, h2]
    ring
  have hball := card_qRepBall_le M_nat
  have hball_r : ((qRepBall M_nat).card : ℝ) ≤ 100 * Real.sqrt (qnorm z : ℝ) := by
    have h1 : (Nat.sqrt M_nat : ℝ) ^ 2 ≤ (M_nat : ℝ) := by
      rw [sq]; exact_mod_cast Nat.sqrt_le M_nat
    have h2 : (M_nat : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := by
      have hsq : (M_nat : ℝ) ^ 2 ≤ (qnorm z : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le (qnorm z)
      have h3 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h3
    have hM100 : (100 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := by
      have : Real.sqrt (10000 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hN)
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      exact this
    have hsm : (Nat.sqrt M_nat : ℝ) ≤ Real.sqrt (Real.sqrt (qnorm z : ℝ)) := by
      have := Real.sqrt_le_sqrt (h1.trans h2)
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
    have hball_real : ((qRepBall M_nat).card : ℝ) ≤ (8 * ((Nat.sqrt M_nat : ℝ) + 1) + 1) ^ 2 := by
      exact_mod_cast hball
    have hsm2 : (Nat.sqrt M_nat : ℝ) ^ 2 ≤ Real.sqrt (qnorm z : ℝ) := h1.trans h2
    have hsm_le : (Nat.sqrt M_nat : ℝ) ≤ Real.sqrt (qnorm z : ℝ) / 10 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt M_nat)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt M_nat)]
  have hK_r : ((K_max - 1 : ℕ) : ℝ) ≤ 2 * (Real.log (qnorm z : ℝ) + 1) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 (qnorm z)) ≤ (qnorm z : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : qnorm z ≠ 0)
    have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) h2pow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
        have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
        have hup := (abs_le.mp hb).2
        norm_num at hup; linarith
      have := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hKe : (K_max - 1 : ℕ) = Nat.log 2 (qnorm z) := Nat.add_sub_cancel _ 1
    rw [hKe]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (qnorm z))]
  have hSr : (S.card : ℝ) ≤ 3 * ((qRepBall M_nat).card : ℝ) * ((K_max - 1 : ℕ) : ℝ) := by
    have : S.card ≤ 3 * (qRepBall M_nat).card * (K_max - 1) := hcard_T ▸ hcard_S
    exact_mod_cast this
  have hLnn : 0 ≤ Real.log (qnorm z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qnorm z))
  have hSr2 : 3 * ((qRepBall M_nat).card : ℝ) * ((K_max - 1 : ℕ) : ℝ) ≤
      3 * (100 * Real.sqrt (qnorm z : ℝ)) * (2 * (Real.log (qnorm z : ℝ) + 1)) := by
    have hprod := mul_le_mul hball_r hK_r (Nat.cast_nonneg _) (by positivity)
    nlinarith
  linarith


lemma card_primeBox_le {z : ZS3} (hN : 10000 ≤ qnorm z) :
    ((primeBox z).card : ℝ) ≤ Real.sqrt (qnorm z : ℝ) ^ 2 / 250 := by
  have hM100 := sqrt_qnorm_ge_hundred hN
  have hLle := boxHalfWidth_le z
  set M : ℝ := Real.sqrt (qnorm z : ℝ)
  rw [card_primeBox]
  have h0 : (0 : ℝ) ≤ (boxHalfWidth z : ℝ) := Nat.cast_nonneg _
  have h1 : (2 * (boxHalfWidth z : ℝ) + 1) ≤ M / 16 := by linarith
  have h2 : ((2 * boxHalfWidth z + 1 : ℕ) : ℝ) ^ 2 ≤ (M / 16) ^ 2 := by
    have : ((2 * boxHalfWidth z + 1 : ℕ) : ℝ) = 2 * (boxHalfWidth z : ℝ) + 1 := by push_cast; ring
    rw [this]; nlinarith
  have hcast : (((2 * boxHalfWidth z + 1) ^ 2 : ℕ) : ℝ) = ((2 * boxHalfWidth z + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  rw [hcast]; nlinarith

/-- Main existence bridge: if the real part of the 2D circle integral beats the prime-power error,
then `z` is a sum of three totally positive primes in `primeBox z`. -/
lemma exists_tp_primes_of_circle_lower {z : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hlow : 200 * Real.sqrt (qnorm z : ℝ) ^ 3 * (Real.log (qnorm z : ℝ) + 1) ^ 4 <
      (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
        (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z).re) :
    ∃ p q r : ZS3, Prime p ∧ Prime q ∧ Prime r ∧
      IsTP p ∧ IsTP q ∧ IsTP r ∧ p + q + r = z := by
  by_contra hno
  push Not at hno
  rw [circle_integral_eq_weighted_rep] at hlow
  set M : ℝ := Real.sqrt (qnorm z : ℝ)
  set L : ℝ := Real.log (qnorm z : ℝ)
  have hM100 : (100 : ℝ) ≤ M := by
    have : Real.sqrt (10000 : ℝ) ≤ M := Real.sqrt_le_sqrt (by exact_mod_cast hN)
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hLpos : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qnorm z))
  -- Every contributing triple (x,y,w) with x+y+w=z must have at least one non-prime with qLambda ≠ 0
  set B := primeBox z
  set S := B.filter (fun x => qLambda x ≠ 0 ∧ ¬ Prime x)
  have hS := card_nonprime_lambda_pos_in_primeBox hz hN
  have hBcard : (B.card : ℝ) ≤ M ^ 2 / 250 := card_primeBox_le hN
  have hlam_le : ∀ x ∈ B, qLambda x ≤ L := by
    intro x hx
    have htp := isTP_of_mem_primeBox hz hN hx
    have hle := qnorm_le_of_mem_primeBox hz hN hx
    calc qLambda x ≤ Real.log (qnorm x : ℝ) := qLambda_le_log_qnorm htp.ne_zero
      _ ≤ L := Real.log_le_log (by exact_mod_cast (qnorm_pos_iff x).mpr htp.ne_zero)
          (by exact_mod_cast hle)
  have hre_eq : (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B,
      if x + y + w = z then ((qLambda x * qLambda y * qLambda w : ℝ) : ℂ) else 0).re =
      ∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B,
        if x + y + w = z then qLambda x * qLambda y * qLambda w else 0 := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [hre_eq] at hlow
  -- Bound each triple by L^3 * (1_{x ∈ S} + 1_{y ∈ S} + 1_{w ∈ S}) * 1_{x + y + w = z}
  have htriple_le : ∀ x ∈ B, ∀ y ∈ B, ∀ w ∈ B,
      (if x + y + w = z then qLambda x * qLambda y * qLambda w else 0) ≤
      L ^ 3 * ((if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) +
               (if y ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) +
               (if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0)) := by
    intro x hx y hy w hw
    by_cases hsum : x + y + w = z
    · rw [if_pos hsum]
      by_cases h0 : qLambda x = 0 ∨ qLambda y = 0 ∨ qLambda w = 0
      · rcases h0 with h | h | h
        · rw [h, zero_mul, zero_mul]; positivity
        · rw [h, mul_zero, zero_mul]; positivity
        · rw [h, mul_zero]; positivity
      · push Not at h0
        rcases h0 with ⟨hlx, hly, hlw⟩
        have hnotall : ¬ Prime x ∨ ¬ Prime y ∨ ¬ Prime w := by
          by_contra hall
          push Not at hall
          exact hno x y w hall.1 hall.2.1 hall.2.2
            (isTP_of_mem_primeBox hz hN hx) (isTP_of_mem_primeBox hz hN hy)
            (isTP_of_mem_primeBox hz hN hw) hsum
        have hprod : qLambda x * qLambda y * qLambda w ≤ L ^ 3 := by
          have hx1 := hlam_le x hx
          have hy1 := hlam_le y hy
          have hw1 := hlam_le w hw
          have hx0 := qLambda_nonneg x
          have hy0 := qLambda_nonneg y
          have hw0 := qLambda_nonneg w
          have hxy : qLambda x * qLambda y ≤ L * L := mul_le_mul hx1 hy1 hy0 hLpos
          calc qLambda x * qLambda y * qLambda w ≤ (L * L) * L :=
                mul_le_mul hxy hw1 hw0 (mul_nonneg hLpos hLpos)
            _ = L ^ 3 := by ring
        have hone : (1 : ℝ) ≤ (if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) +
            (if y ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) +
            (if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) := by
          rcases hnotall with hnp | hnp | hnp
          · have hmem : x ∈ S := Finset.mem_filter.mpr ⟨hx, hlx, hnp⟩
            have ha : (if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) = 1 := if_pos ⟨hmem, hsum⟩
            have h2 : (0 : ℝ) ≤ if y ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
            have h3 : (0 : ℝ) ≤ if w ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
            linarith
          · have hmem : y ∈ S := Finset.mem_filter.mpr ⟨hy, hly, hnp⟩
            have hb : (if y ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) = 1 := if_pos ⟨hmem, hsum⟩
            have h1 : (0 : ℝ) ≤ if x ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
            have h3 : (0 : ℝ) ≤ if w ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
            linarith
          · have hmem : w ∈ S := Finset.mem_filter.mpr ⟨hw, hlw, hnp⟩
            have hc : (if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) = 1 := if_pos ⟨hmem, hsum⟩
            have h1 : (0 : ℝ) ≤ if x ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
            have h2 : (0 : ℝ) ≤ if y ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
            linarith
        nlinarith [pow_nonneg hLpos 3]
    · rw [if_neg hsum]
      have : (0 : ℝ) ≤ L ^ 3 * ((if x ∈ S ∧ x + y + w = z then 1 else 0) +
          (if y ∈ S ∧ x + y + w = z then 1 else 0) +
          (if w ∈ S ∧ x + y + w = z then 1 else 0)) := by
        apply mul_nonneg (pow_nonneg hLpos 3)
        have h1 : (0 : ℝ) ≤ if x ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if y ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ if w ∈ S ∧ x + y + w = z then 1 else 0 := by split_ifs <;> norm_num
        linarith
      exact this
  -- Each of the three indicator sums is ≤ S.card * B.card
  have hcnt1 : (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) ≤
      (S.card : ℝ) * (B.card : ℝ) := by
    have hinner : ∀ x ∈ B, ∀ y ∈ B,
        (∑ w ∈ B, if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) ≤
        if x ∈ S then (1 : ℝ) else 0 := by
      intro x _ y _
      by_cases hxS : x ∈ S
      · rw [if_pos hxS]
        have hsub : B.filter (fun w => x ∈ S ∧ x + y + w = z) ⊆ {z - x - y} := by
          intro w hw
          have := (Finset.mem_filter.mp hw).2.2
          rw [Finset.mem_singleton]
          linear_combination this
        calc (∑ w ∈ B, if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0)
            = ((B.filter (fun w => x ∈ S ∧ x + y + w = z)).card : ℝ) := by
              rw [Finset.sum_boole]
          _ ≤ (({z - x - y} : Finset ZS3).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ = 1 := by simp
      · simp [hxS]
    calc (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0)
        ≤ ∑ x ∈ B, ∑ _y ∈ B, (if x ∈ S then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hinner x hx y hy
      _ = ∑ x ∈ B, (B.card : ℝ) * (if x ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_; simp [Finset.sum_const, nsmul_eq_mul]
      _ = (B.card : ℝ) * (∑ x ∈ B, if x ∈ S then (1 : ℝ) else 0) := by rw [← Finset.mul_sum]
      _ = (S.card : ℝ) * (B.card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), mul_comm]
  have hcnt2 : (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if y ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) ≤
      (S.card : ℝ) * (B.card : ℝ) := by
    rw [Finset.sum_comm]
    have heq : ∀ y ∈ B, ∀ x ∈ B, ∀ w ∈ B,
        (if y ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) =
        (if y ∈ S ∧ y + x + w = z then (1 : ℝ) else 0) := by
      intro y _ x _ w _; congr 1; exact propext (by constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linear_combination h2⟩))
    calc (∑ y ∈ B, ∑ x ∈ B, ∑ w ∈ B, if y ∈ S ∧ x + y + w = z then (1 : ℝ) else 0)
        = ∑ y ∈ B, ∑ x ∈ B, ∑ w ∈ B, if y ∈ S ∧ y + x + w = z then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx =>
            Finset.sum_congr rfl fun w hw => heq y hy x hx w hw
      _ ≤ (S.card : ℝ) * (B.card : ℝ) := hcnt1
  have hcnt3 : (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) ≤
      (S.card : ℝ) * (B.card : ℝ) := by
    have hsw : (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) =
        ∑ w ∈ B, ∑ y ∈ B, ∑ x ∈ B, if w ∈ S ∧ w + y + x = z then (1 : ℝ) else 0 := by
      calc (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0)
          = ∑ x ∈ B, ∑ w ∈ B, ∑ y ∈ B, if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ w ∈ B, ∑ x ∈ B, ∑ y ∈ B, if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ w ∈ B, ∑ y ∈ B, ∑ x ∈ B, if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = ∑ w ∈ B, ∑ y ∈ B, ∑ x ∈ B, if w ∈ S ∧ w + y + x = z then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun x _ => by
                congr 1; exact propext (by constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linear_combination h2⟩))
    rw [hsw]; exact hcnt1
  have hsum_le : (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B,
      if x + y + w = z then qLambda x * qLambda y * qLambda w else 0) ≤
      L ^ 3 * (3 * (S.card : ℝ) * (B.card : ℝ)) := by
    calc (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B,
          if x + y + w = z then qLambda x * qLambda y * qLambda w else 0)
        ≤ ∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B,
            L ^ 3 * ((if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) +
                     (if y ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) +
                     (if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
            Finset.sum_le_sum fun w hw => htriple_le x hx y hy w hw
      _ = L ^ 3 * ((∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if x ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) +
                   (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if y ∈ S ∧ x + y + w = z then (1 : ℝ) else 0) +
                   (∑ x ∈ B, ∑ y ∈ B, ∑ w ∈ B, if w ∈ S ∧ x + y + w = z then (1 : ℝ) else 0)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ L ^ 3 * (3 * (S.card : ℝ) * (B.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hLpos 3)
          linarith
  have hSB : 3 * (S.card : ℝ) * (B.card : ℝ) ≤ 8 * M ^ 3 * (L + 1) := by
    have h1 : (S.card : ℝ) * (B.card : ℝ) ≤ (600 * M * (L + 1)) * (M ^ 2 / 250) :=
      mul_le_mul hS hBcard (Nat.cast_nonneg _) (by positivity)
    have h2 : (600 * M * (L + 1)) * (M ^ 2 / 250) = (12 / 5) * M ^ 3 * (L + 1) := by ring
    have h3 : 0 ≤ M ^ 3 * (L + 1) := by positivity
    linarith
  have hL3 : L ^ 3 * (8 * M ^ 3 * (L + 1)) ≤ 200 * M ^ 3 * (L + 1) ^ 4 := by
    have hle : L ^ 3 ≤ (L + 1) ^ 3 := pow_le_pow_left₀ hLpos (by linarith) 3
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 8 * M ^ 3 * (L + 1) by positivity)
    have hring : (L + 1) ^ 3 * (8 * M ^ 3 * (L + 1)) = 8 * M ^ 3 * (L + 1) ^ 4 := by ring
    have hpos4 : 0 ≤ M ^ 3 * (L + 1) ^ 4 := by positivity
    linarith
  have hfinal := hsum_le.trans (mul_le_mul_of_nonneg_left hSB (pow_nonneg hLpos 3))
  linarith

end ZS3Mitsui
