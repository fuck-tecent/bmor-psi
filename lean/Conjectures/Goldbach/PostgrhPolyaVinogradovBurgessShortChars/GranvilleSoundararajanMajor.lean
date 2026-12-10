import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.GranvilleSoundararajanEuler

/-!
# Granville–Soundararajan Major-Arc Bound for Cubic Characters

Uses Mellin inversion and the Euler-product cubic L-function bound from
`GranvilleSoundararajanEuler` to prove `major_arc_sin_sum_bound`.
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Complex Real MeasureTheory Set Filter Topology BigOperators
open scoped Classical

section MellinCubicTwist

private lemma gamma_mul_rpow_le_majorant {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (t : ℝ) :
    (1 + |t|) ^ ((1 : ℝ) / 9) * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (if |t| ≤ 1 then 8 / (c + |t|) else 14 / t ^ 2) := by
  by_cases ht : |t| ≤ 1
  · simp only [ht, ↓reduceIte]
    have h1 : (1 + |t|) ^ ((1 : ℝ) / 9) ≤ 2 := by
      calc
        (1 + |t|) ^ ((1 : ℝ) / 9) ≤ (2 : ℝ) ^ ((1 : ℝ) / 9) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h2 : ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ 4 / (c + |t|) := by
      have hG := norm_Gamma_le_two_div_norm (t := t) hc hc1
      have hnorm_ge : (c + |t|) / 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have hsq : ((c + |t|) / 2) ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          nlinarith [sq_nonneg (c - |t|), sq_abs t]
        nlinarith [norm_nonneg ((c : ℂ) + (t : ℂ) * I), abs_nonneg t]
      calc
        ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ 2 / ‖(c : ℂ) + (t : ℂ) * I‖ := hG
        _ ≤ 2 / ((c + |t|) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_ge
        _ = 4 / (c + |t|) := by field_simp; ring
    calc
      (1 + |t|) ^ ((1 : ℝ) / 9) * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖
        ≤ 2 * (4 / (c + |t|)) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 8 / (c + |t|) := by ring
  · simp only [ht, ↓reduceIte]
    push Not at ht
    have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht; linarith
    have h1 : (1 + |t|) ^ ((1 : ℝ) / 9) ≤ 2 * |t| := by
      calc
        (1 + |t|) ^ ((1 : ℝ) / 9) ≤ (2 * |t|) ^ ((1 : ℝ) / 9) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ ≤ (2 * |t|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 2 * |t| := Real.rpow_one _
    have h2 := norm_Gamma_le_seven_div_abs_cube (t := t) hc hc1 ht_ne
    calc
      (1 + |t|) ^ ((1 : ℝ) / 9) * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖
        ≤ (2 * |t|) * (7 / |t| ^ 3) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 14 / t ^ 2 := by
          have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
          have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
          field_simp [ht_pos.ne']
          rw [hsq]; ring

private lemma integrable_majorant_M {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Integrable (fun t : ℝ => if |t| ≤ 1 then 8 / (c + |t|) else 14 / t ^ 2) := by
  have hmeas_M : AEStronglyMeasurable (fun t : ℝ => if |t| ≤ 1 then 8 / (c + |t|) else 14 / t ^ 2) volume := by
    have h1 : Measurable (fun t : ℝ => 8 / (c + |t|)) :=
      measurable_const.div (measurable_const.add measurable_abs)
    have h2 : Measurable (fun t : ℝ => 14 / t ^ 2) :=
      measurable_const.div (measurable_id.pow_const 2)
    exact (Measurable.ite (measurableSet_le measurable_abs measurable_const) h1 h2).aestronglyMeasurable
  have hdom2 : ∀ t : ℝ, ‖if |t| ≤ 1 then 8 / (c + |t|) else 14 / t ^ 2‖ ≤ (28 / c) * (1 + t ^ 2)⁻¹ := by
    intro t
    have hnn : 0 ≤ (if |t| ≤ 1 then 8 / (c + |t|) else 14 / t ^ 2) := by split_ifs <;> positivity
    rw [Real.norm_of_nonneg hnn]
    by_cases ht : |t| ≤ 1
    · simp only [ht, ↓reduceIte]
      have h1 : 8 / (c + |t|) ≤ 8 / c := div_le_div_of_nonneg_left (by norm_num) hc (by linarith [abs_nonneg t])
      have h2 : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith [abs_le.mp ht])
      calc
        8 / (c + |t|) ≤ 8 / c := h1
        _ ≤ (28 / c) * (1 / 2 : ℝ) := by
            have : 0 < 1 / c := by positivity
            have he1 : 8 / c = 8 * (1 / c) := by ring
            have he2 : (28 / c) * (1 / 2 : ℝ) = 14 * (1 / c) := by ring
            linarith
        _ ≤ (28 / c) * (1 + t ^ 2)⁻¹ := by gcongr
    · simp only [ht, ↓reduceIte]; push Not at ht
      have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith [sq_abs t]
      have h2 : (2 * t ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
      have h3 : (28 : ℝ) ≤ 28 / c := by rw [le_div_iff₀ hc]; linarith
      calc
        14 / t ^ 2 = 28 * (2 * t ^ 2)⁻¹ := by field_simp; ring
        _ ≤ (28 / c) * (1 + t ^ 2)⁻¹ := by gcongr
  exact (integrable_inv_one_add_sq.const_mul (28 / c)).mono' hmeas_M (ae_of_all _ hdom2)

private lemma norm_cubic_twist_L_le {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ3 : χ ^ 3 = 1)
    {r' : ℕ} [NeZero r'] {ψ : DirichletCharacter ℂ r'} (hψ_odd : ψ (-1) = -1)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (t : ℝ) :
    ‖∑' n : ℕ, (star (χ (n : ZMod q)) * ψ (n : ZMod r')) *
        ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))‖ ≤
      Real.exp 21 * (1 + 1 / c) ^ ((8 : ℝ) / 9) * (24 * (r' : ℝ)) ^ ((1 : ℝ) / 9) *
        (1 + |t|) ^ ((1 : ℝ) / 9) := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => star (χ (n : ZMod q)) * ψ (n : ZMod r')
      map_zero' := by
        have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne_one
        have h0 : χ ((0 : ℕ) : ZMod q) = 0 := by
          rw [Nat.cast_zero]; exact MulChar.map_nonunit _ not_isUnit_zero
        rw [h0, star_zero, zero_mul]
      map_one' := by simp
      map_mul' := fun m n => by
        rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, star_mul']
        ring }
  have hf_le : ∀ n : ℕ, ‖f n‖ ≤ 1 := by
    intro n
    change ‖star (χ (n : ZMod q)) * ψ (n : ZMod r')‖ ≤ 1
    rw [norm_mul, norm_star]
    calc
      ‖χ (n : ZMod q)‖ * ‖ψ (n : ZMod r')‖ ≤ 1 * 1 :=
        mul_le_mul (DirichletCharacter.norm_le_one χ _) (DirichletCharacter.norm_le_one ψ _)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hψ3_ne1 : ψ ^ 3 ≠ 1 := by
    intro h1
    have hval : (ψ ^ 3) (-1) = (1 : DirichletCharacter ℂ r') (-1) := by rw [h1]
    have hlhs : (ψ ^ 3) (-1) = (ψ (-1)) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]; rfl
    have hrhs : (1 : DirichletCharacter ℂ r') (-1) = 1 := MulChar.one_apply isUnit_one.neg
    rw [hlhs, hψ_odd, hrhs] at hval
    norm_num at hval
  have hL3 : ‖∑' n : ℕ, (star (χ (n : ZMod q)) * ψ (n : ZMod r')) ^ 3 *
        ((n : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I)))‖ ≤
      24 * (1 + |t|) * (r' : ℝ) := by
    have hrem := dirichlet_L_cubic_remove_prime hq hχ3 ψ hc (3 * t)
    dsimp only at hrem
    have hcast3t : ((3 * t : ℝ) : ℂ) = (3 * t : ℂ) := by push_cast; rfl
    rw [hcast3t] at hrem
    rw [hrem, norm_mul]
    have hpref : ‖1 - (ψ ^ 3) (q : ZMod r') * (q : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I))‖ ≤ 2 := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
      calc
        ‖1 - (ψ ^ 3) (q : ZMod r') * (q : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I))‖
          ≤ ‖(1 : ℂ)‖ + ‖(ψ ^ 3) (q : ZMod r') * (q : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I))‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_one, norm_mul, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
            have hre : (-((1 + c : ℂ) + (3 * t : ℂ) * I)).re = -(1 + c) := by simp
            rw [hre, Real.rpow_neg hq_pos.le]
            have hqpow : 1 ≤ (q : ℝ) ^ (1 + c) := Real.one_le_rpow hq1 (by linarith)
            have hinv : ((q : ℝ) ^ (1 + c))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqpow
            have h1 := DirichletCharacter.norm_le_one (ψ ^ 3) (q : ZMod r')
            nlinarith [norm_nonneg ((ψ ^ 3) (q : ZMod r'))]
        _ = 2 := by norm_num
    have habel := abel_summation_dirichlet_L_le hψ3_ne1 hc hc1 (3 * t)
    rw [hcast3t] at habel
    have h3t : 1 + |3 * t| ≤ 3 * (1 + |t|) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    calc
      ‖1 - (ψ ^ 3) (q : ZMod r') * (q : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I))‖ *
          ‖∑' n : ℕ, (ψ ^ 3) (n : ZMod r') * ((n : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I)))‖
        ≤ 2 * (4 * (1 + |3 * t|) * (r' : ℝ)) :=
          mul_le_mul hpref habel (norm_nonneg _) (by norm_num)
      _ ≤ 2 * (4 * (3 * (1 + |t|)) * (r' : ℝ)) := by gcongr
      _ = 24 * (1 + |t|) * (r' : ℝ) := by ring
  have heul := euler_product_cube_L_bound f hf_le hc t
  have hrpow_le : ‖∑' n : ℕ, (star (χ (n : ZMod q)) * ψ (n : ZMod r')) ^ 3 *
        ((n : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I)))‖ ^ ((1 : ℝ) / 9) ≤
      (24 * (r' : ℝ)) ^ ((1 : ℝ) / 9) * (1 + |t|) ^ ((1 : ℝ) / 9) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
    linarith
  have heul' : ‖∑' n : ℕ, (star (χ (n : ZMod q)) * ψ (n : ZMod r')) *
        ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))‖ ≤
      Real.exp 21 * (1 + 1 / c) ^ ((8 : ℝ) / 9) *
        ‖∑' n : ℕ, (star (χ (n : ZMod q)) * ψ (n : ZMod r')) ^ 3 *
          ((n : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I)))‖ ^ ((1 : ℝ) / 9) := heul
  calc
    ‖∑' n : ℕ, (star (χ (n : ZMod q)) * ψ (n : ZMod r')) *
        ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))‖
      ≤ Real.exp 21 * (1 + 1 / c) ^ ((8 : ℝ) / 9) *
          ((24 * (r' : ℝ)) ^ ((1 : ℝ) / 9) * (1 + |t|) ^ ((1 : ℝ) / 9)) :=
        heul'.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    _ = Real.exp 21 * (1 + 1 / c) ^ ((8 : ℝ) / 9) * (24 * (r' : ℝ)) ^ ((1 : ℝ) / 9) *
          (1 + |t|) ^ ((1 : ℝ) / 9) := by ring

lemma mellin_cubic_twist_sum_bound {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ3 : χ ^ 3 = 1)
    {r' : ℕ} [NeZero r'] {ψ : DirichletCharacter ℂ r'} (hψ_odd : ψ (-1) = -1)
    {x : ℝ} (hx : Real.exp 2 ≤ x) :
    ‖∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (star (χ (m : ZMod q)) * ψ (m : ZMod r')) / (m : ℂ)‖ ≤
      Real.exp 26 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
        (r' : ℝ) ^ ((1 : ℝ) / 9) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hx
  have hlogx_ge2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  let c : ℝ := 1 / Real.log x
  have hc : 0 < c := by positivity
  have hc12 : c ≤ 1 / 2 := by
    dsimp [c]; rw [div_le_iff₀ hlogx_pos]; linarith
  have hc1 : c ≤ 1 := by linarith
  let f : ℕ → ℂ := fun n => star (χ (n : ZMod q)) * ψ (n : ZMod r')
  have hf0 : f 0 = 0 := by
    dsimp [f]
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne_one
    have h0 : χ ((0 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_zero]; exact MulChar.map_nonunit _ not_isUnit_zero
    rw [h0, map_zero, zero_mul]
  have hf_le : ∀ n : ℕ, ‖f n‖ ≤ 1 := by
    intro n
    change ‖star (χ (n : ZMod q)) * ψ (n : ZMod r')‖ ≤ 1
    rw [norm_mul, norm_star]
    calc
      ‖χ (n : ZMod q)‖ * ‖ψ (n : ZMod r')‖ ≤ 1 * 1 :=
        mul_le_mul (DirichletCharacter.norm_le_one χ _) (DirichletCharacter.norm_le_one ψ _)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsmooth := smoothing_error_le_three (a := f) hf0 hf_le hx1
  have hmellin := dirichlet_exp_mellin_inversion (a := f) hf0 hf_le hx_pos hc hc1
  let Lf : ℝ → ℂ := fun t => ∑' n : ℕ, f n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))
  let A : ℝ := Real.exp 21 * (1 + 1 / c) ^ ((8 : ℝ) / 9) * (24 * (r' : ℝ)) ^ ((1 : ℝ) / 9)
  have hA_nn : 0 ≤ A := by positivity
  let M : ℝ → ℝ := fun t => if |t| ≤ 1 then 8 / (c + |t|) else 14 / t ^ 2
  have hxc : x ^ c = Real.exp 1 := by
    dsimp [c]
    rw [Real.rpow_def_of_pos hx_pos, mul_one_div_cancel hlogx_pos.ne']
  have hpt : ∀ t : ℝ, ‖Lf t * Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ ≤ A * Real.exp 1 * M t := by
    intro t
    have hLf_le : ‖Lf t‖ ≤ A * (1 + |t|) ^ ((1 : ℝ) / 9) :=
      norm_cubic_twist_L_le hq hχ3 hψ_odd hc hc1 t
    have hG_prod : (1 + |t|) ^ ((1 : ℝ) / 9) * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ M t :=
      gamma_mul_rpow_le_majorant hc hc1 t
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre_xc : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    rw [hre_xc, hxc]
    calc
      ‖Lf t‖ * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * Real.exp 1
        ≤ (A * (1 + |t|) ^ ((1 : ℝ) / 9)) * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * Real.exp 1 := by
          gcongr
      _ = A * Real.exp 1 * ((1 + |t|) ^ ((1 : ℝ) / 9) * ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖) := by
          ring
      _ ≤ A * Real.exp 1 * M t := by gcongr
  have hM_int : Integrable (fun t : ℝ => A * Real.exp 1 * M t) :=
    (integrable_majorant_M hc hc1).const_mul _
  have hint_le : ‖∫ t : ℝ, Lf t * Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ ≤
      A * Real.exp 1 * (16 * Real.log (2 / c) + 28) := by
    have hnorm_int : ‖∫ t : ℝ, Lf t * Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ ≤
        ∫ t : ℝ, ‖Lf t * Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
    have hint_lhs : Integrable (fun t : ℝ => ‖Lf t * Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖) := by
      have hmeas_Lf : AEStronglyMeasurable Lf volume := by
        have hcont_term : ∀ n : ℕ, Continuous (fun t : ℝ =>
            f n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))) := by
          intro n
          rcases eq_or_ne n 0 with rfl | hn0
          · rw [hf0]; simp only [zero_mul]; exact continuous_const
          · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
            exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne))
        have hcont_N : ∀ N : ℕ, Continuous (fun t : ℝ =>
            ∑ n ∈ Finset.range N, f n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))) := by
          intro N
          induction N with
          | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
          | succ k ih =>
            simp_rw [Finset.sum_range_succ]
            exact ih.add (hcont_term k)
        refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hcont_N N).aestronglyMeasurable)
          (ae_of_all _ fun t => ?_)
        have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + c))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by linarith)
        have hsum_t : Summable (fun n : ℕ => f n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))) := by
          refine Summable.of_norm_bounded hsum_nat fun n => ?_
          rcases eq_or_ne n 0 with rfl | hn0
          · rw [hf0, zero_mul, norm_zero]; positivity
          · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
            rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            have hre : (-((1 + c : ℂ) + (t : ℂ) * I)).re = -(1 + c) := by simp
            rw [hre, Real.rpow_neg hn_pos.le]
            calc
              ‖f n‖ * ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 * ((n : ℝ) ^ (1 + c))⁻¹ := by gcongr; exact hf_le n
              _ = ((n : ℝ) ^ (1 + c))⁻¹ := one_mul _
        exact hsum_t.hasSum.tendsto_sum_nat
      have hmeas_xc : AEStronglyMeasurable (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) volume :=
        (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).aestronglyMeasurable
      have hmeas_all : AEStronglyMeasurable (fun t : ℝ =>
          Lf t * Complex.Gamma ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) volume :=
        (hmeas_Lf.mul (continuous_Gamma_vertical hc).aestronglyMeasurable).mul hmeas_xc
      exact (hM_int.mono' hmeas_all (ae_of_all _ hpt)).norm
    have hmono := integral_mono hint_lhs hM_int hpt
    rw [integral_const_mul] at hmono
    exact hnorm_int.trans (hmono.trans (mul_le_mul_of_nonneg_left (integral_majorant_le hc hc1) (by positivity)))
  have htsum_le : ‖∑' n : ℕ, (f n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ))‖ ≤
      (1 / (2 * Real.pi)) * (A * Real.exp 1 * (16 * Real.log (2 / c) + 28)) := by
    rw [hmellin, norm_mul]
    have hpref : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [one_div, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    rw [hpref]
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have htri : ‖∑ m ∈ Finset.Icc 1 ⌊x⌋₊, f m / (m : ℂ)‖ ≤
      3 + (1 / (2 * Real.pi)) * (A * Real.exp 1 * (16 * Real.log (2 / c) + 28)) := by
    have h1 := norm_add_le
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, f m / (m : ℂ) -
        ∑' n : ℕ, (f n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ)))
      (∑' n : ℕ, (f n / (n : ℂ)) * Complex.exp (-((n : ℝ) / x : ℂ)))
    rw [sub_add_cancel] at h1
    linarith
  have hA_le : A ≤ 4 * Real.exp 21 * (Real.log x) ^ ((8 : ℝ) / 9) * (r' : ℝ) ^ ((1 : ℝ) / 9) := by
    dsimp [A, c]
    rw [one_div_one_div]
    have h1 : (1 + Real.log x) ^ ((8 : ℝ) / 9) ≤ 2 * (Real.log x) ^ ((8 : ℝ) / 9) := by
      calc
        (1 + Real.log x) ^ ((8 : ℝ) / 9) ≤ (2 * Real.log x) ^ ((8 : ℝ) / 9) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (2 : ℝ) ^ ((8 : ℝ) / 9) * (Real.log x) ^ ((8 : ℝ) / 9) :=
          Real.mul_rpow (by norm_num) hlogx_pos.le
        _ ≤ 2 * (Real.log x) ^ ((8 : ℝ) / 9) := by
          have h2 : (2 : ℝ) ^ ((8 : ℝ) / 9) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h2
          gcongr
    have h2 : (24 * (r' : ℝ)) ^ ((1 : ℝ) / 9) ≤ 2 * (r' : ℝ) ^ ((1 : ℝ) / 9) := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg r')]
      have h24 : (24 : ℝ) ^ ((1 : ℝ) / 9) ≤ 2 := by
        have hpow : (24 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
        have := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 9)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this
        exact this
      gcongr
    calc
      Real.exp 21 * (1 + Real.log x) ^ ((8 : ℝ) / 9) * (24 * (r' : ℝ)) ^ ((1 : ℝ) / 9)
        ≤ Real.exp 21 * (2 * (Real.log x) ^ ((8 : ℝ) / 9)) * (2 * (r' : ℝ) ^ ((1 : ℝ) / 9)) := by
          gcongr
      _ = 4 * Real.exp 21 * (Real.log x) ^ ((8 : ℝ) / 9) * (r' : ℝ) ^ ((1 : ℝ) / 9) := by ring
  have hlog2c : 16 * Real.log (2 / c) + 28 ≤ 20 * (Real.log (Real.log x) + 2) := by
    dsimp [c]
    rw [div_eq_mul_inv, one_div, inv_inv, Real.log_mul (by norm_num) hlogx_pos.ne']
    have hlog2 : Real.log 2 ≤ 3 / 4 := by
      linarith [Real.log_two_lt_d9]
    linarith
  have hpi : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 6 := by
    have := Real.pi_gt_three
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmain_coeff : (1 / (2 * Real.pi)) * (4 * Real.exp 21 * Real.exp 1 * 20) ≤
      Real.exp 26 - 3 := by
    have hexp4 : (14 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h2 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
      nlinarith
    have hexp_eq : Real.exp 26 = Real.exp 22 * Real.exp 4 := by
      rw [← Real.exp_add]; norm_num
    have hexp21_1 : Real.exp 21 * Real.exp 1 = Real.exp 22 := by
      rw [← Real.exp_add]; norm_num
    have h4_eq : 4 * Real.exp 21 * Real.exp 1 * 20 = 80 * Real.exp 22 := by
      rw [← hexp21_1]; ring
    rw [h4_eq]
    have h1 : (1 / (2 * Real.pi)) * (80 * Real.exp 22) ≤ (1 / 6) * (80 * Real.exp 22) :=
      mul_le_mul_of_nonneg_right hpi (by positivity)
    have h2 : (1 / 6 : ℝ) * (80 * Real.exp 22) + 3 ≤ Real.exp 22 * 14 := by
      have hbig : (10 : ℝ) ≤ Real.exp 22 := by
        have := Real.add_one_le_exp (22 : ℝ); linarith
      linarith
    nlinarith
  have hlog2c_nn : 0 ≤ Real.log (2 / c) := Real.log_nonneg (by rw [one_le_div hc]; linarith)
  have hr_ge1 : (1 : ℝ) ≤ (r' : ℝ) ^ ((1 : ℝ) / 9) :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos r')) (by norm_num)
  have hlogx89_ge1 : (1 : ℝ) ≤ (Real.log x) ^ ((8 : ℝ) / 9) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hfac_ge1 : 1 ≤ (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
      (r' : ℝ) ^ ((1 : ℝ) / 9) := by
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) := by nlinarith
    nlinarith
  calc
    ‖∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (star (χ (m : ZMod q)) * ψ (m : ZMod r')) / (m : ℂ)‖
      ≤ 3 + (1 / (2 * Real.pi)) * (A * Real.exp 1 * (16 * Real.log (2 / c) + 28)) := htri
    _ ≤ 3 + (1 / (2 * Real.pi)) *
          ((4 * Real.exp 21 * (Real.log x) ^ ((8 : ℝ) / 9) * (r' : ℝ) ^ ((1 : ℝ) / 9)) *
            Real.exp 1 * (20 * (Real.log (Real.log x) + 2))) := by gcongr
    _ = 3 + ((1 / (2 * Real.pi)) * (4 * Real.exp 21 * Real.exp 1 * 20)) *
          ((Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
            (r' : ℝ) ^ ((1 : ℝ) / 9)) := by ring
    _ ≤ 3 + (Real.exp 26 - 3) *
          ((Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
            (r' : ℝ) ^ ((1 : ℝ) / 9)) := by gcongr
    _ ≤ Real.exp 26 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
          (r' : ℝ) ^ ((1 : ℝ) / 9) := by nlinarith

end MellinCubicTwist

section GaussSumAndMajorArc

private lemma sum_stdAddChar_zmod_eq_ite {r' : ℕ} [NeZero r'] (x : ZMod r') :
    ∑ b : ZMod r', ZMod.stdAddChar (b * x) = if x = 0 then (r' : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ite_true]
  · simp only [hx, ite_false]
    have hne1 : ZMod.stdAddChar x ≠ 1 := by
      intro h1
      have hcoe : ((x.val : ℤ) : ZMod r') = x := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [← hcoe, ZMod.stdAddChar_coe, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have him := congrArg Complex.im hk
      have hr_pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr (NeZero.pos r')
      have h1' : 2 * Real.pi * (x.val : ℝ) / (r' : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have hL : (2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℤ) : ℂ) / (r' : ℂ)).im =
            2 * Real.pi * (x.val : ℝ) / (r' : ℝ) := by
          have : 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℤ) : ℂ) / (r' : ℂ) =
              ((2 * Real.pi * (x.val : ℝ) / (r' : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this]; simp
        have hR : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
          have : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
              (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this]; simp
        linarith
      have hxval : (x.val : ℝ) = (k : ℝ) * (r' : ℝ) := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have h2 : (x.val : ℝ) / (r' : ℝ) = (k : ℝ) := by
          have : 2 * Real.pi * ((x.val : ℝ) / (r' : ℝ)) = 2 * Real.pi * (k : ℝ) := by
            rw [← mul_div_assoc]; linarith
          exact mul_left_cancel₀ hpi this
        exact (div_eq_iff hr_pos.ne').mp h2
      have hlt : x.val < r' := ZMod.val_lt x
      have hpos_x : 0 < x.val := by
        by_contra h0
        have : x.val = 0 := by omega
        exact hx (by rw [← ZMod.natCast_zmod_val x, this, Nat.cast_zero])
      have hk_bounds : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by
        constructor <;> nlinarith [show (0 : ℝ) < (x.val : ℝ) from Nat.cast_pos.mpr hpos_x,
          show (x.val : ℝ) < (r' : ℝ) from by exact_mod_cast hlt]
      have hk_int : (0 : ℤ) < k ∧ k < 1 := ⟨Int.cast_lt.mp hk_bounds.1, Int.cast_lt.mp hk_bounds.2⟩
      omega
    have hmul : ZMod.stdAddChar x * ∑ b : ZMod r', ZMod.stdAddChar (b * x) =
        ∑ b : ZMod r', ZMod.stdAddChar (b * x) := by
      rw [Finset.mul_sum]
      let eAdd : ZMod r' ≃ ZMod r' := Equiv.addLeft (1 : ZMod r')
      refine Fintype.sum_equiv eAdd _ _ fun b => ?_
      dsimp [eAdd]
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
    have hsub : (ZMod.stdAddChar x - 1) * ∑ b : ZMod r', ZMod.stdAddChar (b * x) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

lemma parseval_gauss_sum_le_sqrt {r' : ℕ} [NeZero r'] (ψ : DirichletCharacter ℂ r')
    {a : ℤ} (hcop : Nat.Coprime a.natAbs r') :
    ‖∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)‖ ≤ Real.sqrt (r' : ℝ) := by
  let G : ZMod r' → ℂ := fun b => ∑ c : ZMod r', ψ c * ZMod.stdAddChar (b * c)
  have ha_unit : IsUnit (a : ZMod r') := by
    rcases Int.natAbs_eq a with h | h
    · rw [h, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a.natAbs r').mpr hcop
    · rw [h, Int.cast_neg, Int.cast_natCast]
      exact ((ZMod.isUnit_iff_coprime a.natAbs r').mpr hcop).neg
  have hnorm_eq : ∀ u : (ZMod r')ˣ, ‖G (u : ZMod r')‖ = ‖G (a : ZMod r')‖ := by
    intro u
    let v : (ZMod r')ˣ := ha_unit.unit
    let w : (ZMod r')ˣ := u * v⁻¹
    have hwu : (u : ZMod r') = (w : ZMod r') * (a : ZMod r') := by
      calc
        (u : ZMod r') = (u : ZMod r') * 1 := (mul_one _).symm
        _ = (u : ZMod r') * (((v⁻¹ : (ZMod r')ˣ) : ZMod r') * (v : ZMod r')) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = (w : ZMod r') * (a : ZMod r') := by
              dsimp [w, v]; ring
    have hG_eq : G (u : ZMod r') = ψ ((w⁻¹ : (ZMod r')ˣ) : ZMod r') * G (a : ZMod r') := by
      dsimp [G]
      rw [Finset.mul_sum]
      let eW : ZMod r' ≃ ZMod r' :=
        { toFun := fun c => (w : ZMod r') * c
          invFun := fun c => ((w⁻¹ : (ZMod r')ˣ) : ZMod r') * c
          left_inv := fun c => by
            dsimp; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          right_inv := fun c => by
            dsimp; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
      refine Fintype.sum_equiv eW _ _ fun c => ?_
      dsimp [eW]
      rw [hwu, ← mul_assoc, ← map_mul]
      have h1 : ((w⁻¹ : (ZMod r')ˣ) : ZMod r') * ((w : ZMod r') * c) = c := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [h1]
      congr 2; ring
    rw [hG_eq, norm_mul, dirichlet_norm_eq_one_of_isUnit ψ (w⁻¹).isUnit, one_mul]
  have hparseval : ∑ b : ZMod r', ‖G b‖ ^ 2 = (r' : ℝ) * (r'.totient : ℝ) := by
    have hC : ((∑ b : ZMod r', ‖G b‖ ^ 2 : ℝ) : ℂ) =
        ∑ b : ZMod r', G b * star (G b) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change ((‖G b‖ ^ 2 : ℝ) : ℂ) = G b * (starRingEnd ℂ) (G b)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdouble : ∑ b : ZMod r', G b * star (G b) =
        (r' : ℂ) * ∑ c : ZMod r', ψ c * star (ψ c) := by
      have hexp : ∀ b : ZMod r', G b * star (G b) =
          ∑ c₁ : ZMod r', ∑ c₂ : ZMod r',
            (ψ c₁ * star (ψ c₂)) * ZMod.stdAddChar (b * (c₁ - c₂)) := by
        intro b
        dsimp [G]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [(starRingEnd ℂ).map_mul]
        have hstar_add : (starRingEnd ℂ) (ZMod.stdAddChar (b * c₂)) = ZMod.stdAddChar (-(b * c₂)) := by
          have hcoe : (((b * c₂).val : ℤ) : ZMod r') = b * c₂ := by
            rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          have hneg : ((-((b * c₂).val : ℤ) : ℤ) : ZMod r') = -(b * c₂) := by
            rw [Int.cast_neg, hcoe]
          conv_lhs => rw [← hcoe]
          conv_rhs => rw [← hneg]
          rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_conj]
          congr 1
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_intCast, map_natCast, Int.cast_neg]
          ring
        rw [hstar_add]
        have hadd : ZMod.stdAddChar (b * c₁) * ZMod.stdAddChar (-(b * c₂)) =
            ZMod.stdAddChar (b * (c₁ - c₂)) := by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        calc
          ψ c₁ * ZMod.stdAddChar (b * c₁) * ((starRingEnd ℂ) (ψ c₂) * ZMod.stdAddChar (-(b * c₂)))
            = (ψ c₁ * (starRingEnd ℂ) (ψ c₂)) *
                (ZMod.stdAddChar (b * c₁) * ZMod.stdAddChar (-(b * c₂))) := by ring
          _ = (ψ c₁ * (starRingEnd ℂ) (ψ c₂)) * ZMod.stdAddChar (b * (c₁ - c₂)) := by rw [hadd]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap : (∑ c₁ : ZMod r', ∑ b : ZMod r', ∑ c₂ : ZMod r',
            (ψ c₁ * star (ψ c₂)) * ZMod.stdAddChar (b * (c₁ - c₂))) =
          ∑ c₁ : ZMod r', ∑ c₂ : ZMod r',
            (ψ c₁ * star (ψ c₂)) * ∑ b : ZMod r', ZMod.stdAddChar (b * (c₁ - c₂)) := by
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      simp_rw [sum_stdAddChar_zmod_eq_ite, sub_eq_zero]
      simp [mul_comm]
    have htot : (∑ c : ZMod r', ψ c * star (ψ c)) = (r'.totient : ℂ) := by
      have hterm : ∀ c : ZMod r', ψ c * star (ψ c) = if IsUnit c then 1 else 0 := by
        intro c
        by_cases hu : IsUnit c
        · simp only [hu, ↓reduceIte]
          change ψ c * (starRingEnd ℂ) (ψ c) = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, dirichlet_norm_eq_one_of_isUnit ψ hu]
          norm_num
        · simp only [hu, ↓reduceIte, MulChar.map_nonunit ψ hu, zero_mul]
      simp_rw [hterm, Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun c : ZMod r' => IsUnit c)).card = r'.totient := by
        rw [← ZMod.card_units_eq_totient r']
        refine Finset.card_bij (fun c hc => (Finset.mem_filter.mp hc).2.unit)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ h => by
            have := congrArg Units.val h
            simpa using this)
          (fun u _ => ⟨(u : ZMod r'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by
            ext; simp⟩)
      rw [hcard]
    rw [hdouble, htot] at hC
    exact_mod_cast hC
  have hunit_sum : (r'.totient : ℝ) * ‖G (a : ZMod r')‖ ^ 2 ≤ ∑ b : ZMod r', ‖G b‖ ^ 2 := by
    have h1 : (r'.totient : ℝ) * ‖G (a : ZMod r')‖ ^ 2 =
        ∑ u : (ZMod r')ˣ, ‖G (u : ZMod r')‖ ^ 2 := by
      simp_rw [hnorm_eq]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
    rw [h1]
    have h2 : ∑ u : (ZMod r')ˣ, ‖G (u : ZMod r')‖ ^ 2 =
        ∑ b ∈ Finset.univ.image (fun u : (ZMod r')ˣ => (u : ZMod r')), ‖G b‖ ^ 2 := by
      rw [Finset.sum_image (fun u₁ _ u₂ _ h => Units.ext h)]
    rw [h2]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [hparseval] at hunit_sum
  have htot_pos : (0 : ℝ) < (r'.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos r'))
  have hsq_le : ‖G (a : ZMod r')‖ ^ 2 ≤ (r' : ℝ) := by nlinarith
  exact Real.le_sqrt_of_sq_le hsq_le

lemma sin_eq_odd_dirichlet_expansion {r' : ℕ} [NeZero r'] (a : ℤ)
    {m : ℕ} (hm : Nat.Coprime m r') :
    ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) : ℝ) : ℂ) =
      (1 / (Complex.I * (r'.totient : ℂ))) *
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ r' => ψ (-1) = -1),
          (∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) *
            ψ⁻¹ (m : ZMod r') := by
  have hm_unit : IsUnit (m : ZMod r') := (ZMod.isUnit_iff_coprime m r').mpr hm
  have htot_ne : (r'.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos r')).ne'
  have hfourier : ∀ b : ZMod r',
      ∑ ψ : DirichletCharacter ℂ r',
        (∑ c : ZMod r', ψ c * ZMod.stdAddChar (b * c)) * ψ⁻¹ (m : ZMod r') =
        (r'.totient : ℂ) * ZMod.stdAddChar (b * (m : ZMod r')) := by
    intro b
    have hinv_eq : ∀ ψ : DirichletCharacter ℂ r',
        ψ⁻¹ (m : ZMod r') = ψ (m : ZMod r')⁻¹ := by
      intro ψ
      rcases hm_unit with ⟨u, hu⟩
      rw [← hu]
      have h1 : (ψ⁻¹) (u : ZMod r') = (ψ (u : ZMod r'))⁻¹ := by
        have hmul : ψ⁻¹ (u : ZMod r') * ψ (u : ZMod r') = 1 := by
          have : (ψ⁻¹ * ψ) (u : ZMod r') = (1 : DirichletCharacter ℂ r') (u : ZMod r') := by
            rw [inv_mul_cancel]
          rw [MulChar.one_apply u.isUnit] at this
          exact this
        exact eq_inv_of_mul_eq_one_left hmul
      have h2 : ψ ((u : ZMod r')⁻¹) = (ψ (u : ZMod r'))⁻¹ := by
        have hinv_u : ((u : ZMod r')⁻¹) = ((u⁻¹ : (ZMod r')ˣ) : ZMod r') := by
          exact ZMod.inv_coe_unit u
        rw [hinv_u]
        have hmul : ψ ((u⁻¹ : (ZMod r')ˣ) : ZMod r') * ψ (u : ZMod r') = 1 := by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        exact eq_inv_of_mul_eq_one_left hmul
      rw [h1, h2]
    simp_rw [hinv_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ c : ZMod r',
        (∑ ψ : DirichletCharacter ℂ r',
          ψ c * ZMod.stdAddChar (b * c) * ψ (m : ZMod r')⁻¹) =
        ZMod.stdAddChar (b * c) *
          ∑ ψ : DirichletCharacter ℂ r', ψ (m : ZMod r')⁻¹ * ψ c := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => by ring
    simp_rw [hinner, DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hm_unit]
    simp [mul_comm]
  have hdiff : ∑ ψ : DirichletCharacter ℂ r',
      ((∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) -
        (∑ c : ZMod r', ψ c * ZMod.stdAddChar (-(a : ZMod r') * c))) * ψ⁻¹ (m : ZMod r') =
      (r'.totient : ℂ) * (ZMod.stdAddChar ((a : ZMod r') * (m : ZMod r')) -
        ZMod.stdAddChar (-(a : ZMod r') * (m : ZMod r'))) := by
    have hsub : ∀ ψ : DirichletCharacter ℂ r',
        ((∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) -
          (∑ c : ZMod r', ψ c * ZMod.stdAddChar (-(a : ZMod r') * c))) * ψ⁻¹ (m : ZMod r') =
        (∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) * ψ⁻¹ (m : ZMod r') -
        (∑ c : ZMod r', ψ c * ZMod.stdAddChar (-(a : ZMod r') * c)) * ψ⁻¹ (m : ZMod r') :=
      fun _ => sub_mul _ _ _
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, hfourier (a : ZMod r'), hfourier (-(a : ZMod r'))]
    ring
  have hneg_G : ∀ ψ : DirichletCharacter ℂ r',
      (∑ c : ZMod r', ψ c * ZMod.stdAddChar (-(a : ZMod r') * c)) =
      ψ (-1) * ∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c) := by
    intro ψ
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod r')) _ _ fun c => ?_
    dsimp [Equiv.neg]
    have hsq1 : (ψ (-1)) ^ 2 = 1 := by rw [sq, ← map_mul]; simp
    rw [show (-c : ZMod r') = (-1 : ZMod r') * c by ring, map_mul ψ (-1) c,
      show -(a : ZMod r') * c = (a : ZMod r') * ((-1 : ZMod r') * c) by ring]
    calc
      ψ c * ZMod.stdAddChar ((a : ZMod r') * ((-1 : ZMod r') * c))
        = ψ c * ZMod.stdAddChar ((a : ZMod r') * ((-1 : ZMod r') * c)) * 1 := (mul_one _).symm
      _ = ψ c * ZMod.stdAddChar ((a : ZMod r') * ((-1 : ZMod r') * c)) * (ψ (-1)) ^ 2 := by rw [hsq1]
      _ = ψ (-1) * (ψ (-1) * ψ c * ZMod.stdAddChar ((a : ZMod r') * ((-1 : ZMod r') * c))) := by ring
  have hsin_eq : ZMod.stdAddChar ((a : ZMod r') * (m : ZMod r')) -
      ZMod.stdAddChar (-(a : ZMod r') * (m : ZMod r')) =
      2 * Complex.I * ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) : ℝ) : ℂ) := by
    have hcoe1 : ((a * (m : ℤ) : ℤ) : ZMod r') = (a : ZMod r') * (m : ZMod r') := by push_cast; rfl
    have hcoe2 : ((-(a * (m : ℤ)) : ℤ) : ZMod r') = -(a : ZMod r') * (m : ZMod r') := by
      push_cast; ring
    rw [← hcoe1, ← hcoe2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    let θ : ℝ := 2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((a * (m : ℤ) : ℤ) : ℂ) / (r' : ℂ) =
        (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(a * (m : ℤ)) : ℤ) : ℂ) / (r' : ℂ) =
        -((θ : ℂ) * Complex.I) := by
      dsimp [θ]; push_cast; ring
    rw [h1, h2, Complex.ofReal_sin, Complex.exp_mul_I,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  have hodd_filter : ∑ ψ : DirichletCharacter ℂ r',
      ((∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) -
        (∑ c : ZMod r', ψ c * ZMod.stdAddChar (-(a : ZMod r') * c))) * ψ⁻¹ (m : ZMod r') =
      2 * ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ r' => ψ (-1) = -1),
        (∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) * ψ⁻¹ (m : ZMod r') := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [hneg_G ψ]
    have hsq1 : (ψ (-1)) ^ 2 = 1 := by
      rw [sq, ← map_mul]; simp
    by_cases hm1 : ψ (-1) = -1
    · simp only [hm1, ↓reduceIte]; ring
    · have h1 : ψ (-1) = 1 := (sq_eq_one_iff.mp hsq1).resolve_right hm1
      rw [ite_eq_right_iff.mpr fun h => absurd h hm1, h1]; ring
  rw [hodd_filter, hsin_eq] at hdiff
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hsolve : ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) : ℝ) : ℂ) =
      (1 / (Complex.I * (r'.totient : ℂ))) *
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ r' => ψ (-1) = -1),
          (∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) * ψ⁻¹ (m : ZMod r') := by
    field_simp [hI_ne, htot_ne]
    linear_combination -hdiff / 2
  exact hsolve

lemma major_arc_sin_sum_bound {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ3 : χ ^ 3 = 1)
    {r : ℕ} (hr : 1 ≤ r) {a : ℤ} (hcop : Nat.Coprime a.natAbs r)
    {x : ℝ} (hx : Real.exp 2 ≤ x) :
    ‖∑ h ∈ Finset.Icc 1 ⌊x⌋₊, star (χ (h : ZMod q)) *
      ((Real.sin (2 * Real.pi * (h : ℝ) * (a : ℝ) / (r : ℝ)) / (h : ℝ) : ℝ) : ℂ)‖ ≤
      Real.exp 27 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
        (r : ℝ) ^ ((11 : ℝ) / 18) * (Real.log (r : ℝ) + 1) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx_ge2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let H : ℕ := ⌊x⌋₊
  have hH_le_x : (H : ℝ) ≤ x := Nat.floor_le hx_pos.le
  -- Partition `h ∈ Icc 1 H` by `g = Nat.gcd h r ∈ r.divisors`.
  have hfiber : (∑ h ∈ Finset.Icc 1 H, star (χ (h : ZMod q)) *
        ((Real.sin (2 * Real.pi * (h : ℝ) * (a : ℝ) / (r : ℝ)) / (h : ℝ) : ℝ) : ℂ)) =
      ∑ g ∈ r.divisors, (star (χ (g : ZMod q)) / (g : ℂ)) *
        ∑ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m (r / g)),
          star (χ (m : ZMod q)) *
            ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / ((r / g : ℕ) : ℝ)) / (m : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h => Nat.gcd h r)
      (fun h _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right h r, by omega⟩)]
    refine Finset.sum_congr rfl fun g hg => ?_
    rcases Nat.mem_divisors.mp hg with ⟨hdvd, _⟩
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hdvd (by omega)
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun h => h / g) ?_ ?_ ?_ ?_
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hh_Icc, hgcd⟩
      rcases Finset.mem_Icc.mp hh_Icc with ⟨hh1, hhH⟩
      have hgh : g ∣ h := hgcd ▸ Nat.gcd_dvd_left h r
      have hpos_m : 1 ≤ h / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgh) hg_pos
      have hle_m : h / g ≤ H / g := Nat.div_le_div_right hhH
      have hcop_m : Nat.Coprime (h / g) (r / g) := by
        have := Nat.coprime_div_gcd_div_gcd (m := h) (n := r) (by rw [hgcd]; exact hg_pos)
        rwa [hgcd] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos_m, hle_m⟩, hcop_m⟩
    · intro h₁ hh₁ h₂ hh₂ heq
      rcases Finset.mem_filter.mp hh₁ with ⟨_, hgcd₁⟩
      rcases Finset.mem_filter.mp hh₂ with ⟨_, hgcd₂⟩
      have hd₁ : g ∣ h₁ := hgcd₁ ▸ Nat.gcd_dvd_left h₁ r
      have hd₂ : g ∣ h₂ := hgcd₂ ▸ Nat.gcd_dvd_left h₂ r
      dsimp only at heq
      calc
        h₁ = g * (h₁ / g) := (Nat.mul_div_cancel' hd₁).symm
        _ = g * (h₂ / g) := by rw [heq]
        _ = h₂ := Nat.mul_div_cancel' hd₂
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_Icc, hcop_m⟩
      rcases Finset.mem_Icc.mp hm_Icc with ⟨hm1, hmH⟩
      refine ⟨g * m, ?_, Nat.mul_div_cancel_left m hg_pos⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos hm1, ?_⟩, ?_⟩
      · calc
          g * m ≤ g * (H / g) := Nat.mul_le_mul_left g hmH
          _ ≤ H := Nat.mul_div_le H g
      · conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
        rw [Nat.gcd_mul_left, hcop_m.gcd_eq_one, mul_one]
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨_, hgcd⟩
      have hgh : g ∣ h := hgcd ▸ Nat.gcd_dvd_left h r
      have hh_eq : h = g * (h / g) := (Nat.mul_div_cancel' hgh).symm
      have hr_eq : r = g * (r / g) := (Nat.mul_div_cancel' hdvd).symm
      have harg : 2 * Real.pi * (h : ℝ) * (a : ℝ) / (r : ℝ) =
          2 * Real.pi * ((h / g : ℕ) : ℝ) * (a : ℝ) / ((r / g : ℕ) : ℝ) := by
        conv_lhs => rw [hh_eq, hr_eq]
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        push_cast; field_simp [hg_ne]
      rw [harg]
      have hχ_mul : χ (h : ZMod q) = χ (g : ZMod q) * χ ((h / g : ℕ) : ZMod q) := by
        conv_lhs => rw [hh_eq]
        rw [Nat.cast_mul, map_mul]
      have hh_mul : (h : ℂ) = (g : ℂ) * ((h / g : ℕ) : ℂ) := by
        conv_lhs => rw [hh_eq]
        rw [Nat.cast_mul]
      rw [hχ_mul, star_mul', Complex.ofReal_div, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_natCast, hh_mul]
      ring
  have hinner_bound : ∀ g ∈ r.divisors,
      ‖∑ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m (r / g)),
        star (χ (m : ZMod q)) *
          ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / ((r / g : ℕ) : ℝ)) / (m : ℝ) : ℝ) : ℂ)‖ ≤
      Real.exp 27 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
        (r : ℝ) ^ ((11 : ℝ) / 18) := by
    intro g hg
    rcases Nat.mem_divisors.mp hg with ⟨hdvd, _⟩
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hdvd (by omega)
    let r' : ℕ := r / g
    have hr'_pos : 0 < r' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hg_pos
    have hr'_le_r : r' ≤ r := Nat.div_le_self r g
    have : NeZero r' := ⟨hr'_pos.ne'⟩
    by_cases hr'2 : r' ≤ 2
    · have hzero : ∀ m : ℕ, Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) = 0 := by
        intro m
        have hcase : r' = 1 ∨ r' = 2 := by omega
        rcases hcase with h1 | h2
        · rw [h1, Nat.cast_one, div_one]
          have : 2 * Real.pi * (m : ℝ) * (a : ℝ) = ((2 * (m : ℤ) * a : ℤ) : ℝ) * Real.pi := by
            push_cast; ring
          rw [this]; exact Real.sin_int_mul_pi _
        · rw [h2, Nat.cast_ofNat]
          have : 2 * Real.pi * (m : ℝ) * (a : ℝ) / 2 = (((m : ℤ) * a : ℤ) : ℝ) * Real.pi := by
            push_cast; ring
          rw [this]; exact Real.sin_int_mul_pi _
      change ‖∑ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m r'),
        star (χ (m : ZMod q)) *
          ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) / (m : ℝ) : ℝ) : ℂ)‖ ≤ _
      simp only [hzero, zero_div, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, norm_zero]
      positivity
    · push Not at hr'2
      have hcop' : Nat.Coprime a.natAbs r' := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdvd)
      by_cases hsmall : H / g < 8
      · have hle8 : ‖∑ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m r'),
            star (χ (m : ZMod q)) *
              ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) / (m : ℝ) : ℝ) : ℂ)‖ ≤ 8 := by
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m r'),
                ‖star (χ (m : ZMod q)) *
                  ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) / (m : ℝ) : ℝ) : ℂ)‖
              ≤ ∑ _m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m r'), (1 : ℝ) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
                  exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
                have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
                rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_div,
                  abs_of_pos hm_pos]
                have h1 : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
                have h2 : |Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ))| / (m : ℝ) ≤ 1 := by
                  rw [div_le_one hm_pos]
                  exact (Real.abs_sin_le_one _).trans hm1
                calc
                  ‖χ (m : ZMod q)‖ *
                      (|Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ))| / (m : ℝ))
                    ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
                  _ = 1 := one_mul 1
            _ ≤ ((Finset.Icc 1 (H / g)).card : ℝ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast Finset.card_filter_le _ _
            _ ≤ 8 := by
                rw [Nat.card_Icc]; exact_mod_cast (by omega : H / g + 1 - 1 ≤ 8)
        have hbig : (8 : ℝ) ≤ Real.exp 27 * (Real.log x) ^ ((8 : ℝ) / 9) *
            (Real.log (Real.log x) + 2) * (r : ℝ) ^ ((11 : ℝ) / 18) := by
          have h1 : (1 : ℝ) ≤ (Real.log x) ^ ((8 : ℝ) / 9) := Real.one_le_rpow (by linarith) (by norm_num)
          have h2 : (2 : ℝ) ≤ Real.log (Real.log x) + 2 := by linarith
          have h3 : (1 : ℝ) ≤ (r : ℝ) ^ ((11 : ℝ) / 18) := Real.one_le_rpow (by exact_mod_cast hr) (by norm_num)
          have h4 : (28 : ℝ) ≤ Real.exp 27 := by linarith [Real.add_one_le_exp (27 : ℝ)]
          have h12 : (2 : ℝ) ≤ (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) := by nlinarith
          have h123 : (2 : ℝ) ≤ (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
              (r : ℝ) ^ ((11 : ℝ) / 18) := by nlinarith
          nlinarith
        exact hle8.trans hbig
      · push Not at hsmall
        let x' : ℝ := ((H / g : ℕ) : ℝ)
        have hx'_ge : Real.exp 2 ≤ x' := by
          have he2 : Real.exp 2 ≤ 8 := by
            have h1 : Real.exp 1 ≤ 2.72 := (Real.exp_one_lt_d9.trans (by norm_num)).le
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            nlinarith [Real.exp_pos 1]
          have h8 : (8 : ℝ) ≤ x' := by dsimp [x']; exact_mod_cast hsmall
          linarith
        have hx'_le_x : x' ≤ x := by
          have h1 : H / g ≤ H := Nat.div_le_self H g
          exact (by dsimp [x']; exact_mod_cast h1 : x' ≤ (H : ℝ)).trans hH_le_x
        have hfloor_x' : ⌊x'⌋₊ = H / g := Nat.floor_natCast (H / g)
        -- Expand `sin` via odd characters mod `r'` and extend sum over all `m ∈ Icc 1 (H / g)`.
        let odds : Finset (DirichletCharacter ℂ r') :=
          Finset.univ.filter (fun ψ : DirichletCharacter ℂ r' => ψ (-1) = -1)
        have hexpand : (∑ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m r'),
              star (χ (m : ZMod q)) *
                ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) / (m : ℝ) : ℝ) : ℂ)) =
            (1 / (Complex.I * (r'.totient : ℂ))) *
              ∑ ψ ∈ odds,
                (∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) *
                  ∑ m ∈ Finset.Icc 1 ⌊x'⌋₊,
                    (star (χ (m : ZMod q)) * ψ⁻¹ (m : ZMod r')) / (m : ℂ) := by
          have hstep1 : ∀ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m r'),
              star (χ (m : ZMod q)) *
                ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / (r' : ℝ)) / (m : ℝ) : ℝ) : ℂ) =
              (1 / (Complex.I * (r'.totient : ℂ))) *
                ∑ ψ ∈ odds,
                  (∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) *
                    ((star (χ (m : ZMod q)) * ψ⁻¹ (m : ZMod r')) / (m : ℂ)) := by
            intro m hm
            have hcop_m : Nat.Coprime m r' := (Finset.mem_filter.mp hm).2
            rw [Complex.ofReal_div, Complex.ofReal_natCast, sin_eq_odd_dirichlet_expansion a hcop_m]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ψ _ => by ring
          rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [← Finset.mul_sum, hfloor_x']
          congr 1
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs with hcop_m
          · rfl
          · have hnotu : ¬ IsUnit (m : ZMod r') := by
              rwa [ZMod.isUnit_iff_coprime]
            rw [MulChar.map_nonunit ψ⁻¹ hnotu, mul_zero, zero_div]
        rw [hexpand, norm_mul]
        have hpref : ‖(1 / (Complex.I * (r'.totient : ℂ)))‖ = 1 / (r'.totient : ℝ) := by
          rw [one_div, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, one_div]
        rw [hpref]
        have hlogx'_le : Real.log x' ≤ Real.log x :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 2) hx'_ge) hx'_le_x
        have hlogx'_ge2 : 2 ≤ Real.log x' :=
          (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 2) hx'_ge)).mpr hx'_ge
        have hterm_psi : ∀ ψ ∈ odds,
            ‖(∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) *
              ∑ m ∈ Finset.Icc 1 ⌊x'⌋₊,
                (star (χ (m : ZMod q)) * ψ⁻¹ (m : ZMod r')) / (m : ℂ)‖ ≤
            Real.sqrt (r' : ℝ) *
              (Real.exp 26 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
                (r' : ℝ) ^ ((1 : ℝ) / 9)) := by
          intro ψ hψ
          have hψ_odd : ψ (-1) = -1 := (Finset.mem_filter.mp hψ).2
          have hψinv_odd : ψ⁻¹ (-1) = -1 := by
            have hmul : ψ⁻¹ (-1) * ψ (-1) = 1 := by
              have : (ψ⁻¹ * ψ) (-1) = (1 : DirichletCharacter ℂ r') (-1) := by rw [inv_mul_cancel]
              rw [MulChar.one_apply isUnit_one.neg] at this
              exact this
            rw [hψ_odd] at hmul
            linear_combination -hmul
          rw [norm_mul]
          have hG := parseval_gauss_sum_le_sqrt ψ hcop'
          have hS := mellin_cubic_twist_sum_bound hq hχ3 hψinv_odd hx'_ge
          have hS_mono : Real.exp 26 * (Real.log x') ^ ((8 : ℝ) / 9) *
              (Real.log (Real.log x') + 2) * (r' : ℝ) ^ ((1 : ℝ) / 9) ≤
              Real.exp 26 * (Real.log x) ^ ((8 : ℝ) / 9) *
                (Real.log (Real.log x) + 2) * (r' : ℝ) ^ ((1 : ℝ) / 9) := by
            have h1 : (Real.log x') ^ ((8 : ℝ) / 9) ≤ (Real.log x) ^ ((8 : ℝ) / 9) :=
              Real.rpow_le_rpow (by linarith) hlogx'_le (by norm_num)
            have h2 : Real.log (Real.log x') ≤ Real.log (Real.log x) :=
              Real.log_le_log (by linarith) hlogx'_le
            have h3 : 0 ≤ Real.log (Real.log x') + 2 := by
              linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log x')]
            gcongr
          exact mul_le_mul hG (hS.trans hS_mono) (norm_nonneg _) (Real.sqrt_nonneg _)
        have hcard_odds : (odds.card : ℝ) ≤ (r'.totient : ℝ) := by
          have h1 : odds.card ≤ Fintype.card (DirichletCharacter ℂ r') := Finset.card_le_univ odds
          rw [← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r'] at h1
          exact_mod_cast h1
        have htot_pos : (0 : ℝ) < (r'.totient : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr hr'_pos)
        have hsqrt_pow : Real.sqrt (r' : ℝ) * (r' : ℝ) ^ ((1 : ℝ) / 9) = (r' : ℝ) ^ ((11 : ℝ) / 18) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr hr'_pos)]
          norm_num
        have hr'_rpow : (r' : ℝ) ^ ((11 : ℝ) / 18) ≤ (r : ℝ) ^ ((11 : ℝ) / 18) :=
          Real.rpow_le_rpow (Nat.cast_nonneg r') (by exact_mod_cast hr'_le_r) (by norm_num)
        have hexp26_27 : Real.exp 26 ≤ Real.exp 27 := Real.exp_le_exp.mpr (by norm_num)
        calc
          1 / (r'.totient : ℝ) *
              ‖∑ ψ ∈ odds, (∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) *
                ∑ m ∈ Finset.Icc 1 ⌊x'⌋₊, (star (χ (m : ZMod q)) * ψ⁻¹ (m : ZMod r')) / (m : ℂ)‖
            ≤ 1 / (r'.totient : ℝ) *
                ∑ ψ ∈ odds, ‖(∑ c : ZMod r', ψ c * ZMod.stdAddChar ((a : ZMod r') * c)) *
                  ∑ m ∈ Finset.Icc 1 ⌊x'⌋₊, (star (χ (m : ZMod q)) * ψ⁻¹ (m : ZMod r')) / (m : ℂ)‖ := by
                gcongr; exact norm_sum_le _ _
          _ ≤ 1 / (r'.totient : ℝ) *
                ∑ _ψ ∈ odds, (Real.sqrt (r' : ℝ) *
                  (Real.exp 26 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
                    (r' : ℝ) ^ ((1 : ℝ) / 9))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_psi) (by positivity)
          _ = (odds.card : ℝ) / (r'.totient : ℝ) *
                (Real.exp 26 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
                  (Real.sqrt (r' : ℝ) * (r' : ℝ) ^ ((1 : ℝ) / 9))) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 * (Real.exp 27 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
                (r : ℝ) ^ ((11 : ℝ) / 18)) := by
                rw [hsqrt_pow]
                have hfrac : (odds.card : ℝ) / (r'.totient : ℝ) ≤ 1 :=
                  (div_le_one htot_pos).mpr hcard_odds
                gcongr
          _ = Real.exp 27 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
                (r : ℝ) ^ ((11 : ℝ) / 18) := one_mul _
  have hdiv_sum : ∑ g ∈ r.divisors, (1 : ℝ) / (g : ℝ) ≤ Real.log (r : ℝ) + 1 := by
    have hsub : r.divisors ⊆ Finset.Icc 1 r := by
      intro g hg
      rcases Nat.mem_divisors.mp hg with ⟨hdvd, _⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (by omega), Nat.le_of_dvd (by omega) hdvd⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_Icc_le_log_add_one r hr)
  rw [hfiber]
  calc
    ‖∑ g ∈ r.divisors, (star (χ (g : ZMod q)) / (g : ℂ)) *
        ∑ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m (r / g)),
          star (χ (m : ZMod q)) *
            ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / ((r / g : ℕ) : ℝ)) / (m : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ g ∈ r.divisors, ‖(star (χ (g : ZMod q)) / (g : ℂ)) *
          ∑ m ∈ (Finset.Icc 1 (H / g)).filter (fun m => Nat.Coprime m (r / g)),
            star (χ (m : ZMod q)) *
              ((Real.sin (2 * Real.pi * (m : ℝ) * (a : ℝ) / ((r / g : ℕ) : ℝ)) / (m : ℝ) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ g ∈ r.divisors, ((1 : ℝ) / (g : ℝ)) *
          (Real.exp 27 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
            (r : ℝ) ^ ((11 : ℝ) / 18)) := by
        refine Finset.sum_le_sum fun g hg => ?_
        rw [norm_mul, norm_div, norm_star, Complex.norm_natCast]
        have h1 : ‖χ (g : ZMod q)‖ / (g : ℝ) ≤ 1 / (g : ℝ) := by
          gcongr; exact DirichletCharacter.norm_le_one χ _
        exact mul_le_mul h1 (hinner_bound g hg) (norm_nonneg _) (by positivity)
    _ = (Real.exp 27 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
          (r : ℝ) ^ ((11 : ℝ) / 18)) * ∑ g ∈ r.divisors, (1 : ℝ) / (g : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
    _ ≤ Real.exp 27 * (Real.log x) ^ ((8 : ℝ) / 9) * (Real.log (Real.log x) + 2) *
          (r : ℝ) ^ ((11 : ℝ) / 18) * (Real.log (r : ℝ) + 1) := by
        gcongr

end GaussSumAndMajorArc

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
