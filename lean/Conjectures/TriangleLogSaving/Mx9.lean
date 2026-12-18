import Mathlib

namespace Conjectures.TriangleLogSaving.Mx9Aux

open MeasureTheory Filter Topology
open scoped Classical

private noncomputable def ee (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

private lemma integrable_exp_neg_abs (L : ℝ) (hL : 0 < L) :
    Integrable (fun ξ : ℝ => Real.exp (-L * |ξ|)) volume := by
  have hpos : IntegrableOn (fun ξ : ℝ => Real.exp (-L * |ξ|)) (Set.Ioi (0 : ℝ)) volume := by
    have h := integrableOn_exp_mul_Ioi (by linarith : -L < 0) 0
    refine h.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hξ
    rw [abs_of_pos hξ]
  have hneg : IntegrableOn (fun ξ : ℝ => Real.exp (-L * |ξ|)) (Set.Iic (0 : ℝ)) volume := by
    have h := integrableOn_exp_mul_Iic (by linarith : 0 < L) 0
    refine h.congr_fun (fun ξ hξ => ?_) measurableSet_Iic
    rw [Set.mem_Iic] at hξ
    rw [abs_of_nonpos hξ]
    ring_nf
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma integrable_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integral_exp_neg_mul_cos (L d : ℝ) (hL : 0 < L) :
    (∫ ξ : ℝ, Real.exp (-L * |ξ|) * Real.cos (ξ * d)) = 2 * L / (L ^ 2 + d ^ 2) := by
  have hden : L ^ 2 + d ^ 2 ≠ 0 := by positivity
  have hint_Ioi : (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-L * ξ) * Real.cos (ξ * d)) =
      L / (L ^ 2 + d ^ 2) := by
    let F : ℝ → ℝ := fun ξ =>
      Real.exp (-L * ξ) * (-L * Real.cos (ξ * d) + d * Real.sin (ξ * d)) / (L ^ 2 + d ^ 2)
    have hderiv : ∀ ξ : ℝ, HasDerivAt F (Real.exp (-L * ξ) * Real.cos (ξ * d)) ξ := by
      intro ξ
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-L * x)) (Real.exp (-L * ξ) * (-L)) ξ := by
        have := ((hasDerivAt_id ξ).const_mul (-L)).exp
        simpa [mul_one] using this
      have h2 : HasDerivAt (fun x : ℝ => Real.cos (x * d)) (-Real.sin (ξ * d) * d) ξ := by
        have := ((hasDerivAt_id ξ).mul_const d).cos
        simpa [one_mul] using this
      have h3 : HasDerivAt (fun x : ℝ => Real.sin (x * d)) (Real.cos (ξ * d) * d) ξ := by
        have := ((hasDerivAt_id ξ).mul_const d).sin
        simpa [one_mul] using this
      have h4 := (h2.const_mul (-L)).add (h3.const_mul d)
      have h5 := (h1.mul h4).div_const (L ^ 2 + d ^ 2)
      convert h5 using 1
      dsimp only [Pi.add_apply, Pi.mul_apply]
      field_simp [hden]
      ring
    have hF0 : F 0 = -L / (L ^ 2 + d ^ 2) := by
      simp [F]
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have hexp : Tendsto (fun ξ : ℝ => Real.exp (-L * ξ)) atTop (𝓝 0) := by
        have hmul : Tendsto (fun ξ : ℝ => -L * ξ) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        exact Real.tendsto_exp_atBot.comp hmul
      have hbd : ∀ ξ : ℝ, |F ξ| ≤ Real.exp (-L * ξ) * ((|L| + |d|) / (L ^ 2 + d ^ 2)) := by
        intro ξ
        simp only [F]
        rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < L ^ 2 + d ^ 2)]
        have htrig : |-L * Real.cos (ξ * d) + d * Real.sin (ξ * d)| ≤ |L| + |d| := by
          calc
            |-L * Real.cos (ξ * d) + d * Real.sin (ξ * d)|
                ≤ |-L * Real.cos (ξ * d)| + |d * Real.sin (ξ * d)| := abs_add_le _ _
            _ = |L| * |Real.cos (ξ * d)| + |d| * |Real.sin (ξ * d)| := by
                rw [abs_mul, abs_neg, abs_mul]
            _ ≤ |L| * 1 + |d| * 1 := by
                gcongr
                · exact Real.abs_cos_le_one _
                · exact Real.abs_sin_le_one _
            _ = |L| + |d| := by ring
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right htrig (by positivity)) (Real.exp_pos _).le
      have hlim_bd : Tendsto (fun ξ : ℝ => Real.exp (-L * ξ) * ((|L| + |d|) / (L ^ 2 + d ^ 2)))
          atTop (𝓝 0) := by
        simpa using hexp.mul_const ((|L| + |d|) / (L ^ 2 + d ^ 2))
      exact squeeze_zero_norm' (Filter.Eventually.of_forall hbd) hlim_bd
    have hint_on : IntegrableOn (fun ξ : ℝ => Real.exp (-L * ξ) * Real.cos (ξ * d))
        (Set.Ioi (0 : ℝ)) volume := by
      have h0 := integrableOn_exp_mul_Ioi (by linarith : -L < 0) 0
      refine h0.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun ξ _ => hderiv ξ) hint_on hF_lim
    rw [hftc, hF0]
    ring
  have hint_all : Integrable (fun ξ : ℝ => Real.exp (-L * |ξ|) * Real.cos (ξ * d)) volume := by
    have hexp := integrable_exp_neg_abs L hL
    refine hexp.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have heven : (∫ ξ : ℝ, Real.exp (-L * |ξ|) * Real.cos (ξ * d)) =
      2 * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-L * ξ) * Real.cos (ξ * d) := by
    have h1 : (∫ ξ : ℝ, Real.exp (-L * |ξ|) * Real.cos (ξ * d)) =
        (∫ ξ in Set.Iic (0 : ℝ), Real.exp (-L * |ξ|) * Real.cos (ξ * d)) +
        (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-L * |ξ|) * Real.cos (ξ * d)) := by
      have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := Set.compl_Iic
      rw [← hcompl]
      exact (MeasureTheory.integral_add_compl measurableSet_Iic hint_all).symm
    have hpos_eq : (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-L * |ξ|) * Real.cos (ξ * d)) =
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-L * ξ) * Real.cos (ξ * d) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro ξ hξ
      rw [Set.mem_Ioi] at hξ
      dsimp only
      rw [abs_of_pos hξ]
    have hneg_eq : (∫ ξ in Set.Iic (0 : ℝ), Real.exp (-L * |ξ|) * Real.cos (ξ * d)) =
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-L * ξ) * Real.cos (ξ * d) := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_neg_eq_self (fun ξ => (Set.Iio (0 : ℝ)).indicator
          (fun t => Real.exp (-L * |t|) * Real.cos (t * d)) ξ) volume]
      have hind : (fun ξ : ℝ => (Set.Iio (0 : ℝ)).indicator
            (fun t => Real.exp (-L * |t|) * Real.cos (t * d)) (-ξ)) =
          (Set.Ioi (0 : ℝ)).indicator (fun ξ => Real.exp (-L * ξ) * Real.cos (ξ * d)) := by
        funext ξ
        by_cases hξ : 0 < ξ
        · have h1 : -ξ ∈ Set.Iio (0 : ℝ) := by rw [Set.mem_Iio]; linarith
          have h2 : ξ ∈ Set.Ioi (0 : ℝ) := hξ
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, abs_neg, abs_of_pos hξ,
            show -ξ * d = -(ξ * d) by ring, Real.cos_neg]
        · have h1 : -ξ ∉ Set.Iio (0 : ℝ) := by rw [Set.mem_Iio]; linarith
          have h2 : ξ ∉ Set.Ioi (0 : ℝ) := hξ
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [h1, hpos_eq, hneg_eq]
    ring
  rw [heven, hint_Ioi]
  ring

private lemma W_integral_rep (L d : ℝ) (hL : 0 < L) :
    Real.cos (4 * Real.pi * d) / (1 + (d / L) ^ 2) =
      (L / 4) * ∫ ξ : ℝ,
        (Real.exp (-L * |ξ - 4 * Real.pi|) + Real.exp (-L * |ξ + 4 * Real.pi|)) *
          Real.cos (ξ * d) := by
  have hint_shift : ∀ c : ℝ,
      (∫ ξ : ℝ, Real.exp (-L * |ξ - c|) * Real.cos (ξ * d)) =
        Real.cos (c * d) * (2 * L / (L ^ 2 + d ^ 2)) := by
    intro c
    have htrans := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun ξ : ℝ => Real.exp (-L * |ξ|) * Real.cos ((ξ + c) * d)) c
    have hfun : (fun ξ : ℝ => Real.exp (-L * |ξ - c|) * Real.cos (ξ * d)) =
        (fun ξ : ℝ => Real.exp (-L * |ξ - c|) * Real.cos (((ξ - c) + c) * d)) := by
      funext ξ; simp
    rw [hfun, htrans]
    have hcos_add : (fun ξ : ℝ => Real.exp (-L * |ξ|) * Real.cos ((ξ + c) * d)) =
        (fun ξ : ℝ =>
          Real.cos (c * d) * (Real.exp (-L * |ξ|) * Real.cos (ξ * d)) -
          Real.sin (c * d) * (Real.exp (-L * |ξ|) * Real.sin (ξ * d))) := by
      funext ξ; rw [add_mul, Real.cos_add]; ring
    rw [hcos_add]
    have hexp := integrable_exp_neg_abs L hL
    have hint_c : Integrable (fun ξ : ℝ => Real.exp (-L * |ξ|) * Real.cos (ξ * d)) volume := by
      refine hexp.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hint_s : Integrable (fun ξ : ℝ => Real.exp (-L * |ξ|) * Real.sin (ξ * d)) volume := by
      refine hexp.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    rw [MeasureTheory.integral_sub (hint_c.const_mul _) (hint_s.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hodd : (∫ ξ : ℝ, Real.exp (-L * |ξ|) * Real.sin (ξ * d)) = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self
        (fun ξ : ℝ => Real.exp (-L * |ξ|) * Real.sin (ξ * d)) volume
      have hfun2 : (fun ξ : ℝ => Real.exp (-L * |-ξ|) * Real.sin (-ξ * d)) =
          (fun ξ : ℝ => -(Real.exp (-L * |ξ|) * Real.sin (ξ * d))) := by
        funext ξ; rw [abs_neg, show -ξ * d = -(ξ * d) by ring, Real.sin_neg]; ring
      rw [hfun2, MeasureTheory.integral_neg] at hneg
      linarith
    rw [hodd, mul_zero, sub_zero, integral_exp_neg_mul_cos L d hL]
  have hexp := integrable_exp_neg_abs L hL
  have hint_pos : Integrable (fun ξ : ℝ => Real.exp (-L * |ξ - 4 * Real.pi|) * Real.cos (ξ * d)) volume := by
    refine (hexp.comp_sub_right (4 * Real.pi)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hint_neg : Integrable (fun ξ : ℝ => Real.exp (-L * |ξ + 4 * Real.pi|) * Real.cos (ξ * d)) volume := by
    refine (hexp.comp_add_right (4 * Real.pi)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplit : (fun ξ : ℝ =>
        (Real.exp (-L * |ξ - 4 * Real.pi|) + Real.exp (-L * |ξ + 4 * Real.pi|)) * Real.cos (ξ * d)) =
      fun ξ : ℝ =>
        Real.exp (-L * |ξ - 4 * Real.pi|) * Real.cos (ξ * d) +
        Real.exp (-L * |ξ + 4 * Real.pi|) * Real.cos (ξ * d) := by
    funext ξ; ring
  rw [hsplit, MeasureTheory.integral_add hint_pos hint_neg]
  have h1 := hint_shift (4 * Real.pi)
  have h2 : (∫ ξ : ℝ, Real.exp (-L * |ξ + 4 * Real.pi|) * Real.cos (ξ * d)) =
      Real.cos (4 * Real.pi * d) * (2 * L / (L ^ 2 + d ^ 2)) := by
    have heq : (fun ξ : ℝ => Real.exp (-L * |ξ + 4 * Real.pi|) * Real.cos (ξ * d)) =
        fun ξ : ℝ => Real.exp (-L * |ξ - (-(4 * Real.pi))|) * Real.cos (ξ * d) := by
      funext ξ; ring_nf
    rw [heq, hint_shift (-(4 * Real.pi)), neg_mul, Real.cos_neg]
  rw [h1, h2]
  have hden1 : 1 + (d / L) ^ 2 ≠ 0 := by positivity
  have hden2 : L ^ 2 + d ^ 2 ≠ 0 := by positivity
  field_simp [hL.ne', hden1, hden2]
  ring

private lemma norm_sq_sum_ee {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    ‖∑ i ∈ s, ee (y i)‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, Real.cos (y i - y j) := by
  have hre : ‖∑ i ∈ s, ee (y i)‖ ^ 2 =
      ((∑ i ∈ s, ee (y i)) * star (∑ j ∈ s, ee (y j))).re := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, Complex.star_def, map_sum, Finset.sum_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hstar : (starRingEnd ℂ) (ee (y j)) = ee (-y j) := by
    simp only [ee, ← Complex.exp_conj]
    congr 1; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  rw [hstar]
  have hprod : ee (y i) * ee (-y j) = ee (y i - y j) := by
    simp only [ee, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hprod]
  simp only [ee]
  rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma sum_W_nonneg {ι : Type*} (s : Finset ι) (L : ℝ) (hL : 0 < L) (z : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, Real.cos (4 * Real.pi * (z i - z j)) / (1 + ((z i - z j) / L) ^ 2) := by
  set Kρ : ℝ → ℝ := fun ξ => Real.exp (-L * |ξ - 4 * Real.pi|) + Real.exp (-L * |ξ + 4 * Real.pi|)
  have hKρ_pos : ∀ ξ, 0 < Kρ ξ := fun ξ => add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hKρ_int : Integrable Kρ volume :=
    ((integrable_exp_neg_abs L hL).comp_sub_right (4 * Real.pi)).add
      ((integrable_exp_neg_abs L hL).comp_add_right (4 * Real.pi))
  have hint_ij : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun ξ : ℝ => Kρ ξ * Real.cos (ξ * (z i - z j))) volume := by
    intro i _ j _
    refine hKρ_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hKρ_pos ξ)]
    exact mul_le_of_le_one_right (hKρ_pos ξ).le (Real.abs_cos_le_one _)
  have hrep : (∑ i ∈ s, ∑ j ∈ s,
        Real.cos (4 * Real.pi * (z i - z j)) / (1 + ((z i - z j) / L) ^ 2)) =
      (L / 4) * ∫ ξ : ℝ, Kρ ξ * ‖∑ i ∈ s, ee (ξ * z i)‖ ^ 2 := by
    have hnorm : (fun ξ : ℝ => Kρ ξ * ‖∑ i ∈ s, ee (ξ * z i)‖ ^ 2) =
        fun ξ : ℝ => ∑ i ∈ s, ∑ j ∈ s, Kρ ξ * Real.cos (ξ * (z i - z j)) := by
      funext ξ
      rw [norm_sq_sum_ee s (fun i => ξ * z i), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_sub]
    rw [hnorm, integral_finset_sum_real s _ (fun i hi =>
      integrable_finset_sum_real s _ (fun j hj => hint_ij i hi j hj)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [integral_finset_sum_real s _ (fun j hj => hint_ij i hi j hj), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => W_integral_rep L (z i - z j) hL)
  rw [hrep]
  refine mul_nonneg (by positivity) ?_
  exact MeasureTheory.integral_nonneg (fun ξ => mul_nonneg (hKρ_pos ξ).le (sq_nonneg _))

private lemma two_lt_log_of_ge16 (M : ℕ) (hM : 16 ≤ M) : (2 : ℝ) < Real.log (M : ℝ) := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (M : ℝ) := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.exp_pos 1]
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) hexp2

private lemma cut_bounds (M : ℕ) (hM : 16 ≤ M) :
    4 ≤ ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊ ∧
    3 ≤ M - ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊ := by
  set cut := ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog_gt2 : (2 : ℝ) < Real.log (M : ℝ) := two_lt_log_of_ge16 M hM
  have hsqrt_pos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  constructor
  · have hlog_lt : Real.log (M : ℝ) < ((M : ℝ) / 4) ^ 2 := by
      have h1 : Real.log (M : ℝ) ≤ (M : ℝ) - 1 := Real.log_le_sub_one_of_pos hM_pos
      nlinarith
    have hsqrt_lt : Real.sqrt (Real.log (M : ℝ)) < (M : ℝ) / 4 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hlog_lt
    have hge4 : (4 : ℝ) ≤ (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
      rw [le_div_iff₀ hsqrt_pos]
      linarith
    exact Nat.le_floor hge4
  · have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt (Real.log (M : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hle : (cut : ℝ) ≤ (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := Nat.floor_le (by positivity)
    have hlt : (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) < (M : ℝ) / (7 / 5) :=
      div_lt_div_of_pos_left hM_pos (by norm_num) hsqrt_gt
    have hcut_r : (cut : ℝ) < 5 * (M : ℝ) / 7 := by linarith
    have hcut_nat : 7 * cut < 5 * M := by
      have : (7 * cut : ℝ) < (5 * M : ℝ) := by linarith
      exact_mod_cast this
    omega

private lemma tendsto_cut_div_self :
    Tendsto (fun M : ℕ => (⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊ : ℝ) / (M : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun M : ℕ => Real.sqrt (Real.log (M : ℝ))) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => by
      rcases (Filter.tendsto_atTop_atTop.mp hlog) (max 0 b ^ 2) with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have h1 : max 0 b ^ 2 ≤ Real.log (n : ℝ) := hN n hn
      have h2 : max 0 b ≤ Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.le_sqrt (le_max_left _ _) (le_trans (sq_nonneg _) h1)]
        exact h1
      exact le_trans (le_max_right _ _) h2
  have hinv : Tendsto (fun M : ℕ => (Real.sqrt (Real.log (M : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  refine squeeze_zero' ?_ ?_ hinv
  · exact Filter.Eventually.of_forall fun M => by positivity
  · filter_upwards [Filter.eventually_ge_atTop 16] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlog_pos : 0 < Real.log (M : ℝ) := lt_trans (by norm_num) (two_lt_log_of_ge16 M hM)
    have hfl : (⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊ : ℝ) ≤
        (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hM_pos]
    calc
      (⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊ : ℝ)
          ≤ (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := hfl
      _ = (Real.sqrt (Real.log (M : ℝ)))⁻¹ * (M : ℝ) := by ring

private lemma tendsto_cut_atTop :
    Tendsto (fun M : ℕ => ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨max 16 (16 * (B + 1) ^ 2), fun M hM => ?_⟩
  have hM16 : 16 ≤ M := le_trans (le_max_left _ _) hM
  have hMB : 16 * (B + 1) ^ 2 ≤ M := le_trans (le_max_right _ _) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog_pos : 0 < Real.log (M : ℝ) := lt_trans (by norm_num) (two_lt_log_of_ge16 M hM16)
  have hlog_le : Real.log (M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
    have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.sqrt (M : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM_pos)
    have h2 : Real.log (M : ℝ) = 2 * Real.log (Real.sqrt (M : ℝ)) := by
      rw [Real.log_sqrt hM_pos.le]; ring
    linarith
  have hsqrt_le : Real.sqrt (Real.log (M : ℝ)) ≤ 2 * Real.sqrt (M : ℝ) := by
    have h1 : Real.log (M : ℝ) ≤ (2 * Real.sqrt (M : ℝ)) ^ 2 := by
      have hrt : 1 ≤ Real.sqrt (M : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hM_pos.le]
        have : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
        linarith
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  have hdiv_ge : Real.sqrt (M : ℝ) / 2 ≤ (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr hlog_pos)]
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    have hrt : Real.sqrt (Real.log (M : ℝ)) ≤ 2 * Real.sqrt (M : ℝ) := hsqrt_le
    -- Actually need sqrt(M) / 2 * sqrt(log M) <= M, i.e. sqrt(log M) <= 2 * sqrt(M), true!
    nlinarith [Real.sqrt_nonneg (M : ℝ)]
  have hB_le : (B : ℝ) ≤ Real.sqrt (M : ℝ) / 2 := by
    have hMB_r : (16 * (B + 1) ^ 2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMB
    have h1 : (2 * (B : ℝ)) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (by positivity) hM_pos.le]
      nlinarith [Nat.cast_nonneg (α := ℝ) B]
    linarith
  exact Nat.le_floor (le_trans hB_le hdiv_ge)

private lemma tendsto_sub_cut_atTop :
    Tendsto (fun M : ℕ => M - ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨max 16 (7 * B), fun M hM => ?_⟩
  have hM16 : 16 ≤ M := le_trans (le_max_left _ _) hM
  have hMB : 7 * B ≤ M := le_trans (le_max_right _ _) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog_gt2 : (2 : ℝ) < Real.log (M : ℝ) := two_lt_log_of_ge16 M hM16
  have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt (Real.log (M : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hle : (⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊ : ℝ) ≤
      (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := Nat.floor_le (by positivity)
  have hlt : (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) < (M : ℝ) / (7 / 5) :=
    div_lt_div_of_pos_left hM_pos (by norm_num) hsqrt_gt
  have hcut_nat : 7 * ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊ < 5 * M := by
    have : (7 * ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊ : ℝ) < (5 * M : ℝ) := by linarith
    exact_mod_cast this
  omega

private lemma log_le_four_rpow_quarter (M : ℕ) (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hrt1 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hrt2 : 0 < Real.sqrt (Real.sqrt (M : ℝ)) := Real.sqrt_pos.mpr hrt1
  have h1 : Real.log (Real.sqrt (Real.sqrt (M : ℝ))) ≤ Real.sqrt (Real.sqrt (M : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos hrt2
  have h2 : Real.log (M : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (M : ℝ))) := by
    rw [Real.log_sqrt hrt1.le, Real.log_sqrt hM_pos.le]; ring
  linarith

private lemma part3_lower (x : (M : ℕ) → Fin M → ℝ)
    (hx_pts : ∀ M ≥ 3, Function.Injective (x M) ∧ ∀ i : Fin M, 0 ≤ x M i ∧ x M i ≤ (M : ℝ)) :
    let cut := fun M : ℕ => ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊
    let y := fun (M : ℕ) (i : Fin M) =>
      if hi : i.val < M - cut M then x (M - cut M) ⟨i.val, hi⟩
      else (M : ℝ) - ((M - 1 - i.val : ℕ) : ℝ) / 2
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ M ≥ M₀,
      c * Real.sqrt (Real.log (M : ℝ)) ≤
        (∑ i : Fin M, ∑ j : Fin M,
          Real.cos (4 * Real.pi * (y M i - y M j)) / (1 + ((y M i - y M j) / Real.log (M : ℝ)) ^ 2)) / (M : ℝ) := by
  intro cut y
  have hsep : ∀ M : ℕ, 16 ≤ M →
      ∀ (i j : Fin M), i.val < M - cut M → M - cut M ≤ j.val →
        ((cut M : ℝ) + 1) / 2 ≤ y M j - y M i := by
    intro M hM i j hi hj
    have hcb : 4 ≤ cut M ∧ 3 ≤ M - cut M := cut_bounds M hM
    have hxi : y M i ≤ ((M - cut M : ℕ) : ℝ) := by
      simp only [y, dif_pos hi]
      exact ((hx_pts (M - cut M) hcb.2).2 ⟨i.val, hi⟩).2
    have hxj : (M : ℝ) - ((cut M - 1 : ℕ) : ℝ) / 2 ≤ y M j := by
      have hnot : ¬ j.val < M - cut M := by omega
      simp only [y, dif_neg hnot]
      have hle : M - 1 - j.val ≤ cut M - 1 := by omega
      have hle_r : ((M - 1 - j.val : ℕ) : ℝ) ≤ ((cut M - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hcast1 : ((M - cut M : ℕ) : ℝ) = (M : ℝ) - (cut M : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((cut M - 1 : ℕ) : ℝ) = (cut M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  refine ⟨1 / 8, by norm_num, ?_⟩
  have hev : ∀ᶠ M : ℕ in atTop,
      16 ≤ M ∧
      (M : ℝ) / (2 * Real.sqrt (Real.log (M : ℝ))) ≤ (cut M : ℝ) ∧
      2 * ⌊2 * Real.log (M : ℝ)⌋₊ ≤ cut M ∧
      8 * (Real.log (M : ℝ)) ^ 2 / (cut M : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (Real.log (M : ℝ)) := by
    -- Prove each of the 4 eventually properties
    have hev1 : ∀ᶠ M : ℕ in atTop, 16 ≤ M := Filter.eventually_ge_atTop 16
    have hev2 : ∀ᶠ M : ℕ in atTop, (M : ℝ) / (2 * Real.sqrt (Real.log (M : ℝ))) ≤ (cut M : ℝ) := by
      have hcut2 : ∀ᶠ M : ℕ in atTop, 2 ≤ cut M :=
        (Filter.tendsto_atTop.mp tendsto_cut_atTop) 2
      filter_upwards [Filter.eventually_ge_atTop 16, hcut2] with M hM h2
      have hlt : (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) - 1 < (cut M : ℝ) := by
        have := Nat.lt_floor_add_one ((M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
        linarith
      have h2r : (2 : ℝ) ≤ (cut M : ℝ) := by exact_mod_cast h2
      have hdiv : (M : ℝ) / (2 * Real.sqrt (Real.log (M : ℝ))) =
          ((M : ℝ) / Real.sqrt (Real.log (M : ℝ))) / 2 := by ring
      rw [hdiv]
      linarith
    have hev3 : ∀ᶠ M : ℕ in atTop, 2 * ⌊2 * Real.log (M : ℝ)⌋₊ ≤ cut M := by
      filter_upwards [Filter.eventually_ge_atTop 10000, hev2] with M hM hcut_lo
      have hM16 : 16 ≤ M := by omega
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hlog_pos : 0 < Real.log (M : ℝ) := lt_trans (by norm_num) (two_lt_log_of_ge16 M hM16)
      have hlog_le := log_le_four_rpow_quarter M (by omega)
      set q : ℝ := Real.sqrt (Real.sqrt (M : ℝ))
      have hq_ge10 : 10 ≤ q := by
        have h1 : (100 : ℝ) ≤ Real.sqrt (M : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hM_pos.le]
          exact_mod_cast hM
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
        linarith
      have hq4 : q ^ 4 = (M : ℝ) := by
        have h1 : q * q = Real.sqrt (M : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
        have h2 : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
        calc q ^ 4 = (q * q) * (q * q) := by ring
          _ = (M : ℝ) := by rw [h1, h2]
      have hsqrt_log_le : Real.sqrt (Real.log (M : ℝ)) ≤ 2 * q := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have : 4 * q ≤ 4 * q ^ 2 := by nlinarith
        linarith
      have hfl_le : (2 * ⌊2 * Real.log (M : ℝ)⌋₊ : ℝ) ≤ 4 * Real.log (M : ℝ) := by
        have h1 : (⌊2 * Real.log (M : ℝ)⌋₊ : ℝ) ≤ 2 * Real.log (M : ℝ) := Nat.floor_le (by positivity)
        push_cast; linarith
      have hbound : 4 * Real.log (M : ℝ) ≤ (M : ℝ) / (2 * Real.sqrt (Real.log (M : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 4 * Real.log (M : ℝ) * (2 * Real.sqrt (Real.log (M : ℝ))) ≤
            (16 * q) * (4 * q) := by
          have ha : 4 * Real.log (M : ℝ) ≤ 16 * q := by linarith
          have hb : 2 * Real.sqrt (Real.log (M : ℝ)) ≤ 4 * q := by linarith
          exact mul_le_mul ha hb (by positivity) (by positivity)
        have h2 : (16 * q) * (4 * q) ≤ q ^ 4 := by
          have : 64 ≤ q ^ 2 := by nlinarith
          nlinarith [sq_nonneg q]
        linarith
      exact_mod_cast le_trans hfl_le (le_trans hbound hcut_lo)
    have hev4 : ∀ᶠ M : ℕ in atTop,
        8 * (Real.log (M : ℝ)) ^ 2 / (cut M : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (Real.log (M : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 100000000, hev2] with M hM hcut_lo
      have hM16 : 16 ≤ M := by omega
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hlog_pos : 0 < Real.log (M : ℝ) := lt_trans (by norm_num) (two_lt_log_of_ge16 M hM16)
      have hcut_pos : (0 : ℝ) < (cut M : ℝ) := by
        have hcb : 4 ≤ cut M ∧ 3 ≤ M - cut M := cut_bounds M hM16
        exact_mod_cast (by omega : 0 < cut M)
      have hlog_le := log_le_four_rpow_quarter M (by omega)
      set q : ℝ := Real.sqrt (Real.sqrt (M : ℝ))
      have hq_ge100 : 100 ≤ q := by
        have h1 : (10000 : ℝ) ≤ Real.sqrt (M : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hM_pos.le]
          exact_mod_cast hM
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
        linarith
      have hq4 : q ^ 4 = (M : ℝ) := by
        have h1 : q * q = Real.sqrt (M : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
        have h2 : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
        calc q ^ 4 = (q * q) * (q * q) := by ring
          _ = (M : ℝ) := by rw [h1, h2]
      have hstep1 : 8 * (Real.log (M : ℝ)) ^ 2 / (cut M : ℝ) ≤
          16 * (Real.log (M : ℝ)) ^ 2 * Real.sqrt (Real.log (M : ℝ)) / (M : ℝ) := by
        rw [div_le_div_iff₀ hcut_pos hM_pos]
        have h1 : (M : ℝ) ≤ 2 * Real.sqrt (Real.log (M : ℝ)) * (cut M : ℝ) := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (Real.log (M : ℝ)))).mp hcut_lo
          linarith
        have h2 : 8 * (Real.log (M : ℝ)) ^ 2 * (M : ℝ) ≤
            8 * (Real.log (M : ℝ)) ^ 2 * (2 * Real.sqrt (Real.log (M : ℝ)) * (cut M : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have hstep2 : 16 * (Real.log (M : ℝ)) ^ 2 * Real.sqrt (Real.log (M : ℝ)) / (M : ℝ) ≤
          (1 / 8 : ℝ) * Real.sqrt (Real.log (M : ℝ)) := by
        rw [div_le_iff₀ hM_pos]
        have hlog2 : 128 * (Real.log (M : ℝ)) ^ 2 ≤ (M : ℝ) := by
          have h1 : (Real.log (M : ℝ)) ^ 2 ≤ (4 * q) ^ 2 :=
            pow_le_pow_left₀ hlog_pos.le hlog_le 2
          have h2 : 128 * (4 * q) ^ 2 ≤ q ^ 4 := by
            have : 2048 ≤ q ^ 2 := by nlinarith
            nlinarith [sq_nonneg q]
          linarith
        nlinarith [Real.sqrt_nonneg (Real.log (M : ℝ))]
      exact le_trans hstep1 hstep2
    filter_upwards [hev1, hev2, hev3, hev4] with M h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases Filter.eventually_atTop.mp hev with ⟨M0, hM0⟩
  refine ⟨max 16 M0, le_max_left _ _, fun M hM => ?_⟩
  rcases hM0 M (le_trans (le_max_right _ _) hM) with ⟨hM16, hcut_lo, hK_le, hcross_small⟩
  have hcb : 4 ≤ cut M ∧ 3 ≤ M - cut M := cut_bounds M hM16
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set L : ℝ := Real.log (M : ℝ)
  have hL_pos : 0 < L := lt_trans (by norm_num) (two_lt_log_of_ge16 M hM16)
  set W : ℝ → ℝ := fun d => Real.cos (4 * Real.pi * d) / (1 + (d / L) ^ 2)
  set First : Finset (Fin M) := Finset.univ.filter (fun i => i.val < M - cut M)
  set Second : Finset (Fin M) := Finset.univ.filter (fun i => ¬ i.val < M - cut M)
  have hdisj : Disjoint First Second := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [First, Second, Finset.mem_filter] at hi1 hi2
    exact hi2.2 hi1.2
  have hunion : First ∪ Second = Finset.univ := by
    ext i
    simp only [First, Second, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  -- Decompose ∑_{i,j} W = ∑_{First,First} + ∑_{Second,Second} + 2 * ∑_{First,Second}
  have hdecomp : (∑ i : Fin M, ∑ j : Fin M, W (y M i - y M j)) =
      (∑ i ∈ First, ∑ j ∈ First, W (y M i - y M j)) +
      (∑ i ∈ Second, ∑ j ∈ Second, W (y M i - y M j)) +
      2 * (∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j)) := by
    have hsymm : (∑ i ∈ Second, ∑ j ∈ First, W (y M i - y M j)) =
        ∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [W]
      have h1 : 4 * Real.pi * (y M j - y M i) = -(4 * Real.pi * (y M i - y M j)) := by ring
      have h2 : ((y M j - y M i) / L) ^ 2 = ((y M i - y M j) / L) ^ 2 := by ring
      rw [h1, Real.cos_neg, h2]
    have hrow_split : ∀ i : Fin M,
        (∑ j : Fin M, W (y M i - y M j)) =
          (∑ j ∈ First, W (y M i - y M j)) + (∑ j ∈ Second, W (y M i - y M j)) := by
      intro i
      rw [← hunion, Finset.sum_union hdisj]
    calc
      (∑ i : Fin M, ∑ j : Fin M, W (y M i - y M j))
          = (∑ i ∈ First, ∑ j : Fin M, W (y M i - y M j)) +
            (∑ i ∈ Second, ∑ j : Fin M, W (y M i - y M j)) := by
              rw [← hunion, Finset.sum_union hdisj]
      _ = (∑ i ∈ First, ((∑ j ∈ First, W (y M i - y M j)) + (∑ j ∈ Second, W (y M i - y M j)))) +
          (∑ i ∈ Second, ((∑ j ∈ First, W (y M i - y M j)) + (∑ j ∈ Second, W (y M i - y M j)))) := by
            simp_rw [hrow_split]
      _ = (∑ i ∈ First, ∑ j ∈ First, W (y M i - y M j)) +
          (∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j)) +
          ((∑ i ∈ Second, ∑ j ∈ First, W (y M i - y M j)) +
           (∑ i ∈ Second, ∑ j ∈ Second, W (y M i - y M j))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i ∈ First, ∑ j ∈ First, W (y M i - y M j)) +
          (∑ i ∈ Second, ∑ j ∈ Second, W (y M i - y M j)) +
          2 * (∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j)) := by
            rw [hsymm]; ring
  -- 1) First × First ≥ 0
  have hFF_nn : 0 ≤ ∑ i ∈ First, ∑ j ∈ First, W (y M i - y M j) :=
    sum_W_nonneg First L hL_pos (y M)
  -- 2) Second × Second ≥ (cut M / 2) * L ≥ (1/4) * M * √L
  have hSS_ge : (1 / 4 : ℝ) * (M : ℝ) * Real.sqrt L ≤
      ∑ i ∈ Second, ∑ j ∈ Second, W (y M i - y M j) := by
    have hcos_sec : ∀ i ∈ Second, ∀ j ∈ Second, Real.cos (4 * Real.pi * (y M i - y M j)) = 1 := by
      intro i hi j hj
      simp only [Second, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      simp only [y, dif_neg hi, dif_neg hj]
      have hdiff : 4 * Real.pi * (((M : ℝ) - ((M - 1 - i.val : ℕ) : ℝ) / 2) -
          ((M : ℝ) - ((M - 1 - j.val : ℕ) : ℝ) / 2)) =
          ((((M - 1 - j.val : ℕ) : ℤ) - ((M - 1 - i.val : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [hdiff]
      exact Real.cos_int_mul_two_pi _
    have hW_sec_nn : ∀ i ∈ Second, ∀ j ∈ Second, 0 ≤ W (y M i - y M j) := by
      intro i hi j hj
      simp only [W, hcos_sec i hi j hj]
      positivity
    set K : ℕ := ⌊2 * L⌋₊
    set GoodI : Finset (Fin M) := Second.filter (fun i => i.val + K < M)
    have hrow_ge : ∀ i ∈ GoodI, L ≤ ∑ j ∈ Second, W (y M i - y M j) := by
      intro i hi
      simp only [GoodI, Second, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      set Sub : Finset (Fin M) := Second.filter (fun j => i.val ≤ j.val ∧ j.val ≤ i.val + K)
      have hsub_le : (∑ j ∈ Sub, W (y M i - y M j)) ≤ ∑ j ∈ Second, W (y M i - y M j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j hj _ => hW_sec_nn i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩) j hj)
      have hterm_ge : ∀ j ∈ Sub, (1 / 2 : ℝ) ≤ W (y M i - y M j) := by
        intro j hj
        simp only [Sub, Second, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hcos := hcos_sec i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩)
          j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩)
        simp only [W, hcos]
        have hdiff_abs : |y M i - y M j| ≤ L := by
          simp only [y, dif_neg hi.1, dif_neg hj.1]
          have hji : M - 1 - j.val ≤ M - 1 - i.val := by omega
          have hsub_n : (M - 1 - i.val) - (M - 1 - j.val) = j.val - i.val := by omega
          have hsub_eq : ((M : ℝ) - ((M - 1 - i.val : ℕ) : ℝ) / 2) -
              ((M : ℝ) - ((M - 1 - j.val : ℕ) : ℝ) / 2) = -(((j.val - i.val : ℕ) : ℝ) / 2) := by
            have h1 : ((M - 1 - i.val : ℕ) : ℝ) - ((M - 1 - j.val : ℕ) : ℝ) =
                ((j.val - i.val : ℕ) : ℝ) := by
              rw [← hsub_n, Nat.cast_sub hji]
            linarith
          rw [hsub_eq, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hleK : ((j.val - i.val : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : j.val - i.val ≤ K)
          have hK_le_2L : (K : ℝ) ≤ 2 * L := Nat.floor_le (by positivity)
          linarith
        have hsq_le : ((y M i - y M j) / L) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hL_pos, div_le_one hL_pos]
          exact hdiff_abs
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hSub_card : Sub.card = K + 1 := by
        have hbij : Sub.card = (Finset.range (K + 1)).card := by
          refine Finset.card_bij (fun j _ => j.val - i.val) ?_ ?_ ?_
          · intro j hj
            simp only [Sub, Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          · intro a ha b hb heq
            simp only [Sub, Finset.mem_filter] at ha hb
            exact Fin.ext (by omega)
          · intro d hd
            rw [Finset.mem_range] at hd
            refine ⟨⟨i.val + d, by omega⟩, ?_, by simp only; omega⟩
            simp only [Sub, Second, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        rw [hbij, Finset.card_range]
      have hsum_sub : L ≤ ∑ j ∈ Sub, W (y M i - y M j) := by
        calc
          L ≤ ((K + 1 : ℕ) : ℝ) * (1 / 2) := by
              have := Nat.lt_floor_add_one (2 * L)
              push_cast; linarith
          _ = ∑ _j ∈ Sub, (1 / 2 : ℝ) := by simp [hSub_card]
          _ ≤ ∑ j ∈ Sub, W (y M i - y M j) := Finset.sum_le_sum hterm_ge
      exact le_trans hsum_sub hsub_le
    have hGoodI_card : cut M - K ≤ GoodI.card := by
      have hbij : (Finset.Ico (M - cut M) (M - K)).card ≤ GoodI.card := by
        refine Finset.card_le_card_of_injOn (fun n => ⟨min n (M - 1), by omega⟩) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_Ico] at hn
          simp only [GoodI, Second, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmin : min n (M - 1) = n := min_eq_left (by omega)
          rw [hmin]
          omega
        · intro a ha b hb heq
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
          have hval := Fin.mk.inj heq
          have hma : min a (M - 1) = a := min_eq_left (by omega)
          have hmb : min b (M - 1) = b := min_eq_left (by omega)
          omega
      rw [Nat.card_Ico] at hbij
      have : M - K - (M - cut M) = cut M - K := by omega
      omega
    have hsum_good : ((cut M - K : ℕ) : ℝ) * L ≤ ∑ i ∈ Second, ∑ j ∈ Second, W (y M i - y M j) := by
      calc
        ((cut M - K : ℕ) : ℝ) * L ≤ (GoodI.card : ℝ) * L :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hGoodI_card) hL_pos.le
        _ = ∑ _i ∈ GoodI, L := by simp
        _ ≤ ∑ i ∈ GoodI, ∑ j ∈ Second, W (y M i - y M j) := Finset.sum_le_sum hrow_ge
        _ ≤ ∑ i ∈ Second, ∑ j ∈ Second, W (y M i - y M j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i hi _ => Finset.sum_nonneg (fun j hj => hW_sec_nn i hi j hj))
    have hhalf : (cut M : ℝ) / 2 ≤ ((cut M - K : ℕ) : ℝ) := by
      have : cut M ≤ 2 * (cut M - K) := by omega
      have h2 : (cut M : ℝ) ≤ 2 * ((cut M - K : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hfinal : (1 / 4 : ℝ) * (M : ℝ) * Real.sqrt L ≤ ((cut M - K : ℕ) : ℝ) * L := by
      have h1 : (M : ℝ) / (4 * Real.sqrt L) ≤ ((cut M - K : ℕ) : ℝ) := by
        have : (M : ℝ) / (4 * Real.sqrt L) = ((M : ℝ) / (2 * Real.sqrt L)) / 2 := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      have h3 : (M : ℝ) / (4 * Real.sqrt L) * L = (1 / 4 : ℝ) * (M : ℝ) * Real.sqrt L := by
        have hrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        field_simp [hrt_pos.ne']
        linarith
      linarith
    exact le_trans hfinal hsum_good
  -- 3) |2 * ∑_{First, Second} W| ≤ 8 * M * L^2 / cut M ≤ (1/8) * M * √L
  have hFS_bound : |2 * (∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j))| ≤
      (1 / 8 : ℝ) * (M : ℝ) * Real.sqrt L := by
    have hcut_pos : (0 : ℝ) < (cut M : ℝ) := by exact_mod_cast (by omega : 0 < cut M)
    have hterm : ∀ i ∈ First, ∀ j ∈ Second,
        |W (y M i - y M j)| ≤ 4 * L ^ 2 / (cut M : ℝ) ^ 2 := by
      intro i hi j hj
      simp only [First, Second, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hgap := hsep M hM16 i j hi (by omega)
      have hdist : (cut M : ℝ) / 2 ≤ |y M i - y M j| := by
        rw [abs_sub_comm]
        have := le_abs_self (y M j - y M i)
        linarith
      simp only [W]
      rw [abs_div, abs_of_pos (by positivity : 0 < 1 + ((y M i - y M j) / L) ^ 2)]
      have hnum : |Real.cos (4 * Real.pi * (y M i - y M j))| ≤ 1 := Real.abs_cos_le_one _
      have hden : ((cut M : ℝ) / (2 * L)) ^ 2 ≤ 1 + ((y M i - y M j) / L) ^ 2 := by
        have h1 : (cut M : ℝ) / (2 * L) ≤ |y M i - y M j| / L := by
          rw [div_le_div_iff₀ (by positivity) hL_pos]
          nlinarith [hL_pos]
        have h2 : ((cut M : ℝ) / (2 * L)) ^ 2 ≤ (|y M i - y M j| / L) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (|y M i - y M j| / L) ^ 2 = ((y M i - y M j) / L) ^ 2 := by
          rw [div_pow, sq_abs, div_pow]
        linarith
      calc
        |Real.cos (4 * Real.pi * (y M i - y M j))| / (1 + ((y M i - y M j) / L) ^ 2)
            ≤ 1 / ((cut M : ℝ) / (2 * L)) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
        _ = 4 * L ^ 2 / (cut M : ℝ) ^ 2 := by
              field_simp [hcut_pos.ne', hL_pos.ne']
              ring
    have hFirst_card : First.card ≤ M := by
      calc First.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = M := by simp
    have hSecond_card : Second.card ≤ cut M := by
      have hinj : Second.card ≤ (Finset.Ico (M - cut M) M).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin M => i.val) ?_ ?_
        · intro i hi
          simp only [Second, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico] at hi ⊢
          exact ⟨by omega, i.isLt⟩
        · intro a _ b _ heq; exact Fin.ext heq
      rw [Nat.card_Ico] at hinj
      omega
    have hsum_abs : |∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j)| ≤
        (M : ℝ) * (cut M : ℝ) * (4 * L ^ 2 / (cut M : ℝ) ^ 2) := by
      calc
        |∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j)|
            ≤ ∑ i ∈ First, |∑ j ∈ Second, W (y M i - y M j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ First, ∑ j ∈ Second, |W (y M i - y M j)| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i ∈ First, ∑ _j ∈ Second, (4 * L ^ 2 / (cut M : ℝ) ^ 2) :=
            Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hterm i hi j hj))
        _ = (First.card : ℝ) * (Second.card : ℝ) * (4 * L ^ 2 / (cut M : ℝ) ^ 2) := by
            simp [mul_assoc]
        _ ≤ (M : ℝ) * (cut M : ℝ) * (4 * L ^ 2 / (cut M : ℝ) ^ 2) := by
            gcongr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j)|
          ≤ 2 * ((M : ℝ) * (cut M : ℝ) * (4 * L ^ 2 / (cut M : ℝ) ^ 2)) := by linarith
      _ = (M : ℝ) * (8 * L ^ 2 / (cut M : ℝ)) := by field_simp [hcut_pos.ne']; norm_num
      _ ≤ (M : ℝ) * ((1 / 8 : ℝ) * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hcross_small hM_pos.le
      _ = (1 / 8 : ℝ) * (M : ℝ) * Real.sqrt L := by ring
  -- Combine all three bounds!
  rw [le_div_iff₀ hM_pos]
  have hFS_ge : -((1 / 8 : ℝ) * (M : ℝ) * Real.sqrt L) ≤
      2 * (∑ i ∈ First, ∑ j ∈ Second, W (y M i - y M j)) :=
    (abs_le.mp hFS_bound).1
  change (1 / 8 : ℝ) * Real.sqrt L * (M : ℝ) ≤ ∑ i : Fin M, ∑ j : Fin M, W (y M i - y M j)
  rw [hdecomp]
  linarith

end Conjectures.TriangleLogSaving.Mx9Aux

theorem Conjectures.TriangleLogSaving.Mx9 : (open scoped Classical in
open MeasureTheory Filter Topology in
let pts := fun (M : ℕ) (x : Fin M → ℝ) =>
  Function.Injective x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ M
let W := fun (M : ℕ) (d : ℝ) =>
  Real.cos (4*Real.pi*d) / (1+(d/Real.log M)^2)
let F := fun (M : ℕ) (x : Fin M → ℝ) =>
  (∑ i, ∑ j, W M (x i - x j)) / (M:ℝ)
let sinc := fun t : ℝ => if t = 0 then 1 else Real.sin (Real.pi*t)/(Real.pi*t)
let density := fun (k : ℕ) (u : Fin k → ℝ) =>
  let y : Fin (k+1) → ℝ := Fin.cons 0 u
  Matrix.det (Matrix.of fun i j => sinc (y i - y j))
let localLaw := fun x : (M : ℕ) → Fin M → ℝ =>
  (∀ (k : ℕ), 1 ≤ k → ∀ g : (Fin k → ℝ) → ℝ, Continuous g → HasCompactSupport g →
    Tendsto (fun M : ℕ =>
      (∑ a ∈ (Finset.univ : Finset (Fin (k+1) → Fin M)).filter Function.Injective,
        g (fun j => x M (a j.succ) - x M (a 0))) / (M:ℝ))
      atTop (𝓝 (∫ u : Fin k → ℝ, g u * density k u)))
let cut := fun M : ℕ => ⌊(M:ℝ)/Real.sqrt (Real.log M)⌋₊
∀ x : (M : ℕ) → Fin M → ℝ, (∀ M ≥ 3, pts M (x M)) → localLaw x →
let y := fun (M : ℕ) (i : Fin M) =>
  if hi : i.val < M-cut M then x (M-cut M) ⟨i.val,hi⟩
  else (M:ℝ) - ((M-1-i.val:ℕ):ℝ)/2
(∀ M ≥ 16, pts M (y M)) ∧ localLaw y ∧
∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ M ≥ M₀, c*Real.sqrt (Real.log M) ≤ F M (y M)) := by
  open MeasureTheory Filter Topology in
  dsimp only
  intro x hx_pts hx_law
  set cut : ℕ → ℕ := fun M => ⌊(M : ℝ) / Real.sqrt (Real.log (M : ℝ))⌋₊
  set y : (M : ℕ) → Fin M → ℝ := fun M i =>
    if hi : i.val < M - cut M then x (M - cut M) ⟨i.val, hi⟩
    else (M : ℝ) - ((M - 1 - i.val : ℕ) : ℝ) / 2
  -- Helper: gap between first block and second block
  have hsep : ∀ M : ℕ, 16 ≤ M →
      ∀ (i j : Fin M), i.val < M - cut M → M - cut M ≤ j.val →
        ((cut M : ℝ) + 1) / 2 ≤ y M j - y M i := by
    intro M hM i j hi hj
    have hcb := Conjectures.TriangleLogSaving.Mx9Aux.cut_bounds M hM
    have hxi : y M i ≤ ((M - cut M : ℕ) : ℝ) := by
      simp only [y, dif_pos hi]
      exact ((hx_pts (M - cut M) hcb.2).2 ⟨i.val, hi⟩).2
    have hxj : (M : ℝ) - ((cut M - 1 : ℕ) : ℝ) / 2 ≤ y M j := by
      have hnot : ¬ j.val < M - cut M := by omega
      simp only [y, dif_neg hnot]
      have hle : M - 1 - j.val ≤ cut M - 1 := by omega
      have hle_r : ((M - 1 - j.val : ℕ) : ℝ) ≤ ((cut M - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hcast1 : ((M - cut M : ℕ) : ℝ) = (M : ℝ) - (cut M : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((cut M - 1 : ℕ) : ℝ) = (cut M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ∀ M ≥ 16, pts M (y M)
    intro M hM
    change Function.Injective (y M) ∧ ∀ i : Fin M, 0 ≤ y M i ∧ y M i ≤ (M : ℝ)
    have hcb : 4 ≤ cut M ∧ 3 ≤ M - cut M := Conjectures.TriangleLogSaving.Mx9Aux.cut_bounds M hM
    constructor
    · intro i j hij
      by_cases hi : i.val < M - cut M
      · by_cases hj : j.val < M - cut M
        · simp only [y, dif_pos hi, dif_pos hj] at hij
          have hfin := (hx_pts (M - cut M) hcb.2).1 hij
          exact Fin.ext (Fin.mk.inj hfin)
        · have hgap := hsep M hM i j hi (by omega)
          have hpos : (0 : ℝ) < ((cut M : ℝ) + 1) / 2 := by positivity
          linarith
      · by_cases hj : j.val < M - cut M
        · have hgap := hsep M hM j i hj (by omega)
          have hpos : (0 : ℝ) < ((cut M : ℝ) + 1) / 2 := by positivity
          linarith
        · simp only [y, dif_neg hi, dif_neg hj] at hij
          have heq : ((M - 1 - i.val : ℕ) : ℝ) = ((M - 1 - j.val : ℕ) : ℝ) := by linarith
          have heq_n : M - 1 - i.val = M - 1 - j.val := by exact_mod_cast heq
          exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.val < M - cut M
      · simp only [y, dif_pos hi]
        have hbi := (hx_pts (M - cut M) hcb.2).2 ⟨i.val, hi⟩
        have hle : ((M - cut M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M (cut M)
        exact ⟨hbi.1, le_trans hbi.2 hle⟩
      · simp only [y, dif_neg hi]
        have hle : M - 1 - i.val ≤ cut M - 1 := by omega
        have hle_r : ((M - 1 - i.val : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : M - 1 - i.val ≤ M)
        exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) (M - 1 - i.val)]⟩
  · -- Part 2: localLaw y
    intro k hk g hg_cont hg_supp
    -- Get support radius R and uniform bound B for g
    have hcomp : IsCompact (tsupport g) := hg_supp
    rcases hcomp.isBounded.subset_closedBall (0 : Fin k → ℝ) with ⟨R0, hR0⟩
    set R : ℝ := max 1 R0
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsupp_R : ∀ u : Fin k → ℝ, g u ≠ 0 → ∀ j : Fin k, |u j| ≤ R := by
      intro u hu j
      have hmem : u ∈ tsupport g := subset_tsupport g hu
      have hball : u ∈ Metric.closedBall (0 : Fin k → ℝ) R0 := hR0 hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have hj : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
      rw [Real.norm_eq_abs] at hj
      exact le_trans hj (le_trans hball (le_max_right _ _))
    rcases hg_supp.exists_bound_of_continuousOn hg_cont.continuousOn with ⟨B0, hB0⟩
    set B : ℝ := max 0 B0
    have hB_nn : 0 ≤ B := le_max_left _ _
    have hB_bound : ∀ u : Fin k → ℝ, |g u| ≤ B := by
      intro u
      by_cases hu : u ∈ tsupport g
      · have h1 := hB0 u hu
        rw [Real.norm_eq_abs] at h1
        exact le_trans h1 (le_max_right _ _)
      · have h0 : g u = 0 := image_eq_zero_of_notMem_tsupport hu
        rw [h0, abs_zero]
        exact hB_nn
    -- Main term converges to ∫ g * density k
    set I0 : ℝ := ∫ u : Fin k → ℝ, g u *
      Matrix.det (Matrix.of fun i j =>
        (fun t : ℝ => if t = 0 then 1 else Real.sin (Real.pi * t) / (Real.pi * t))
          ((Fin.cons 0 u : Fin (k + 1) → ℝ) i - (Fin.cons 0 u : Fin (k + 1) → ℝ) j))
    have hmain_lim : Tendsto (fun M : ℕ =>
        ((M - cut M : ℕ) : ℝ) / (M : ℝ) *
        ((∑ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin (M - cut M))).filter Function.Injective,
            g (fun j => x (M - cut M) (a j.succ) - x (M - cut M) (a 0))) /
          ((M - cut M : ℕ) : ℝ)))
        atTop (𝓝 I0) := by
      have hratio : Tendsto (fun M : ℕ => ((M - cut M : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun M : ℕ => (1 : ℝ) - (cut M : ℝ) / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub Conjectures.TriangleLogSaving.Mx9Aux.tendsto_cut_div_self
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 16] with M hM
        have hcb : 4 ≤ cut M ∧ 3 ≤ M - cut M := Conjectures.TriangleLogSaving.Mx9Aux.cut_bounds M hM
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        rw [Nat.cast_sub (by omega), sub_div, div_self hM_pos.ne']
      have hx_comp : Tendsto (fun M : ℕ =>
          (∑ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin (M - cut M))).filter Function.Injective,
              g (fun j => x (M - cut M) (a j.succ) - x (M - cut M) (a 0))) /
            ((M - cut M : ℕ) : ℝ))
          atTop (𝓝 I0) :=
        (hx_law k hk g hg_cont hg_supp).comp Conjectures.TriangleLogSaving.Mx9Aux.tendsto_sub_cut_atTop
      simpa [one_mul] using hratio.mul hx_comp
    -- Tail error bound: eventually |total - main| ≤ B * (2 * ⌊2*R⌋₊ + 1)^k * (cut M / M) → 0
    have htail_lim : Tendsto (fun M : ℕ =>
        B * ((2 * ⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ^ k * ((cut M : ℝ) / (M : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        Conjectures.TriangleLogSaving.Mx9Aux.tendsto_cut_div_self.const_mul
          (B * ((2 * ⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ^ k)
    have hev_diff : ∀ᶠ M : ℕ in atTop,
        |(∑ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin M)).filter Function.Injective,
            g (fun j => y M (a j.succ) - y M (a 0))) / (M : ℝ) -
         ((M - cut M : ℕ) : ℝ) / (M : ℝ) *
          ((∑ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin (M - cut M))).filter Function.Injective,
              g (fun j => x (M - cut M) (a j.succ) - x (M - cut M) (a 0))) /
            ((M - cut M : ℕ) : ℝ))| ≤
        B * ((2 * ⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ^ k * ((cut M : ℝ) / (M : ℝ)) := by
      have hev_cut : ∀ᶠ M : ℕ in atTop, ⌈2 * R⌉₊ + 2 ≤ cut M :=
        (Filter.tendsto_atTop.mp Conjectures.TriangleLogSaving.Mx9Aux.tendsto_cut_atTop) (⌈2 * R⌉₊ + 2)
      filter_upwards [Filter.eventually_ge_atTop 16, hev_cut] with M hM hcut_big
      have hcb : 4 ≤ cut M ∧ 3 ≤ M - cut M := Conjectures.TriangleLogSaving.Mx9Aux.cut_bounds M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hMc_pos : (0 : ℝ) < ((M - cut M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - cut M)
      set All := (Finset.univ : Finset (Fin (k + 1) → Fin M)).filter Function.Injective
      set First := All.filter (fun a => ∀ t : Fin (k + 1), (a t).val < M - cut M)
      set Second := All.filter (fun a => ∀ t : Fin (k + 1), M - cut M ≤ (a t).val)
      set Rest := All.filter (fun a => ¬ (∀ t : Fin (k + 1), (a t).val < M - cut M))
      -- Every a ∈ Rest with g ≠ 0 must lie in Second
      have hR_lt_gap : R < ((cut M : ℝ) + 1) / 2 := by
        have h1 : 2 * R ≤ (⌈2 * R⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈2 * R⌉₊ + 2 : ℕ) : ℝ) ≤ (cut M : ℝ) := by exact_mod_cast hcut_big
        push_cast at h2
        linarith
      have hsum_all : (∑ a ∈ All, g (fun j => y M (a j.succ) - y M (a 0))) =
          (∑ a ∈ First, g (fun j => y M (a j.succ) - y M (a 0))) +
          (∑ a ∈ Second, g (fun j => y M (a j.succ) - y M (a 0))) := by
        have hpart : (∑ a ∈ All, g (fun j => y M (a j.succ) - y M (a 0))) =
            (∑ a ∈ First, g (fun j => y M (a j.succ) - y M (a 0))) +
            (∑ a ∈ Rest, g (fun j => y M (a j.succ) - y M (a 0))) :=
          (Finset.sum_filter_add_sum_filter_not All _ _).symm
        rw [hpart]
        congr 1
        symm
        refine Finset.sum_subset ?_ ?_
        · intro a ha
          simp only [Second, Rest, Finset.mem_filter] at ha ⊢
          refine ⟨ha.1, fun hall => ?_⟩
          have h0 := hall 0
          have h0' := ha.2 0
          omega
        · intro a ha hnot
          simp only [Rest, Finset.mem_filter] at ha
          simp only [Second, Finset.mem_filter, ha.1, true_and, not_forall] at hnot
          by_contra hne
          have hbd := hsupp_R _ hne
          push_neg at hnot
          rcases hnot with ⟨t1, ht1⟩
          have hnot_all := ha.2
          push_neg at hnot_all
          rcases hnot_all with ⟨t2, ht2⟩
          by_cases h0 : (a 0).val < M - cut M
          · -- t2 ≥ M - cut M, so t2 ≠ 0, hence t2 = j.succ
            have ht2_ne0 : t2 ≠ 0 := by intro hc; subst hc; omega
            rcases Fin.exists_succ_eq.mpr ht2_ne0 with ⟨j, hj⟩
            have hgap := hsep M hM (a 0) (a t2) h0 ht2
            have habs := hbd j
            rw [hj] at habs
            have hle := le_abs_self (y M (a t2) - y M (a 0))
            linarith
          · -- a 0 ≥ M - cut M, and t1 < M - cut M, so t1 ≠ 0, hence t1 = j.succ
            have ht1_ne0 : t1 ≠ 0 := by intro hc; subst hc; omega
            rcases Fin.exists_succ_eq.mpr ht1_ne0 with ⟨j, hj⟩
            have hgap := hsep M hM (a t1) (a 0) ht1 (by omega)
            have habs := hbd j
            rw [hj, abs_sub_comm] at habs
            have hle := le_abs_self (y M (a 0) - y M (a t1))
            linarith
      -- Sum over First equals the x (M - cut M) sum
      have hsum_first : (∑ a ∈ First, g (fun j => y M (a j.succ) - y M (a 0))) =
          ∑ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin (M - cut M))).filter Function.Injective,
            g (fun j => x (M - cut M) (a j.succ) - x (M - cut M) (a 0)) := by
        refine Finset.sum_bij (fun a ha => fun t => ⟨(a t).val, (Finset.mem_filter.mp ha).2 t⟩)
          ?_ ?_ ?_ ?_
        · intro a ha
          simp only [First, All, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          intro t1 t2 heq
          dsimp only at heq
          apply ha.1
          exact Fin.ext (Fin.mk.inj heq)
        · intro a1 ha1 a2 ha2 heq
          funext t
          have h1 := congrFun heq t
          exact Fin.ext (Fin.mk.inj h1)
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨fun t => ⟨(b t).val, lt_of_lt_of_le (b t).isLt (Nat.sub_le M (cut M))⟩, ?_, ?_⟩
          · simp only [First, All, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun t1 t2 heq => by dsimp only at heq; exact hb (Fin.ext (Fin.mk.inj heq)), fun t => (b t).isLt⟩
          · funext t; exact Fin.ext rfl
        · intro a ha
          have hlt := (Finset.mem_filter.mp ha).2
          congr 1; funext j
          simp only [y, dif_pos (hlt j.succ), dif_pos (hlt 0)]
      -- Bound |∑ a ∈ Second, g ...|
      set K : ℕ := ⌊2 * R⌋₊
      set GoodSecond := Second.filter (fun a => g (fun j => y M (a j.succ) - y M (a 0)) ≠ 0)
      have hsum_second_eq : (∑ a ∈ Second, g (fun j => y M (a j.succ) - y M (a 0))) =
          ∑ a ∈ GoodSecond, g (fun j => y M (a j.succ) - y M (a 0)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro a ha hnm
        simp only [GoodSecond, Finset.mem_filter, ha, true_and, not_not] at hnm
        exact hnm
      have hGood_card : GoodSecond.card ≤ cut M * (2 * K + 1) ^ k := by
        set Tgt : Finset (ℕ × (Fin k → ℤ)) :=
          (Finset.Ico (M - cut M) M) ×ˢ
            (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(K : ℤ)) (K : ℤ)))
        have hTgt_card : Tgt.card = cut M * (2 * K + 1) ^ k := by
          simp only [Tgt, Finset.card_product, Fintype.card_piFinset, Nat.card_Ico,
            Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h1 : M - (M - cut M) = cut M := by omega
          have h2 : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
          rw [h1, h2]
        rw [← hTgt_card]
        refine Finset.card_le_card_of_injOn
          (fun a : Fin (k + 1) → Fin M =>
            ((a 0).val, fun j : Fin k => ((a j.succ).val : ℤ) - ((a 0).val : ℤ))) ?_ ?_
        · intro a ha
          simp only [GoodSecond, Second, Finset.mem_coe, Finset.mem_filter] at ha
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset]
          refine ⟨⟨ha.1.2 0, (a 0).isLt⟩, fun j => ?_⟩
          rw [Finset.mem_Icc]
          have hbd := hsupp_R _ ha.2 j
          have h0_ge := ha.1.2 0
          have hj_ge := ha.1.2 j.succ
          have h0_not : ¬ (a 0).val < M - cut M := by omega
          have hj_not : ¬ (a j.succ).val < M - cut M := by omega
          simp only [y, dif_neg h0_not, dif_neg hj_not] at hbd
          have hdiff_eq : ((M : ℝ) - ((M - 1 - (a j.succ).val : ℕ) : ℝ) / 2) -
              ((M : ℝ) - ((M - 1 - (a 0).val : ℕ) : ℝ) / 2) =
              ((((a j.succ).val : ℤ) - ((a 0).val : ℤ) : ℤ) : ℝ) / 2 := by
            have h1 : ((M - 1 - (a j.succ).val : ℕ) : ℝ) = (M : ℝ) - 1 - ((a j.succ).val : ℝ) := by
              have hle : (a j.succ).val ≤ M - 1 := by omega
              rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
            have h2 : ((M - 1 - (a 0).val : ℕ) : ℝ) = (M : ℝ) - 1 - ((a 0).val : ℝ) := by
              have hle : (a 0).val ≤ M - 1 := by omega
              rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
            rw [h1, h2]; push_cast; ring
          rw [hdiff_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
          have habs_r : |((((a j.succ).val : ℤ) - ((a 0).val : ℤ) : ℤ) : ℝ)| ≤ 2 * R := by linarith
          have hlt_K : |(((a j.succ).val : ℤ) - ((a 0).val : ℤ))| < (K : ℤ) + 1 := by
            have h1 : 2 * R < (K : ℝ) + 1 := Nat.lt_floor_add_one (2 * R)
            have h2 : (((|(((a j.succ).val : ℤ) - ((a 0).val : ℤ))| : ℤ) : ℝ)) < (((K : ℤ) + 1 : ℤ) : ℝ) := by
              rw [Int.cast_abs]
              push_cast
              rw [Int.cast_sub] at habs_r
              push_cast at habs_r
              linarith
            exact_mod_cast h2
          have hle_K : |(((a j.succ).val : ℤ) - ((a 0).val : ℤ))| ≤ (K : ℤ) := by omega
          exact abs_le.mp hle_K
        · intro a _ b _ heq
          have h0 : (a 0).val = (b 0).val := congrArg Prod.fst heq
          have hsucc : ∀ j : Fin k, ((a j.succ).val : ℤ) - ((a 0).val : ℤ) =
              ((b j.succ).val : ℤ) - ((b 0).val : ℤ) := fun j => congrFun (congrArg Prod.snd heq) j
          funext t
          refine Fin.cases ?_ ?_ t
          · exact Fin.ext h0
          · intro j
            have hj := hsucc j
            exact Fin.ext (by omega)
      have hsecond_bound : |∑ a ∈ Second, g (fun j => y M (a j.succ) - y M (a 0))| ≤
          B * ((2 * K + 1 : ℕ) : ℝ) ^ k * (cut M : ℝ) := by
        rw [hsum_second_eq]
        calc
          |∑ a ∈ GoodSecond, g (fun j => y M (a j.succ) - y M (a 0))|
              ≤ ∑ a ∈ GoodSecond, |g (fun j => y M (a j.succ) - y M (a 0))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a ∈ GoodSecond, B := Finset.sum_le_sum (fun a _ => hB_bound _)
          _ = (GoodSecond.card : ℝ) * B := by simp [mul_comm]
          _ ≤ ((cut M * (2 * K + 1) ^ k : ℕ) : ℝ) * B := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_card) hB_nn
          _ = B * ((2 * K + 1 : ℕ) : ℝ) ^ k * (cut M : ℝ) := by push_cast; ring
      have hsimp : ((M - cut M : ℕ) : ℝ) / (M : ℝ) *
          ((∑ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin (M - cut M))).filter Function.Injective,
              g (fun j => x (M - cut M) (a j.succ) - x (M - cut M) (a 0))) /
            ((M - cut M : ℕ) : ℝ)) =
          (∑ a ∈ First, g (fun j => y M (a j.succ) - y M (a 0))) / (M : ℝ) := by
        rw [hsum_first]
        field_simp [hMc_pos.ne', hM_pos.ne']
      rw [hsimp, hsum_all, add_div, add_sub_cancel_left, abs_div, abs_of_pos hM_pos]
      rw [div_le_iff₀ hM_pos]
      have : B * ((2 * K + 1 : ℕ) : ℝ) ^ k * ((cut M : ℝ) / (M : ℝ)) * (M : ℝ) =
          B * ((2 * K + 1 : ℕ) : ℝ) ^ k * (cut M : ℝ) := by
        field_simp [hM_pos.ne']
      rw [this]
      exact hsecond_bound
    -- Combine main_lim and hev_diff via squeeze
    have hdiff_zero : Tendsto (fun M : ℕ =>
        (∑ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin M)).filter Function.Injective,
            g (fun j => y M (a j.succ) - y M (a 0))) / (M : ℝ) -
         ((M - cut M : ℕ) : ℝ) / (M : ℝ) *
          ((∑ a ∈ (Finset.univ : Finset (Fin (k + 1) → Fin (M - cut M))).filter Function.Injective,
              g (fun j => x (M - cut M) (a j.succ) - x (M - cut M) (a 0))) /
            ((M - cut M : ℕ) : ℝ))) atTop (𝓝 0) :=
      squeeze_zero_norm' hev_diff htail_lim
    have hadd := hdiff_zero.add hmain_lim
    simpa [sub_add_cancel, zero_add] using hadd
  · exact Conjectures.TriangleLogSaving.Mx9Aux.part3_lower x hx_pts
