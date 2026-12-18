import Mathlib

namespace Conjectures.TriangleLogSaving.H10Aux

open MeasureTheory Filter Topology
open scoped Classical

private noncomputable def ee (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

private lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  simp only [ee, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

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
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have h1 : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_cons ha
    rw [h1]
    exact ha_int.add hs_int

private lemma integral_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s f (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have h1 : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_cons ha
    rw [h1, integral_add ha_int hs_int, Finset.sum_cons, ih]
    intro i hi
    exact hf i (Finset.mem_cons_of_mem hi)

private lemma integrable_finset_sum_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have h1 : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_cons ha
    rw [h1]
    exact ha_int.add hs_int

private lemma integral_finset_sum_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_complex s f (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have h1 : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_cons ha
    rw [h1, integral_add ha_int hs_int, Finset.sum_cons, ih]
    intro i hi
    exact hf i (Finset.mem_cons_of_mem hi)

private lemma integral_exp_neg_mul_cos (L d : ℝ) (hL : 0 < L) :
    (∫ ξ : ℝ, Real.exp (-L * |ξ|) * Real.cos (ξ * d)) = 2 * L / (L ^ 2 + d ^ 2) := by
  have hden : L ^ 2 + d ^ 2 ≠ 0 := by positivity
  have hint_Ioi : (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-L * ξ) * Real.cos (ξ * d)) =
      L / (L ^ 2 + d ^ 2) := by
    let F : ℝ → ℝ := fun t =>
      Real.exp (-L * t) * (-L * Real.cos (t * d) + d * Real.sin (t * d)) / (L ^ 2 + d ^ 2)
    have hderiv : ∀ t : ℝ, HasDerivAt F (Real.exp (-L * t) * Real.cos (t * d)) t := by
      intro t
      have h1 : HasDerivAt (fun s => Real.exp (-L * s)) (Real.exp (-L * t) * (-L)) t := by
        have := ((hasDerivAt_id t).const_mul (-L)).exp
        simpa [mul_one] using this
      have h2 : HasDerivAt (fun s => Real.cos (s * d)) (-Real.sin (t * d) * d) t := by
        have := ((hasDerivAt_id t).mul_const d).cos
        simpa [one_mul] using this
      have h3 : HasDerivAt (fun s => Real.sin (s * d)) (Real.cos (t * d) * d) t := by
        have := ((hasDerivAt_id t).mul_const d).sin
        simpa [one_mul] using this
      have h4 : HasDerivAt (fun s => -L * Real.cos (s * d) + d * Real.sin (s * d))
          (-L * (-Real.sin (t * d) * d) + d * (Real.cos (t * d) * d)) t :=
        (h2.const_mul (-L)).add (h3.const_mul d)
      have h5 := (h1.mul h4).div_const (L ^ 2 + d ^ 2)
      convert h5 using 1
      field_simp [hden]
      ring
    have hF_tendsto : Tendsto F atTop (𝓝 0) := by
      have hbound : ∀ t : ℝ, 0 ≤ t →
          ‖F t‖ ≤ Real.exp (-L * t) * ((|L| + |d|) / (L ^ 2 + d ^ 2)) := by
        intro t _
        rw [Real.norm_eq_abs]
        simp only [F]
        rw [abs_div, abs_of_pos (by positivity : 0 < L ^ 2 + d ^ 2), abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have htri : |-L * Real.cos (t * d) + d * Real.sin (t * d)| ≤ |L| + |d| := by
          calc
            |-L * Real.cos (t * d) + d * Real.sin (t * d)|
                ≤ |-L * Real.cos (t * d)| + |d * Real.sin (t * d)| := abs_add_le _ _
            _ = |L| * |Real.cos (t * d)| + |d| * |Real.sin (t * d)| := by
                rw [abs_mul, abs_neg, abs_mul]
            _ ≤ |L| * 1 + |d| * 1 := by
                gcongr
                · exact Real.abs_cos_le_one _
                · exact Real.abs_sin_le_one _
            _ = |L| + |d| := by ring
        calc
          Real.exp (-L * t) * |-L * Real.cos (t * d) + d * Real.sin (t * d)| / (L ^ 2 + d ^ 2)
              ≤ Real.exp (-L * t) * (|L| + |d|) / (L ^ 2 + d ^ 2) := by gcongr
          _ = Real.exp (-L * t) * ((|L| + |d|) / (L ^ 2 + d ^ 2)) := by ring
      have hexp0 : Tendsto (fun t : ℝ => Real.exp (-L * t) * ((|L| + |d|) / (L ^ 2 + d ^ 2)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => -L * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        have h2 : Tendsto (fun t : ℝ => Real.exp (-L * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp h1
        simpa using h2.mul_const ((|L| + |d|) / (L ^ 2 + d ^ 2))
      exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨0, hbound⟩) hexp0
    have hint_dom : IntegrableOn (fun ξ : ℝ => Real.exp (-L * ξ) * Real.cos (ξ * d))
        (Set.Ioi (0 : ℝ)) volume := by
      have hexp_int : IntegrableOn (fun ξ : ℝ => Real.exp (-L * ξ)) (Set.Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      refine hexp_int.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hderiv t) hint_dom hF_tendsto
    have hF0 : F 0 = -L / (L ^ 2 + d ^ 2) := by simp [F]
    rw [hftc, hF0]
    ring
  have heven : (∫ ξ : ℝ, Real.exp (-L * |ξ|) * Real.cos (ξ * d)) =
      2 * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-L * ξ) * Real.cos (ξ * d) := by
    have hint_all : Integrable (fun ξ : ℝ => Real.exp (-L * |ξ|) * Real.cos (ξ * d)) volume := by
      refine (integrable_exp_neg_abs L hL).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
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
      (fun ξ : ℝ => Real.exp (-L * |ξ - 4 * Real.pi|) * Real.cos (ξ * d) +
        Real.exp (-L * |ξ + 4 * Real.pi|) * Real.cos (ξ * d)) := by
    funext ξ; ring
  rw [hsplit, MeasureTheory.integral_add hint_pos hint_neg, hint_shift (4 * Real.pi)]
  have hplus : (∫ ξ : ℝ, Real.exp (-L * |ξ + 4 * Real.pi|) * Real.cos (ξ * d)) =
      Real.cos (4 * Real.pi * d) * (2 * L / (L ^ 2 + d ^ 2)) := by
    have h := hint_shift (-(4 * Real.pi))
    have hsub : (fun ξ : ℝ => Real.exp (-L * |ξ - -(4 * Real.pi)|) * Real.cos (ξ * d)) =
        (fun ξ : ℝ => Real.exp (-L * |ξ + 4 * Real.pi|) * Real.cos (ξ * d)) := by
      funext ξ; ring_nf
    rw [hsub] at h
    rw [h, neg_mul, Real.cos_neg]
  rw [hplus]
  have hden : L ^ 2 + d ^ 2 ≠ 0 := by positivity
  field_simp [hL.ne', hden]
  ring

private lemma window_overlap (L a b : ℝ) (hL : 0 < L) :
    (∫ u : ℝ, (Set.Icc (0 : ℝ) L).indicator (fun _ => (1 : ℝ)) (u - a) *
      (Set.Icc (0 : ℝ) L).indicator (fun _ => (1 : ℝ)) (u - b)) =
      L * max 0 (1 - |a - b| / L) := by
  have hfun : (fun u : ℝ => (Set.Icc (0 : ℝ) L).indicator (fun _ => (1 : ℝ)) (u - a) *
      (Set.Icc (0 : ℝ) L).indicator (fun _ => (1 : ℝ)) (u - b)) =
      (Set.Icc (max a b) (min (a + L) (b + L))).indicator (fun _ => (1 : ℝ)) := by
    funext u
    by_cases h1 : u - a ∈ Set.Icc (0 : ℝ) L <;> by_cases h2 : u - b ∈ Set.Icc (0 : ℝ) L
    · have h3 : u ∈ Set.Icc (max a b) (min (a + L) (b + L)) := by
        rw [Set.mem_Icc] at h1 h2 ⊢
        exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
      simp [h1, h2, h3]
    · have h3 : u ∉ Set.Icc (max a b) (min (a + L) (b + L)) := by
        intro hc; rw [Set.mem_Icc] at hc; apply h2; rw [Set.mem_Icc]
        exact ⟨by linarith [le_max_right a b], by linarith [min_le_right (a + L) (b + L)]⟩
      simp [h1, h2, h3]
    · have h3 : u ∉ Set.Icc (max a b) (min (a + L) (b + L)) := by
        intro hc; rw [Set.mem_Icc] at hc; apply h1; rw [Set.mem_Icc]
        exact ⟨by linarith [le_max_left a b], by linarith [min_le_left (a + L) (b + L)]⟩
      simp [h1, h2, h3]
    · have h3 : u ∉ Set.Icc (max a b) (min (a + L) (b + L)) := by
        intro hc; rw [Set.mem_Icc] at hc; apply h1; rw [Set.mem_Icc]
        exact ⟨by linarith [le_max_left a b], by linarith [min_le_left (a + L) (b + L)]⟩
      simp [h1, h2, h3]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, Real.volume_real_Icc]
  have hdiff : min (a + L) (b + L) - max a b = L - |a - b| := by
    rcases le_total a b with h | h
    · rw [min_eq_left (by linarith), max_eq_right h, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonneg (by linarith)]
      ring
  rw [hdiff]
  by_cases hle : |a - b| ≤ L
  · have h1 : 0 ≤ L - |a - b| := by linarith
    have h2 : 0 ≤ 1 - |a - b| / L := by
      have : |a - b| / L ≤ 1 := (div_le_one hL).mpr hle
      linarith
    rw [max_eq_left h1, max_eq_right h2]
    field_simp [hL.ne']
  · have h1 : L - |a - b| ≤ 0 := by linarith
    have h2 : 1 - |a - b| / L ≤ 0 := by
      have : 1 ≤ |a - b| / L := (one_le_div hL).mpr (by linarith)
      linarith
    rw [max_eq_right h1, max_eq_left h2, mul_zero]

private lemma norm_sq_sum_ee {ι : Type*} (s : Finset ι) (w : ι → ℝ) (y : ι → ℝ) :
    ‖∑ i ∈ s, (w i : ℂ) * ee (y i)‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * Real.cos (y i - y j) := by
  have hre : ‖∑ i ∈ s, (w i : ℂ) * ee (y i)‖ ^ 2 =
      ((∑ i ∈ s, (w i : ℂ) * ee (y i)) * star (∑ j ∈ s, (w j : ℂ) * ee (y j))).re := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, Complex.star_def, map_sum, Finset.sum_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hstar : (starRingEnd ℂ) ((w j : ℂ) * ee (y j)) = (w j : ℂ) * ee (-y j) := by
    simp only [ee, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    congr 1; congr 1; push_cast; ring
  rw [hstar]
  have hprod : (w i : ℂ) * ee (y i) * ((w j : ℂ) * ee (-y j)) =
      ((w i * w j : ℝ) : ℂ) * ee (y i - y j) := by
    simp only [ee]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    congr 1; congr 1; ring
  rw [hprod]
  simp only [ee, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hexp_re : (Complex.exp (Complex.I * ((y i - y j : ℝ) : ℂ))).re = Real.cos (y i - y j) := by
    rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hexp_re]

private lemma bessel_Icc {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ)
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) T) volume)
    (hf2 : IntegrableOn (fun u => ‖f u‖ ^ 2) (Set.Icc (0 : ℝ) T) volume)
    (S : Finset ℤ) :
    (∑ k ∈ S, ‖∫ u in Set.Icc (0 : ℝ) T, f u * ee (-(2 * Real.pi * (k : ℝ) / T) * u)‖ ^ 2) ≤
      T * ∫ u in Set.Icc (0 : ℝ) T, ‖f u‖ ^ 2 := by
  let e : ℤ → ℝ → ℂ := fun k u => ee ((2 * Real.pi * (k : ℝ) / T) * u)
  let c : ℤ → ℂ := fun k => (1 / (T : ℂ)) * ∫ u in Set.Icc (0 : ℝ) T, f u * star (e k u)
  have he_star : ∀ k u, star (e k u) = ee (-(2 * Real.pi * (k : ℝ) / T) * u) := by
    intro k u
    simp only [e, ee, Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have he_cont : ∀ k, Continuous (e k) := by
    intro k
    change Continuous (fun u : ℝ => Complex.exp (Complex.I * (((2 * Real.pi * (k : ℝ) / T) * u : ℝ) : ℂ)))
    fun_prop
  have horth : ∀ k l : ℤ,
      (∫ u in Set.Icc (0 : ℝ) T, e k u * star (e l u)) = if k = l then (T : ℂ) else 0 := by
    intro k l
    have hprod : (fun u : ℝ => e k u * star (e l u)) =
        (fun u : ℝ => ee ((2 * Real.pi * ((k - l : ℤ) : ℝ) / T) * u)) := by
      funext u
      rw [he_star]
      simp only [e, ee, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hprod]
    by_cases hkl : k = l
    · subst hkl
      simp only [sub_self, Int.cast_zero, mul_zero, zero_div, zero_mul, ee, Complex.ofReal_zero,
        Complex.exp_zero, ↓reduceIte, MeasureTheory.setIntegral_const, Complex.real_smul,
        Real.volume_real_Icc_of_le hT.le, sub_zero, mul_one]
    · simp only [hkl, ↓reduceIte]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      set ω : ℝ := 2 * Real.pi * ((k - l : ℤ) : ℝ) / T
      have hω_ne_r : ω ≠ 0 := by
        have hkl_r : ((k - l : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hkl
        exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkl_r) hT.ne'
      have hIω_ne : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω_ne_r)
      have hderiv : ∀ u : ℝ, HasDerivAt
          (fun s : ℝ => ee (ω * s) / (Complex.I * (ω : ℂ))) (ee (ω * u)) u := by
        intro u
        have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((ω * s : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) u := by
          have hd := ((hasDerivAt_id u).const_mul ω).ofReal_comp.const_mul Complex.I
          simpa [mul_one] using hd
        have h2 := h1.cexp.div_const (Complex.I * (ω : ℂ))
        convert h2 using 1
        simp only [ee]
        rw [mul_div_cancel_right₀ _ hIω_ne]
        rfl
      have hcont : Continuous (fun u : ℝ => ee (ω * u)) := by
        change Continuous (fun u : ℝ => Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)))
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
        (hcont.intervalIntegrable 0 T)]
      have hT_exp : ee (ω * T) = 1 := by
        simp only [ee, ω]
        have hmul : 2 * Real.pi * ((k - l : ℤ) : ℝ) / T * T = ((k - l : ℤ) : ℝ) * (2 * Real.pi) := by
          field_simp [hT.ne']
        rw [hmul]
        have hcast : Complex.I * ((((k - l : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
            ((k - l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hcast]
        exact Complex.exp_int_mul_two_pi_mul_I (k - l)
      have h0_exp : ee (ω * 0) = 1 := by simp [ee]
      rw [hT_exp, h0_exp, sub_self]
  let g : ℝ → ℂ := fun u => ∑ k ∈ S, c k * e k u
  have hg_cont : Continuous g := by
    have : ∀ s : Finset ℤ, Continuous (fun u => ∑ k ∈ s, c k * e k u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hfun : (fun u => ∑ k ∈ insert a s, c k * e k u) =
            fun u => c a * e a u + ∑ k ∈ s, c k * e k u := by
          funext u; exact Finset.sum_insert ha
        rw [hfun]
        exact (continuous_const.mul (he_cont a)).add ih
    exact this S
  have hfe_int : ∀ k ∈ S, IntegrableOn (fun u => f u * star (e k u)) (Set.Icc (0 : ℝ) T) volume := by
    intro k _
    have hcont_s : Continuous (fun u => star (e k u)) := by
      have : (fun u => star (e k u)) = fun u => ee (-(2 * Real.pi * (k : ℝ) / T) * u) :=
        funext (he_star k)
      rw [this]
      change Continuous (fun u : ℝ => Complex.exp (Complex.I * ((-(2 * Real.pi * (k : ℝ) / T) * u : ℝ) : ℂ)))
      fun_prop
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont_s.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul, he_star, norm_ee, mul_one]
  have hfg_int : IntegrableOn (fun u => f u * star (g u)) (Set.Icc (0 : ℝ) T) volume := by
    have h1 : (fun u => f u * star (g u)) = fun u => ∑ k ∈ S, star (c k) * (f u * star (e k u)) := by
      funext u
      simp only [g, Complex.star_def, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1]
    exact integrable_finset_sum_complex S _ (fun k hk => (hfe_int k hk).const_mul _)
  have hgg_int : IntegrableOn (fun u => ‖g u‖ ^ 2) (Set.Icc (0 : ℝ) T) volume :=
    (hg_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hnonneg : 0 ≤ ∫ u in Set.Icc (0 : ℝ) T, ‖f u - g u‖ ^ 2 :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hexp_pt : (fun u => ‖f u - g u‖ ^ 2) =
      fun u => ‖f u‖ ^ 2 - 2 * (f u * star (g u)).re + ‖g u‖ ^ 2 := by
    funext u
    have h1 : ‖f u - g u‖ ^ 2 = ((f u - g u) * star (f u - g u)).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ‖f u‖ ^ 2 = (f u * star (f u)).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h3 : ‖g u‖ ^ 2 = (g u * star (g u)).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h4 : (g u * star (f u)).re = (f u * star (g u)).re := by
      have := Complex.conj_re (f u * star (g u))
      simp only [Complex.star_def, map_mul, starRingEnd_self_apply] at this ⊢
      rw [mul_comm]
      exact this
    rw [h1, h2, h3]
    simp only [Complex.star_def, map_sub, sub_mul, mul_sub, Complex.sub_re]
    have h4' : (g u * (starRingEnd ℂ) (f u)).re = (f u * (starRingEnd ℂ) (g u)).re := h4
    linarith
  rw [hexp_pt] at hnonneg
  have hre_fg_int : IntegrableOn (fun u => (f u * star (g u)).re) (Set.Icc (0 : ℝ) T) volume :=
    Complex.reCLM.integrable_comp hfg_int
  have h2re_int : IntegrableOn (fun u => 2 * (f u * star (g u)).re) (Set.Icc (0 : ℝ) T) volume :=
    hre_fg_int.const_mul 2
  have hsub_int : IntegrableOn (fun u => ‖f u‖ ^ 2 - 2 * (f u * star (g u)).re) (Set.Icc (0 : ℝ) T) volume :=
    hf2.sub h2re_int
  rw [MeasureTheory.integral_add hsub_int hgg_int,
    MeasureTheory.integral_sub hf2 h2re_int,
    MeasureTheory.integral_const_mul] at hnonneg
  have hint_fg : (∫ u in Set.Icc (0 : ℝ) T, (f u * star (g u)).re) =
      T * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    have hre_comm : (∫ u in Set.Icc (0 : ℝ) T, (f u * star (g u)).re) =
        (∫ u in Set.Icc (0 : ℝ) T, f u * star (g u)).re :=
      Complex.reCLM.integral_comp_comm hfg_int
    rw [hre_comm]
    have h1 : (fun u => f u * star (g u)) = fun u => ∑ k ∈ S, star (c k) * (f u * star (e k u)) := by
      funext u
      simp only [g, Complex.star_def, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1, integral_finset_sum_complex S _ (fun k hk => (hfe_int k hk).const_mul _)]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [MeasureTheory.integral_const_mul]
    have hc_eq : (∫ u in Set.Icc (0 : ℝ) T, f u * star (e k u)) = (T : ℂ) * c k := by
      simp only [c]
      have hT_ne : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp [hT_ne]
    rw [hc_eq]
    have hprod : star (c k) * ((T : ℂ) * c k) = ((T * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      have : c k * star (c k) = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      calc
        star (c k) * ((T : ℂ) * c k) = (T : ℂ) * (c k * star (c k)) := by ring
        _ = (T : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ) := by rw [this]
        _ = ((T * ‖c k‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hprod, Complex.ofReal_re]
  have hint_gg : (∫ u in Set.Icc (0 : ℝ) T, ‖g u‖ ^ 2) = T * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    have hgg_c : (fun u => ‖g u‖ ^ 2) = fun u => (g u * star (g u)).re := by
      funext u; rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hgg_c_int : IntegrableOn (fun u => g u * star (g u)) (Set.Icc (0 : ℝ) T) volume :=
      (hg_cont.mul (continuous_star.comp hg_cont)).continuousOn.integrableOn_compact isCompact_Icc
    have hre_gg : (∫ u in Set.Icc (0 : ℝ) T, (g u * star (g u)).re) =
        (∫ u in Set.Icc (0 : ℝ) T, g u * star (g u)).re :=
      Complex.reCLM.integral_comp_comm hgg_c_int
    rw [hgg_c, hre_gg]
    have h1 : (fun u => g u * star (g u)) =
        fun u => ∑ k ∈ S, ∑ l ∈ S, (c k * star (c l)) * (e k u * star (e l u)) := by
      funext u
      simp only [g, Complex.star_def, map_sum, map_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    have hint_kl : ∀ k l : ℤ,
        IntegrableOn (fun u => c k * star (c l) * (e k u * star (e l u))) (Set.Icc (0 : ℝ) T) volume :=
      fun k l => (continuous_const.mul ((he_cont k).mul (continuous_star.comp (he_cont l)))).continuousOn.integrableOn_compact isCompact_Icc
    rw [h1, integral_finset_sum_complex S _ (fun k _ =>
      integrable_finset_sum_complex S _ (fun l _ => hint_kl k l))]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [integral_finset_sum_complex S _ (fun l _ => hint_kl k l)]
    have hinner : (∑ l ∈ S, ∫ u in Set.Icc (0 : ℝ) T, (c k * star (c l)) * (e k u * star (e l u))) =
        c k * star (c k) * (T : ℂ) := by
      rw [Finset.sum_eq_single k]
      · rw [MeasureTheory.integral_const_mul, horth k k, if_pos rfl]
      · intro l _ hlk
        rw [MeasureTheory.integral_const_mul, horth k l, if_neg (Ne.symm hlk), mul_zero]
      · intro hnm; exact (hnm hk).elim
    rw [hinner, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    have : ((‖c k‖ ^ 2 : ℝ) : ℂ) * (T : ℂ) = ((T * ‖c k‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hint_fg, hint_gg] at hnonneg
  have hbound_c : T * ∑ k ∈ S, ‖c k‖ ^ 2 ≤ ∫ u in Set.Icc (0 : ℝ) T, ‖f u‖ ^ 2 := by linarith
  have hsum_eq : (∑ k ∈ S, ‖∫ u in Set.Icc (0 : ℝ) T, f u * ee (-(2 * Real.pi * (k : ℝ) / T) * u)‖ ^ 2) =
      T ^ 2 * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [c, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hT, he_star]
    field_simp [hT.ne']
  rw [hsum_eq]
  nlinarith

private lemma norm_integral_ee_window (L η : ℝ) (hL : 0 < L) (hη : |η| ≤ 1 / L) :
    L / 2 ≤ ‖∫ u in Set.Icc (0 : ℝ) L, ee (-η * u)‖ := by
  have hcont : Continuous (fun u : ℝ => ee (-η * u)) := by
    change Continuous (fun u : ℝ => Complex.exp (Complex.I * ((-η * u : ℝ) : ℂ)))
    fun_prop
  have hint : IntegrableOn (fun u : ℝ => ee (-η * u)) (Set.Icc (0 : ℝ) L) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hre_le : (∫ u in Set.Icc (0 : ℝ) L, ee (-η * u)).re ≤
      ‖∫ u in Set.Icc (0 : ℝ) L, ee (-η * u)‖ := Complex.re_le_norm _
  have hre_eq : (∫ u in Set.Icc (0 : ℝ) L, ee (-η * u)).re =
      ∫ u in Set.Icc (0 : ℝ) L, Real.cos (η * u) := by
    have hcomm : (∫ u in Set.Icc (0 : ℝ) L, (ee (-η * u)).re) =
        (∫ u in Set.Icc (0 : ℝ) L, ee (-η * u)).re :=
      Complex.reCLM.integral_comp_comm hint
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro u _
    simp only [ee]
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      neg_mul, Real.cos_neg]
    ring
  have hcos_ge : ∀ u ∈ Set.Icc (0 : ℝ) L, (1 / 2 : ℝ) ≤ Real.cos (η * u) := by
    intro u hu
    have habs : |η * u| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      have h1 : |η| * u ≤ (1 / L) * L := mul_le_mul hη hu.2 hu.1 (by positivity)
      have h2 : (1 / L) * L = 1 := by field_simp [hL.ne']
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hcos_abs : Real.cos (η * u) = Real.cos |η * u| := by
      rcases le_total 0 (η * u) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cos_neg]
    rw [hcos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans habs (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
  have hmono : (∫ _ in Set.Icc (0 : ℝ) L, (1 / 2 : ℝ)) ≤
      ∫ u in Set.Icc (0 : ℝ) L, Real.cos (η * u) := by
    have hcos_cont : Continuous (fun u : ℝ => Real.cos (η * u)) := by fun_prop
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Icc_lt_top.ne))
      (hcos_cont.continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc hcos_ge
  have hconst : (∫ _ in Set.Icc (0 : ℝ) L, (1 / 2 : ℝ)) = L / 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hL.le, sub_zero]
    ring
  linarith

private lemma part1_bound (M : ℕ) (hM : 3 ≤ M) (x : Fin M → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ (M : ℝ)) :
    let L := Real.log (M : ℝ)
    let W := fun d : ℝ => Real.cos (4 * Real.pi * d) / (1 + (d / L) ^ 2)
    let F := (∑ i : Fin M, ∑ j : Fin M, W (x i - x j)) / (M : ℝ)
    let G := (∑ i : Fin M, ∑ j : Fin M, W (x i - x j) * max 0 (1 - |x i - x j| / L)) / (M : ℝ)
    F ≤ 100 * (1 + G) := by
  intro L W F G
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  set Kρ : ℝ → ℝ := fun ξ => Real.exp (-L * |ξ - 4 * Real.pi|) + Real.exp (-L * |ξ + 4 * Real.pi|)
  have hKρ_pos : ∀ ξ, 0 < Kρ ξ := fun ξ => add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hKρ_int : Integrable Kρ volume :=
    ((integrable_exp_neg_abs L hL_pos).comp_sub_right (4 * Real.pi)).add
      ((integrable_exp_neg_abs L hL_pos).comp_add_right (4 * Real.pi))
  -- Step 1: F = (L / (4 * M)) * ∫ ξ, Kρ ξ * ‖∑ i, ee (ξ * x i)‖^2
  have hF_rep : (M : ℝ) * F =
      (L / 4) * ∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2 := by
    have hMF : (M : ℝ) * F = ∑ i : Fin M, ∑ j : Fin M, W (x i - x j) := by
      simp only [F]; field_simp [hM_pos.ne']
    rw [hMF]
    have hnorm : (fun ξ : ℝ => Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2) =
        fun ξ : ℝ => ∑ i : Fin M, ∑ j : Fin M, Kρ ξ * Real.cos (ξ * (x i - x j)) := by
      funext ξ
      have h1 := norm_sq_sum_ee (Finset.univ : Finset (Fin M)) (fun _ => 1) (fun i => ξ * x i)
      simp only [Complex.ofReal_one, one_mul] at h1
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [mul_sub]
    have hint_ij : ∀ i j : Fin M, Integrable (fun ξ : ℝ => Kρ ξ * Real.cos (ξ * (x i - x j))) volume := by
      intro i j
      refine hKρ_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hKρ_pos ξ)]
      exact mul_le_of_le_one_right (hKρ_pos ξ).le (Real.abs_cos_le_one _)
    rw [hnorm, integral_finset_sum_real Finset.univ _ (fun i _ =>
      integrable_finset_sum_real Finset.univ _ (fun j _ => hint_ij i j)), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [integral_finset_sum_real Finset.univ _ (fun j _ => hint_ij i j), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact W_integral_rep L (x i - x j) hL_pos
  -- Step 2: Window representation of G on [0, T] where T = M + 2 * L
  set T : ℝ := (M : ℝ) + 2 * L
  have hT_pos : 0 < T := by positivity
  let ind : Fin M → ℝ → ℝ := fun i u => (Set.Icc (0 : ℝ) L).indicator (fun _ => (1 : ℝ)) (u - x i)
  let g : ℝ → ℝ → ℂ := fun ξ u => ∑ i : Fin M, (ind i u : ℂ) * ee (ξ * x i)
  have hind_supp : ∀ i u, u ∉ Set.Icc (0 : ℝ) T → ind i u = 0 := by
    intro i u hu
    simp only [ind]
    apply Set.indicator_of_notMem
    intro hc
    apply hu
    rw [Set.mem_Icc] at hc ⊢
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hG_rep : (M : ℝ) * G =
      (1 / 4) * ∫ ξ : ℝ, Kρ ξ * (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2) := by
    have hMG : (M : ℝ) * G =
        ∑ i : Fin M, ∑ j : Fin M, W (x i - x j) * max 0 (1 - |x i - x j| / L) := by
      simp only [G]; field_simp [hM_pos.ne']
    rw [hMG]
    have hinner_u : ∀ ξ : ℝ, (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2) =
        ∑ i : Fin M, ∑ j : Fin M, L * max 0 (1 - |x i - x j| / L) * Real.cos (ξ * (x i - x j)) := by
      intro ξ
      have hnorm : (fun u : ℝ => ‖g ξ u‖ ^ 2) =
          fun u : ℝ => ∑ i : Fin M, ∑ j : Fin M, ind i u * ind j u * Real.cos (ξ * (x i - x j)) := by
        funext u
        have h1 := norm_sq_sum_ee (Finset.univ : Finset (Fin M)) (fun i => ind i u) (fun i => ξ * x i)
        rw [h1]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by congr 2; ring))
      have hint_u_ij : ∀ i j : Fin M,
          IntegrableOn (fun u : ℝ => ind i u * ind j u * Real.cos (ξ * (x i - x j)))
            (Set.Icc (0 : ℝ) T) volume := by
        intro i j
        have h1 : Integrable (fun u : ℝ => ind i u * ind j u) volume := by
          have hfun : (fun u : ℝ => ind i u * ind j u) =
              (Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L))).indicator (fun _ => (1 : ℝ)) := by
            funext u
            by_cases h1 : u - x i ∈ Set.Icc (0 : ℝ) L <;> by_cases h2 : u - x j ∈ Set.Icc (0 : ℝ) L
            · have h3 : u ∈ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                rw [Set.mem_Icc] at h1 h2 ⊢
                exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
              simp [ind, h1, h2, h3]
            · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                intro hc; rw [Set.mem_Icc] at hc; apply h2; rw [Set.mem_Icc]
                exact ⟨by linarith [le_max_right (x i) (x j)],
                  by linarith [min_le_right (x i + L) (x j + L)]⟩
              simp [ind, h1, h2, h3]
            · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                intro hc; rw [Set.mem_Icc] at hc; apply h1; rw [Set.mem_Icc]
                exact ⟨by linarith [le_max_left (x i) (x j)],
                  by linarith [min_le_left (x i + L) (x j + L)]⟩
              simp [ind, h1, h2, h3]
            · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                intro hc; rw [Set.mem_Icc] at hc; apply h1; rw [Set.mem_Icc]
                exact ⟨by linarith [le_max_left (x i) (x j)],
                  by linarith [min_le_left (x i + L) (x j + L)]⟩
              simp [ind, h1, h2, h3]
          rw [hfun]
          exact (integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
        exact (h1.mul_const _).integrableOn
      rw [hnorm, integral_finset_sum_real Finset.univ _ (fun i _ =>
        integrable_finset_sum_real Finset.univ _ (fun j _ => hint_u_ij i j))]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [integral_finset_sum_real Finset.univ _ (fun j _ => hint_u_ij i j)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [MeasureTheory.integral_mul_const]
      congr 1
      have heq_univ : (∫ u in Set.Icc (0 : ℝ) T, ind i u * ind j u) =
          ∫ u : ℝ, ind i u * ind j u := by
        rw [← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1
        funext u
        by_cases hu : u ∈ Set.Icc (0 : ℝ) T
        · simp [hu]
        · simp [hu, hind_supp i u hu]
      rw [heq_univ]
      exact window_overlap L (x i) (x j) hL_pos
    have hfun_ξ : (fun ξ : ℝ => Kρ ξ * (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2)) =
        fun ξ : ℝ => ∑ i : Fin M, ∑ j : Fin M,
          (L * max 0 (1 - |x i - x j| / L)) * (Kρ ξ * Real.cos (ξ * (x i - x j))) := by
      funext ξ
      rw [hinner_u ξ, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    have hint_ξ_ij : ∀ i j : Fin M,
        Integrable (fun ξ : ℝ => (L * max 0 (1 - |x i - x j| / L)) *
          (Kρ ξ * Real.cos (ξ * (x i - x j)))) volume := by
      intro i j
      have h1 : Integrable (fun ξ : ℝ => Kρ ξ * Real.cos (ξ * (x i - x j))) volume := by
        refine hKρ_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hKρ_pos ξ)]
        exact mul_le_of_le_one_right (hKρ_pos ξ).le (Real.abs_cos_le_one _)
      exact h1.const_mul _
    rw [hfun_ξ, integral_finset_sum_real Finset.univ _ (fun i _ =>
      integrable_finset_sum_real Finset.univ _ (fun j _ => hint_ξ_ij i j)), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [integral_finset_sum_real Finset.univ _ (fun j _ => hint_ξ_ij i j), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp only [W]
    rw [MeasureTheory.integral_const_mul, W_integral_rep L (x i - x j) hL_pos]
    ring
  -- Step 3: Bessel lower bound on ∫ u in Icc 0 T, ‖g ξ u‖^2
  set K : ℕ := ⌊T / (2 * Real.pi * L)⌋₊
  set S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hη_bound : ∀ k ∈ S, |2 * Real.pi * (k : ℝ) / T| ≤ 1 / L := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_abs : |(k : ℝ)| ≤ (K : ℝ) := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    have hK_le : (K : ℝ) ≤ T / (2 * Real.pi * L) := Nat.floor_le (by positivity)
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hT_pos]
    rw [div_le_div_iff₀ hT_pos hL_pos, one_mul]
    have h1 : (K : ℝ) * (2 * Real.pi * L) ≤ T := (le_div_iff₀ (by positivity)).mp hK_le
    have h2 : 2 * Real.pi * |(k : ℝ)| * L ≤ (K : ℝ) * (2 * Real.pi * L) := by
      have hpos : 0 < 2 * Real.pi * L := by positivity
      have := mul_le_mul_of_nonneg_right hk_abs hpos.le
      linarith
    linarith
  have hbessel_pt : ∀ ξ : ℝ,
      ((L ^ 2 / (4 * T)) * ∑ k ∈ S,
        ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2) ≤
      ∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2 := by
    intro ξ
    have hg_int : IntegrableOn (g ξ) (Set.Icc (0 : ℝ) T) volume := by
      refine integrable_finset_sum_complex Finset.univ _ (fun i _ => ?_)
      have h1 : Integrable (fun u : ℝ => (ind i u : ℂ)) volume := by
        have hfun : (fun u : ℝ => (ind i u : ℂ)) =
            (Set.Icc (x i) (x i + L)).indicator (fun _ => (1 : ℂ)) := by
          funext u
          by_cases h : u - x i ∈ Set.Icc (0 : ℝ) L
          · have h2 : u ∈ Set.Icc (x i) (x i + L) := by
              rw [Set.mem_Icc] at h ⊢; exact ⟨by linarith, by linarith⟩
            simp [ind, h, h2]
          · have h2 : u ∉ Set.Icc (x i) (x i + L) := by
              intro hc; apply h; rw [Set.mem_Icc] at hc ⊢; exact ⟨by linarith, by linarith⟩
            simp [ind, h, h2]
        rw [hfun]
        exact (integrable_indicator_iff measurableSet_Icc).mpr
          (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
      exact (h1.mul_const _).integrableOn
    have hg2_int : IntegrableOn (fun u => ‖g ξ u‖ ^ 2) (Set.Icc (0 : ℝ) T) volume := by
      have hbound : ∀ u : ℝ, ‖g ξ u‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
        intro u
        have h1 : ‖g ξ u‖ ≤ (M : ℝ) := by
          calc
            ‖∑ i : Fin M, (ind i u : ℂ) * ee (ξ * x i)‖
                ≤ ∑ i : Fin M, ‖(ind i u : ℂ) * ee (ξ * x i)‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin M, (1 : ℝ) := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
                by_cases h : u - x i ∈ Set.Icc (0 : ℝ) L <;> simp [ind, h]
            _ = (M : ℝ) := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine (MeasureTheory.integrableOn_const (C := (M : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (hg_int.aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound u
    have hbes := bessel_Icc hT_pos (g ξ) hg_int hg2_int S
    have hterm_k : ∀ k ∈ S,
        (L ^ 2 / 4) * ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2 ≤
        ‖∫ u in Set.Icc (0 : ℝ) T, g ξ u * ee (-(2 * Real.pi * (k : ℝ) / T) * u)‖ ^ 2 := by
      intro k hk
      set η : ℝ := 2 * Real.pi * (k : ℝ) / T
      have hfactor : (∫ u in Set.Icc (0 : ℝ) T, g ξ u * ee (-η * u)) =
          (∑ i : Fin M, ee ((ξ - η) * x i)) * (∫ w in Set.Icc (0 : ℝ) L, ee (-η * w)) := by
        have hsum_u : (fun u : ℝ => g ξ u * ee (-η * u)) =
            fun u : ℝ => ∑ i : Fin M, (ind i u : ℂ) * ee (ξ * x i) * ee (-η * u) := by
          funext u; simp only [g, Finset.sum_mul]
        rw [hsum_u, integral_finset_sum_complex Finset.univ _ (fun i _ => by
          have h1 : Integrable (fun u : ℝ => (ind i u : ℂ) * ee (ξ * x i) * ee (-η * u)) volume := by
            have hfun : (fun u : ℝ => (ind i u : ℂ)) =
                (Set.Icc (x i) (x i + L)).indicator (fun _ => (1 : ℂ)) := by
              funext u
              by_cases h : u - x i ∈ Set.Icc (0 : ℝ) L
              · have h2 : u ∈ Set.Icc (x i) (x i + L) := by
                  rw [Set.mem_Icc] at h ⊢; exact ⟨by linarith, by linarith⟩
                simp [ind, h, h2]
              · have h2 : u ∉ Set.Icc (x i) (x i + L) := by
                  intro hc; apply h; rw [Set.mem_Icc] at hc ⊢; exact ⟨by linarith, by linarith⟩
                simp [ind, h, h2]
            have hcont_e : Continuous (fun u : ℝ => ee (-η * u)) := by
              change Continuous (fun u : ℝ => Complex.exp (Complex.I * ((-η * u : ℝ) : ℂ)))
              fun_prop
            have hint1 : Integrable (fun u : ℝ => (ind i u : ℂ)) volume := by
              rw [hfun]
              exact (integrable_indicator_iff measurableSet_Icc).mpr
                (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
            refine (hint1.norm).mono'
              ((hint1.aestronglyMeasurable.mul aestronglyMeasurable_const).mul
                hcont_e.aestronglyMeasurable) (Filter.Eventually.of_forall fun u => ?_)
            rw [norm_mul, norm_mul, norm_ee, norm_ee, mul_one, mul_one]
          exact h1.integrableOn)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hIcc_eq : (∫ u in Set.Icc (0 : ℝ) T, (ind i u : ℂ) * ee (ξ * x i) * ee (-η * u)) =
            ∫ u in Set.Icc (x i) (x i + L), ee (ξ * x i) * ee (-η * u) := by
          have h1 : (∫ u in Set.Icc (0 : ℝ) T, (ind i u : ℂ) * ee (ξ * x i) * ee (-η * u)) =
              ∫ u : ℝ, (ind i u : ℂ) * ee (ξ * x i) * ee (-η * u) := by
            rw [← MeasureTheory.integral_indicator measurableSet_Icc]
            congr 1; funext u
            by_cases hu : u ∈ Set.Icc (0 : ℝ) T
            · simp [hu]
            · simp [hu, hind_supp i u hu]
          rw [h1, ← MeasureTheory.integral_indicator measurableSet_Icc]
          congr 1; funext u
          by_cases h : u - x i ∈ Set.Icc (0 : ℝ) L
          · have h2 : u ∈ Set.Icc (x i) (x i + L) := by
              rw [Set.mem_Icc] at h ⊢; exact ⟨by linarith, by linarith⟩
            simp [ind, h, h2]
          · have h2 : u ∉ Set.Icc (x i) (x i + L) := by
              intro hc; apply h; rw [Set.mem_Icc] at hc ⊢; exact ⟨by linarith, by linarith⟩
            simp [ind, h, h2]
        rw [hIcc_eq, ← MeasureTheory.integral_indicator measurableSet_Icc,
          ← MeasureTheory.integral_add_right_eq_self (μ := volume)
            (fun u : ℝ => (Set.Icc (x i) (x i + L)).indicator (fun t => ee (ξ * x i) * ee (-η * t)) u) (x i)]
        have hind_shift : (fun w : ℝ => (Set.Icc (x i) (x i + L)).indicator
              (fun t => ee (ξ * x i) * ee (-η * t)) (w + x i)) =
            (Set.Icc (0 : ℝ) L).indicator (fun w => ee ((ξ - η) * x i) * ee (-η * w)) := by
          funext w
          by_cases hw : w ∈ Set.Icc (0 : ℝ) L
          · have hwx : w + x i ∈ Set.Icc (x i) (x i + L) := by
              rw [Set.mem_Icc] at hw ⊢; exact ⟨by linarith, by linarith⟩
            rw [Set.indicator_of_mem hwx, Set.indicator_of_mem hw]
            simp only [ee, ← Complex.exp_add]
            congr 1; push_cast; ring
          · have hwx : w + x i ∉ Set.Icc (x i) (x i + L) := by
              intro hc; apply hw; rw [Set.mem_Icc] at hc ⊢; exact ⟨by linarith, by linarith⟩
            rw [Set.indicator_of_notMem hwx, Set.indicator_of_notMem hw]
        rw [hind_shift, MeasureTheory.integral_indicator measurableSet_Icc,
          MeasureTheory.integral_const_mul]
      rw [hfactor, norm_mul, mul_pow]
      have hwin := norm_integral_ee_window L η hL_pos (hη_bound k hk)
      have hwin2 : L ^ 2 / 4 ≤ ‖∫ w in Set.Icc (0 : ℝ) L, ee (-η * w)‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hwin 2
        linarith
      calc
        L ^ 2 / 4 * ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ^ 2
            = ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ^ 2 * (L ^ 2 / 4) := by ring
        _ ≤ ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ^ 2 * ‖∫ w in Set.Icc (0 : ℝ) L, ee (-η * w)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hwin2 (sq_nonneg _)
    have hsum_le : (L ^ 2 / 4) * ∑ k ∈ S,
          ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2 ≤
        T * ∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum hterm_k) hbes
    set A : ℝ := ∑ k ∈ S, ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2
    have hdiv : ((L ^ 2 / 4) * A) / T = (L ^ 2 / (4 * T)) * A := by ring
    rw [← hdiv, div_le_iff₀ hT_pos]
    linarith
  -- Step 4: Integrate hbessel_pt against Kρ ξ and shift ξ ↦ ξ + η_k
  have hint_norm_shift : ∀ η : ℝ,
      Integrable (fun ξ : ℝ => Kρ ξ * ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ^ 2) volume := by
    intro η
    have hcont_s : Continuous (fun ξ : ℝ => ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ^ 2) := by
      have h1 : Continuous (fun ξ : ℝ => ∑ i : Fin M, ee ((ξ - η) * x i)) := by
        have hterm : ∀ i : Fin M, Continuous (fun ξ : ℝ => ee ((ξ - η) * x i)) := by
          intro i
          change Continuous (fun ξ : ℝ => Complex.exp (Complex.I * (((ξ - η) * x i : ℝ) : ℂ)))
          fun_prop
        have : ∀ s : Finset (Fin M), Continuous (fun ξ : ℝ => ∑ i ∈ s, ee ((ξ - η) * x i)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            have hfun : (fun ξ => ∑ i ∈ insert a s, ee ((ξ - η) * x i)) =
                fun ξ => ee ((ξ - η) * x a) + ∑ i ∈ s, ee ((ξ - η) * x i) := by
              funext ξ; exact Finset.sum_insert ha
            rw [hfun]; exact (hterm a).add ih
        exact this Finset.univ
      exact (h1.norm).pow 2
    refine (hKρ_int.const_mul ((M : ℝ) ^ 2)).mono'
      ((hKρ_int.aestronglyMeasurable).mul hcont_s.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hKρ_pos ξ), abs_of_nonneg (sq_nonneg _)]
    have hM2 : ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
      have h1 : ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ≤ (M : ℝ) := by
        calc
          ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ≤ ∑ i : Fin M, ‖ee ((ξ - η) * x i)‖ := norm_sum_le _ _
          _ = (M : ℝ) := by simp [norm_ee]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [hKρ_pos ξ]
  have hint_G_rhs : Integrable (fun ξ : ℝ => Kρ ξ * (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2)) volume := by
    have hcont_g : Continuous (fun ξ : ℝ => ∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2) := by
      -- Express as finite sum of cos(ξ * (x i - x j))
      have hfun : (fun ξ : ℝ => ∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2) =
          fun ξ : ℝ => ∑ i : Fin M, ∑ j : Fin M,
            L * max 0 (1 - |x i - x j| / L) * Real.cos (ξ * (x i - x j)) := by
        funext ξ
        have hnorm : (fun u : ℝ => ‖g ξ u‖ ^ 2) =
            fun u : ℝ => ∑ i : Fin M, ∑ j : Fin M, ind i u * ind j u * Real.cos (ξ * (x i - x j)) := by
          funext u
          have h1 := norm_sq_sum_ee (Finset.univ : Finset (Fin M)) (fun i => ind i u) (fun i => ξ * x i)
          rw [h1]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by congr 2; ring))
        rw [hnorm, integral_finset_sum_real Finset.univ _ (fun i _ =>
          integrable_finset_sum_real Finset.univ _ (fun j _ => by
            have h1 : Integrable (fun u : ℝ => ind i u * ind j u) volume := by
              have hfun : (fun u : ℝ => ind i u * ind j u) =
                  (Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L))).indicator (fun _ => (1 : ℝ)) := by
                funext u
                by_cases h1 : u - x i ∈ Set.Icc (0 : ℝ) L <;> by_cases h2 : u - x j ∈ Set.Icc (0 : ℝ) L
                · have h3 : u ∈ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                    rw [Set.mem_Icc] at h1 h2 ⊢
                    exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
                  simp [ind, h1, h2, h3]
                · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                    intro hc; rw [Set.mem_Icc] at hc; apply h2; rw [Set.mem_Icc]
                    exact ⟨by linarith [le_max_right (x i) (x j)],
                      by linarith [min_le_right (x i + L) (x j + L)]⟩
                  simp [ind, h1, h2, h3]
                · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                    intro hc; rw [Set.mem_Icc] at hc; apply h1; rw [Set.mem_Icc]
                    exact ⟨by linarith [le_max_left (x i) (x j)],
                      by linarith [min_le_left (x i + L) (x j + L)]⟩
                  simp [ind, h1, h2, h3]
                · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                    intro hc; rw [Set.mem_Icc] at hc; apply h1; rw [Set.mem_Icc]
                    exact ⟨by linarith [le_max_left (x i) (x j)],
                      by linarith [min_le_left (x i + L) (x j + L)]⟩
                  simp [ind, h1, h2, h3]
              rw [hfun]
              exact (integrable_indicator_iff measurableSet_Icc).mpr
                (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
            exact (h1.mul_const _).integrableOn))]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_finset_sum_real Finset.univ _ (fun j _ => by
          have h1 : Integrable (fun u : ℝ => ind i u * ind j u) volume := by
            have hfun : (fun u : ℝ => ind i u * ind j u) =
                (Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L))).indicator (fun _ => (1 : ℝ)) := by
              funext u
              by_cases h1 : u - x i ∈ Set.Icc (0 : ℝ) L <;> by_cases h2 : u - x j ∈ Set.Icc (0 : ℝ) L
              · have h3 : u ∈ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                  rw [Set.mem_Icc] at h1 h2 ⊢
                  exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
                simp [ind, h1, h2, h3]
              · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                  intro hc; rw [Set.mem_Icc] at hc; apply h2; rw [Set.mem_Icc]
                  exact ⟨by linarith [le_max_right (x i) (x j)],
                    by linarith [min_le_right (x i + L) (x j + L)]⟩
                simp [ind, h1, h2, h3]
              · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                  intro hc; rw [Set.mem_Icc] at hc; apply h1; rw [Set.mem_Icc]
                  exact ⟨by linarith [le_max_left (x i) (x j)],
                    by linarith [min_le_left (x i + L) (x j + L)]⟩
                simp [ind, h1, h2, h3]
              · have h3 : u ∉ Set.Icc (max (x i) (x j)) (min (x i + L) (x j + L)) := by
                  intro hc; rw [Set.mem_Icc] at hc; apply h1; rw [Set.mem_Icc]
                  exact ⟨by linarith [le_max_left (x i) (x j)],
                    by linarith [min_le_left (x i + L) (x j + L)]⟩
                simp [ind, h1, h2, h3]
            rw [hfun]
            exact (integrable_indicator_iff measurableSet_Icc).mpr
              (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
          exact (h1.mul_const _).integrableOn)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [MeasureTheory.integral_mul_const]
        congr 1
        have heq_univ : (∫ u in Set.Icc (0 : ℝ) T, ind i u * ind j u) =
            ∫ u : ℝ, ind i u * ind j u := by
          rw [← MeasureTheory.integral_indicator measurableSet_Icc]
          congr 1; funext u
          by_cases hu : u ∈ Set.Icc (0 : ℝ) T
          · simp [hu]
          · simp [hu, hind_supp i u hu]
        rw [heq_univ]
        exact window_overlap L (x i) (x j) hL_pos
      rw [hfun]
      have hsum_cont : ∀ (s : Finset (Fin M)) (f : Fin M → ℝ → ℝ),
          (∀ i ∈ s, Continuous (f i)) → Continuous (fun ξ => ∑ i ∈ s, f i ξ) := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hfun' : (fun ξ => ∑ i ∈ insert a s, f i ξ) = fun ξ => f a ξ + ∑ i ∈ s, f i ξ := by
            funext ξ; exact Finset.sum_insert ha
          rw [hfun']
          exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      exact hsum_cont Finset.univ
        (fun i ξ => ∑ j : Fin M, L * max 0 (1 - |x i - x j| / L) * Real.cos (ξ * (x i - x j)))
        (fun i _ => hsum_cont Finset.univ
          (fun j ξ => L * max 0 (1 - |x i - x j| / L) * Real.cos (ξ * (x i - x j)))
          (fun j _ => continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))))
    refine (hKρ_int.const_mul (T * (M : ℝ) ^ 2)).mono'
      (hKρ_int.aestronglyMeasurable.mul hcont_g.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hKρ_pos ξ)]
    have hnn : 0 ≤ ∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2 :=
      MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    rw [abs_of_nonneg hnn]
    have hle : (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2) ≤ T * (M : ℝ) ^ 2 := by
      have hbound : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
        intro u _
        have h1 : ‖g ξ u‖ ≤ (M : ℝ) := by
          calc
            ‖∑ i : Fin M, (ind i u : ℂ) * ee (ξ * x i)‖
                ≤ ∑ i : Fin M, ‖(ind i u : ℂ) * ee (ξ * x i)‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin M, (1 : ℝ) := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
                by_cases h : u - x i ∈ Set.Icc (0 : ℝ) L <;> simp [ind, h]
            _ = (M : ℝ) := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hg2_int : IntegrableOn (fun u => ‖g ξ u‖ ^ 2) (Set.Icc (0 : ℝ) T) volume := by
        refine (MeasureTheory.integrableOn_const (C := (M : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
          ((by
            have h1 : IntegrableOn (g ξ) (Set.Icc (0 : ℝ) T) volume := by
              refine integrable_finset_sum_complex Finset.univ _ (fun i _ => ?_)
              have hfun : (fun u : ℝ => (ind i u : ℂ)) =
                  (Set.Icc (x i) (x i + L)).indicator (fun _ => (1 : ℂ)) := by
                funext u
                by_cases h : u - x i ∈ Set.Icc (0 : ℝ) L
                · have h2 : u ∈ Set.Icc (x i) (x i + L) := by
                    rw [Set.mem_Icc] at h ⊢; exact ⟨by linarith, by linarith⟩
                  simp [ind, h, h2]
                · have h2 : u ∉ Set.Icc (x i) (x i + L) := by
                    intro hc; apply h; rw [Set.mem_Icc] at hc ⊢; exact ⟨by linarith, by linarith⟩
                  simp [ind, h, h2]
              have hint1 : Integrable (fun u : ℝ => (ind i u : ℂ)) volume := by
                rw [hfun]
                exact (integrable_indicator_iff measurableSet_Icc).mpr
                  (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
              exact (hint1.mul_const _).integrableOn
            exact h1.aestronglyMeasurable.norm.pow 2))
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖g ξ u‖ ≤ (M : ℝ) := by
          calc
            ‖∑ i : Fin M, (ind i u : ℂ) * ee (ξ * x i)‖
                ≤ ∑ i : Fin M, ‖(ind i u : ℂ) * ee (ξ * x i)‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin M, (1 : ℝ) := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
                by_cases h : u - x i ∈ Set.Icc (0 : ℝ) L <;> simp [ind, h]
            _ = (M : ℝ) := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc
        (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2)
            ≤ ∫ _ in Set.Icc (0 : ℝ) T, (M : ℝ) ^ 2 :=
              MeasureTheory.setIntegral_mono_on hg2_int
                (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
                measurableSet_Icc hbound
        _ = T * (M : ℝ) ^ 2 := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hT_pos.le,
                sub_zero]
    nlinarith [hKρ_pos ξ]
  have hshift_k : ∀ k ∈ S,
      Real.exp (-1) * (∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2) ≤
      ∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2 := by
    intro k hk
    set η : ℝ := 2 * Real.pi * (k : ℝ) / T
    have htrans := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun ξ : ℝ => Kρ ξ * ‖∑ i : Fin M, ee ((ξ - η) * x i)‖ ^ 2) η
    rw [← htrans]
    have hfun : (fun ξ : ℝ => Kρ (ξ + η) * ‖∑ i : Fin M, ee ((ξ + η - η) * x i)‖ ^ 2) =
        fun ξ : ℝ => Kρ (ξ + η) * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2 := by
      funext ξ; simp
    rw [hfun, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono
      ((hint_norm_shift 0).congr (Filter.Eventually.of_forall fun ξ => by simp) |>.const_mul _)
      ((hint_norm_shift η).comp_add_right η |>.congr (Filter.Eventually.of_forall fun ξ => by simp))
      ?_
    intro ξ
    have hη_le : L * |η| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (hη_bound k hk) hL_pos.le
      have h1 : L * (1 / L) = 1 := by field_simp [hL_pos.ne']
      linarith
    have hK_ge : Real.exp (-1) * Kρ ξ ≤ Kρ (ξ + η) := by
      have h1 : |ξ + η - 4 * Real.pi| ≤ |ξ - 4 * Real.pi| + |η| := by
        have := abs_add_le (ξ - 4 * Real.pi) η
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have h2 : |ξ + η + 4 * Real.pi| ≤ |ξ + 4 * Real.pi| + |η| := by
        have := abs_add_le (ξ + 4 * Real.pi) η
        simpa [add_assoc, add_comm, add_left_comm] using this
      have he1 : Real.exp (-1) * Real.exp (-L * |ξ - 4 * Real.pi|) ≤
          Real.exp (-L * |ξ + η - 4 * Real.pi|) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have he2 : Real.exp (-1) * Real.exp (-L * |ξ + 4 * Real.pi|) ≤
          Real.exp (-L * |ξ + η + 4 * Real.pi|) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      simp only [Kρ]
      linarith
    have hnn : 0 ≤ ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2 := sq_nonneg _
    nlinarith
  have hmain_int :
      (L ^ 2 / (4 * T)) * (S.card : ℝ) * Real.exp (-1) *
        (∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2) ≤
      ∫ ξ : ℝ, Kρ ξ * (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2) := by
    have h1 : (∫ ξ : ℝ, (L ^ 2 / (4 * T)) * ∑ k ∈ S,
          Kρ ξ * ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2) ≤
        ∫ ξ : ℝ, Kρ ξ * (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2) := by
      refine MeasureTheory.integral_mono
        ((integrable_finset_sum_real S _ (fun k _ => hint_norm_shift _)).const_mul _)
        hint_G_rhs ?_
      intro ξ
      have hb := hbessel_pt ξ
      have hmul := mul_le_mul_of_nonneg_left hb (hKρ_pos ξ).le
      have hcomm : (L ^ 2 / (4 * T)) * ∑ k ∈ S,
          Kρ ξ * ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2 =
          Kρ ξ * ((L ^ 2 / (4 * T)) * ∑ k ∈ S,
            ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2) := by
        rw [← Finset.mul_sum]; ring
      linarith
    rw [MeasureTheory.integral_const_mul,
      integral_finset_sum_real S _ (fun k _ => hint_norm_shift _)] at h1
    have h2 : (S.card : ℝ) * (Real.exp (-1) *
          (∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2)) ≤
        ∑ k ∈ S, ∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2 := by
      calc
        (S.card : ℝ) * (Real.exp (-1) * (∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2))
            = ∑ _k ∈ S, (Real.exp (-1) * (∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2)) := by
              simp [Finset.sum_const]
        _ ≤ ∑ k ∈ S, ∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee ((ξ - 2 * Real.pi * (k : ℝ) / T) * x i)‖ ^ 2 :=
              Finset.sum_le_sum hshift_k
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L ^ 2 / (4 * T))
    linarith
  have hS_card : T / (2 * Real.pi * L) ≤ (S.card : ℝ) := by
    have hcard : S.card = 2 * K + 1 := by
      simp only [S, Int.card_Icc]
      omega
    rw [hcard]
    have hlt : T / (2 * Real.pi * L) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have hI_nn : 0 ≤ ∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2 :=
    MeasureTheory.integral_nonneg (fun ξ => mul_nonneg (hKρ_pos ξ).le (sq_nonneg _))
  have hMG_ge : (1 / (8 * Real.pi * Real.exp 1)) * ((M : ℝ) * F) ≤ (M : ℝ) * G := by
    have h1 : (L ^ 2 / (4 * T)) * (T / (2 * Real.pi * L)) * Real.exp (-1) *
          (∫ ξ : ℝ, Kρ ξ * ‖∑ i : Fin M, ee (ξ * x i)‖ ^ 2) ≤
        ∫ ξ : ℝ, Kρ ξ * (∫ u in Set.Icc (0 : ℝ) T, ‖g ξ u‖ ^ 2) := by
      have ha : (L ^ 2 / (4 * T)) * (T / (2 * Real.pi * L)) ≤ (L ^ 2 / (4 * T)) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hS_card (by positivity)
      have hb : (L ^ 2 / (4 * T)) * (T / (2 * Real.pi * L)) * Real.exp (-1) ≤
          (L ^ 2 / (4 * T)) * (S.card : ℝ) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
      exact le_trans (mul_le_mul_of_nonneg_right hb hI_nn) hmain_int
    have hsimp : (1 / 4) * ((L ^ 2 / (4 * T)) * (T / (2 * Real.pi * L)) * Real.exp (-1)) =
        (1 / (8 * Real.pi * Real.exp 1)) * (L / 4) := by
      rw [Real.exp_neg]
      field_simp [hT_pos.ne', hL_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
      ring
    rw [hG_rep, hF_rep]
    nlinarith
  have hFG : F ≤ 8 * Real.pi * Real.exp 1 * G := by
    have h1 : (M : ℝ) * F ≤ (M : ℝ) * (8 * Real.pi * Real.exp 1 * G) := by
      have hpos : 0 < 8 * Real.pi * Real.exp 1 := by positivity
      have := mul_le_mul_of_nonneg_left hMG_ge hpos.le
      have hcancel : (8 * Real.pi * Real.exp 1) * ((1 / (8 * Real.pi * Real.exp 1)) * ((M : ℝ) * F)) =
          (M : ℝ) * F := by field_simp [hpos.ne']
      linarith
    exact le_of_mul_le_mul_left h1 hM_pos
  have hG_nn : 0 ≤ G := by
    have hMG_nn : 0 ≤ (M : ℝ) * G := by
      rw [hG_rep]
      exact mul_nonneg (by norm_num) (MeasureTheory.integral_nonneg fun ξ =>
        mul_nonneg (hKρ_pos ξ).le (MeasureTheory.integral_nonneg fun _ => sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hMG_nn hM_pos
  have hconst_le : 8 * Real.pi * Real.exp 1 ≤ 100 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  nlinarith

end Conjectures.TriangleLogSaving.H10Aux

theorem Conjectures.TriangleLogSaving.H10 : (open scoped Classical in
open Filter Topology in
let pts := fun (M : ℕ) (x : Fin M → ℝ) =>
  Function.Injective x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ M
let W := fun (M : ℕ) (d : ℝ) =>
  Real.cos (4*Real.pi*d) / (1+(d/Real.log M)^2)
let F := fun (M : ℕ) (x : Fin M → ℝ) =>
  (∑ i, ∑ j, W M (x i - x j)) / (M:ℝ)
let ok := fun (M : ℕ) (x : Fin M → ℝ) =>
  pts M x ∧ ∀ t : ℝ, (Finset.univ.filter (fun i => t ≤ x i ∧ x i < t+1)).card ≤ 4
let G := fun (M : ℕ) (x : Fin M → ℝ) (r : ℝ) =>
  (∑ i, ∑ j, W M (x i - x j) * max 0 (1 - |x i - x j|/r)) / (M:ℝ)
(∃ C : ℝ, 0 < C ∧ ∀ M ≥ 3, ∀ x : Fin M → ℝ, ok M x →
  F M x ≤ C*(1+G M x (Real.log M))) ∧
(∀ R : ℕ → ℝ, Tendsto R atTop atTop →
  Tendsto (fun M : ℕ => R M / Real.log M) atTop (𝓝 0) →
  ∀ B : ℝ, 0 < B → ∀ n : ℕ, ∃ M ≥ max 3 n, 0 < R M ∧
  ∃ x : Fin M → ℝ, ok M x ∧ B*(1+G M x (R M)) < F M x)) := by
  open Filter Topology in
  open scoped Classical in
  dsimp only
  constructor
  · refine ⟨100, by norm_num, ?_⟩
    intro M hM x hok
    exact Conjectures.TriangleLogSaving.H10Aux.part1_bound M hM x hok.1.2
  · intro R hR_top hR_ratio B hB n
    have hEv1 : ∀ᶠ M : ℕ in atTop, 1 < R M :=
      hR_top.eventually (Filter.eventually_gt_atTop 1)
    have hEv2 : ∀ᶠ M : ℕ in atTop, R M / Real.log (M : ℝ) < 1 / (20 * B) := by
      have h1 := hR_ratio.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (20 * B)))
      exact h1
    have hEv3 : ∀ᶠ M : ℕ in atTop, max (max 100 n) (⌈Real.exp (20 * B)⌉₊) ≤ M :=
      Filter.eventually_ge_atTop _
    obtain ⟨M, hM1, hM2, hM3⟩ := (hEv1.and (hEv2.and hEv3)).exists
    have hM_ge3 : 3 ≤ M := by omega
    have hM_ge100 : 100 ≤ M := by omega
    have hM_ge_n : n ≤ M := by omega
    have hL_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hL_ge : 20 * B ≤ Real.log (M : ℝ) := by
      have h1 : Real.exp (20 * B) ≤ (M : ℝ) := by
        have hceil : Real.exp (20 * B) ≤ (⌈Real.exp (20 * B)⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈Real.exp (20 * B)⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp (20 * B)⌉₊ ≤ M)
        linarith
      have := Real.log_le_log (Real.exp_pos (20 * B)) h1
      rwa [Real.log_exp] at this
    refine ⟨M, max_le hM_ge3 hM_ge_n, by linarith, fun i : Fin M => (i.val : ℝ) / 2, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i j hij
        have h1 : (i.val : ℝ) = (j.val : ℝ) := by linarith
        exact Fin.ext (Nat.cast_injective h1)
      · intro i
        have hi : (i.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.isLt.le
        exact ⟨by positivity, by linarith⟩
      · intro t
        set m : ℤ := ⌊2 * t⌋
        have hinj : ((Finset.univ : Finset (Fin M)).filter
            (fun i => t ≤ (i.val : ℝ) / 2 ∧ (i.val : ℝ) / 2 < t + 1)).card ≤
            (Finset.Icc m (m + 3)).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin M => (i.val : ℤ)) ?_ ?_
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [Finset.mem_coe, Finset.mem_Icc]
            have hm1 : (m : ℝ) ≤ 2 * t := Int.floor_le (2 * t)
            have hm2 : 2 * t < (m : ℝ) + 1 := Int.lt_floor_add_one (2 * t)
            have hlo : (m : ℝ) ≤ (i.val : ℝ) := by linarith [hi.1]
            have hhi : (i.val : ℝ) < (m : ℝ) + 3 := by linarith [hi.2]
            have hlo_z : m ≤ (i.val : ℤ) := by exact_mod_cast hlo
            have hhi_z : (i.val : ℤ) < m + 3 := by exact_mod_cast hhi
            dsimp only
            omega
          · intro a _ b _ heq
            exact Fin.ext (Int.ofNat.inj heq)
        have hIcc : (Finset.Icc m (m + 3)).card = 4 := by
          rw [Int.card_Icc]; omega
        dsimp only
        omega
    · set x : Fin M → ℝ := fun i => (i.val : ℝ) / 2
      set L : ℝ := Real.log (M : ℝ)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hcos_one : ∀ i j : Fin M, Real.cos (4 * Real.pi * (x i - x j)) = 1 := by
        intro i j
        have hdiff : 4 * Real.pi * (x i - x j) = (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          simp only [x]; push_cast; ring
        rw [hdiff]
        exact Real.cos_int_mul_two_pi ((i.val : ℤ) - (j.val : ℤ))
      -- Upper bound G ≤ 4 * R M + 1
      have hG_le : (∑ i : Fin M, ∑ j : Fin M,
            Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) *
              max 0 (1 - |x i - x j| / R M)) / (M : ℝ) ≤ 4 * R M + 1 := by
        have hrow : ∀ i : Fin M,
            (∑ j : Fin M, Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) *
              max 0 (1 - |x i - x j| / R M)) ≤ 4 * R M + 1 := by
          intro i
          set K : ℕ := ⌊2 * R M⌋₊
          set Near : Finset (Fin M) :=
            Finset.univ.filter (fun j : Fin M => |(i.val : ℤ) - (j.val : ℤ)| ≤ (K : ℤ))
          have hsum_near : (∑ j : Fin M,
              Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) *
                max 0 (1 - |x i - x j| / R M)) =
              ∑ j ∈ Near,
                Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) *
                  max 0 (1 - |x i - x j| / R M) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro j _ hj_nm
            simp only [Near, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_nm
            have hgt : (K : ℤ) + 1 ≤ |(i.val : ℤ) - (j.val : ℤ)| := by omega
            have hgt_r : 2 * R M < |((i.val : ℝ) - (j.val : ℝ))| := by
              have h1 : 2 * R M < (K : ℝ) + 1 := Nat.lt_floor_add_one _
              have h2 : ((K : ℤ) + 1 : ℝ) ≤ (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) := by
                exact_mod_cast hgt
              push_cast at h2
              linarith
            have hdiv : 1 ≤ |x i - x j| / R M := by
              rw [one_le_div (by linarith)]
              have hxij : |x i - x j| = |((i.val : ℝ) - (j.val : ℝ))| / 2 := by
                simp only [x, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
            have hmax0 : max 0 (1 - |x i - x j| / R M) = 0 := max_eq_left (by linarith)
            rw [hmax0, mul_zero]
          rw [hsum_near]
          have hterm_le1 : ∀ j ∈ Near,
              Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) *
                max 0 (1 - |x i - x j| / R M) ≤ 1 := by
            intro j _
            rw [hcos_one i j]
            have h1 : 1 / (1 + ((x i - x j) / L) ^ 2) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith [sq_nonneg ((x i - x j) / L)]
            have h2 : max 0 (1 - |x i - x j| / R M) ≤ 1 := by
              apply max_le (by norm_num)
              have : 0 ≤ |x i - x j| / R M := div_nonneg (abs_nonneg _) (by linarith)
              linarith
            have h3 : 0 ≤ max 0 (1 - |x i - x j| / R M) := le_max_left _ _
            nlinarith
          have hNear_card : Near.card ≤ 2 * K + 1 := by
            have hinj : Near.card ≤ (Finset.Icc ((i.val : ℤ) - (K : ℤ)) ((i.val : ℤ) + (K : ℤ))).card := by
              refine Finset.card_le_card_of_injOn (fun j : Fin M => (j.val : ℤ)) ?_ ?_
              · intro j hj
                simp only [Near, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [Finset.mem_coe, Finset.mem_Icc]
                rw [abs_le] at hj
                dsimp only
                omega
              · intro a _ b _ heq
                exact Fin.ext (Int.ofNat.inj heq)
            have hIcc : (Finset.Icc ((i.val : ℤ) - (K : ℤ)) ((i.val : ℤ) + (K : ℤ))).card = 2 * K + 1 := by
              rw [Int.card_Icc]; omega
            omega
          calc
            (∑ j ∈ Near, Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) *
                max 0 (1 - |x i - x j| / R M))
                ≤ ∑ _j ∈ Near, (1 : ℝ) := Finset.sum_le_sum hterm_le1
            _ = (Near.card : ℝ) := by simp
            _ ≤ (2 * K + 1 : ℕ) := by exact_mod_cast hNear_card
            _ ≤ 4 * R M + 1 := by
                have hK_le : (K : ℝ) ≤ 2 * R M := Nat.floor_le (by linarith)
                push_cast
                linarith
        rw [div_le_iff₀ hM_pos]
        calc
          (∑ i : Fin M, ∑ j : Fin M,
              Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) *
                max 0 (1 - |x i - x j| / R M))
              ≤ ∑ _i : Fin M, (4 * R M + 1) := Finset.sum_le_sum (fun i _ => hrow i)
          _ = (4 * R M + 1) * (M : ℝ) := by simp; ring
      -- Lower bound F ≥ (1 / 2) * L
      have hF_ge : L / 2 ≤
          (∑ i : Fin M, ∑ j : Fin M,
            Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2)) / (M : ℝ) := by
        set K : ℕ := ⌊2 * L⌋₊
        have hK_le_half : K ≤ M / 2 := by
          have hL_le : 2 * L ≤ (M : ℝ) / 2 - 4 := by
            have hsq : Real.log (Real.sqrt (M : ℝ)) ≤ Real.sqrt (M : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM_pos)
            have hlog : L = 2 * Real.log (Real.sqrt (M : ℝ)) := by
              simp only [L]; rw [Real.log_sqrt hM_pos.le]; ring
            have hrt : 10 ≤ Real.sqrt (M : ℝ) := by
              rw [Real.le_sqrt (by norm_num) hM_pos.le]
              exact_mod_cast hM_ge100
            have hrt2 : 4 * Real.sqrt (M : ℝ) ≤ (M : ℝ) / 2 := by
              have h1 : 8 * Real.sqrt (M : ℝ) ≤ Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := by
                nlinarith
              nlinarith [Real.mul_self_sqrt hM_pos.le]
            linarith
          have hK_r : (K : ℝ) ≤ (M : ℝ) / 2 - 4 := le_trans (Nat.floor_le (by positivity)) hL_le
          have hM_div : (M : ℝ) / 2 - 4 ≤ (M / 2 : ℕ) := by
            have : M ≤ 2 * (M / 2) + 1 := by omega
            have h2 : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          exact_mod_cast le_trans hK_r hM_div
        have hrow_ge : ∀ i : Fin M, i.val < M - K →
            L ≤ ∑ j : Fin M, Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) := by
          intro i hi
          set Sub : Finset (Fin M) :=
            Finset.univ.filter (fun j : Fin M => i.val ≤ j.val ∧ j.val ≤ i.val + K)
          have hsub_le : (∑ j ∈ Sub,
                Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2)) ≤
              ∑ j : Fin M, Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
            intro j _ _
            rw [hcos_one i j]
            positivity
          have hterm_ge : ∀ j ∈ Sub,
              (1 / 2 : ℝ) ≤ Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) := by
            intro j hj
            rw [hcos_one i j]
            simp only [Sub, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hdiff : |x i - x j| ≤ L := by
              have h1 : ((j.val - i.val : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : j.val - i.val ≤ K)
              have h2 : (K : ℝ) ≤ 2 * L := Nat.floor_le (by positivity)
              have h3 : (j.val : ℝ) - (i.val : ℝ) = ((j.val - i.val : ℕ) : ℝ) := by
                rw [Nat.cast_sub hj.1]
              have h4 : |x i - x j| = ((j.val : ℝ) - (i.val : ℝ)) / 2 := by
                simp only [x, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                rw [abs_of_nonpos (by linarith [Nat.cast_le (α := ℝ).mpr hj.1])]
                ring
              linarith
            have hsq : ((x i - x j) / L) ^ 2 ≤ 1 := by
              have h1 : |x i - x j| / L ≤ 1 := (div_le_one hL_pos).mpr hdiff
              have h2 : |(x i - x j) / L| ≤ 1 := by rwa [abs_div, abs_of_pos hL_pos]
              have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
              simpa [sq_abs] using h3
            rw [le_div_iff₀ (by positivity)]
            linarith
          have hSub_card : Sub.card = K + 1 := by
            have hbij : Sub.card = (Finset.Icc i.val (i.val + K)).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj
                simp only [Sub, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_Icc.mpr hj
              · intro a _ b _ heq; exact Fin.ext heq
              · intro k hk
                rw [Finset.mem_Icc] at hk
                refine ⟨⟨k, by omega⟩, ?_, rfl⟩
                simp only [Sub, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hk
            rw [hbij, Nat.card_Icc]
            omega
          have hK_gt : 2 * L < (K : ℝ) + 1 := Nat.lt_floor_add_one _
          calc
            L ≤ ((K + 1 : ℕ) : ℝ) * (1 / 2) := by push_cast; linarith
            _ = ∑ _j ∈ Sub, (1 / 2 : ℝ) := by rw [Finset.sum_const, hSub_card, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Sub, Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) :=
                Finset.sum_le_sum hterm_ge
            _ ≤ ∑ j : Fin M, Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) :=
                hsub_le
        set Good : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => i.val < M - K)
        have hGood_card : Good.card = M - K := by
          have hbij : Good.card = (Finset.range (M - K)).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi
              simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_range.mpr hi
            · intro a _ b _ heq; exact Fin.ext heq
            · intro k hk
              rw [Finset.mem_range] at hk
              refine ⟨⟨k, by omega⟩, ?_, rfl⟩
              simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hk
          rw [hbij, Finset.card_range]
        have hM_sub_ge : (M : ℝ) / 2 ≤ ((M - K : ℕ) : ℝ) := by
          have : M ≤ 2 * (M - K) := by omega
          have h2 : (M : ℝ) ≤ 2 * ((M - K : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        rw [le_div_iff₀ hM_pos]
        calc
          L / 2 * (M : ℝ) = ((M : ℝ) / 2) * L := by ring
          _ ≤ ((M - K : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right hM_sub_ge hL_pos.le
          _ = ∑ _i ∈ Good, L := by rw [Finset.sum_const, hGood_card, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Good, ∑ j : Fin M,
                Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) :=
              Finset.sum_le_sum (fun i hi => by
                simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact hrow_ge i hi)
          _ ≤ ∑ i : Fin M, ∑ j : Fin M,
                Real.cos (4 * Real.pi * (x i - x j)) / (1 + ((x i - x j) / L) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
                Finset.sum_nonneg (fun j _ => by rw [hcos_one i j]; positivity))
      -- Combine: B * (1 + G) ≤ B * (4 * R M + 2) < L / 2 ≤ F
      have hR_lt : R M < L / (20 * B) := by
        have h1 : R M / L < 1 / (20 * B) := hM2
        rwa [div_lt_iff₀ hL_pos, one_div_mul_eq_div] at h1
      have hBR : 4 * B * R M < L / 5 := by
        have := mul_lt_mul_of_pos_left hR_lt (by positivity : 0 < 4 * B)
        have hsimp : 4 * B * (L / (20 * B)) = L / 5 := by field_simp [hB.ne']; ring
        linarith
      have h2B : 2 * B ≤ L / 10 := by linarith
      nlinarith
