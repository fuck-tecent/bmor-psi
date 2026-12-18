import Conjectures.TriangleLogSaving.Mbr15.Tail
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Conjectures.TriangleLogSaving.Mbr15Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

lemma continuous_finset_sum' {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_sum' {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have heq : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have heq : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [heq, Finset.sum_insert hk]
    have h1 := hf k (Finset.mem_insert_self k s)
    have h2 := intervalIntegrable_finset_sum' s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

def K_tail (T : ℕ) (y v : ℝ) : ℂ :=
  (1 / (1 + ((y + v : ℝ) : ℂ) * Complex.I)) * E ((y + v) * (3 * Real.log (T : ℝ))) *
    (tailLeft y v + tailLeft v y)

def K_mid (T : ℕ) (y v : ℝ) : ℂ :=
  (1 / (1 + ((y + v : ℝ) : ℂ) * Complex.I)) *
    ∫ u in (1 / 8 : ℝ)..(7 / 8),
      ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
        E (y * (3 * Real.log (T : ℝ) + Real.log u)) *
        E (v * (3 * Real.log (T : ℝ) + Real.log (1 - u)))

lemma K_eq_tail_add_mid {T : ℕ} (hT : 100 ≤ T) (y v : ℝ) :
    K ((T : ℝ) ^ 3) y v = K_tail T y v + K_mid T y v := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlog3 : Real.log ((T : ℝ) ^ 3) = 3 * Real.log (T : ℝ) := by
    rw [Real.log_pow]; norm_num
  rw [K_eq_beta_integral (pow_pos hTpos 3) y v, hlog3]
  unfold K_tail K_mid
  rw [mul_assoc, ← mul_add]
  congr 1
  let g : ℝ → ℂ := fun u =>
    ((1 / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
      E (y * (3 * Real.log (T : ℝ) + Real.log u)) *
      E (v * (3 * Real.log (T : ℝ) + Real.log (1 - u)))
  have hint_g : IntervalIntegrable g volume 0 1 := by
    have hbeta := Complex.betaIntegral_convergent (u := ρ y) (v := ρ v) (by simp [ρ]) (by simp [ρ])
    have hconst := hbeta.const_mul (E ((y + v) * (3 * Real.log (T : ℝ))))
    refine hconst.congr_ae ?_
    have hne01 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 ∧ u ≠ 1 :=
      (by rw [ae_iff]; simp : ∀ᵐ u : ℝ ∂volume, u ≠ 0).and (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_of_ae hne01, ae_restrict_mem measurableSet_uIoc] with u ⟨hu0, hu1⟩ huI
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at huI
    have hu_pos : 0 < u := huI.1
    have h1u_pos : 0 < 1 - u := lt_of_le_of_ne (sub_nonneg.mpr huI.2) (sub_ne_zero.mpr hu1.symm).symm
    dsimp only [g]
    rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
        cpow_rho_sub_one hu_pos y, cpow_rho_sub_one h1u_pos v]
    have hsqrt : (1 / Real.sqrt u : ℝ) * (1 / Real.sqrt (1 - u)) = 1 / Real.sqrt (u * (1 - u)) := by
      rw [Real.sqrt_mul hu_pos.le]; ring
    have hEcomb : E ((y + v) * (3 * Real.log (T : ℝ))) * E (y * Real.log u) * E (v * Real.log (1 - u)) =
        E (y * (3 * Real.log (T : ℝ) + Real.log u)) * E (v * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
      rw [← E_add, ← E_add, ← E_add]; congr 1; ring
    calc
      E ((y + v) * (3 * Real.log (T : ℝ))) *
          ((((1 / Real.sqrt u : ℝ) : ℂ) * E (y * Real.log u)) *
            (((1 / Real.sqrt (1 - u) : ℝ) : ℂ) * E (v * Real.log (1 - u))))
        = (((1 / Real.sqrt u : ℝ) * (1 / Real.sqrt (1 - u)) : ℝ) : ℂ) *
            (E ((y + v) * (3 * Real.log (T : ℝ))) * E (y * Real.log u) * E (v * Real.log (1 - u))) := by
          push_cast; ring
      _ = ((1 / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
            E (y * (3 * Real.log (T : ℝ) + Real.log u)) *
            E (v * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by rw [hsqrt, hEcomb]; ring
  have hcont_χC : Continuous (fun u : ℝ => (χ u : ℂ)) := Complex.continuous_ofReal.comp continuous_χ
  have hcont_1χC : Continuous (fun u : ℝ => ((1 - χ u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_χ)
  have hint_mid_01 : IntervalIntegrable (fun u => (χ u : ℂ) * g u) volume 0 1 :=
    hint_g.continuousOn_mul hcont_χC.continuousOn
  have hint_tail_01 : IntervalIntegrable (fun u => ((1 - χ u : ℝ) : ℂ) * g u) volume 0 1 :=
    hint_g.continuousOn_mul hcont_1χC.continuousOn
  have hsplit_01 : (∫ u in (0 : ℝ)..1, g u) =
      (∫ u in (0 : ℝ)..1, ((1 - χ u : ℝ) : ℂ) * g u) + (∫ u in (0 : ℝ)..1, (χ u : ℂ) * g u) := by
    rw [← intervalIntegral.integral_add hint_tail_01 hint_mid_01]
    refine intervalIntegral.integral_congr fun u _ => ?_
    push_cast; ring
  have hmid_eq : (∫ u in (0 : ℝ)..1, (χ u : ℂ) * g u) =
      ∫ u in (1 / 8 : ℝ)..(7 / 8),
        ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
          E (y * (3 * Real.log (T : ℝ) + Real.log u)) *
          E (v * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
    have h1 : (∫ u in (0 : ℝ)..1, (χ u : ℂ) * g u) =
        (∫ u in (0 : ℝ)..(1 / 8), (χ u : ℂ) * g u) +
        (∫ u in (1 / 8 : ℝ)..(7 / 8), (χ u : ℂ) * g u) +
        (∫ u in (7 / 8 : ℝ)..1, (χ u : ℂ) * g u) := by
      have ha : IntervalIntegrable (fun u => (χ u : ℂ) * g u) volume 0 (1 / 8) :=
        hint_mid_01.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; norm_num))
      have hb : IntervalIntegrable (fun u => (χ u : ℂ) * g u) volume (1 / 8) (7 / 8) :=
        hint_mid_01.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; norm_num)
          (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; norm_num))
      have hc : IntervalIntegrable (fun u => (χ u : ℂ) * g u) volume (7 / 8) 1 :=
        hint_mid_01.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; norm_num) Set.right_mem_uIcc)
      rw [intervalIntegral.integral_add_adjacent_intervals ha hb,
          intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc]
    have hz1 : (∫ u in (0 : ℝ)..(1 / 8), (χ u : ℂ) * g u) = 0 := by
      have h0 : (∫ _u in (0 : ℝ)..(1 / 8), (0 : ℂ)) = 0 := intervalIntegral.integral_zero
      rw [← h0]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hu
      rw [χ_eq_zero_of_le_eighth hu.2]; simp
    have hz2 : (∫ u in (7 / 8 : ℝ)..1, (χ u : ℂ) * g u) = 0 := by
      have h0 : (∫ _u in (7 / 8 : ℝ)..1, (0 : ℂ)) = 0 := intervalIntegral.integral_zero
      rw [← h0]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (7 / 8 : ℝ) ≤ 1)] at hu
      rw [χ_eq_zero_of_ge_seven_eighths hu.1]; simp
    rw [h1, hz1, hz2, zero_add, add_zero]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [g]; push_cast; ring
  have htail_eq : (∫ u in (0 : ℝ)..1, ((1 - χ u : ℝ) : ℂ) * g u) =
      E ((y + v) * (3 * Real.log (T : ℝ))) * (tailLeft y v + tailLeft v y) := by
    have ha : IntervalIntegrable (fun u => ((1 - χ u : ℝ) : ℂ) * g u) volume 0 (1 / 4) :=
      hint_tail_01.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; norm_num))
    have hb : IntervalIntegrable (fun u => ((1 - χ u : ℝ) : ℂ) * g u) volume (1 / 4) (3 / 4) :=
      hint_tail_01.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; norm_num)
        (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; norm_num))
    have hc : IntervalIntegrable (fun u => ((1 - χ u : ℝ) : ℂ) * g u) volume (3 / 4) 1 :=
      hint_tail_01.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; norm_num) Set.right_mem_uIcc)
    have h1 : (∫ u in (0 : ℝ)..1, ((1 - χ u : ℝ) : ℂ) * g u) =
        (∫ u in (0 : ℝ)..(1 / 4), ((1 - χ u : ℝ) : ℂ) * g u) +
        (∫ u in (1 / 4 : ℝ)..(3 / 4), ((1 - χ u : ℝ) : ℂ) * g u) +
        (∫ u in (3 / 4 : ℝ)..1, ((1 - χ u : ℝ) : ℂ) * g u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals ha hb,
          intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc]
    have hz : (∫ u in (1 / 4 : ℝ)..(3 / 4), ((1 - χ u : ℝ) : ℂ) * g u) = 0 := by
      have h0 : (∫ _u in (1 / 4 : ℝ)..(3 / 4), (0 : ℂ)) = 0 := intervalIntegral.integral_zero
      rw [← h0]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hu
      rw [χ_eq_one_of_Icc hu.1 hu.2]; simp
    have hL : (∫ u in (0 : ℝ)..(1 / 4), ((1 - χ u : ℝ) : ℂ) * g u) =
        E ((y + v) * (3 * Real.log (T : ℝ))) * tailLeft y v := by
      unfold tailLeft
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
      rw [χ_eq_χL_of_le_half (by linarith [hu.2])]
      dsimp only [g]
      have hE : E (y * (3 * Real.log (T : ℝ) + Real.log u)) *
          E (v * (3 * Real.log (T : ℝ) + Real.log (1 - u))) =
          E ((y + v) * (3 * Real.log (T : ℝ))) * E (y * Real.log u + v * Real.log (1 - u)) := by
        rw [← E_add, ← E_add]; congr 1; ring
      calc
        ((1 - χL u : ℝ) : ℂ) * (((1 / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
            E (y * (3 * Real.log (T : ℝ) + Real.log u)) *
            E (v * (3 * Real.log (T : ℝ) + Real.log (1 - u))))
          = (((1 - χL u) / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              (E (y * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (v * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) := by push_cast; ring
        _ = E ((y + v) * (3 * Real.log (T : ℝ))) *
              ((((1 - χL u) / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (y * Real.log u + v * Real.log (1 - u))) := by rw [hE]; ring
    have hR : (∫ u in (3 / 4 : ℝ)..1, ((1 - χ u : ℝ) : ℂ) * g u) =
        E ((y + v) * (3 * Real.log (T : ℝ))) * tailLeft v y := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun w : ℝ => ((1 - χ w : ℝ) : ℂ) * g w) (1 : ℝ) (a := 0) (b := 1 / 4)
      have hsub_num : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
      have hsub_num0 : (1 : ℝ) - 0 = 1 := by norm_num
      rw [hsub_num, hsub_num0] at hsub
      rw [← hsub]
      unfold tailLeft
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hw
      rw [χ_symm, χ_eq_χL_of_le_half (by linarith [hw.2])]
      dsimp only [g]
      rw [sub_sub_cancel, show (1 - w) * w = w * (1 - w) by ring]
      have hE : E (y * (3 * Real.log (T : ℝ) + Real.log (1 - w))) *
          E (v * (3 * Real.log (T : ℝ) + Real.log w)) =
          E ((y + v) * (3 * Real.log (T : ℝ))) * E (v * Real.log w + y * Real.log (1 - w)) := by
        rw [← E_add, ← E_add]; congr 1; ring
      calc
        ((1 - χL w : ℝ) : ℂ) * (((1 / Real.sqrt (w * (1 - w)) : ℝ) : ℂ) *
            E (y * (3 * Real.log (T : ℝ) + Real.log (1 - w))) *
            E (v * (3 * Real.log (T : ℝ) + Real.log w)))
          = (((1 - χL w) / Real.sqrt (w * (1 - w)) : ℝ) : ℂ) *
              (E (y * (3 * Real.log (T : ℝ) + Real.log (1 - w))) *
                E (v * (3 * Real.log (T : ℝ) + Real.log w))) := by push_cast; ring
        _ = E ((y + v) * (3 * Real.log (T : ℝ))) *
              ((((1 - χL w) / Real.sqrt (w * (1 - w)) : ℝ) : ℂ) *
                E (v * Real.log w + y * Real.log (1 - w))) := by rw [hE]; ring
    rw [h1, hz, add_zero, hL, hR, mul_add]
  rw [hsplit_01, htail_eq, hmid_eq]

lemma norm_one_add_mul_I_ge (s : ℝ) : |s| ≤ ‖(1 : ℂ) + (s : ℂ) * Complex.I‖ := by
  have h1 : ((1 : ℂ) + (s : ℂ) * Complex.I).im = s := by simp
  conv_lhs => rw [← h1]
  exact Complex.abs_im_le_norm _


lemma K_tail_le {T : ℕ} (hT : 100 ≤ T) {y v : ℝ}
    (hy : y ∈ Set.Ico (T : ℝ) (2 * T)) (hv : v ∈ Set.Ico (T : ℝ) (2 * T)) :
    ‖K_tail T y v‖ ≤ 12000 / (T : ℝ) ^ 3 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  unfold K_tail
  rw [norm_mul, norm_mul, norm_div, norm_one, norm_E, mul_one]
  have hden : 2 * (T : ℝ) ≤ ‖(1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I‖ := by
    have h := norm_one_add_mul_I_ge (y + v)
    rw [abs_of_nonneg (by linarith [hy.1, hv.1])] at h
    linarith [hy.1, hv.1]
  have hinv : 1 / ‖(1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I‖ ≤ 1 / (2 * (T : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hL1 := norm_tailLeft_le hTpos ⟨hy.1, hy.2.le⟩ ⟨hv.1, hv.2.le⟩
  have hL2 := norm_tailLeft_le hTpos ⟨hv.1, hv.2.le⟩ ⟨hy.1, hy.2.le⟩
  have hsum : ‖tailLeft y v + tailLeft v y‖ ≤ 24000 / (T : ℝ) ^ 2 := by
    have := norm_add_le (tailLeft y v) (tailLeft v y)
    linarith [show 12000 / (T : ℝ) ^ 2 + 12000 / (T : ℝ) ^ 2 = 24000 / (T : ℝ) ^ 2 by ring]
  have hm := mul_le_mul hinv hsum (norm_nonneg _) (by positivity)
  linarith [show 1 / (2 * (T : ℝ)) * (24000 / (T : ℝ) ^ 2) = 12000 / (T : ℝ) ^ 3 by ring]

lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ u in a..b, f u * g u) ^ 2 ≤ (∫ u in a..b, f u ^ 2) * (∫ u in a..b, g u ^ 2) := by
  have hf2 : IntervalIntegrable (fun u => f u ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun u => g u ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun u => f u * g u) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  set A := ∫ u in a..b, f u ^ 2
  set B := ∫ u in a..b, f u * g u
  set C := ∫ u in a..b, g u ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ u in a..b, (t * f u + g u) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
    have hexp : (∫ u in a..b, (t * f u + g u) ^ 2) = A * t ^ 2 + 2 * B * t + C := by
      have hrew : (fun u => (t * f u + g u) ^ 2) =
          fun u => (t ^ 2 * f u ^ 2 + (2 * t) * (f u * g u)) + g u ^ 2 := by
        ext u; ring
      rw [hrew, intervalIntegral.integral_add ((hf2.const_mul _).add (hfg.const_mul _)) hg2,
          intervalIntegral.integral_add (hf2.const_mul _) (hfg.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [A, B, C]; ring
    linarith
  have hAnn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hlt
    push Not at hlt
    rw [hA0, zero_mul] at hlt
    have hBne : B ≠ 0 := by intro h0; rw [h0] at hlt; norm_num at hlt
    have hq := hquad (-(C + 1) / (2 * B))
    rw [hA0, zero_mul, zero_add] at hq
    have hc : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hBne]
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hc, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith


def wFn (T : ℕ) (t : ℝ) : ℂ :=
  (-Complex.I * ((t - (3 / 2 : ℝ) * (T : ℝ) : ℝ) : ℂ)) /
    (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)

def S_r (T : ℕ) (r : ℕ) {n : ℕ} (X : Fin n → ℝ) (u : ℝ) : ℂ :=
  ∑ j : Fin n, (wFn T (X j)) ^ r * E (X j * (3 * Real.log (T : ℝ) + Real.log u))

lemma norm_wFn_le {T : ℕ} (hT : 100 ≤ T) {t R : ℝ}
    (ht : |t - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ)) :
    ‖wFn T t‖ ≤ R / 3 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  unfold wFn
  rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hden : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
    have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
    rw [abs_of_nonneg (by positivity)] at h
    exact h
  have hden_pos : 0 < ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by linarith
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
  have hRnn : 0 ≤ R := by
    have : 0 ≤ R * (T : ℝ) := le_trans (abs_nonneg _) ht
    exact nonneg_of_mul_nonneg_left this hTpos
  nlinarith


def midTerm (T m : ℕ) {n : ℕ} (X : Fin n → ℝ) : ℂ :=
  (1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
    ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℂ) *
      ∫ u in (1 / 8 : ℝ)..(7 / 8),
        ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u)


lemma sum_K_mid_eq_tendsto {T n : ℕ} (hT : 100 ≤ T) {X : Fin n → ℝ}
    (hX_mem : ∀ j, X j ∈ Set.Ico (T : ℝ) (2 * T)) :
    Filter.Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, midTerm T m X)
      Filter.atTop (nhds (∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j))) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hgeom : ∀ (y v : ℝ), y ∈ Set.Ico (T : ℝ) (2 * T) → v ∈ Set.Ico (T : ℝ) (2 * T) →
      ∀ M : ℕ,
        (1 : ℂ) / (1 + ((y + v : ℝ) : ℂ) * Complex.I) -
          (1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
            ∑ m ∈ Finset.range M, (wFn T y + wFn T v) ^ m =
        (1 / (1 + ((y + v : ℝ) : ℂ) * Complex.I)) * (wFn T y + wFn T v) ^ M := by
    intro y v hy hv M
    set D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
    set D : ℂ := 1 + ((y + v : ℝ) : ℂ) * Complex.I
    set z : ℂ := wFn T y + wFn T v
    have hD0_ne : D0 ≠ 0 := by
      intro h0
      have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
      change |3 * (T : ℝ)| ≤ ‖D0‖ at h
      rw [h0, norm_zero] at h
      have : 0 < |3 * (T : ℝ)| := abs_pos.mpr (by positivity)
      linarith
    have hD_ne : D ≠ 0 := by
      intro h0
      have h := norm_one_add_mul_I_ge (y + v)
      change |y + v| ≤ ‖D‖ at h
      rw [h0, norm_zero] at h
      have : 0 < |y + v| := abs_pos.mpr (by linarith [hy.1, hv.1])
      linarith
    have h1mz : 1 - z = D / D0 := by
      rw [eq_div_iff hD0_ne]
      dsimp only [z, D, D0, wFn]
      rw [sub_mul, one_mul, add_mul, div_mul_cancel₀ _ hD0_ne, div_mul_cancel₀ _ hD0_ne]
      push_cast; ring
    have h1mz_ne : 1 - z ≠ 0 := by rw [h1mz]; exact div_ne_zero hD_ne hD0_ne
    have hgs : (1 - z) * ∑ m ∈ Finset.range M, z ^ m = 1 - z ^ M := by
      have h := geom_sum_mul z M
      linear_combination -h
    have hinv : 1 / D = (1 / D0) / (1 - z) := by
      rw [h1mz]; field_simp [hD_ne, hD0_ne]
    rw [hinv]
    field_simp [hD0_ne, h1mz_ne]
    linear_combination -hgs
  have hM_eq : ∀ M : ℕ,
      (∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)) - (∑ m ∈ Finset.range M, midTerm T m X) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((1 / (1 + ((X i + X j : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ M) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
    intro M
    have hmid_exp : ∀ m : ℕ, midTerm T m X =
        ∑ i : Fin n, ∑ j : Fin n,
          ((1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ m) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
      intro m
      unfold midTerm S_r
      have hcont_wt : ContinuousOn (fun u : ℝ => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ))
          (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
        refine Complex.continuous_ofReal.comp_continuousOn (continuous_χ.continuousOn.div ?_ ?_)
        · exact (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
        · intro u hu; exact (Real.sqrt_pos.mpr (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))).ne'
      have hcont_E : ∀ (a : ℝ), ContinuousOn (fun u : ℝ => E (a * (3 * Real.log (T : ℝ) + Real.log u)))
          (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
        intro a
        have hlog : ContinuousOn Real.log (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
          Real.continuousOn_log.mono fun u hu => ne_of_gt (by linarith [hu.1])
        unfold E
        exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlog))))
      have hcont_Erev : ∀ (a : ℝ), ContinuousOn (fun u : ℝ => E (a * (3 * Real.log (T : ℝ) + Real.log (1 - u))))
          (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
        intro a
        exact (hcont_E a).comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hterm_int : ∀ r : ℕ,
          (∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              (∑ i : Fin n, (wFn T (X i)) ^ r * E (X i * (3 * Real.log (T : ℝ) + Real.log u))) *
              (∑ j : Fin n, (wFn T (X j)) ^ (m - r) * E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))))) =
          ∑ i : Fin n, ∑ j : Fin n, (wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
        intro r
        have hrew : ∀ u : ℝ,
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              (∑ i : Fin n, (wFn T (X i)) ^ r * E (X i * (3 * Real.log (T : ℝ) + Real.log u))) *
              (∑ j : Fin n, (wFn T (X j)) ^ (m - r) * E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) =
            ∑ i : Fin n, ∑ j : Fin n,
              ((wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r)) *
                (((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                  E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                  E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) := by
          intro u
          conv_lhs => arg 1; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hrew]
        have hint_ij : ∀ i j : Fin n,
            IntervalIntegrable (fun u => ((wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r)) *
              (((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))))
              volume (1 / 8) (7 / 8) := fun i j =>
          (continuousOn_const.mul ((hcont_wt.mul (hcont_E (X i))).mul (hcont_Erev (X j)))).intervalIntegrable_of_Icc
            (by norm_num)
        rw [integral_finset_sum' Finset.univ fun i _ =>
          intervalIntegrable_finset_sum' Finset.univ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum' Finset.univ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      simp_rw [hterm_int]
      rw [Finset.mul_sum]
      calc
        (∑ r ∈ Finset.range (m + 1),
            1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I) *
              ((Nat.choose m r : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
                (wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r) *
                  ∫ u in (1 / 8 : ℝ)..(7 / 8),
                    ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                      E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                      E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))))
          = ∑ r ∈ Finset.range (m + 1), ∑ i : Fin n, ∑ j : Fin n,
              (1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
                ((wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r) * (Nat.choose m r : ℂ)) *
                ∫ u in (1 / 8 : ℝ)..(7 / 8),
                  ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                    E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                    E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.range (m + 1),
              (1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
                ((wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r) * (Nat.choose m r : ℂ)) *
                ∫ u in (1 / 8 : ℝ)..(7 / 8),
                  ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                    E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                    E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n,
              ((1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ m) *
                ∫ u in (1 / 8 : ℝ)..(7 / 8),
                  ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                    E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                    E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, add_pow]
    simp_rw [hmid_exp]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    have hswap2 : (∑ i : Fin n, ∑ m ∈ Finset.range M, ∑ j : Fin n,
          ((1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ m) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
            ∑ m ∈ Finset.range M, (wFn T (X i) + wFn T (X j)) ^ m) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold K_mid
    rw [← sub_mul, hgeom (X i) (X j) (hX_mem i) (hX_mem j) M]
  -- Bound the remainder norm by C * (1/3)^M -> 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrem_bd : ∀ M : ℕ,
      ‖(∑ m ∈ Finset.range M, midTerm T m X) - ∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)‖ ≤
      ((n : ℝ) ^ 2 * 4) * ((1 / 3 : ℝ) ^ M) := by
    intro M
    rw [norm_sub_rev, hM_eq M]
    have hpt_ij : ∀ i j : Fin n,
        ‖((1 / (1 + ((X i + X j : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ M) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))‖ ≤ 4 * (1 / 3 : ℝ) ^ M := by
      intro i j
      rw [norm_mul, norm_mul, norm_div, norm_one, norm_pow]
      have hden : (1 : ℝ) ≤ ‖(1 : ℂ) + ((X i + X j : ℝ) : ℂ) * Complex.I‖ := by
        have h := norm_one_add_mul_I_ge (X i + X j)
        rw [abs_of_nonneg (by linarith [(hX_mem i).1, (hX_mem j).1])] at h
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
        linarith [(hX_mem i).1, (hX_mem j).1]
      have hinv1 : 1 / ‖(1 : ℂ) + ((X i + X j : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hden
      have hw_sum : ‖wFn T (X i) + wFn T (X j)‖ ≤ 1 / 3 := by
        have hi : |X i - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 2 : ℝ) * (T : ℝ) := by
          rw [abs_le]; constructor <;> linarith [(hX_mem i).1, (hX_mem i).2]
        have hj : |X j - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 2 : ℝ) * (T : ℝ) := by
          rw [abs_le]; constructor <;> linarith [(hX_mem j).1, (hX_mem j).2]
        have h1 := norm_wFn_le hT hi
        have h2 := norm_wFn_le hT hj
        linarith [norm_add_le (wFn T (X i)) (wFn T (X j))]
      have hint_bd : ‖∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))‖ ≤ 4 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4) (fun u hu => by
          rw [Set.uIoc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)] at hu
          rw [norm_mul, norm_mul, norm_E, norm_E, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hpos : 0 < Real.sqrt (u * (1 - u)) :=
            Real.sqrt_pos.mpr (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))
          have hge : 1 / 4 ≤ Real.sqrt (u * (1 - u)) := by
            rw [Real.le_sqrt (by norm_num) (by nlinarith [hu.1, hu.2])]; nlinarith [hu.1, hu.2]
          rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds u).1, div_le_iff₀ hpos]
          linarith [(χ_bounds u).2])).trans ?_
        have : |(7 / 8 : ℝ) - 1 / 8| ≤ 1 := by norm_num
        nlinarith
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hw_sum M
      have hm1 := mul_le_mul hinv1 hpow (by positivity) (by norm_num)
      rw [one_mul] at hm1
      have hm2 := mul_le_mul hm1 hint_bd (norm_nonneg _) (by positivity)
      linarith [show (1 / 3 : ℝ) ^ M * 4 = 4 * (1 / 3 : ℝ) ^ M by ring]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => hpt_ij i j)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [show (n : ℝ) * ((n : ℝ) * (4 * (1 / 3 : ℝ) ^ M)) = ((n : ℝ) ^ 2 * 4) * (1 / 3 : ℝ) ^ M by ring]
  have hzero : Filter.Tendsto (fun M : ℕ => ((n : ℝ) ^ 2 * 4) * ((1 / 3 : ℝ) ^ M)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    simpa using h1.const_mul ((n : ℝ) ^ 2 * 4)
  exact squeeze_zero (fun _ => norm_nonneg _) hrem_bd hzero


end

end Conjectures.TriangleLogSaving.Mbr15Proof
