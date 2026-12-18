import Conjectures.TriangleLogSaving.Mbr04.Tail
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Conjectures.TriangleLogSaving.Mbr04Proof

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

lemma K_tail_diff_le {T : ℕ} (hT : 100 ≤ T) {y1 v1 y2 v2 h : ℝ}
    (hh : 0 ≤ h)
    (hy1 : y1 ∈ Set.Icc (T : ℝ) (2 * T)) (hv1 : v1 ∈ Set.Icc (T : ℝ) (2 * T))
    (hy2 : y2 ∈ Set.Icc (T : ℝ) (2 * T)) (hv2 : v2 ∈ Set.Icc (T : ℝ) (2 * T))
    (hdy : |y1 - y2| ≤ h) (hdv : |v1 - v2| ≤ h) :
    ‖K_tail T y1 v1 - K_tail T y2 v2‖ ≤ 700000 * h * Real.log (T : ℝ) / (T : ℝ) ^ 3 := by
  have hT_r : (100 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hL_ge : (4 : ℝ) ≤ Real.log (T : ℝ) := by
    have h1 : Real.exp 4 ≤ (T : ℝ) := by
      have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have h34 : (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 4
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos 4) h1
  set L := Real.log (T : ℝ)
  set P1 : ℂ := (1 / (1 + ((y1 + v1 : ℝ) : ℂ) * Complex.I)) * E ((y1 + v1) * (3 * L))
  set P2 : ℂ := (1 / (1 + ((y2 + v2 : ℝ) : ℂ) * Complex.I)) * E ((y2 + v2) * (3 * L))
  set B1 : ℂ := tailLeft y1 v1 + tailLeft v1 y1
  set B2 : ℂ := tailLeft y2 v2 + tailLeft v2 y2
  have hsplit : K_tail T y1 v1 - K_tail T y2 v2 = (P1 - P2) * B1 + P2 * (B1 - B2) := by
    unfold K_tail P1 P2 B1 B2 L; ring
  rw [hsplit]
  have hd1_ge : 2 * (T : ℝ) ≤ ‖(1 : ℂ) + ((y1 + v1 : ℝ) : ℂ) * Complex.I‖ := by
    have h := norm_one_add_mul_I_ge (y1 + v1)
    rw [abs_of_nonneg (by linarith [hy1.1, hv1.1])] at h
    linarith [hy1.1, hv1.1]
  have hd2_ge : 2 * (T : ℝ) ≤ ‖(1 : ℂ) + ((y2 + v2 : ℝ) : ℂ) * Complex.I‖ := by
    have h := norm_one_add_mul_I_ge (y2 + v2)
    rw [abs_of_nonneg (by linarith [hy2.1, hv2.1])] at h
    linarith [hy2.1, hv2.1]
  have hP2_bd : ‖P2‖ ≤ 1 / (2 * (T : ℝ)) := by
    dsimp only [P2]
    rw [norm_mul, norm_E, mul_one, norm_div, norm_one]
    exact one_div_le_one_div_of_le (by positivity) hd2_ge
  have hB1_bd : ‖B1‖ ≤ 24000 / (T : ℝ) ^ 2 := by
    dsimp only [B1]
    have h1 := norm_tailLeft_le hTpos hy1 hv1
    have h2 := norm_tailLeft_le hTpos hv1 hy1
    have htri := norm_add_le (tailLeft y1 v1) (tailLeft v1 y1)
    linarith [show 12000 / (T : ℝ) ^ 2 + 12000 / (T : ℝ) ^ 2 = 24000 / (T : ℝ) ^ 2 by ring]
  have hBdiff : ‖B1 - B2‖ ≤ 1000000 * h / (T : ℝ) ^ 2 := by
    dsimp only [B1, B2]
    rw [show tailLeft y1 v1 + tailLeft v1 y1 - (tailLeft y2 v2 + tailLeft v2 y2) =
        (tailLeft y1 v1 - tailLeft y2 v2) + (tailLeft v1 y1 - tailLeft v2 y2) by ring]
    have h1 := tailLeft_lip hT_r hy1 hv1 hy2 hv2
    have h2 := tailLeft_lip hT_r hv1 hy1 hv2 hy2
    have htri := norm_add_le (tailLeft y1 v1 - tailLeft y2 v2) (tailLeft v1 y1 - tailLeft v2 y2)
    have hD : |y1 - y2| + |v1 - v2| ≤ 2 * h := by linarith
    have hD2 : |v1 - v2| + |y1 - y2| ≤ 2 * h := by linarith
    have h1' : ‖tailLeft y1 v1 - tailLeft y2 v2‖ ≤ 500000 * h / (T : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 250000 / (T : ℝ) ^ 2)
      linarith [show 250000 / (T : ℝ) ^ 2 * (2 * h) = 500000 * h / (T : ℝ) ^ 2 by ring]
    have h2' : ‖tailLeft v1 y1 - tailLeft v2 y2‖ ≤ 500000 * h / (T : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ 250000 / (T : ℝ) ^ 2)
      linarith [show 250000 / (T : ℝ) ^ 2 * (2 * h) = 500000 * h / (T : ℝ) ^ 2 by ring]
    linarith [show 500000 * h / (T : ℝ) ^ 2 + 500000 * h / (T : ℝ) ^ 2 = 1000000 * h / (T : ℝ) ^ 2 by ring]
  have hPdiff : ‖P1 - P2‖ ≤ 4 * h * L / (T : ℝ) := by
    dsimp only [P1, P2]
    set z1 : ℂ := 1 + ((y1 + v1 : ℝ) : ℂ) * Complex.I
    set z2 : ℂ := 1 + ((y2 + v2 : ℝ) : ℂ) * Complex.I
    have hz1ne : z1 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hd1_ge; linarith
    have hz2ne : z2 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hd2_ge; linarith
    have hrew : (1 / z1) * E ((y1 + v1) * (3 * L)) - (1 / z2) * E ((y2 + v2) * (3 * L)) =
        ((z2 - z1) / (z1 * z2)) * E ((y1 + v1) * (3 * L)) +
        (1 / z2) * (E ((y1 + v1) * (3 * L)) - E ((y2 + v2) * (3 * L))) := by
      field_simp [hz1ne, hz2ne]; ring
    rw [hrew]
    have hA : ‖((z2 - z1) / (z1 * z2)) * E ((y1 + v1) * (3 * L))‖ ≤ h / (2 * (T : ℝ) ^ 2) := by
      rw [norm_mul, norm_E, mul_one, norm_div, norm_mul]
      have hzd : ‖z2 - z1‖ ≤ 2 * h := by
        have : z2 - z1 = (((y2 + v2) - (y1 + v1) : ℝ) : ℂ) * Complex.I := by
          dsimp only [z1, z2]; push_cast; ring
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [show y2 + v2 - (y1 + v1) = (y2 - y1) + (v2 - v1) by ring]
        have htri := abs_add_le (y2 - y1) (v2 - v1)
        rw [abs_sub_comm y2 y1, abs_sub_comm v2 v1] at htri
        linarith
      have hprod : 4 * (T : ℝ) ^ 2 ≤ ‖z1‖ * ‖z2‖ := by
        have := mul_le_mul hd1_ge hd2_ge (by positivity) (by positivity)
        linarith [show 2 * (T : ℝ) * (2 * (T : ℝ)) = 4 * (T : ℝ) ^ 2 by ring]
      rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hz1ne) (norm_pos_iff.mpr hz2ne)) (by positivity)]
      nlinarith
    have hB : ‖(1 / z2) * (E ((y1 + v1) * (3 * L)) - E ((y2 + v2) * (3 * L)))‖ ≤ 3 * h * L / (T : ℝ) := by
      rw [norm_mul, norm_div, norm_one]
      have h1 : 1 / ‖z2‖ ≤ 1 / (2 * (T : ℝ)) := one_div_le_one_div_of_le (by positivity) hd2_ge
      have h2 : ‖E ((y1 + v1) * (3 * L)) - E ((y2 + v2) * (3 * L))‖ ≤ 6 * h * L := by
        refine (norm_E_sub_E_le _ _).trans ?_
        rw [show (y1 + v1) * (3 * L) - (y2 + v2) * (3 * L) = ((y1 - y2) + (v1 - v2)) * (3 * L) by ring,
            abs_mul, abs_of_nonneg (by linarith : 0 ≤ 3 * L)]
        have htri := abs_add_le (y1 - y2) (v1 - v2)
        nlinarith
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      linarith [show 1 / (2 * (T : ℝ)) * (6 * h * L) = 3 * h * L / (T : ℝ) by ring]
    have h1le : h / (2 * (T : ℝ) ^ 2) ≤ h * L / (T : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hTpos]
      have h2LT : 1 ≤ 2 * L * (T : ℝ) := by nlinarith
      nlinarith [show h * L * (2 * (T : ℝ) ^ 2) = (h * (T : ℝ)) * (2 * L * (T : ℝ)) by ring,
                 mul_nonneg hh hTpos.le]
    have htri := norm_add_le (((z2 - z1) / (z1 * z2)) * E ((y1 + v1) * (3 * L)))
        ((1 / z2) * (E ((y1 + v1) * (3 * L)) - E ((y2 + v2) * (3 * L))))
    linarith [show h * L / (T : ℝ) + 3 * h * L / (T : ℝ) = 4 * h * L / (T : ℝ) by ring]
  have h1 : ‖(P1 - P2) * B1‖ ≤ 96000 * h * L / (T : ℝ) ^ 3 := by
    rw [norm_mul]
    have hmul := mul_le_mul hPdiff hB1_bd (norm_nonneg _) (by positivity)
    linarith [show 4 * h * L / (T : ℝ) * (24000 / (T : ℝ) ^ 2) = 96000 * h * L / (T : ℝ) ^ 3 by ring]
  have h2 : ‖P2 * (B1 - B2)‖ ≤ 500000 * h / (T : ℝ) ^ 3 := by
    rw [norm_mul]
    have hmul := mul_le_mul hP2_bd hBdiff (norm_nonneg _) (by positivity)
    linarith [show 1 / (2 * (T : ℝ)) * (1000000 * h / (T : ℝ) ^ 2) = 500000 * h / (T : ℝ) ^ 3 by ring]
  have h2' : 500000 * h / (T : ℝ) ^ 3 ≤ 500000 * h * L / (T : ℝ) ^ 3 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have htri := norm_add_le ((P1 - P2) * B1) (P2 * (B1 - B2))
  have hsum : 96000 * h * L / (T : ℝ) ^ 3 + 500000 * h * L / (T : ℝ) ^ 3 ≤
      700000 * h * L / (T : ℝ) ^ 3 := by
    have : 0 ≤ h * L / (T : ℝ) ^ 3 := by positivity
    linarith [show 96000 * h * L / (T : ℝ) ^ 3 = 96000 * (h * L / (T : ℝ) ^ 3) by ring,
              show 500000 * h * L / (T : ℝ) ^ 3 = 500000 * (h * L / (T : ℝ) ^ 3) by ring,
              show 700000 * h * L / (T : ℝ) ^ 3 = 700000 * (h * L / (T : ℝ) ^ 3) by ring]
  linarith

lemma good_card_le {T n : ℕ} {X : Fin n → ℝ} {B : ℝ}
    (hX_mem : ∀ j, X j ∈ Set.Ico (T : ℝ) (2 * T))
    (hX_den : ∀ a : ℝ, ((Finset.univ.filter fun j => X j ∈ Set.Ico a (a + 1)).card : ℝ) ≤ B) :
    (n : ℝ) ≤ (T : ℝ) * B := by
  have hcov : (Finset.univ : Finset (Fin n)) ⊆
      (Finset.range T).biUnion (fun k => Finset.univ.filter fun j =>
        X j ∈ Set.Ico ((T : ℝ) + (k : ℝ)) ((T : ℝ) + (k : ℝ) + 1)) := by
    intro j _
    rw [Finset.mem_biUnion]
    set k : ℕ := Nat.floor (X j - (T : ℝ))
    have hdiff_nn : 0 ≤ X j - (T : ℝ) := sub_nonneg.mpr (hX_mem j).1
    have hdiff_lt : X j - (T : ℝ) < (T : ℝ) := by linarith [(hX_mem j).2]
    have hk_lt : k < T := (Nat.floor_lt hdiff_nn).mpr hdiff_lt
    refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    have hfl1 : (k : ℝ) ≤ X j - (T : ℝ) := Nat.floor_le hdiff_nn
    have hfl2 : X j - (T : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    exact ⟨by linarith, by linarith⟩
  have hcard : (n : ℝ) ≤ ∑ k ∈ Finset.range T,
      ((Finset.univ.filter fun j =>
        X j ∈ Set.Ico ((T : ℝ) + (k : ℝ)) ((T : ℝ) + (k : ℝ) + 1)).card : ℝ) := by
    have h1 : n ≤ ((Finset.range T).biUnion (fun k => Finset.univ.filter fun j =>
        X j ∈ Set.Ico ((T : ℝ) + (k : ℝ)) ((T : ℝ) + (k : ℝ) + 1))).card := by
      simpa using Finset.card_le_card hcov
    have h2 := h1.trans (Finset.card_biUnion_le)
    exact_mod_cast h2
  calc
    (n : ℝ) ≤ ∑ k ∈ Finset.range T,
        ((Finset.univ.filter fun j =>
          X j ∈ Set.Ico ((T : ℝ) + (k : ℝ)) ((T : ℝ) + (k : ℝ) + 1)).card : ℝ) := hcard
    _ ≤ ∑ _k ∈ Finset.range T, B := Finset.sum_le_sum fun k _ => hX_den ((T : ℝ) + (k : ℝ))
    _ = (T : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma sum_K_tail_diff_le {T n : ℕ} (hT : 100 ≤ T) {X Y : Fin n → ℝ} {h : ℝ}
    (hh : 0 ≤ h)
    (hX_mem : ∀ j, X j ∈ Set.Ico (T : ℝ) (2 * T))
    (hX_den : ∀ a : ℝ, ((Finset.univ.filter fun j => X j ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hY_mem : ∀ j, Y j ∈ Set.Ico (T : ℝ) (2 * T))
    (hXY : ∀ j, |X j - Y j| ≤ h) :
    ‖∑ i : Fin n, ∑ j : Fin n, (K_tail T (X i) (X j) - K_tail T (Y i) (Y j))‖ ≤
      70000000 * h * Real.log (T : ℝ) ^ 3 / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hLnn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hn : (n : ℝ) ≤ 10 * (T : ℝ) * Real.log (T : ℝ) := by
    have := good_card_le hX_mem hX_den
    linarith
  calc
    ‖∑ i : Fin n, ∑ j : Fin n, (K_tail T (X i) (X j) - K_tail T (Y i) (Y j))‖
      ≤ ∑ i : Fin n, ∑ j : Fin n, ‖K_tail T (X i) (X j) - K_tail T (Y i) (Y j)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (700000 * h * Real.log (T : ℝ) / (T : ℝ) ^ 3) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact K_tail_diff_le hT hh ⟨(hX_mem i).1, (hX_mem i).2.le⟩ ⟨(hX_mem j).1, (hX_mem j).2.le⟩
          ⟨(hY_mem i).1, (hY_mem i).2.le⟩ ⟨(hY_mem j).1, (hY_mem j).2.le⟩ (hXY i) (hXY j)
    _ = (n : ℝ) ^ 2 * (700000 * h * Real.log (T : ℝ) / (T : ℝ) ^ 3) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (10 * (T : ℝ) * Real.log (T : ℝ)) ^ 2 * (700000 * h * Real.log (T : ℝ) / (T : ℝ) ^ 3) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2) (by positivity)
    _ = 70000000 * h * Real.log (T : ℝ) ^ 3 / (T : ℝ) := by
        field_simp [hTpos.ne']; ring

/-! ### Elementary Cauchy-Schwarz and Fejer L2 bound -/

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

lemma fejer_integral_val (ξ : ℝ) :
    (∫ x in (-4 : ℝ)..4, ((1 - |x| / 4 : ℝ) : ℂ) * E (ξ * x)) =
      (((if ξ = 0 then (4 : ℝ) else (1 - Real.cos (4 * ξ)) / (2 * ξ ^ 2)) : ℝ) : ℂ) := by
  have hcont : Continuous (fun x : ℝ => ((1 - |x| / 4 : ℝ) : ℂ) * E (ξ * x)) := by
    unfold E; fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-4) 0) (hcont.intervalIntegrable (μ := volume) 0 4)
  rw [← hsplit]
  have hneg : (∫ x in (-4 : ℝ)..0, ((1 - |x| / 4 : ℝ) : ℂ) * E (ξ * x)) =
      ∫ x in (0 : ℝ)..4, ((1 - x / 4 : ℝ) : ℂ) * E (-(ξ * x)) := by
    have h := intervalIntegral.integral_comp_neg
      (fun x : ℝ => ((1 - |x| / 4 : ℝ) : ℂ) * E (ξ * x)) (a := 0) (b := 4)
    simp only [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hx
    rw [abs_neg, abs_of_nonneg hx.1, mul_neg]
  have hpos : (∫ x in (0 : ℝ)..4, ((1 - |x| / 4 : ℝ) : ℂ) * E (ξ * x)) =
      ∫ x in (0 : ℝ)..4, ((1 - x / 4 : ℝ) : ℂ) * E (ξ * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hx
    rw [abs_of_nonneg hx.1]
  rw [hneg, hpos]
  have hc1 : Continuous (fun x : ℝ => ((1 - x / 4 : ℝ) : ℂ) * E (-(ξ * x))) := by unfold E; fun_prop
  have hc2 : Continuous (fun x : ℝ => ((1 - x / 4 : ℝ) : ℂ) * E (ξ * x)) := by unfold E; fun_prop
  rw [← intervalIntegral.integral_add (hc1.intervalIntegrable 0 4) (hc2.intervalIntegrable 0 4)]
  have hcos_eq : ∀ x : ℝ, ((1 - x / 4 : ℝ) : ℂ) * E (-(ξ * x)) + ((1 - x / 4 : ℝ) : ℂ) * E (ξ * x) =
      (((2 * (1 - x / 4) * Real.cos (ξ * x) : ℝ) : ℂ)) := by
    intro x
    unfold E
    have h1 : Complex.exp (Complex.I * ((-(ξ * x) : ℝ) : ℂ)) + Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) =
        (2 * Real.cos (ξ * x) : ℂ) := by
      push_cast
      have he1 : Complex.exp (Complex.I * -((ξ : ℂ) * (x : ℂ))) =
          Complex.exp (-((ξ : ℂ) * (x : ℂ)) * Complex.I) := by congr 1; ring
      have he2 : Complex.exp (Complex.I * ((ξ : ℂ) * (x : ℂ))) =
          Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) := by congr 1; ring
      rw [he1, he2, Complex.cos]
      ring
    calc
      ((1 - x / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(ξ * x) : ℝ) : ℂ)) +
          ((1 - x / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ))
        = ((1 - x / 4 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-(ξ * x) : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ))) := by ring
      _ = ((1 - x / 4 : ℝ) : ℂ) * (2 * Real.cos (ξ * x) : ℂ) := by rw [h1]
      _ = (((2 * (1 - x / 4) * Real.cos (ξ * x) : ℝ) : ℂ)) := by push_cast; ring
  simp_rw [hcos_eq]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  by_cases hξ : ξ = 0
  · subst hξ
    rw [ite_eq_left rfl]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 4,
        HasDerivAt (fun t : ℝ => 2 * t - t ^ 2 / 4) (2 * (1 - x / 4) * Real.cos (0 * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        exact ((hasDerivAt_id' x).const_mul 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (2 * x / 4) x := by
        exact ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring)
      refine (h1.sub h2).congr_deriv ?_
      simp; ring
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => 2 * (1 - x / 4) * Real.cos (0 * x)).intervalIntegrable 0 4)
    rw [hEq]; norm_num
  · rw [ite_eq_right hξ]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 4,
        HasDerivAt
          (fun t : ℝ => 2 * ((1 - t / 4) * Real.sin (ξ * t) / ξ - Real.cos (ξ * t) / (4 * ξ ^ 2)))
          (2 * (1 - x / 4) * Real.cos (ξ * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => ξ * t) ξ x :=
        ((hasDerivAt_id' x).const_mul ξ).congr_deriv (by ring)
      have h1 : HasDerivAt (fun t : ℝ => 1 - t / 4) (-(1 / 4 : ℝ)) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).div_const 4)).congr_deriv (by ring)
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (ξ * t)) (Real.cos (ξ * x) * ξ) x :=
        (Real.hasDerivAt_sin (ξ * x)).comp x hlin
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (ξ * t)) (-Real.sin (ξ * x) * ξ) x :=
        (Real.hasDerivAt_cos (ξ * x)).comp x hlin
      have hA := (h1.mul hsin).div_const ξ
      have hB := hcos.div_const (4 * ξ ^ 2)
      refine ((hA.sub hB).const_mul 2).congr_deriv ?_
      field_simp [hξ]
      ring
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => 2 * (1 - x / 4) * Real.cos (ξ * x)).intervalIntegrable 0 4)
    rw [hEq]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero]
    field_simp [hξ]
    ring

lemma fejer_val_bound (ξ : ℝ) :
    0 ≤ (if ξ = 0 then (4 : ℝ) else (1 - Real.cos (4 * ξ)) / (2 * ξ ^ 2)) ∧
    (if ξ = 0 then (4 : ℝ) else (1 - Real.cos (4 * ξ)) / (2 * ξ ^ 2)) ≤ 8 / (1 + ξ ^ 2) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp; norm_num
  · rw [ite_eq_right hξ]
    have h1mc : 0 ≤ 1 - Real.cos (4 * ξ) := by linarith [Real.cos_le_one (4 * ξ)]
    refine ⟨div_nonneg h1mc (by positivity), ?_⟩
    by_cases hle : |ξ| ≤ 1
    · have hsq : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
      have hcos_bd : 1 - Real.cos (4 * ξ) ≤ (4 * ξ) ^ 2 / 2 := by
        have hsin := Real.sin_le (abs_nonneg (2 * ξ))
        have h1 : 1 - Real.cos (4 * ξ) = 2 * Real.sin (2 * ξ) ^ 2 := by
          rw [show 4 * ξ = 2 * (2 * ξ) by ring, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (2 * ξ)]
        rw [h1]
        have h2 : |Real.sin (2 * ξ)| ≤ |2 * ξ| := by
          simpa [Real.abs_sin_le_abs] using Real.abs_sin_le_abs (x := 2 * ξ)
        have h3 : Real.sin (2 * ξ) ^ 2 ≤ (2 * ξ) ^ 2 := by
          rw [← sq_abs (Real.sin (2 * ξ)), ← sq_abs (2 * ξ)]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        linarith
      have h4 : (1 - Real.cos (4 * ξ)) / (2 * ξ ^ 2) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [show (4 * ξ) ^ 2 / 2 = 4 * (2 * ξ ^ 2) by ring]
      have h8 : (4 : ℝ) ≤ 8 / (1 + ξ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    · push Not at hle
      have hsq : 1 ≤ ξ ^ 2 := by nlinarith [sq_abs ξ]
      have h2 : 1 - Real.cos (4 * ξ) ≤ 2 := by linarith [Real.neg_one_le_cos (4 * ξ)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

lemma sum_inv_one_add_sq_le {n : ℕ} {Z : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hZ : ∀ a : ℝ, ((Finset.univ.filter fun k => Z k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ B)
    (j : Fin n) :
    (∑ k : Fin n, 1 / (1 + (Z k - Z j) ^ 2)) ≤ 6 * B := by
  let fl : Fin n → ℤ := fun k => Int.floor (Z k - Z j)
  let M : Finset ℤ := Finset.univ.image fl
  let K : ℕ := M.sup (fun m => m.natAbs) + 2
  have hsub : M ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    intro m hm
    rw [Finset.mem_Icc]
    have hle : m.natAbs ≤ M.sup (fun x => x.natAbs) := Finset.le_sup hm
    have hK : (m.natAbs : ℤ) ≤ (K : ℤ) := by omega
    have habs : -(m.natAbs : ℤ) ≤ m ∧ m ≤ (m.natAbs : ℤ) := by
      rcases Int.natAbs_eq m with h | h <;> omega
    omega
  have hgroup : (∑ k : Fin n, 1 / (1 + (Z k - Z j) ^ 2)) =
      ∑ m ∈ M, ∑ k ∈ Finset.univ.filter (fun k => fl k = m), 1 / (1 + (Z k - Z j) ^ 2) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_image_of_mem fl (Finset.mem_univ k))]
  let w : ℤ → ℝ := fun m =>
    if m = -1 ∨ m = 0 then 1
    else if 1 ≤ m then 1 / (1 + (m : ℝ) ^ 2)
    else 1 / (1 + ((m + 1 : ℤ) : ℝ) ^ 2)
  have hfiber_le : ∀ m ∈ M,
      (∑ k ∈ Finset.univ.filter (fun k => fl k = m), 1 / (1 + (Z k - Z j) ^ 2)) ≤ B * w m := by
    intro m _
    have hterm : ∀ k ∈ Finset.univ.filter (fun k => fl k = m),
        1 / (1 + (Z k - Z j) ^ 2) ≤ w m := by
      intro k hk
      have hfl : Int.floor (Z k - Z j) = m := (Finset.mem_filter.mp hk).2
      have hlo : (m : ℝ) ≤ Z k - Z j := by rw [← hfl]; exact Int.floor_le _
      have hhi : Z k - Z j < (m : ℝ) + 1 := by rw [← hfl]; exact Int.lt_floor_add_one _
      dsimp only [w]
      split_ifs with h0 h1
      · rw [div_le_one (by positivity)]; nlinarith
      · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      · have hm2 : m ≤ -2 := by omega
        have hm1 : ((m + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : m + 1 ≤ 0)
        have hhi' : Z k - Z j ≤ ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
    have hcard_le : ((Finset.univ.filter (fun k => fl k = m)).card : ℝ) ≤ B := by
      have hsub_f : Finset.univ.filter (fun k => fl k = m) ⊆
          Finset.univ.filter (fun k => Z k ∈ Set.Ico (Z j + (m : ℝ)) (Z j + (m : ℝ) + 1)) := by
        intro k hk
        have hfl : Int.floor (Z k - Z j) = m := (Finset.mem_filter.mp hk).2
        have hlo : (m : ℝ) ≤ Z k - Z j := by rw [← hfl]; exact Int.floor_le _
        have hhi : Z k - Z j < (m : ℝ) + 1 := by rw [← hfl]; exact Int.lt_floor_add_one _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨by linarith, by linarith⟩⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub_f) (hZ (Z j + (m : ℝ)))
    have hwnn : 0 ≤ w m := by dsimp only [w]; split_ifs <;> positivity
    calc
      (∑ k ∈ Finset.univ.filter (fun k => fl k = m), 1 / (1 + (Z k - Z j) ^ 2))
        ≤ ∑ _k ∈ Finset.univ.filter (fun k => fl k = m), w m := Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (fun k => fl k = m)).card : ℝ) * w m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * w m := mul_le_mul_of_nonneg_right hcard_le hwnn
  have hsum_w : (∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), w m) ≤ 6 := by
    have htail : ∀ N : ℕ, 2 ≤ N → (∑ r ∈ Finset.Icc 2 N, (1 : ℝ) / (1 + (r : ℝ) ^ 2)) ≤ 1 := by
      intro N hN
      have htele : ∀ r ∈ Finset.Icc 2 N,
          (1 : ℝ) / (1 + (r : ℝ) ^ 2) ≤ 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
        intro r hr
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrr : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        have hr1p : 0 < (r : ℝ) - 1 := by linarith
        have hrp : 0 < (r : ℝ) := by linarith
        rw [show 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / (((r : ℝ) - 1) * (r : ℝ)) by
          field_simp [hr1p.ne', hrp.ne']; ring]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      refine (Finset.sum_le_sum htele).trans ?_
      have hind : ∀ M : ℕ, 1 ≤ M →
          (∑ r ∈ Finset.Icc 2 (M + 1), ((1 : ℝ) / ((r : ℝ) - 1) - 1 / (r : ℝ))) = 1 - 1 / ((M : ℝ) + 1) := by
        intro M hM
        induction M with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; norm_num
          · have hm1 : 1 ≤ m := by omega
            have hIcc : Finset.Icc 2 (m + 1 + 1) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih hm1]
            push_cast; ring
      have hN1 : 1 ≤ N - 1 := by omega
      have hNeq : N = (N - 1) + 1 := by omega
      rw [hNeq, hind (N - 1) hN1]
      have : (0 : ℝ) ≤ 1 / (((N - 1 : ℕ) : ℝ) + 1) := by positivity
      linarith
    have hsplit_Icc : (∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), w m) =
        (∑ r ∈ Finset.Icc 2 K, w (-(r : ℤ))) + w (-1) + w 0 + w 1 + (∑ r ∈ Finset.Icc 2 K, w (r : ℤ)) := by
      have hK2 : 2 ≤ K := by omega
      let Sneg := (Finset.Icc 2 K).image (fun r : ℕ => -(r : ℤ))
      let Spos := (Finset.Icc 2 K).image (fun r : ℕ => (r : ℤ))
      let Smid : Finset ℤ := {-1, 0, 1}
      have hunion : Finset.Icc (-(K : ℤ)) (K : ℤ) = Sneg ∪ (Smid ∪ Spos) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Sneg, Spos, Smid]
        constructor
        · intro ⟨hlo, hhi⟩
          by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
          · right; left; exact hm
          · by_cases hpos : 2 ≤ m
            · right; right; exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
            · left; exact ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨r, ⟨hr1, hr2⟩, rfl⟩ | (rfl | rfl | rfl) | ⟨r, ⟨hr1, hr2⟩, rfl⟩) <;> omega
      have hd1 : Disjoint Sneg (Smid ∪ Spos) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Sneg, Smid, Spos, Finset.mem_image, Finset.mem_Icc, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with ⟨r, ⟨hr1, _⟩, rfl⟩
        rcases hm2 with (h | h | h) | ⟨s, ⟨hs1, _⟩, h⟩ <;> omega
      have hd2 : Disjoint Smid Spos := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Smid, Spos, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton] at hm1 hm2
        rcases hm2 with ⟨s, ⟨hs1, _⟩, rfl⟩
        rcases hm1 with h | h | h <;> omega
      rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2]
      have hneg_eq : ∑ m ∈ Sneg, w m = ∑ r ∈ Finset.Icc 2 K, w (-(r : ℤ)) :=
        Finset.sum_image (fun a _ b _ h => by omega)
      have hpos_eq : ∑ m ∈ Spos, w m = ∑ r ∈ Finset.Icc 2 K, w (r : ℤ) :=
        Finset.sum_image (fun a _ b _ h => by omega)
      have hmid_eq : ∑ m ∈ Smid, w m = w (-1) + w 0 + w 1 := by
        dsimp only [Smid]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [hneg_eq, hpos_eq, hmid_eq]; ring
    rw [hsplit_Icc]
    have hw_m1 : w (-1) = 1 := by simp [w]
    have hw_0 : w 0 = 1 := by simp [w]
    have hw_1 : w 1 ≤ 1 := by simp [w]; norm_num
    have hpos_sum : (∑ r ∈ Finset.Icc 2 K, w (r : ℤ)) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun r hr => ?_) (htail K (by omega))
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      dsimp only [w]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
    have hneg_sum : (∑ r ∈ Finset.Icc 2 K, w (-(r : ℤ))) ≤ 2 := by
      have h1 : ∀ r ∈ Finset.Icc 2 K, w (-(r : ℤ)) = 1 / (1 + ((r - 1 : ℕ) : ℝ) ^ 2) := by
        intro r hr
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        dsimp only [w]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hcast : ((-(r : ℤ) + 1 : ℤ) : ℝ) = -((r - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
        rw [hcast, neg_sq]
      rw [Finset.sum_congr rfl h1]
      have hshift : (∑ r ∈ Finset.Icc 2 K, (1 : ℝ) / (1 + ((r - 1 : ℕ) : ℝ) ^ 2)) =
          (1 : ℝ) / (1 + (1 : ℝ) ^ 2) + ∑ s ∈ Finset.Icc 2 (K - 1), (1 : ℝ) / (1 + (s : ℝ) ^ 2) := by
        have hIcc : Finset.Icc 2 K = insert 2 (Finset.Icc 3 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro s hs; simp only [Finset.mem_Icc] at hs
          exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r _; rfl
      rw [hshift]
      by_cases hK3 : 2 ≤ K - 1
      · have := htail (K - 1) hK3; linarith
      · have hemp : Finset.Icc 2 (K - 1) = ∅ := by ext x; simp; omega
        rw [hemp, Finset.sum_empty]; norm_num
    linarith
  rw [hgroup]
  calc
    (∑ m ∈ M, ∑ k ∈ Finset.univ.filter (fun k => fl k = m), 1 / (1 + (Z k - Z j) ^ 2))
      ≤ ∑ m ∈ M, B * w m := Finset.sum_le_sum hfiber_le
    _ = B * ∑ m ∈ M, w m := by rw [← Finset.mul_sum]
    _ ≤ B * ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), w m := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by
          dsimp only [w]; split_ifs <;> positivity
    _ ≤ B * 6 := mul_le_mul_of_nonneg_left hsum_w hB
    _ = 6 * B := by ring

lemma fejer_l2_bound {n : ℕ} {Z : Fin n → ℝ} {c : Fin n → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hZ : ∀ a : ℝ, ((Finset.univ.filter fun k => Z k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ B) :
    (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖∑ j : Fin n, c j * E (Z j * Real.log u)‖ ^ 2) ≤
      192 * B * ∑ j : Fin n, ‖c j‖ ^ 2 := by
  have hexp3 : Real.exp (-3) ≤ 1 / 8 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he1 3
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he3
  let F : ℝ → ℝ := fun u => ‖∑ j : Fin n, c j * E (Z j * Real.log u)‖ ^ 2
  have hF_cont : ContinuousOn F (Set.Icc (Real.exp (-3)) 1) := by
    refine ContinuousOn.pow ?_ 2
    refine ContinuousOn.norm ?_
    refine continuousOn_finset_sum' Finset.univ fun j _ => ?_
    refine continuousOn_const.mul ?_
    unfold E
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine continuousOn_const.mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_const.mul ?_
    exact Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-3)) hu.1)
  have h1 : (∫ u in (1 / 8 : ℝ)..(7 / 8), F u) ≤ ∫ u in (Real.exp (-3))..1, F u := by
    have hint : IntervalIntegrable F volume (Real.exp (-3)) 1 :=
      hF_cont.intervalIntegrable_of_Icc (by linarith : Real.exp (-3) ≤ 1)
    have hsub1 : IntervalIntegrable F volume (Real.exp (-3)) (1 / 8) :=
      hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hexp3, by norm_num⟩))
    have hsub2 : IntervalIntegrable F volume (1 / 8) (7 / 8) :=
      hint.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hexp3, by norm_num⟩)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by norm_num⟩))
    have hsub3 : IntervalIntegrable F volume (7 / 8) 1 :=
      hint.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by norm_num⟩) Set.right_mem_uIcc)
    have hsplit : (∫ u in (Real.exp (-3))..1, F u) =
        (∫ u in (Real.exp (-3))..(1 / 8), F u) + (∫ u in (1 / 8 : ℝ)..(7 / 8), F u) +
        (∫ u in (7 / 8 : ℝ)..1, F u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2,
          intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3]
    have hnn1 : 0 ≤ ∫ u in (Real.exp (-3))..(1 / 8), F u :=
      intervalIntegral.integral_nonneg hexp3 fun _ _ => sq_nonneg _
    have hnn3 : 0 ≤ ∫ u in (7 / 8 : ℝ)..1, F u :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    linarith
  have hS_cont : Continuous fun x : ℝ => ∑ j : Fin n, c j * E (-Z j * x) :=
    continuous_finset_sum' Finset.univ fun j _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hS2_cont : Continuous fun x : ℝ => ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2 :=
    (hS_cont.norm).pow 2
  have h2 : (∫ u in (Real.exp (-3))..1, F u) ≤
      ∫ x in (0 : ℝ)..3, ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2 := by
    have hcov : (∫ x in (0 : ℝ)..3, F (Real.exp (-x)) * (-Real.exp (-x))) =
        ∫ u in (Real.exp 0)..(Real.exp (-3)), F u := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 3,
          HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        intro x _
        exact (hasDerivAt_neg x).exp.congr_deriv (by ring)
      have hcont' : ContinuousOn (fun t : ℝ => -Real.exp (-t)) (Set.uIcc (0 : ℝ) 3) :=
        (Real.continuous_exp.comp continuous_neg).neg.continuousOn
      have hF_im : ContinuousOn F ((fun t : ℝ => Real.exp (-t)) '' Set.uIcc (0 : ℝ) 3) := by
        refine hF_cont.mono ?_
        rintro u ⟨x, hx, rfl⟩
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hx
        exact ⟨Real.exp_le_exp.mpr (by linarith [hx.2]), by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hx.1])⟩
      simpa using intervalIntegral.integral_comp_mul_deriv' hderiv hcont' hF_im
    rw [Real.exp_zero, intervalIntegral.integral_symm (a := Real.exp (-3)) (b := 1)] at hcov
    have hcov2 : -(∫ x in (0 : ℝ)..3, Real.exp (-x) * F (Real.exp (-x))) =
        -(∫ u in (Real.exp (-3))..1, F u) := by
      rw [← hcov, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => by ring
    have heq_int : (∫ u in (Real.exp (-3))..1, F u) =
        ∫ x in (0 : ℝ)..3, Real.exp (-x) * ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2 := by
      have hneg := congrArg Neg.neg hcov2
      simp only [neg_neg] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [F]
      simp only [Real.log_exp]
      have hsum : (∑ j : Fin n, c j * E (Z j * -x)) = ∑ j : Fin n, c j * E (-Z j * x) :=
        Finset.sum_congr rfl fun j _ => by congr 2; ring
      rw [hsum]
    rw [heq_int]
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun x hx => ?_
    · exact ((Real.continuous_exp.comp continuous_neg).mul hS2_cont).intervalIntegrable 0 3
    · exact hS2_cont.intervalIntegrable 0 3
    · have hexp_le : Real.exp (-x) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hx.1])
      nlinarith [sq_nonneg ‖∑ j : Fin n, c j * E (-Z j * x)‖]
  have h3 : (∫ x in (0 : ℝ)..3, ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2) ≤
      4 * ∫ x in (-4 : ℝ)..4, (1 - |x| / 4) * ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2 := by
    let g : ℝ → ℝ := fun x => (1 - |x| / 4) * ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2
    have hg_cont : Continuous g :=
      (continuous_const.sub (continuous_abs.div_const 4)).mul hS2_cont
    have h03 : (∫ x in (0 : ℝ)..3, ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2) ≤
        4 * ∫ x in (0 : ℝ)..3, g x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun x hx => ?_
      · exact hS2_cont.intervalIntegrable 0 3
      · exact (continuous_const.mul hg_cont).intervalIntegrable 0 3
      · dsimp only [g]
        rw [abs_of_nonneg hx.1]
        have : 1 ≤ 4 * (1 - x / 4) := by linarith [hx.2]
        nlinarith [sq_nonneg ‖∑ j : Fin n, c j * E (-Z j * x)‖]
    have hsplit : (∫ x in (-4 : ℝ)..4, g x) =
        (∫ x in (-4 : ℝ)..0, g x) + (∫ x in (0 : ℝ)..3, g x) + (∫ x in (3 : ℝ)..4, g x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (-4) 0) (hg_cont.intervalIntegrable 0 3),
          intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (-4) 3) (hg_cont.intervalIntegrable 3 4)]
    have hnn1 : 0 ≤ ∫ x in (-4 : ℝ)..0, g x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x hx => by
        dsimp only [g]
        have : |x| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        exact mul_nonneg (by linarith) (sq_nonneg _)
    have hnn2 : 0 ≤ ∫ x in (3 : ℝ)..4, g x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x hx => by
        dsimp only [g]
        have : |x| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        exact mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have h4 : (∫ x in (-4 : ℝ)..4, (1 - |x| / 4) * ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2) ≤
      48 * B * ∑ j : Fin n, ‖c j‖ ^ 2 := by
    have hsq_eq : ∀ x : ℝ, (1 - |x| / 4) * ‖∑ j : Fin n, c j * E (-Z j * x)‖ ^ 2 =
        (∑ j : Fin n, ∑ k : Fin n,
          (c j * starRingEnd ℂ (c k)) * (((1 - |x| / 4 : ℝ) : ℂ) * E ((Z k - Z j) * x))).re := by
      intro x
      set S : ℂ := ∑ j : Fin n, c j * E (-Z j * x)
      have hS2 : (‖S‖ ^ 2 : ℝ) = (S * starRingEnd ℂ S).re := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hS2]
      have hprod : S * starRingEnd ℂ S = ∑ j : Fin n, ∑ k : Fin n,
          (c j * starRingEnd ℂ (c k)) * E ((Z k - Z j) * x) := by
        dsimp only [S]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, ← E_neg]
        have hE : E (-Z j * x) * E (-(-Z k * x)) = E ((Z k - Z j) * x) := by
          rw [← E_add]; congr 1; ring
        calc
          c j * E (-Z j * x) * (starRingEnd ℂ (c k) * E (-(-Z k * x)))
            = (c j * starRingEnd ℂ (c k)) * (E (-Z j * x) * E (-(-Z k * x))) := by ring
          _ = (c j * starRingEnd ℂ (c k)) * E ((Z k - Z j) * x) := by rw [hE]
      rw [hprod, show ((1 - |x| / 4 : ℝ)) * (∑ j : Fin n, ∑ k : Fin n,
            (c j * starRingEnd ℂ (c k)) * E ((Z k - Z j) * x)).re =
          (((1 - |x| / 4 : ℝ) : ℂ) * (∑ j : Fin n, ∑ k : Fin n,
            (c j * starRingEnd ℂ (c k)) * E ((Z k - Z j) * x))).re by simp]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hsq_eq]
    have hterm_cont : ∀ j k : Fin n, Continuous fun x : ℝ =>
        (c j * starRingEnd ℂ (c k)) * (((1 - |x| / 4 : ℝ) : ℂ) * E ((Z k - Z j) * x)) := fun j k =>
      continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const 4))).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))))
    have hre_int : (∫ x in (-4 : ℝ)..4, (∑ j : Fin n, ∑ k : Fin n,
          (c j * starRingEnd ℂ (c k)) * (((1 - |x| / 4 : ℝ) : ℂ) * E ((Z k - Z j) * x))).re) =
        (∫ x in (-4 : ℝ)..4, ∑ j : Fin n, ∑ k : Fin n,
          (c j * starRingEnd ℂ (c k)) * (((1 - |x| / 4 : ℝ) : ℂ) * E ((Z k - Z j) * x))).re := by
      have hcont : Continuous (fun x : ℝ => ∑ j : Fin n, ∑ k : Fin n,
          (c j * starRingEnd ℂ (c k)) * (((1 - |x| / 4 : ℝ) : ℂ) * E ((Z k - Z j) * x))) :=
        continuous_finset_sum' Finset.univ fun j _ => continuous_finset_sum' Finset.univ fun k _ => hterm_cont j k
      exact Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) (-4) 4)
    rw [hre_int]
    rw [integral_finset_sum' Finset.univ (fun j _ =>
      (continuous_finset_sum' Finset.univ fun k _ => hterm_cont j k).intervalIntegrable (-4) 4)]
    have hinner : ∀ j : Fin n,
        (∫ x in (-4 : ℝ)..4, ∑ k : Fin n,
          (c j * starRingEnd ℂ (c k)) * (((1 - |x| / 4 : ℝ) : ℂ) * E ((Z k - Z j) * x))) =
        ∑ k : Fin n, (c j * starRingEnd ℂ (c k)) *
          (((if Z k - Z j = 0 then (4 : ℝ) else (1 - Real.cos (4 * (Z k - Z j))) / (2 * (Z k - Z j) ^ 2)) : ℝ) : ℂ) := by
      intro j
      rw [integral_finset_sum' Finset.univ (fun k _ => (hterm_cont j k).intervalIntegrable (-4) 4)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, fejer_integral_val]
    simp_rw [hinner]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ j : Fin n,
        ‖∑ k : Fin n, (c j * starRingEnd ℂ (c k)) *
          (((if Z k - Z j = 0 then (4 : ℝ) else (1 - Real.cos (4 * (Z k - Z j))) / (2 * (Z k - Z j) ^ 2)) : ℝ) : ℂ)‖ ≤
        ∑ k : Fin n, (‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2 * (8 / (1 + (Z k - Z j) ^ 2)) := by
      intro j
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      have hfb := fejer_val_bound (Z k - Z j)
      rw [abs_of_nonneg hfb.1]
      have hamgm : ‖c j‖ * ‖c k‖ ≤ (‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖c j‖ - ‖c k‖)]
      exact mul_le_mul hamgm hfb.2 hfb.1 (by positivity)
    refine (Finset.sum_le_sum fun j _ => hterm_le j).trans ?_
    have hsplit_sum : (∑ j : Fin n, ∑ k : Fin n, (‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2 * (8 / (1 + (Z k - Z j) ^ 2))) =
        4 * (∑ j : Fin n, ‖c j‖ ^ 2 * ∑ k : Fin n, 1 / (1 + (Z k - Z j) ^ 2)) +
        4 * (∑ k : Fin n, ‖c k‖ ^ 2 * ∑ j : Fin n, 1 / (1 + (Z j - Z k) ^ 2)) := by
      have hA : (∑ j : Fin n, ∑ k : Fin n, (‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2 * (8 / (1 + (Z k - Z j) ^ 2))) =
          (∑ j : Fin n, ∑ k : Fin n, 4 * (‖c j‖ ^ 2 * (1 / (1 + (Z k - Z j) ^ 2)))) +
          (∑ j : Fin n, ∑ k : Fin n, 4 * (‖c k‖ ^ 2 * (1 / (1 + (Z j - Z k) ^ 2)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsq : (Z k - Z j) ^ 2 = (Z j - Z k) ^ 2 := by ring
        rw [hsq]; ring
      rw [hA]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    rw [hsplit_sum]
    have hB1 : (∑ j : Fin n, ‖c j‖ ^ 2 * ∑ k : Fin n, 1 / (1 + (Z k - Z j) ^ 2)) ≤
        (6 * B) * ∑ j : Fin n, ‖c j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm (6 * B)]
      exact mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_le hB hZ j) (sq_nonneg _)
    linarith
  linarith


end

end Conjectures.TriangleLogSaving.Mbr04Proof
