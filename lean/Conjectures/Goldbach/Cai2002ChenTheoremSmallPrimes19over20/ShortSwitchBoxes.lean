import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.BjsBridge
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Mertens
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallCore
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhPrimeAP
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortConvBVAux
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortConvBV
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortSwitchBoxesAux

open scoped BigOperators Classical
open Finset Filter MeasureTheory CaiChenCore CaiSmallCore CaiGrhPrimeAP CaiShortConvBV

namespace CaiShortSwitchBoxes

/-! ### 1. Continuous Piecewise-Linear Bump Majorant for the Last Prime Bin -/

/-- Exact discontinuous slice kernel `1_{[a, b]}(x) / x`. -/
noncomputable def switchBase (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then 1 / x else 0

/-- Continuous piecewise-linear bump majorant equal to `1 / x` on `[a - τ, b + τ]` and `0` outside `[a - 2τ, b + 2τ]`. -/
noncomputable def bumpKernel (a b τ x : ℝ) : ℝ :=
  max 0 (min 1 ((x - (a - 2 * τ)) / τ)) * max 0 (min 1 (((b + 2 * τ) - x) / τ)) / max x (a / 2)

lemma bumpKernel_continuous {a b τ : ℝ} (ha : 0 < a) : Continuous (bumpKernel a b τ) := by
  unfold bumpKernel
  have hc1 : Continuous (fun x : ℝ => max 0 (min 1 ((x - (a - 2 * τ)) / τ))) :=
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const τ))
  have hc2 : Continuous (fun x : ℝ => max 0 (min 1 (((b + 2 * τ) - x) / τ))) :=
    continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const τ))
  have hc3 : Continuous (fun x : ℝ => max x (a / 2)) :=
    continuous_id.max continuous_const
  exact (hc1.mul hc2).div hc3 fun x => (lt_of_lt_of_le (half_pos ha) (le_max_right x (a / 2))).ne'

lemma bumpKernel_nonneg {a b τ : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ bumpKernel a b τ x := by
  unfold bumpKernel
  have hden : 0 < max x (a / 2) := lt_of_lt_of_le (half_pos ha) (le_max_right x (a / 2))
  exact div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) hden.le

lemma bumpKernel_le_two_div {a b τ : ℝ} (ha : 0 < a) (x : ℝ) :
    bumpKernel a b τ x ≤ 2 / a := by
  unfold bumpKernel
  have h1 : max 0 (min 1 ((x - (a - 2 * τ)) / τ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h2 : max 0 (min 1 (((b + 2 * τ) - x) / τ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hnum : max 0 (min 1 ((x - (a - 2 * τ)) / τ)) * max 0 (min 1 (((b + 2 * τ) - x) / τ)) ≤ 1 := by
    have hnn1 : 0 ≤ max 0 (min 1 ((x - (a - 2 * τ)) / τ)) := le_max_left _ _
    have hnn2 : 0 ≤ max 0 (min 1 (((b + 2 * τ) - x) / τ)) := le_max_left _ _
    nlinarith
  have hden : a / 2 ≤ max x (a / 2) := le_max_right _ _
  calc max 0 (min 1 ((x - (a - 2 * τ)) / τ)) * max 0 (min 1 (((b + 2 * τ) - x) / τ)) / max x (a / 2)
      ≤ 1 / (a / 2) := div_le_div₀ zero_le_one hnum (half_pos ha) hden
    _ = 2 / a := by field_simp [ha.ne']

lemma bumpKernel_eq_inv_on {a b τ x : ℝ} (hτ : 0 < τ) (h4τ : 4 * τ ≤ a)
    (hlo : a - τ ≤ x) (hhi : x ≤ b + τ) :
    bumpKernel a b τ x = 1 / x := by
  unfold bumpKernel
  have h1 : (1 : ℝ) ≤ (x - (a - 2 * τ)) / τ := by
    rw [one_le_div hτ]; linarith
  have h2 : (1 : ℝ) ≤ ((b + 2 * τ) - x) / τ := by
    rw [one_le_div hτ]; linarith
  have hmax : max x (a / 2) = x := max_eq_left (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one, min_eq_left h2, max_eq_right zero_le_one,
    one_mul, hmax]

lemma bumpKernel_le_switchBase_add_shoulders {a b τ : ℝ} (ha : 0 < a) (_hab : a < b)
    (hτ : 0 < τ) (h4τ : 4 * τ ≤ a) (x : ℝ) :
    bumpKernel a b τ x ≤ switchBase a b x +
      (2 / a) * ((if a - 2 * τ ≤ x ∧ x ≤ a then (1 : ℝ) else 0) +
                 (if b ≤ x ∧ x ≤ b + 2 * τ then (1 : ℝ) else 0)) := by
  by_cases hmid : a ≤ x ∧ x ≤ b
  · have heq : bumpKernel a b τ x = 1 / x :=
      bumpKernel_eq_inv_on hτ h4τ (by linarith [hmid.1]) (by linarith [hmid.2])
    rw [heq]; unfold switchBase; rw [ite_eq_left hmid]
    have hnn : 0 ≤ (2 / a) * ((if a - 2 * τ ≤ x ∧ x ≤ a then (1 : ℝ) else 0) +
        (if b ≤ x ∧ x ≤ b + 2 * τ then (1 : ℝ) else 0)) := by
      refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> norm_num
    linarith
  · unfold switchBase
    rw [ite_eq_right hmid, zero_add]
    by_cases hlt : x < a
    · by_cases hfar : x ≤ a - 2 * τ
      · have hzero : bumpKernel a b τ x = 0 := by
          unfold bumpKernel
          have hle0 : (x - (a - 2 * τ)) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
          have hmin : min 1 ((x - (a - 2 * τ)) / τ) ≤ 0 := (min_le_right _ _).trans hle0
          rw [max_eq_left hmin, zero_mul, zero_div]
        rw [hzero]
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> norm_num
      · have hsh : a - 2 * τ ≤ x ∧ x ≤ a := ⟨by linarith, hlt.le⟩
        rw [ite_eq_left hsh]
        have hnn2 : (0 : ℝ) ≤ if b ≤ x ∧ x ≤ b + 2 * τ then 1 else 0 := by split_ifs <;> norm_num
        have hbd := bumpKernel_le_two_div (b := b) (τ := τ) ha x
        have hmul : (2 / a) * 1 ≤ (2 / a) * (1 + if b ≤ x ∧ x ≤ b + 2 * τ then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    · have hgt : b < x := by
        by_contra hle; exact hmid ⟨not_lt.mp hlt, not_lt.mp hle⟩
      by_cases hfar : b + 2 * τ ≤ x
      · have hzero : bumpKernel a b τ x = 0 := by
          unfold bumpKernel
          have hle0 : ((b + 2 * τ) - x) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
          have hmin : min 1 (((b + 2 * τ) - x) / τ) ≤ 0 := (min_le_right _ _).trans hle0
          rw [max_eq_left hmin, mul_zero, zero_div]
        rw [hzero]
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> norm_num
      · have hsh : b ≤ x ∧ x ≤ b + 2 * τ := ⟨hgt.le, by linarith⟩
        rw [ite_eq_left hsh]
        have hnn1 : (0 : ℝ) ≤ if a - 2 * τ ≤ x ∧ x ≤ a then 1 else 0 := by split_ifs <;> norm_num
        have hbd := bumpKernel_le_two_div (b := b) (τ := τ) ha x
        have hmul : (2 / a) * 1 ≤ (2 / a) * ((if a - 2 * τ ≤ x ∧ x ≤ a then (1 : ℝ) else 0) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith

/-! ### 2. Iterated Log-Integral Identities and Shoulder Error Bounds -/

private lemma intervalIntegrable_of_measurable_bdd_sw {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Measurable f) (hbdd : ∀ x ∈ Set.Ioc a b, |f x| ≤ M) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hconst : IntegrableOn (fun _ : ℝ => max M 0) (Set.Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hconst.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  exact (hbdd x hx).trans (le_max_left _ _)

lemma iterLogIntegral_switchBase_eq :
    ∀ (ids : List ℕ) (i : ℕ) (rem : ℝ),
      CaiChenMertens.iterLogIntegral (switchBase (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1)))
        (ids.map (fun k => (CaiChenCore.cutR k, CaiChenCore.cutR (k + 1)))) rem =
      CaiBjsBridge.switchSliceIntegral (ids ++ [i]) rem
  | [], _, _ => rfl
  | k :: rest, i, rem => by
    simp only [List.map_cons, CaiChenMertens.iterLogIntegral, List.cons_append]
    cases rest with
    | nil =>
      simp only [List.nil_append, List.map_nil, CaiChenMertens.iterLogIntegral,
        CaiBjsBridge.switchSliceIntegral, switchBase]
    | cons k' rest' =>
      simp only [CaiBjsBridge.switchSliceIntegral, List.cons_append]
      refine intervalIntegral.integral_congr fun x _ => ?_
      congr 1
      simpa only [List.map_cons, List.cons_append] using
        iterLogIntegral_switchBase_eq (k' :: rest') i (rem - x)

private lemma iterLogIntegral_reg :
    ∀ (boxes : List (ℝ × ℝ)), (∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2) →
      ∀ {Φ : ℝ → ℝ}, Measurable Φ → (∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ Φ x ∧ Φ x ≤ M) →
      Measurable (CaiChenMertens.iterLogIntegral Φ boxes) ∧
      ∃ M' : ℝ, 0 ≤ M' ∧ ∀ rem, 0 ≤ CaiChenMertens.iterLogIntegral Φ boxes rem ∧
        CaiChenMertens.iterLogIntegral Φ boxes rem ≤ M'
  | [], _, Φ, hmeas, hbdd => ⟨hmeas, hbdd⟩
  | (a, b) :: rest, hboxes, Φ, hmeas, hbdd => by
    obtain ⟨ha, hab_lt⟩ := hboxes (a, b) List.mem_cons_self
    have hba_nn : 0 ≤ b - a := by linarith
    have hrest : ∀ ab ∈ rest, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab h => hboxes ab (List.mem_cons_of_mem _ h)
    obtain ⟨hH_meas, M, hM_nn, hH_bd⟩ := iterLogIntegral_reg rest hrest hmeas hbdd
    have hEq : CaiChenMertens.iterLogIntegral Φ ((a, b) :: rest) =
        fun rem => ∫ x in Set.Ioc a b, (1 / x) * CaiChenMertens.iterLogIntegral Φ rest (rem - x) := by
      funext rem
      simp only [CaiChenMertens.iterLogIntegral]
      exact intervalIntegral.integral_of_le hab_lt.le
    have hmeas_out : Measurable (CaiChenMertens.iterLogIntegral Φ ((a, b) :: rest)) := by
      rw [hEq]
      have hsm : StronglyMeasurable
          (fun p : ℝ × ℝ => (1 / p.2) * CaiChenMertens.iterLogIntegral Φ rest (p.1 - p.2)) :=
        ((measurable_const.div measurable_snd).mul
          (hH_meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
      exact (hsm.integral_prod_right (ν := volume.restrict (Set.Ioc a b))).measurable
    refine ⟨hmeas_out, (b - a) * ((1 / a) * M), by positivity, fun rem => ?_⟩
    simp only [CaiChenMertens.iterLogIntegral]
    constructor
    · refine intervalIntegral.integral_nonneg hab_lt.le fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
      exact mul_nonneg (by positivity) (hH_bd (rem - x)).1
    · have hi : IntervalIntegrable
          (fun x => (1 / x) * CaiChenMertens.iterLogIntegral Φ rest (rem - x)) volume a b := by
        refine intervalIntegrable_of_measurable_bdd_sw hab_lt.le
          ((measurable_const.div measurable_id).mul (hH_meas.comp (measurable_const.sub measurable_id)))
          (M := (1 / a) * M) fun x hx => ?_
        have hx_pos : 0 < x := lt_trans ha hx.1
        rw [abs_of_nonneg (mul_nonneg (by positivity) (hH_bd (rem - x)).1)]
        exact mul_le_mul (one_div_le_one_div_of_le ha hx.1.le) (hH_bd (rem - x)).2
          (hH_bd (rem - x)).1 (by positivity)
      calc ∫ x in a..b, (1 / x) * CaiChenMertens.iterLogIntegral Φ rest (rem - x)
          ≤ ∫ _x in a..b, ((1 / a) * M) := by
            refine intervalIntegral.integral_mono_on hab_lt.le hi intervalIntegrable_const fun x hx => ?_
            exact mul_le_mul (one_div_le_one_div_of_le ha hx.1) (hH_bd (rem - x)).2
              (hH_bd (rem - x)).1 (by positivity)
        _ = (b - a) * ((1 / a) * M) := by rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma iterLogIntegral_mono_bdd :
    ∀ (boxes : List (ℝ × ℝ)), (∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2) →
      ∀ {Φ Ψ : ℝ → ℝ}, Measurable Φ → Measurable Ψ →
      (∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x, 0 ≤ Φ x ∧ Φ x ≤ M₁) →
      (∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ M₂) →
      (∀ x, Φ x ≤ Ψ x) →
      ∀ rem, CaiChenMertens.iterLogIntegral Φ boxes rem ≤ CaiChenMertens.iterLogIntegral Ψ boxes rem
  | [], _, _, _, _, _, _, _, hle, rem => hle rem
  | (a, b) :: rest, hboxes, Φ, Ψ, hm1, hm2, hb1, hb2, hle, rem => by
    obtain ⟨ha, hab_lt⟩ := hboxes (a, b) List.mem_cons_self
    have hrest : ∀ ab ∈ rest, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab h => hboxes ab (List.mem_cons_of_mem _ h)
    obtain ⟨hH1_m, M1, _, hH1_b⟩ := iterLogIntegral_reg rest hrest hm1 hb1
    obtain ⟨hH2_m, M2, _, hH2_b⟩ := iterLogIntegral_reg rest hrest hm2 hb2
    have hi1 : IntervalIntegrable (fun x => (1 / x) * CaiChenMertens.iterLogIntegral Φ rest (rem - x)) volume a b := by
      refine intervalIntegrable_of_measurable_bdd_sw hab_lt.le
        ((measurable_const.div measurable_id).mul (hH1_m.comp (measurable_const.sub measurable_id)))
        (M := (1 / a) * M1) fun x hx => ?_
      have hx_pos : 0 < x := lt_trans ha hx.1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hH1_b (rem - x)).1)]
      exact mul_le_mul (one_div_le_one_div_of_le ha hx.1.le) (hH1_b (rem - x)).2 (hH1_b (rem - x)).1 (by positivity)
    have hi2 : IntervalIntegrable (fun x => (1 / x) * CaiChenMertens.iterLogIntegral Ψ rest (rem - x)) volume a b := by
      refine intervalIntegrable_of_measurable_bdd_sw hab_lt.le
        ((measurable_const.div measurable_id).mul (hH2_m.comp (measurable_const.sub measurable_id)))
        (M := (1 / a) * M2) fun x hx => ?_
      have hx_pos : 0 < x := lt_trans ha hx.1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hH2_b (rem - x)).1)]
      exact mul_le_mul (one_div_le_one_div_of_le ha hx.1.le) (hH2_b (rem - x)).2 (hH2_b (rem - x)).1 (by positivity)
    simp only [CaiChenMertens.iterLogIntegral]
    refine intervalIntegral.integral_mono_on hab_lt.le hi1 hi2 fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    exact mul_le_mul_of_nonneg_left (iterLogIntegral_mono_bdd rest hrest hm1 hm2 hb1 hb2 hle (rem - x)) (by positivity)

private lemma iterLogIntegral_add_bdd :
    ∀ (boxes : List (ℝ × ℝ)), (∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2) →
      ∀ {Φ Ψ : ℝ → ℝ}, Measurable Φ → Measurable Ψ →
      (∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x, 0 ≤ Φ x ∧ Φ x ≤ M₁) →
      (∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ M₂) →
      ∀ rem, CaiChenMertens.iterLogIntegral (fun x => Φ x + Ψ x) boxes rem =
        CaiChenMertens.iterLogIntegral Φ boxes rem + CaiChenMertens.iterLogIntegral Ψ boxes rem
  | [], _, _, _, _, _, _, _, _ => rfl
  | (a, b) :: rest, hboxes, Φ, Ψ, hm1, hm2, hb1, hb2, rem => by
    obtain ⟨ha, hab_lt⟩ := hboxes (a, b) List.mem_cons_self
    have hrest : ∀ ab ∈ rest, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab h => hboxes ab (List.mem_cons_of_mem _ h)
    obtain ⟨hH1_m, M1, _, hH1_b⟩ := iterLogIntegral_reg rest hrest hm1 hb1
    obtain ⟨hH2_m, M2, _, hH2_b⟩ := iterLogIntegral_reg rest hrest hm2 hb2
    have hi1 : IntervalIntegrable (fun x => (1 / x) * CaiChenMertens.iterLogIntegral Φ rest (rem - x)) volume a b := by
      refine intervalIntegrable_of_measurable_bdd_sw hab_lt.le
        ((measurable_const.div measurable_id).mul (hH1_m.comp (measurable_const.sub measurable_id)))
        (M := (1 / a) * M1) fun x hx => ?_
      have hx_pos : 0 < x := lt_trans ha hx.1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hH1_b (rem - x)).1)]
      exact mul_le_mul (one_div_le_one_div_of_le ha hx.1.le) (hH1_b (rem - x)).2 (hH1_b (rem - x)).1 (by positivity)
    have hi2 : IntervalIntegrable (fun x => (1 / x) * CaiChenMertens.iterLogIntegral Ψ rest (rem - x)) volume a b := by
      refine intervalIntegrable_of_measurable_bdd_sw hab_lt.le
        ((measurable_const.div measurable_id).mul (hH2_m.comp (measurable_const.sub measurable_id)))
        (M := (1 / a) * M2) fun x hx => ?_
      have hx_pos : 0 < x := lt_trans ha hx.1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hH2_b (rem - x)).1)]
      exact mul_le_mul (one_div_le_one_div_of_le ha hx.1.le) (hH2_b (rem - x)).2 (hH2_b (rem - x)).1 (by positivity)
    simp only [CaiChenMertens.iterLogIntegral]
    have hcongr : ∫ x in a..b, (1 / x) * CaiChenMertens.iterLogIntegral (fun y => Φ y + Ψ y) rest (rem - x) =
        ∫ x in a..b, ((1 / x) * CaiChenMertens.iterLogIntegral Φ rest (rem - x) +
                      (1 / x) * CaiChenMertens.iterLogIntegral Ψ rest (rem - x)) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [iterLogIntegral_add_bdd rest hrest hm1 hm2 hb1 hb2 (rem - x), mul_add]
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]

private lemma iterLogIntegral_const_mul_eq :
    ∀ (boxes : List (ℝ × ℝ)) (c : ℝ) (Φ : ℝ → ℝ) (rem : ℝ),
      CaiChenMertens.iterLogIntegral (fun x => c * Φ x) boxes rem =
        c * CaiChenMertens.iterLogIntegral Φ boxes rem
  | [], _, _, _ => rfl
  | (a, b) :: rest, c, Φ, rem => by
    simp only [CaiChenMertens.iterLogIntegral]
    have hcongr : ∫ x in a..b, (1 / x) * CaiChenMertens.iterLogIntegral (fun y => c * Φ y) rest (rem - x) =
        ∫ x in a..b, c * ((1 / x) * CaiChenMertens.iterLogIntegral Φ rest (rem - x)) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [iterLogIntegral_const_mul_eq rest c Φ (rem - x)]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]

private lemma integral_inv_ind_Icc_le {a b c d rem : ℝ}
    (ha : CaiChenCore.t0 ≤ a) (hab : a < b) (hcd : c ≤ d) :
    ∫ x in a..b, (1 / x) * (if c ≤ rem - x ∧ rem - x ≤ d then (1 : ℝ) else 0) ≤ 16 * (d - c) := by
  have ht0_pos : 0 < CaiChenCore.t0 := by unfold CaiChenCore.t0; norm_num
  have ha_pos : 0 < a := lt_of_lt_of_le ht0_pos ha
  rw [intervalIntegral.integral_of_le hab.le]
  set f : ℝ → ℝ := fun x => (1 / x) * (if c ≤ rem - x ∧ rem - x ≤ d then (1 : ℝ) else 0)
  set g : ℝ → ℝ := (Set.Icc (rem - d) (rem - c)).indicator (fun _ => (1 / a))
  have hf_meas : Measurable f :=
    (measurable_const.div measurable_id).mul
      (Measurable.ite (measurableSet_Icc.preimage (measurable_const.sub measurable_id))
        measurable_const measurable_const)
  have hf_int : IntegrableOn f (Set.Ioc a b) volume := by
    have h := intervalIntegrable_of_measurable_bdd_sw hab.le hf_meas (M := 1 / a) fun x hx => by
      have hx_pos : 0 < x := lt_trans ha_pos hx.1
      dsimp only [f]
      split_ifs
      · rw [mul_one, abs_of_pos (one_div_pos.mpr hx_pos)]
        exact one_div_le_one_div_of_le ha_pos hx.1.le
      · rw [mul_zero, abs_zero]; positivity
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp h
  have hg_int : Integrable g volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hle_fg : ∀ x ∈ Set.Ioc a b, f x ≤ g x := by
    intro x hx
    dsimp only [f, g]
    by_cases hcond : c ≤ rem - x ∧ rem - x ≤ d
    · have hmem : x ∈ Set.Icc (rem - d) (rem - c) := ⟨by linarith [hcond.2], by linarith [hcond.1]⟩
      rw [ite_eq_left hcond, mul_one, Set.indicator_of_mem hmem]
      exact one_div_le_one_div_of_le ha_pos hx.1.le
    · rw [ite_eq_right hcond, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) x
  have h1 : ∫ x in Set.Ioc a b, f x ≤ ∫ x in Set.Ioc a b, g x :=
    MeasureTheory.setIntegral_mono_on hf_int hg_int.integrableOn measurableSet_Ioc hle_fg
  have h2 : ∫ x in Set.Ioc a b, g x ≤ ∫ x, g x :=
    MeasureTheory.setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun x =>
      Set.indicator_nonneg (fun _ _ => by positivity) x)
  have h3 : ∫ x, g x = (d - c) * (1 / a) := by
    dsimp only [g]
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hinv16 : 1 / a ≤ 16 := by
    have ht0_16 : (1 : ℝ) / 16 ≤ CaiChenCore.t0 := by unfold CaiChenCore.t0; norm_num
    rw [div_le_iff₀ ha_pos]; linarith
  calc ∫ x in Set.Ioc a b, f x ≤ (d - c) * (1 / a) := h1.trans (h2.trans_eq h3)
    _ ≤ (d - c) * 16 := mul_le_mul_of_nonneg_left hinv16 (by linarith)
    _ = 16 * (d - c) := by ring

private lemma iterLogIntegral_ind_Icc_le :
    ∀ (boxes : List (ℝ × ℝ)), boxes ≠ [] →
      (∀ ab ∈ boxes, CaiChenCore.t0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1) →
      ∀ {c d : ℝ}, c ≤ d → ∀ rem,
        CaiChenMertens.iterLogIntegral (fun x => if c ≤ x ∧ x ≤ d then (1 : ℝ) else 0) boxes rem ≤
          (16 : ℝ) ^ boxes.length * (d - c)
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [(a, b)], _, hboxes, c, d, hcd, rem => by
    have hab := hboxes (a, b) List.mem_cons_self
    simpa [CaiChenMertens.iterLogIntegral] using integral_inv_ind_Icc_le hab.1 hab.2.1 hcd (rem := rem)
  | (a, b) :: (a', b') :: rest, _, hboxes, c, d, hcd, rem => by
    have hab := hboxes (a, b) List.mem_cons_self
    have hrest : ∀ ab ∈ (a', b') :: rest, CaiChenCore.t0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 :=
      fun ab h => hboxes ab (List.mem_cons_of_mem _ h)
    have ht0_pos : 0 < CaiChenCore.t0 := by unfold CaiChenCore.t0; norm_num
    have ha_pos : 0 < a := lt_of_lt_of_le ht0_pos hab.1
    have hrest_pos : ∀ ab ∈ (a', b') :: rest, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab h =>
      ⟨lt_of_lt_of_le ht0_pos (hrest ab h).1, (hrest ab h).2.1⟩
    have hm_ind : Measurable (fun x : ℝ => if c ≤ x ∧ x ≤ d then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Icc measurable_const measurable_const
    have hbdd_ind : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ (if c ≤ x ∧ x ≤ d then (1 : ℝ) else 0) ∧
        (if c ≤ x ∧ x ≤ d then (1 : ℝ) else 0) ≤ M :=
      ⟨1, zero_le_one, fun x => by split_ifs <;> norm_num⟩
    obtain ⟨hH_m, M, _, hH_b⟩ := iterLogIntegral_reg ((a', b') :: rest) hrest_pos hm_ind hbdd_ind
    have hi : IntervalIntegrable
        (fun x => (1 / x) * CaiChenMertens.iterLogIntegral
          (fun y => if c ≤ y ∧ y ≤ d then (1 : ℝ) else 0) ((a', b') :: rest) (rem - x)) volume a b := by
      refine intervalIntegrable_of_measurable_bdd_sw hab.2.1.le
        ((measurable_const.div measurable_id).mul (hH_m.comp (measurable_const.sub measurable_id)))
        (M := (1 / a) * M) fun x hx => ?_
      have hx_pos : 0 < x := lt_trans ha_pos hx.1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hH_b (rem - x)).1)]
      exact mul_le_mul (one_div_le_one_div_of_le ha_pos hx.1.le) (hH_b (rem - x)).2 (hH_b (rem - x)).1 (by positivity)
    have hi_const : IntervalIntegrable
        (fun _x : ℝ => (1 / a) * ((16 : ℝ) ^ ((a', b') :: rest).length * (d - c))) volume a b :=
      intervalIntegrable_const
    conv_lhs => unfold CaiChenMertens.iterLogIntegral
    have hmono :
        ∫ x in a..b, (1 / x) * CaiChenMertens.iterLogIntegral
            (fun y => if c ≤ y ∧ y ≤ d then (1 : ℝ) else 0) ((a', b') :: rest) (rem - x) ≤
        ∫ _x in a..b, ((1 / a) * ((16 : ℝ) ^ ((a', b') :: rest).length * (d - c))) := by
      refine intervalIntegral.integral_mono_on hab.2.1.le hi hi_const fun x hx => ?_
      have ih := iterLogIntegral_ind_Icc_le ((a', b') :: rest) (by simp) hrest hcd (rem - x)
      exact mul_le_mul (one_div_le_one_div_of_le ha_pos hx.1) ih (hH_b (rem - x)).1 (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hba_div : (b - a) * (1 / a) ≤ 16 := by
      have ht0_16 : (1 : ℝ) / 16 ≤ CaiChenCore.t0 := by unfold CaiChenCore.t0; norm_num
      have hba1 : b - a ≤ 1 := by linarith [hab.2.2]
      calc (b - a) * (1 / a) ≤ 1 * (1 / a) := mul_le_mul_of_nonneg_right hba1 (by positivity)
        _ = 1 / a := one_mul _
        _ ≤ 16 := by rw [div_le_iff₀ ha_pos]; linarith
    calc ∫ x in a..b, _
        ≤ ((b - a) * (1 / a)) * ((16 : ℝ) ^ ((a', b') :: rest).length * (d - c)) := by
          linarith [show (b - a) * (1 / a * (16 ^ ((a', b') :: rest).length * (d - c))) =
            ((b - a) * (1 / a)) * (16 ^ ((a', b') :: rest).length * (d - c)) by ring]
      _ ≤ 16 * ((16 : ℝ) ^ ((a', b') :: rest).length * (d - c)) :=
          mul_le_mul_of_nonneg_right hba_div (mul_nonneg (by positivity) (by linarith))
      _ = (16 : ℝ) ^ ((a, b) :: (a', b') :: rest).length * (d - c) := by
          simp only [List.length_cons, pow_succ']; ring

private lemma list_dropLast_append_getLastD {l : List ℕ} (hl : l ≠ []) :
    l.dropLast ++ [l.getLastD 0] = l := by
  have hlast : ∀ (x : ℕ) (xs : List ℕ), (x :: xs).getLastD 0 = (x :: xs).getLast (by simp) := by
    intro x xs
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => simp [List.getLastD]
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [hlast x xs, List.dropLast_append_getLast (by simp)]

lemma iterLogIntegral_bump_le {v : List ℕ} (hv : v ∈ posSwitchOccs)
    {τ : ℝ} (hτ : 0 < τ) (h4τ : 4 * τ ≤ 117 / 1000) :
    CaiChenMertens.iterLogIntegral
        (bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ)
        (v.dropLast.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))) 1 ≤
      CaiBjsBridge.switchSliceIntegral v 1 + 100 * (16 : ℝ) ^ 14 * τ := by
  have hvp := posSwitchOccs_props hv
  have hlen3 : 3 ≤ v.length := hvp.1
  have hcut := posSwitchOccs_last_cut_bounds hv
  set a := CaiChenCore.cutR (v.getLastD 0)
  set b := CaiChenCore.cutR (v.getLastD 0 + 1)
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) hcut.2.1
  have hab : a < b := hcut.2.2.1
  have h4τa : 4 * τ ≤ a := h4τ.trans hcut.2.1
  set boxes := v.dropLast.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))
  have hdrop_ne : v.dropLast ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [List.length_dropLast] at this; simp at this; omega
  have hboxes_ne : boxes ≠ [] := fun h => hdrop_ne (List.map_eq_nil_iff.mp h)
  have hboxes_bd : ∀ ab ∈ boxes, CaiChenCore.t0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 := by
    intro ab hab'
    rcases List.mem_map.mp hab' with ⟨i, hi, rfl⟩
    have hi_v : i ∈ v := List.dropLast_subset v hi
    have hi9 : i < 9 := hvp.2.2.1 i hi_v
    exact ⟨CaiChenCore.cutR_ge_t0 i, CaiChenCore.cutR_lt_succ hi9, CaiChenCore.cutR_le_one _⟩
  have hboxes_pos : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab h =>
    ⟨lt_of_lt_of_le (by unfold CaiChenCore.t0; norm_num) (hboxes_bd ab h).1, (hboxes_bd ab h).2.1⟩
  set ind1 : ℝ → ℝ := fun x => if a - 2 * τ ≤ x ∧ x ≤ a then (1 : ℝ) else 0
  set ind2 : ℝ → ℝ := fun x => if b ≤ x ∧ x ≤ b + 2 * τ then (1 : ℝ) else 0
  have hm_bump : Measurable (bumpKernel a b τ) := (bumpKernel_continuous ha_pos).measurable
  have hm_base : Measurable (switchBase a b) :=
    Measurable.ite measurableSet_Icc (measurable_const.div measurable_id) measurable_const
  have hm_ind1 : Measurable ind1 := Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hm_ind2 : Measurable ind2 := Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hm_ind12 : Measurable (fun x => ind1 x + ind2 x) := hm_ind1.add hm_ind2
  have hm_sh : Measurable (fun x => (2 / a) * (ind1 x + ind2 x)) := measurable_const.mul hm_ind12
  have hm_rhs : Measurable (fun x => switchBase a b x + (2 / a) * (ind1 x + ind2 x)) := hm_base.add hm_sh
  have hb_bump : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ bumpKernel a b τ x ∧ bumpKernel a b τ x ≤ M :=
    ⟨2 / a, by positivity, fun x => ⟨bumpKernel_nonneg ha_pos x, bumpKernel_le_two_div ha_pos x⟩⟩
  have hb_base : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ switchBase a b x ∧ switchBase a b x ≤ M :=
    ⟨1 / a, by positivity, fun x => by
      unfold switchBase; split_ifs with h
      · exact ⟨one_div_nonneg.mpr (lt_of_lt_of_le ha_pos h.1).le, one_div_le_one_div_of_le ha_pos h.1⟩
      · exact ⟨le_rfl, by positivity⟩⟩
  have hb_ind1 : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ ind1 x ∧ ind1 x ≤ M :=
    ⟨1, zero_le_one, fun x => by dsimp only [ind1]; split_ifs <;> norm_num⟩
  have hb_ind2 : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ ind2 x ∧ ind2 x ≤ M :=
    ⟨1, zero_le_one, fun x => by dsimp only [ind2]; split_ifs <;> norm_num⟩
  have hb_sh : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ (2 / a) * (ind1 x + ind2 x) ∧ (2 / a) * (ind1 x + ind2 x) ≤ M :=
    ⟨4 / a, by positivity, fun x => by
      have h1 : 0 ≤ ind1 x ∧ ind1 x ≤ 1 := by dsimp only [ind1]; split_ifs <;> norm_num
      have h2 : 0 ≤ ind2 x ∧ ind2 x ≤ 1 := by dsimp only [ind2]; split_ifs <;> norm_num
      constructor
      · exact mul_nonneg (by positivity) (by linarith)
      · have := mul_le_mul_of_nonneg_left (show ind1 x + ind2 x ≤ 2 by linarith) (show 0 ≤ 2 / a by positivity)
        linarith [show (2 / a) * 2 = 4 / a by ring]⟩
  have hb_rhs : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ switchBase a b x + (2 / a) * (ind1 x + ind2 x) ∧
      switchBase a b x + (2 / a) * (ind1 x + ind2 x) ≤ M := by
    obtain ⟨M1, hM1, h1⟩ := hb_base
    obtain ⟨M2, hM2, h2⟩ := hb_sh
    exact ⟨M1 + M2, by linarith, fun x => ⟨by linarith [(h1 x).1, (h2 x).1], by linarith [(h1 x).2, (h2 x).2]⟩⟩
  have hmono := iterLogIntegral_mono_bdd boxes hboxes_pos hm_bump hm_rhs hb_bump hb_rhs
    (bumpKernel_le_switchBase_add_shoulders ha_pos hab hτ h4τa) 1
  rw [iterLogIntegral_add_bdd boxes hboxes_pos hm_base hm_sh hb_base hb_sh 1,
    iterLogIntegral_const_mul_eq boxes (2 / a) (fun x => ind1 x + ind2 x) 1,
    iterLogIntegral_add_bdd boxes hboxes_pos hm_ind1 hm_ind2 hb_ind1 hb_ind2 1] at hmono
  have hv_eq : v.dropLast ++ [v.getLastD 0] = v :=
    list_dropLast_append_getLastD (by intro h; subst h; simp at hlen3)
  have hbase_eq : CaiChenMertens.iterLogIntegral (switchBase a b) boxes 1 =
      CaiBjsBridge.switchSliceIntegral v 1 := by
    rw [iterLogIntegral_switchBase_eq, hv_eq]
  have hind1 := iterLogIntegral_ind_Icc_le boxes hboxes_ne hboxes_bd (c := a - 2 * τ) (d := a) (by linarith) 1
  have hind2 := iterLogIntegral_ind_Icc_le boxes hboxes_ne hboxes_bd (c := b) (d := b + 2 * τ) (by linarith) 1
  have hlen14 : boxes.length ≤ 14 := by
    simp only [boxes, List.length_map, List.length_dropLast]; omega
  have hpow14 : (16 : ℝ) ^ boxes.length ≤ (16 : ℝ) ^ 14 :=
    pow_le_pow_right₀ (by norm_num) hlen14
  have h2div_le : 2 / a ≤ 20 := by
    rw [div_le_iff₀ ha_pos]; linarith [hcut.2.1]
  have hsh_le : (2 / a) * (CaiChenMertens.iterLogIntegral ind1 boxes 1 +
      CaiChenMertens.iterLogIntegral ind2 boxes 1) ≤ 100 * (16 : ℝ) ^ 14 * τ := by
    have hsum_ind : CaiChenMertens.iterLogIntegral ind1 boxes 1 +
        CaiChenMertens.iterLogIntegral ind2 boxes 1 ≤ 4 * (16 : ℝ) ^ 14 * τ := by
      have h1 : (16 : ℝ) ^ boxes.length * (a - (a - 2 * τ)) ≤ 2 * (16 : ℝ) ^ 14 * τ := by
        have := mul_le_mul_of_nonneg_right hpow14 (by linarith : 0 ≤ 2 * τ)
        linarith
      have h2 : (16 : ℝ) ^ boxes.length * (b + 2 * τ - b) ≤ 2 * (16 : ℝ) ^ 14 * τ := by
        have := mul_le_mul_of_nonneg_right hpow14 (by linarith : 0 ≤ 2 * τ)
        linarith
      linarith
    have hsum_nn : 0 ≤ CaiChenMertens.iterLogIntegral ind1 boxes 1 +
        CaiChenMertens.iterLogIntegral ind2 boxes 1 := by
      obtain ⟨_, _, _, h1⟩ := iterLogIntegral_reg boxes hboxes_pos hm_ind1 hb_ind1
      obtain ⟨_, _, _, h2⟩ := iterLogIntegral_reg boxes hboxes_pos hm_ind2 hb_ind2
      linarith [(h1 1).1, (h2 1).1]
    calc (2 / a) * (CaiChenMertens.iterLogIntegral ind1 boxes 1 +
            CaiChenMertens.iterLogIntegral ind2 boxes 1)
        ≤ 20 * (4 * (16 : ℝ) ^ 14 * τ) := mul_le_mul h2div_le hsum_ind hsum_nn (by norm_num)
      _ ≤ 100 * (16 : ℝ) ^ 14 * τ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) 14]
  linarith

/-! ### 3. Linking `countBinPrimes` Sum to `CaiChenMertens.primeIterSumFull` -/

private lemma countBinPrimes_zero_eq_zero (N : ℕ) : ∀ ids : List ℕ, countBinPrimes N ids 0 = 0
  | [] => by simp [countBinPrimes]
  | i :: rest => by
    simp only [countBinPrimes, Nat.zero_div]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs
    · exact countBinPrimes_zero_eq_zero N rest
    · rfl

lemma sum_countBinPrimes_mul_inv_le_primeIterSumFull {N : ℕ} (hN : 2 ≤ N)
    {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 ≤ Φ x) :
    ∀ (ids : List ℕ) (S : Finset ℕ) (rem : ℝ),
      ∑ u ∈ S, (countBinPrimes N ids u : ℝ) * (1 / (u : ℝ)) *
          Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) ≤
      CaiChenMertens.primeIterSumFull N Φ
        (ids.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))) rem
  | [], S, rem => by
    simp only [List.map_nil, CaiChenMertens.primeIterSumFull, countBinPrimes]
    have hrew : ∑ u ∈ S, ((if u = 1 then (1 : ℕ) else 0 : ℕ) : ℝ) * (1 / (u : ℝ)) *
          Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) =
        ∑ u ∈ S, if u = 1 then Φ rem else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = 1
      · subst hu; simp
      · simp [hu]
    rw [hrew, Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact hΦ rem
  | i :: rest, S, rem => by
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    simp only [List.map_cons, CaiChenMertens.primeIterSumFull, countBinPrimes]
    set Pbin := CaiChenMertens.primeBin N (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1))
    have hswap :
        ∑ u ∈ S, (∑ p ∈ Pbin, if p ∣ u then countBinPrimes N rest (u / p) else 0 : ℕ) *
            (1 / (u : ℝ)) * Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) =
        ∑ p ∈ Pbin, ∑ u ∈ S.filter (fun u => p ∣ u),
          (countBinPrimes N rest (u / p) : ℝ) * (1 / (u : ℝ)) *
            Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) := by
      have h1 : ∀ u, ((∑ p ∈ Pbin, if p ∣ u then countBinPrimes N rest (u / p) else 0 : ℕ) : ℝ) *
            (1 / (u : ℝ)) * Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) =
          ∑ p ∈ Pbin, if p ∣ u then
            (countBinPrimes N rest (u / p) : ℝ) * (1 / (u : ℝ)) *
              Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) else 0 := by
        intro u
        rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpP : p.Prime := (CaiChenMertens.mem_primeBin_iff.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    set S' := ((S.filter (fun u => p ∣ u)).filter (fun u => u ≠ 0)).image (fun u => u / p)
    have hdrop0 :
        ∑ u ∈ S.filter (fun u => p ∣ u),
          (countBinPrimes N rest (u / p) : ℝ) * (1 / (u : ℝ)) *
            Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) =
        ∑ u ∈ (S.filter (fun u => p ∣ u)).filter (fun u => u ≠ 0),
          (countBinPrimes N rest (u / p) : ℝ) * (1 / (u : ℝ)) *
            Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu0 : u = 0
      · subst hu0; simp [countBinPrimes_zero_eq_zero]
      · simp [hu0]
    rw [hdrop0]
    have hinj : Set.InjOn (fun u => u / p) (((S.filter (fun u => p ∣ u)).filter (fun u => u ≠ 0) : Finset ℕ) : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : p ∣ u₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
      have h2 : p ∣ u₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
      dsimp only at heq
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    have hterm_le :
        ∑ u ∈ (S.filter (fun u => p ∣ u)).filter (fun u => u ≠ 0),
          (countBinPrimes N rest (u / p) : ℝ) * (1 / (u : ℝ)) *
            Φ (rem - Real.log (u : ℝ) / Real.log (N : ℝ)) ≤
        ∑ w ∈ S', (1 / ((p : ℝ) - 1)) *
          ((countBinPrimes N rest w : ℝ) * (1 / (w : ℝ)) *
            Φ ((rem - Real.log (p : ℝ) / Real.log (N : ℝ)) - Real.log (w : ℝ) / Real.log (N : ℝ))) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun u hu => ?_
      have hpu : p ∣ u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hmul : p * (u / p) = u := Nat.mul_div_cancel' hpu
      have hdiv0 : u / p ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hu0 hmul.symm
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have hw_pos : (0 : ℝ) < ((u / p : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hdiv0
      have hlog_eq : rem - Real.log (u : ℝ) / Real.log (N : ℝ) =
          (rem - Real.log (p : ℝ) / Real.log (N : ℝ)) - Real.log ((u / p : ℕ) : ℝ) / Real.log (N : ℝ) := by
        have h1 : (u : ℝ) = (p : ℝ) * ((u / p : ℕ) : ℝ) := by exact_mod_cast hmul.symm
        rw [h1, Real.log_mul hp_pos.ne' hw_pos.ne', add_div]; ring
      have hinv_eq : 1 / (u : ℝ) = (1 / (p : ℝ)) * (1 / ((u / p : ℕ) : ℝ)) := by
        have h1 : (u : ℝ) = (p : ℝ) * ((u / p : ℕ) : ℝ) := by exact_mod_cast hmul.symm
        rw [h1]; field_simp [hp_pos.ne', hw_pos.ne']
      have hinv_le : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      rw [hlog_eq, hinv_eq]
      have hfac_nn : 0 ≤ (countBinPrimes N rest (u / p) : ℝ) * (1 / ((u / p : ℕ) : ℝ)) *
          Φ ((rem - Real.log (p : ℝ) / Real.log (N : ℝ)) - Real.log ((u / p : ℕ) : ℝ) / Real.log (N : ℝ)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hΦ _)
      have hstep := mul_le_mul_of_nonneg_right hinv_le hfac_nn
      linarith [show (countBinPrimes N rest (u / p) : ℝ) * ((1 / (p : ℝ)) * (1 / ((u / p : ℕ) : ℝ))) *
          Φ ((rem - Real.log (p : ℝ) / Real.log (N : ℝ)) - Real.log ((u / p : ℕ) : ℝ) / Real.log (N : ℝ)) =
          (1 / (p : ℝ)) * ((countBinPrimes N rest (u / p) : ℝ) * (1 / ((u / p : ℕ) : ℝ)) *
          Φ ((rem - Real.log (p : ℝ) / Real.log (N : ℝ)) - Real.log ((u / p : ℕ) : ℝ) / Real.log (N : ℝ))) by ring]
    refine hterm_le.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_countBinPrimes_mul_inv_le_primeIterSumFull hN hΦ rest S' (rem - Real.log (p : ℝ) / Real.log (N : ℝ)))
      (one_div_nonneg.mpr (by linarith))

/-! ### 4. GRH Upper Bound for Single-Box Prime Counts and `shortSwitchMass` -/

private lemma geomPt_max_bound_sw {N : ℕ} {U_lo U_hi : ℝ} (hN : 1048576 ≤ N)
    (hU_pos : 0 < U_lo) (hU_le : U_lo ≤ U_hi) {j : ℕ} (hj : j < geomCount N U_lo U_hi) :
    geomPt N U_lo j ≤ 4 * U_hi := by
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hη_le1 := ηBox_le_one hN
  have hlog_pos : 0 < Real.log (1 + ηBox N) := Real.log_pos (by linarith)
  have hj_le : j ≤ Nat.ceil (Real.log (U_hi / U_lo) / Real.log (1 + ηBox N)) := by
    unfold geomCount at hj; omega
  have hj_lt : (j : ℝ) ≤ Real.log (U_hi / U_lo) / Real.log (1 + ηBox N) + 1 := by
    have h1 : (j : ℝ) ≤ (Nat.ceil (Real.log (U_hi / U_lo) / Real.log (1 + ηBox N)) : ℝ) := by
      exact_mod_cast hj_le
    have h2 := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hU_pos).mpr hU_le)) hlog_pos.le)
    linarith
  have hpow : (1 + ηBox N) ^ j ≤ (U_hi / U_lo) * (1 + ηBox N) := by
    have hlog_pow : Real.log ((1 + ηBox N) ^ j) ≤ Real.log ((U_hi / U_lo) * (1 + ηBox N)) := by
      rw [Real.log_pow, Real.log_mul (div_pos (lt_of_lt_of_le hU_pos hU_le) hU_pos).ne' (by linarith)]
      have hmul := mul_le_mul_of_nonneg_right hj_lt hlog_pos.le
      rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne', one_mul] at hmul
      exact hmul
    rw [← Real.exp_log (pow_pos (by linarith : 0 < 1 + ηBox N) j),
      ← Real.exp_log (mul_pos (div_pos (lt_of_lt_of_le hU_pos hU_le) hU_pos) (by linarith))]
    exact Real.exp_le_exp.mpr hlog_pow
  unfold geomPt
  calc U_lo * (1 + ηBox N) ^ j
      ≤ U_lo * ((U_hi / U_lo) * (1 + ηBox N)) := mul_le_mul_of_nonneg_left hpow hU_pos.le
    _ = U_hi * (1 + ηBox N) := by field_simp [hU_pos.ne']
    _ ≤ 4 * U_hi := by nlinarith

private lemma pInterval_bump_len_log {N j u : ℕ} {v : List ℕ} {δ τ : ℝ}
    (hNbig : 1048576 ≤ N) (hv : v ∈ posSwitchOccs)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 0 < τ) (h4τ : 4 * τ ≤ 117 / 1000)
    (hlogN200 : 200 ≤ Real.log (N : ℝ))
    (hlog8τ : Real.log 8 / τ ≤ Real.log (N : ℝ))
    (hlog4δ : 50 * Real.log 4 / δ ≤ Real.log (N : ℝ))
    (hlog8δ : 8 / δ ≤ Real.log (N : ℝ))
    (hlog67 : Real.log (64 / δ) / (67 / 1000) ≤ Real.log (N : ℝ))
    (hlog117 : Real.log 64 / (117 / 1000) ≤ Real.log (N : ℝ))
    (hj : j < geomCount N (uLoR N) (uHiR N)) (hu : u ∈ uInterval N (uLoR N) j)
    (hAB : pLoNat N (uLoR N) (pLoR N v) j < pHiNat N (uLoR N) (pHiR N v) j) :
    1 ≤ pLoNat N (uLoR N) (pLoR N v) j ∧
    (u : ℝ) ≤ 8 * uHiR N ∧
    0 < Real.log ((N : ℝ) / (u : ℝ)) ∧
    bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ
        (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) =
      1 / (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) ∧
    ((pHiNat N (uLoR N) (pHiR N v) j - pLoNat N (uLoR N) (pLoR N v) j : ℕ) : ℝ) ≤
      (1 + δ / 4) * (XReal N / (u : ℝ)) ∧
    (1 / (1 + δ / 4)) * Real.log ((N : ℝ) / (u : ℝ)) ≤
      Real.log ((pLoNat N (uLoR N) (pLoR N v) j + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hUpos : 0 < uLoR N := by unfold uLoR; positivity
  have hUle : uLoR N ≤ uHiR N := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hUhi_pos : 0 < uHiR N := lt_of_lt_of_le hUpos hUle
  have hX_pos := XReal_pos (N := N) (by omega : 1 ≤ N)
  have hcut := posSwitchOccs_last_cut_bounds hv
  have hpbd := posSwitchOccs_pLo_pHi_bounds (N := N) (by omega : 1 ≤ N) hv
  have hub := uInterval_mem_bounds (by omega) hUpos hu
  have hpt_pos := geomPt_pos (N := N) (by omega) hUpos j
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le hpt_pos hub.1
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hη_le1 := ηBox_le_one hNbig
  have hpt1_eq : geomPt N (uLoR N) (j + 1) = geomPt N (uLoR N) j * (1 + ηBox N) := by
    unfold geomPt; rw [pow_succ]; ring
  set A := pLoNat N (uLoR N) (pLoR N v) j
  set B := pHiNat N (uLoR N) (pHiR N v) j
  have hN117_ge64 : (64 : ℝ) ≤ (N : ℝ) ^ ((117 : ℝ) / 1000) := by
    have hmul : Real.log 64 ≤ (117 / 1000 : ℝ) * Real.log (N : ℝ) := by
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 117 / 1000)).mp hlog117]
    calc (64 : ℝ) = Real.exp (Real.log 64) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (((117 : ℝ) / 1000) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (N : ℝ) ^ ((117 : ℝ) / 1000) := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
  have hN67_ge : 64 / δ ≤ (N : ℝ) ^ ((67 : ℝ) / 1000) := by
    have hmul : Real.log (64 / δ) ≤ (67 / 1000 : ℝ) * Real.log (N : ℝ) := by
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 67 / 1000)).mp hlog67]
    calc 64 / δ = Real.exp (Real.log (64 / δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (((67 : ℝ) / 1000) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (N : ℝ) ^ ((67 : ℝ) / 1000) := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
  have hA_ge1 : 1 ≤ A := by
    have hplo2 : (2 : ℝ) ≤ pLoR N v := le_trans (by norm_num) (hN117_ge64.trans hpbd.1)
    have hc : 2 ≤ Nat.ceil (pLoR N v) := by exact_mod_cast hplo2.trans (Nat.le_ceil _)
    have : Nat.ceil (pLoR N v) - 1 ≤ A := le_max_left _ _
    omega
  have hu_le_8hi : (u : ℝ) ≤ 8 * uHiR N := by
    have hmax := geomPt_max_bound_sw hNbig hUpos hUle hj
    calc (u : ℝ) ≤ geomPt N (uLoR N) (j + 1) := hub.2.le
      _ = geomPt N (uLoR N) j * (1 + ηBox N) := hpt1_eq
      _ ≤ (4 * uHiR N) * 2 := mul_le_mul hmax (by linarith) (by positivity) (by positivity)
      _ = 8 * uHiR N := by ring
  have hNdivu_ge : (N : ℝ) ^ ((117 : ℝ) / 1000) / 8 ≤ (N : ℝ) / (u : ℝ) := by
    have hprod : uHiR N * (N : ℝ) ^ ((117 : ℝ) / 1000) = (N : ℝ) := by
      unfold uHiR; rw [← Real.rpow_add hNpos]; norm_num
    rw [div_le_div_iff₀ (by norm_num) hu_pos]
    calc (N : ℝ) ^ ((117 : ℝ) / 1000) * (u : ℝ)
        ≤ (N : ℝ) ^ ((117 : ℝ) / 1000) * (8 * uHiR N) := mul_le_mul_of_nonneg_left hu_le_8hi (by positivity)
      _ = (N : ℝ) * 8 := by linarith [hprod]
  have hpt1_le_2u : geomPt N (uLoR N) (j + 1) ≤ 2 * (u : ℝ) := by
    rw [hpt1_eq]; nlinarith [hub.1]
  have hlog_nu_eq : Real.log ((N : ℝ) / (u : ℝ)) =
      (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) := by
    rw [Real.log_div hNpos.ne' hu_pos.ne']
    field_simp [hlogN_pos.ne']
  have hbump_eq :
      bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ
        (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) =
      1 / (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) := by
    refine bumpKernel_eq_inv_on hτ (h4τ.trans hcut.2.1) ?_ ?_
    · have hplo_lt : pLoR N v - 1 < (N : ℝ) / geomPt N (uLoR N) j := by
        have h1 : Nat.ceil (pLoR N v) - 1 < Nat.floor ((N : ℝ) / geomPt N (uLoR N) j) :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hAB (min_le_right _ _))
        have hc : 1 ≤ Nat.ceil (pLoR N v) := Nat.ceil_pos.mpr (by unfold pLoR; positivity)
        have h2 : (Nat.ceil (pLoR N v) : ℝ) - 1 < (Nat.floor ((N : ℝ) / geomPt N (uLoR N) j) : ℝ) := by
          have : ((Nat.ceil (pLoR N v) - 1 : ℕ) : ℝ) < (Nat.floor ((N : ℝ) / geomPt N (uLoR N) j) : ℝ) := by
            exact_mod_cast h1
          rw [Nat.cast_sub hc, Nat.cast_one] at this; exact this
        linarith [Nat.le_ceil (pLoR N v), Nat.floor_le (div_nonneg hNpos.le hpt_pos.le)]
      have hdiv_ge : pLoR N v / 4 ≤ (N : ℝ) / (u : ℝ) := by
        have hplo2 : (2 : ℝ) ≤ pLoR N v := le_trans (by norm_num) (hN117_ge64.trans hpbd.1)
        have h1 : pLoR N v / 2 ≤ (N : ℝ) / geomPt N (uLoR N) j := by linarith
        have h2 : (N : ℝ) / geomPt N (uLoR N) j ≤ 2 * ((N : ℝ) / (u : ℝ)) := by
          rw [show 2 * ((N : ℝ) / (u : ℝ)) = (N : ℝ) / ((u : ℝ) / 2) by ring]
          refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
          have hmul2 := mul_le_mul_of_nonneg_left (show 1 + ηBox N ≤ 2 by linarith) hpt_pos.le
          linarith [hub.2, hpt1_eq]
        linarith
      have hlog_ge : CaiChenCore.cutR (v.getLastD 0) * Real.log (N : ℝ) - Real.log 4 ≤
          Real.log ((N : ℝ) / (u : ℝ)) := by
        have h := Real.log_le_log (by unfold pLoR; positivity) hdiv_ge
        rw [Real.log_div (by unfold pLoR; positivity) (by norm_num)] at h
        unfold pLoR at h; rw [Real.log_rpow hNpos] at h; linarith
      have hlog4_τ : Real.log 4 / Real.log (N : ℝ) ≤ τ := by
        have h48 : Real.log 4 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
        rw [div_le_iff₀ hlogN_pos]
        have := (div_le_iff₀ hτ).mp hlog8τ
        linarith
      rw [hlog_nu_eq] at hlog_ge
      have hdiv := (div_le_iff₀ hlogN_pos).mpr (by linarith :
        CaiChenCore.cutR (v.getLastD 0) * Real.log (N : ℝ) - Real.log 4 ≤
          (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ))
      have hrew : (CaiChenCore.cutR (v.getLastD 0) * Real.log (N : ℝ) - Real.log 4) / Real.log (N : ℝ) =
          CaiChenCore.cutR (v.getLastD 0) - Real.log 4 / Real.log (N : ℝ) := by
        field_simp [hlogN_pos.ne']
      linarith
    · have hfl_lt : ((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1) < pHiR N v + 1 := by
        have h1 : Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1)) < Nat.floor (pHiR N v) :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hAB (min_le_left _ _))
        have h2 : (Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1)) : ℝ) + 1 ≤
            (Nat.floor (pHiR N v) : ℝ) := by exact_mod_cast h1
        have h3 := Nat.lt_floor_add_one (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1))
        have h4 := Nat.floor_le (show 0 ≤ pHiR N v by unfold pHiR; positivity)
        linarith
      have hdiv_le : (N : ℝ) / (u : ℝ) ≤ 8 * pHiR N v := by
        have hNX_ge : (N : ℝ) / 2 ≤ ((N - XNat N : ℕ) : ℝ) := by
          have hXh := XNat_le_half hNbig
          have : N ≤ 2 * (N - XNat N) := by omega
          have hR : (N : ℝ) ≤ 2 * ((N - XNat N : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hphi1 : (1 : ℝ) ≤ pHiR N v := le_trans (by norm_num) (hN117_ge64.trans (hpbd.1.trans hpbd.2.1))
        have h1 : ((N : ℝ) / 2) / (2 * (u : ℝ)) ≤ ((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1) :=
          div_le_div₀ (Nat.cast_nonneg _) hNX_ge (geomPt_pos (by omega) hUpos (j + 1)) hpt1_le_2u
        linarith [show ((N : ℝ) / 2) / (2 * (u : ℝ)) = ((N : ℝ) / (u : ℝ)) / 4 by ring]
      have hlog_le : Real.log ((N : ℝ) / (u : ℝ)) ≤
          CaiChenCore.cutR (v.getLastD 0 + 1) * Real.log (N : ℝ) + Real.log 8 := by
        have h := Real.log_le_log (div_pos hNpos hu_pos) hdiv_le
        rw [Real.log_mul (by norm_num) (by unfold pHiR; positivity)] at h
        unfold pHiR at h; rw [Real.log_rpow hNpos] at h; linarith
      have hlog8_τ : Real.log 8 / Real.log (N : ℝ) ≤ τ := by
        rw [div_le_iff₀ hlogN_pos]
        have := (div_le_iff₀ hτ).mp hlog8τ
        linarith
      rw [hlog_nu_eq] at hlog_le
      have hdiv := (le_div_iff₀ hlogN_pos).mpr hlog_le
      have hrew : (CaiChenCore.cutR (v.getLastD 0 + 1) * Real.log (N : ℝ) + Real.log 8) / Real.log (N : ℝ) =
          CaiChenCore.cutR (v.getLastD 0 + 1) + Real.log 8 / Real.log (N : ℝ) := by
        field_simp [hlogN_pos.ne']
      linarith
  have hBA_le : ((B - A : ℕ) : ℝ) ≤ (1 + δ / 4) * (XReal N / (u : ℝ)) := by
    rw [Nat.cast_sub hAB.le]
    have hB_le : (B : ℝ) ≤ (N : ℝ) / geomPt N (uLoR N) j :=
      (by exact_mod_cast min_le_right _ _ : (B : ℝ) ≤ (Nat.floor ((N : ℝ) / geomPt N (uLoR N) j) : ℝ)).trans
        (Nat.floor_le (div_nonneg hNpos.le hpt_pos.le))
    have hA_ge : ((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1) - 1 ≤ (A : ℝ) := by
      have h1 : (Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1)) : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith [Nat.lt_floor_add_one (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1))]
    have hNX_ge : (N : ℝ) - XReal N ≤ ((N - XNat N : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by have := XNat_le_sub_two hNbig; omega)]
      unfold XNat; linarith [Nat.floor_le hX_pos.le]
    have hdiff_eq : (N : ℝ) / geomPt N (uLoR N) j - ((N : ℝ) - XReal N) / geomPt N (uLoR N) (j + 1) =
        (XReal N + ηBox N * (N : ℝ)) / geomPt N (uLoR N) (j + 1) := by
      rw [hpt1_eq]; field_simp [hpt_pos.ne', show 1 + ηBox N ≠ 0 by linarith]; ring
    have hdiv_u : (XReal N + ηBox N * (N : ℝ)) / geomPt N (uLoR N) (j + 1) ≤
        (XReal N + ηBox N * (N : ℝ)) / (u : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hu_pos hub.2.le
    have hηN_le : ηBox N * (N : ℝ) ≤ (δ / 8) * XReal N := by
      have hlog4 : 8 / δ ≤ (Real.log (N : ℝ)) ^ 4 :=
        hlog8δ.trans (le_self_pow₀ (by linarith) (by norm_num))
      have hηN_eq : ηBox N * (N : ℝ) = XReal N / (Real.log (N : ℝ)) ^ 4 := by
        unfold ηBox XReal
        have hmul : (N : ℝ) ^ ((19 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)]
        calc (N : ℝ) * (Real.log (N : ℝ)) ^ 4
            = ((N : ℝ) ^ ((19 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20)) * (Real.log (N : ℝ)) ^ 4 := by rw [hmul]
          _ = (N : ℝ) ^ ((19 : ℝ) / 20) * ((Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 20)) := by ring
      rw [hηN_eq, div_le_iff₀ (pow_pos hlogN_pos 4)]
      have hmul := mul_le_mul_of_nonneg_left hlog4 (show 0 ≤ (δ / 8) * XReal N by positivity)
      have hid : (δ / 8) * XReal N * (8 / δ) = XReal N := by field_simp [hδ0.ne']
      linarith
    have h1_le : (1 : ℝ) ≤ (δ / 8) * (XReal N / (u : ℝ)) := by
      rw [show (δ / 8) * (XReal N / (u : ℝ)) = (δ * XReal N) / (8 * (u : ℝ)) by ring,
        one_le_div (by positivity)]
      have hmul : uHiR N * (N : ℝ) ^ ((67 : ℝ) / 1000) = XReal N := by
        unfold uHiR XReal; rw [← Real.rpow_add hNpos]; congr 1; norm_num
      have hδN : (64 : ℝ) ≤ δ * (N : ℝ) ^ ((67 : ℝ) / 1000) := by
        have := mul_le_mul_of_nonneg_left hN67_ge hδ0.le
        have hid : δ * (64 / δ) = 64 := by field_simp [hδ0.ne']
        linarith
      calc 8 * (u : ℝ) ≤ 64 * uHiR N := by linarith
        _ ≤ (δ * (N : ℝ) ^ ((67 : ℝ) / 1000)) * uHiR N := mul_le_mul_of_nonneg_right hδN (by unfold uHiR; positivity)
        _ = δ * XReal N := by rw [mul_assoc, mul_comm ((N : ℝ) ^ ((67 : ℝ) / 1000)), hmul]
    have hdiv_ge : ((N : ℝ) - XReal N) / geomPt N (uLoR N) (j + 1) ≤
        ((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1) :=
      div_le_div_of_nonneg_right hNX_ge (geomPt_pos (by omega) hUpos (j + 1)).le
    have hstep : (XReal N + ηBox N * (N : ℝ)) / (u : ℝ) ≤ (1 + δ / 8) * (XReal N / (u : ℝ)) := by
      rw [show (1 + δ / 8) * (XReal N / (u : ℝ)) = ((1 + δ / 8) * XReal N) / (u : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hu_pos.le
    linarith
  have hlog_nu_ge : (1 / 10 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (u : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hNdivu_ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos] at h1
    have hlog8_le : Real.log 8 ≤ (17 / 1000 : ℝ) * Real.log (N : ℝ) := by
      have h8 : Real.log 8 ≤ 3 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h23 : (2 : ℝ) ^ (3 : ℕ) ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 3
        have he3 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        have h8e : (8 : ℝ) ≤ Real.exp 3 := by linarith [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
        exact (Real.log_le_log (by norm_num) h8e).trans_eq (Real.log_exp 3)
      linarith
    linarith
  have hlog_nu_pos : 0 < Real.log ((N : ℝ) / (u : ℝ)) := by linarith
  have hA1_ge : (N : ℝ) / (u : ℝ) / 4 ≤ ((A + 1 : ℕ) : ℝ) := by
    have h1 : ((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1) < ((A + 1 : ℕ) : ℝ) := by
      have hfl : Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1)) ≤ A := le_max_right _ _
      have hflR : (Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1)) : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast hfl
      push_cast; linarith [Nat.lt_floor_add_one (((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1))]
    have hNX_ge : (N : ℝ) / 2 ≤ ((N - XNat N : ℕ) : ℝ) := by
      have hXh := XNat_le_half hNbig
      have : N ≤ 2 * (N - XNat N) := by omega
      have hR : (N : ℝ) ≤ 2 * ((N - XNat N : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : ((N : ℝ) / 2) / (2 * (u : ℝ)) ≤ ((N - XNat N : ℕ) : ℝ) / geomPt N (uLoR N) (j + 1) :=
      div_le_div₀ (Nat.cast_nonneg _) hNX_ge (geomPt_pos (by omega) hUpos (j + 1)) hpt1_le_2u
    linarith [show ((N : ℝ) / 2) / (2 * (u : ℝ)) = (N : ℝ) / (u : ℝ) / 4 by ring]
  have hlogA1_ge : (1 / (1 + δ / 4)) * Real.log ((N : ℝ) / (u : ℝ)) ≤ Real.log ((A + 1 : ℕ) : ℝ) := by
    have hlog_sub : Real.log ((N : ℝ) / (u : ℝ)) - Real.log 4 ≤ Real.log ((A + 1 : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity) hA1_ge
      rw [Real.log_div (div_pos hNpos hu_pos).ne' (by norm_num)] at h
      exact h
    have hlog4_le : Real.log 4 ≤ (δ / 5) * Real.log ((N : ℝ) / (u : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog4δ (show 0 ≤ δ / 50 by positivity)
      have hid : (δ / 50) * (50 * Real.log 4 / δ) = Real.log 4 := by field_simp [hδ0.ne']
      have h1 : Real.log 4 ≤ (δ / 50) * Real.log (N : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left hlog_nu_ge (show 0 ≤ δ / 5 by positivity)
      linarith [show (δ / 5) * ((1 / 10 : ℝ) * Real.log (N : ℝ)) = (δ / 50) * Real.log (N : ℝ) by ring]
    have hcoeff : 1 / (1 + δ / 4) ≤ 1 - δ / 5 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hδ0, hδ1]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hlog_nu_pos.le
    linarith
  exact ⟨hA_ge1, hu_le_8hi, hlog_nu_pos, hbump_eq, hBA_le, hlogA1_ge⟩

private lemma pInterval_prime_card_upper (hGRH : GrhPsiHyp) {δ τ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 0 < τ) (h4τ : 4 * τ ≤ 117 / 1000) :
    ∃ N₁ : ℕ, 1048576 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → ∀ v ∈ posSwitchOccs,
      ∀ j < geomCount N (uLoR N) (uHiR N), ∀ u ∈ uInterval N (uLoR N) j,
        (((pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime).card : ℝ) ≤
          (1 + δ) * (XReal N / Real.log (N : ℝ)) * (1 / (u : ℝ)) *
            bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ
              (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) := by
  obtain ⟨C_pi, hCpi, hpi⟩ := grh_pi_Ioc_upper hGRH
  obtain ⟨N_err, _, hN_err⟩ := exists_nat_log_pow_le_rpow
    (c := δ / (192 * C_pi)) (α := (17 : ℝ) / 2000) (by positivity) (by norm_num) 2
  set L_req : ℝ := max (max 200 (Real.log 8 / τ))
    (max (50 * Real.log 4 / δ) (max (8 / δ) (max (Real.log (64 / δ) / (67 / 1000)) (Real.log 64 / (117 / 1000)))))
  set N_L : ℕ := Nat.ceil (Real.exp L_req)
  set N₁ : ℕ := max (max 1048576 N_L) N_err
  refine ⟨N₁, le_trans (le_max_left 1048576 _) (le_max_left _ _), fun N hN v hv j hj u hu => ?_⟩
  have hNbig : 1048576 ≤ N := le_trans (le_max_left 1048576 _) ((le_max_left _ _).trans hN)
  have hNL : N_L ≤ N := le_trans (le_max_right 1048576 _) ((le_max_left _ _).trans hN)
  have hNerr' : N_err ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : L_req ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp L_req]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hNL))
  have hlogN200 : 200 ≤ Real.log (N : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hlogN_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hUpos : 0 < uLoR N := by unfold uLoR; positivity
  have hX_pos := XReal_pos (N := N) (by omega : 1 ≤ N)
  have hcut := posSwitchOccs_last_cut_bounds hv
  have hpbd := posSwitchOccs_pLo_pHi_bounds (N := N) (by omega : 1 ≤ N) hv
  have ha_pos : 0 < CaiChenCore.cutR (v.getLastD 0) := lt_of_lt_of_le (by norm_num) hcut.2.1
  have hub := uInterval_mem_bounds (by omega) hUpos hu
  have hpt_pos := geomPt_pos (N := N) (by omega) hUpos j
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le hpt_pos hub.1
  have hη_le1 := ηBox_le_one hNbig
  have hpt1_eq : geomPt N (uLoR N) (j + 1) = geomPt N (uLoR N) j * (1 + ηBox N) := by
    unfold geomPt; rw [pow_succ]; ring
  set A := pLoNat N (uLoR N) (pLoR N v) j
  set B := pHiNat N (uLoR N) (pHiR N v) j
  by_cases hAB : A < B
  · obtain ⟨hA_ge1, hu_le_8hi, hlog_nu_pos, hbump_eq, hBA_le, hlogA1_ge⟩ :=
      pInterval_bump_len_log hNbig hv hδ0 hδ1 hτ h4τ hlogN200
        (((le_max_right _ _).trans (le_max_left _ _)).trans hlogN_ge)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hlogN_ge)
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogN_ge)
        (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hlogN_ge)
        (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hlogN_ge)
        hj hu hAB
    have hlog_nu_eq : Real.log ((N : ℝ) / (u : ℝ)) =
        (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) := by
      rw [Real.log_div hNpos.ne' hu_pos.ne']
      field_simp [hlogN_pos.ne']
    have hgrh := hpi A B hA_ge1 hAB
    have hterm1 : ((B - A : ℕ) : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) ≤
        (1 + 3 * δ / 4) * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) := by
      calc ((B - A : ℕ) : ℝ) / Real.log ((A + 1 : ℕ) : ℝ)
          ≤ ((1 + δ / 4) * (XReal N / (u : ℝ))) / ((1 / (1 + δ / 4)) * Real.log ((N : ℝ) / (u : ℝ))) :=
            div_le_div₀ (by positivity) hBA_le (mul_pos (by positivity) hlog_nu_pos) hlogA1_ge
        _ = (1 + δ / 4) ^ 2 * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) := by
            field_simp [hu_pos.ne', hlog_nu_pos.ne', show (1 + δ / 4 : ℝ) ≠ 0 by linarith]
        _ ≤ (1 + 3 * δ / 4) * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
    have hterm2 : C_pi * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 / Real.log ((A + 1 : ℕ) : ℝ) ≤
        (δ / 4) * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) := by
      have hB_le_Ndiv : (B : ℝ) ≤ 2 * ((N : ℝ) / (u : ℝ)) := by
        have h1 : (B : ℝ) ≤ (N : ℝ) / geomPt N (uLoR N) j :=
          (by exact_mod_cast min_le_right _ _ : (B : ℝ) ≤ (Nat.floor ((N : ℝ) / geomPt N (uLoR N) j) : ℝ)).trans
            (Nat.floor_le (div_nonneg hNpos.le hpt_pos.le))
        have h2 : (N : ℝ) / geomPt N (uLoR N) j ≤ 2 * ((N : ℝ) / (u : ℝ)) := by
          rw [show 2 * ((N : ℝ) / (u : ℝ)) = (N : ℝ) / ((u : ℝ) / 2) by ring]
          refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
          have : (u : ℝ) ≤ 2 * geomPt N (uLoR N) j := by
            have := mul_le_mul_of_nonneg_left (show 1 + ηBox N ≤ 2 by linarith) hpt_pos.le
            linarith [hub.2, hpt1_eq]
          linarith
        exact h1.trans h2
      have hB_le_N : (B : ℝ) ≤ (N : ℝ) :=
        (by exact_mod_cast min_le_left _ _ : (B : ℝ) ≤ (Nat.floor (pHiR N v) : ℝ)).trans
          ((Nat.floor_le (by unfold pHiR; positivity)).trans hpbd.2.2)
      have hsqrt_B : Real.sqrt (B : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) / (u : ℝ)) := by
        calc Real.sqrt (B : ℝ) ≤ Real.sqrt (2 * ((N : ℝ) / (u : ℝ))) := Real.sqrt_le_sqrt hB_le_Ndiv
          _ = Real.sqrt 2 * Real.sqrt ((N : ℝ) / (u : ℝ)) := Real.sqrt_mul (by norm_num) _
          _ ≤ 2 * Real.sqrt ((N : ℝ) / (u : ℝ)) := mul_le_mul_of_nonneg_right
              (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg _)
      have hlog2B : (Real.log (2 * (B : ℝ))) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
        have h2BN2 : 2 * (B : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
          have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
          nlinarith
        have hle := Real.log_le_log (by positivity) h2BN2
        rw [Real.log_pow] at hle
        have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (by simpa using hle : Real.log (2 * (B : ℝ)) ≤ 2 * Real.log (N : ℝ)) 2
        linarith [show (2 * Real.log (N : ℝ)) ^ 2 = 4 * (Real.log (N : ℝ)) ^ 2 by ring]
      have hlogA1_half : (1 / 2 : ℝ) * Real.log ((N : ℝ) / (u : ℝ)) ≤ Real.log ((A + 1 : ℕ) : ℝ) := by
        have : (1 / 2 : ℝ) ≤ 1 / (1 + δ / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
        exact (mul_le_mul_of_nonneg_right this hlog_nu_pos.le).trans hlogA1_ge
      have hsqrt_Nu : Real.sqrt ((N : ℝ) * (u : ℝ)) ≤ 3 * (N : ℝ) ^ ((1883 : ℝ) / 2000) := by
        have hNu : (N : ℝ) * (u : ℝ) ≤ 8 * (N : ℝ) ^ ((1883 : ℝ) / 1000) := by
          calc (N : ℝ) * (u : ℝ) ≤ (N : ℝ) * (8 * uHiR N) := mul_le_mul_of_nonneg_left hu_le_8hi hNpos.le
            _ = 8 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((883 : ℝ) / 1000)) := by unfold uHiR; rw [Real.rpow_one]; ring
            _ = 8 * (N : ℝ) ^ ((1883 : ℝ) / 1000) := by rw [← Real.rpow_add hNpos]; congr 2; norm_num
        calc Real.sqrt ((N : ℝ) * (u : ℝ)) ≤ Real.sqrt (8 * (N : ℝ) ^ ((1883 : ℝ) / 1000)) := Real.sqrt_le_sqrt hNu
          _ = Real.sqrt 8 * Real.sqrt ((N : ℝ) ^ ((1883 : ℝ) / 1000)) := Real.sqrt_mul (by norm_num) _
          _ ≤ 3 * (N : ℝ) ^ ((1883 : ℝ) / 2000) := by
              rw [Real.sqrt_eq_rpow ((N : ℝ) ^ ((1883 : ℝ) / 1000)), ← Real.rpow_mul hNpos.le,
                show ((1883 : ℝ) / 1000) * (1 / 2) = 1883 / 2000 by norm_num]
              exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (by positivity)
      have hsqrt_id : Real.sqrt ((N : ℝ) / (u : ℝ)) = Real.sqrt ((N : ℝ) * (u : ℝ)) / (u : ℝ) := by
        rw [Real.sqrt_div hNpos.le, Real.sqrt_mul hNpos.le, div_eq_div_iff (Real.sqrt_pos.mpr hu_pos).ne' hu_pos.ne']
        have hsq := Real.mul_self_sqrt hu_pos.le
        calc Real.sqrt (N : ℝ) * (u : ℝ) = Real.sqrt (N : ℝ) * (Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ)) := by rw [hsq]
          _ = Real.sqrt (N : ℝ) * Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) := by ring
      have hnum_le : C_pi * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 ≤
          24 * C_pi * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 2 / (u : ℝ) := by
        have h1 : C_pi * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 ≤
            C_pi * (2 * Real.sqrt ((N : ℝ) / (u : ℝ))) * (4 * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_B hCpi.le) hlog2B (sq_nonneg _) (by positivity)
        rw [hsqrt_id] at h1
        have h2 : C_pi * (2 * (Real.sqrt ((N : ℝ) * (u : ℝ)) / (u : ℝ))) * (4 * (Real.log (N : ℝ)) ^ 2) =
            8 * C_pi * Real.sqrt ((N : ℝ) * (u : ℝ)) * (Real.log (N : ℝ)) ^ 2 / (u : ℝ) := by ring
        rw [h2] at h1
        refine h1.trans (div_le_div_of_nonneg_right ?_ hu_pos.le)
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_Nu (sq_nonneg (Real.log (N : ℝ))))
          (show 0 ≤ 8 * C_pi by positivity)
        linarith
      have hmain_err : 48 * C_pi * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 4) * XReal N := by
        have h1 := hN_err N hNerr'
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 48 * C_pi * (N : ℝ) ^ ((1883 : ℝ) / 2000) by positivity)
        have h3 : 48 * C_pi * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (δ / (192 * C_pi) * (N : ℝ) ^ ((17 : ℝ) / 2000)) =
            (δ / 4) * ((N : ℝ) ^ ((1883 : ℝ) / 2000) * (N : ℝ) ^ ((17 : ℝ) / 2000)) := by
          field_simp [hCpi.ne']; ring
        have h4 : (N : ℝ) ^ ((1883 : ℝ) / 2000) * (N : ℝ) ^ ((17 : ℝ) / 2000) = XReal N := by
          rw [← Real.rpow_add hNpos]; unfold XReal; congr 1; norm_num
        rw [h4] at h3
        linarith
      calc C_pi * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 / Real.log ((A + 1 : ℕ) : ℝ)
          ≤ (24 * C_pi * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 2 / (u : ℝ)) /
              ((1 / 2 : ℝ) * Real.log ((N : ℝ) / (u : ℝ))) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hlogA1_half
        _ = (48 * C_pi * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 2) /
              ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ))) := by field_simp [hu_pos.ne', hlog_nu_pos.ne']; ring
        _ ≤ ((δ / 4) * XReal N) / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ))) :=
            div_le_div_of_nonneg_right hmain_err (by positivity)
        _ = (δ / 4) * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) := by ring
    have hrhs_eq :
        (1 + δ) * (XReal N / Real.log (N : ℝ)) * (1 / (u : ℝ)) *
          bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ
            (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) =
        (1 + δ) * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) := by
      rw [hbump_eq, hlog_nu_eq]
      have h1x_ne : 1 - Real.log (u : ℝ) / Real.log (N : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hlog_nu_eq; linarith
      field_simp [hu_pos.ne', hlogN_pos.ne', h1x_ne]
    rw [hrhs_eq]
    unfold pInterval
    linarith [show (1 + 3 * δ / 4) * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) +
      (δ / 4) * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) =
      (1 + δ) * (XReal N / ((u : ℝ) * Real.log ((N : ℝ) / (u : ℝ)))) by ring]
  · have hemp : pInterval N (uLoR N) (pLoR N v) (pHiR N v) j = ∅ := Finset.Ioc_eq_empty hAB
    rw [hemp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (div_nonneg hX_pos.le hlogN_pos.le))
      (by positivity)) (bumpKernel_nonneg ha_pos _)

private lemma shortSwitchMass_le_primeIterSumFull (hGRH : GrhPsiHyp) {δ τ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 0 < τ) (h4τ : 4 * τ ≤ 117 / 1000) :
    ∃ N₁ : ℕ, 1048576 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → ∀ v ∈ posSwitchOccs,
      shortSwitchMass N v ≤
        (1 + δ) * (XReal N / Real.log (N : ℝ)) *
          (CaiChenMertens.primeIterSumFull N
            (bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ)
            (v.dropLast.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))) 1) /
          (CaiChenCore.occFact v : ℝ) := by
  obtain ⟨N₁, hN₁_big, hCard⟩ := pInterval_prime_card_upper hGRH hδ0 hδ1 hτ h4τ
  refine ⟨N₁, hN₁_big, fun N hN v hv => ?_⟩
  have hNbig : 1048576 ≤ N := hN₁_big.trans hN
  have hUpos : 0 < uLoR N := by unfold uLoR; positivity
  have hcut := posSwitchOccs_last_cut_bounds hv
  have ha_pos : 0 < CaiChenCore.cutR (v.getLastD 0) := lt_of_lt_of_le (by norm_num) hcut.2.1
  have hfac_pos : (0 : ℝ) < (CaiChenCore.occFact v : ℝ) := by exact_mod_cast CaiChenCore.occFact_pos v
  set J := geomCount N (uLoR N) (uHiR N)
  set b : ℕ → ℝ := fun u => (countBinPrimes N v.dropLast u : ℝ)
  set Φ := bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ
  have hmass_eq : shortSwitchMass N v =
      (∑ j ∈ Finset.range J, ∑ u ∈ uInterval N (uLoR N) j,
        b u * (((pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime).card : ℝ)) /
        (CaiChenCore.occFact v : ℝ) := by
    unfold shortSwitchMass shortSwitchWeight
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := sum_Icc_rectWeight_eq (I := uInterval N (uLoR N) j)
      (J := pInterval N (uLoR N) (pLoR N v) (pHiR N v) j) (b := b) (M := 2 * N)
      (fun u hu p hp => let hr := rect_prod_bounds hNbig hv hu hp; ⟨hr.1, hr.2.1⟩) (fun _ => (1 : ℝ))
    simp only [one_mul] at h1
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hmass_eq]
  refine div_le_div_of_nonneg_right ?_ hfac_pos.le
  have hstep1 :
      ∑ j ∈ Finset.range J, ∑ u ∈ uInterval N (uLoR N) j,
        b u * (((pInterval N (uLoR N) (pLoR N v) (pHiR N v) j).filter Nat.Prime).card : ℝ) ≤
      (1 + δ) * (XReal N / Real.log (N : ℝ)) *
        ∑ j ∈ Finset.range J, ∑ u ∈ uInterval N (uLoR N) j,
          b u * (1 / (u : ℝ)) * Φ (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hc := hCard N hN v hv j (Finset.mem_range.mp hj) u hu
    have hmul := mul_le_mul_of_nonneg_left hc (show 0 ≤ b u by dsimp [b]; positivity)
    linarith [show b u * ((1 + δ) * (XReal N / Real.log (N : ℝ)) * (1 / (u : ℝ)) *
        Φ (1 - Real.log (u : ℝ) / Real.log (N : ℝ))) =
      (1 + δ) * (XReal N / Real.log (N : ℝ)) * (b u * (1 / (u : ℝ)) *
        Φ (1 - Real.log (u : ℝ) / Real.log (N : ℝ))) by ring]
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) (fun j => uInterval N (uLoR N) j) := by
    intro j₁ _ j₂ _ hne
    exact uInterval_disjoint (by omega) hUpos hne
  have hbi :
      ∑ j ∈ Finset.range J, ∑ u ∈ uInterval N (uLoR N) j,
        b u * (1 / (u : ℝ)) * Φ (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) =
      ∑ u ∈ (Finset.range J).biUnion (fun j => uInterval N (uLoR N) j),
        b u * (1 / (u : ℝ)) * Φ (1 - Real.log (u : ℝ) / Real.log (N : ℝ)) :=
    (Finset.sum_biUnion hdisj).symm
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  refine hstep1.trans ?_
  rw [hbi]
  exact mul_le_mul_of_nonneg_left
    (sum_countBinPrimes_mul_inv_le_primeIterSumFull (by omega) (bumpKernel_nonneg ha_pos) v.dropLast _ 1)
    (mul_nonneg (by linarith) (div_nonneg (XReal_pos (N := N) (by omega)).le hlogN_pos.le))

/-! ### 5. Main Mass Upper Asymptotic and Switched Remainder Bound -/

private lemma exists_list_nonneg_sum_bound {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) :
    ∃ M : ℝ, 0 ≤ M ∧ (l.map f).sum ≤ M :=
  ⟨(l.map f).sum, List.sum_nonneg fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hf x hx, le_rfl⟩

private lemma exists_N_primeIterSumFull_list (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ (l : List (List ℕ)), (∀ v ∈ l, v ∈ posSwitchOccs) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ v ∈ l,
        CaiChenMertens.primeIterSumFull N
            (bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ)
            (v.dropLast.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))) 1 ≤
          CaiChenMertens.iterLogIntegral
            (bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ)
            (v.dropLast.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))) 1 + ε
  | [], _ => ⟨2, fun _ _ _ hv => by simp at hv⟩
  | v :: vs, hl => by
    have hv : v ∈ posSwitchOccs := hl v List.mem_cons_self
    have hvs : ∀ w ∈ vs, w ∈ posSwitchOccs := fun w hw => hl w (List.mem_cons_of_mem v hw)
    have hvp := posSwitchOccs_props hv
    have hcut := posSwitchOccs_last_cut_bounds hv
    have ha_pos : 0 < CaiChenCore.cutR (v.getLastD 0) := lt_of_lt_of_le (by norm_num) hcut.2.1
    set boxes := v.dropLast.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))
    have hboxes : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2 := by
      intro ab hab
      rcases List.mem_map.mp hab with ⟨i, hi, rfl⟩
      exact ⟨CaiChenCore.cutR_pos i, CaiChenCore.cutR_lt_succ (hvp.2.2.1 i (List.dropLast_subset v hi))⟩
    obtain ⟨N_head, hhead⟩ := CaiChenMertens.prime_reciprocal_box_integral_weighted boxes 1 1
      (Φ := bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ)
      hboxes (bumpKernel_continuous ha_pos).continuousOn 0 ε hε
    obtain ⟨N_tail, htail⟩ := exists_N_primeIterSumFull_list τ ε hτ hε vs hvs
    refine ⟨max (max 2 N_head) N_tail, fun N hN w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hmem
    · have hN2 : 2 ≤ N := (le_max_left 2 N_head).trans ((le_max_left _ _).trans hN)
      have h := (hhead N 1 ∅ 1 ⟨le_rfl, le_rfl⟩ ((le_max_right 2 N_head).trans ((le_max_left _ _).trans hN)) le_rfl (by norm_num; omega) (by simp)).1
      linarith [(abs_le.mp h).2]
    · exact htail N ((le_max_right _ _).trans hN) w hmem

private lemma switchOccJ_nonneg {v : List ℕ} (hv : v ∈ posSwitchOccs) :
    0 ≤ CaiBjsBridge.switchOccJ v := by
  have hvp := posSwitchOccs_props hv
  have hcut := posSwitchOccs_last_cut_bounds hv
  have ha_pos : 0 < CaiChenCore.cutR (v.getLastD 0) := lt_of_lt_of_le (by norm_num) hcut.2.1
  set boxes := v.dropLast.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))
  have hboxes : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2 := by
    intro ab hab
    rcases List.mem_map.mp hab with ⟨i, hi, rfl⟩
    exact ⟨CaiChenCore.cutR_pos i, CaiChenCore.cutR_lt_succ (hvp.2.2.1 i (List.dropLast_subset v hi))⟩
  have hm_base : Measurable (switchBase (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1))) :=
    Measurable.ite measurableSet_Icc (measurable_const.div measurable_id) measurable_const
  have hb_base : ∃ M : ℝ, 0 ≤ M ∧ ∀ x,
      0 ≤ switchBase (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) x ∧
      switchBase (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) x ≤ M :=
    ⟨1 / CaiChenCore.cutR (v.getLastD 0), by positivity, fun x => by
      unfold switchBase; split_ifs with h
      · exact ⟨one_div_nonneg.mpr (lt_of_lt_of_le ha_pos h.1).le, one_div_le_one_div_of_le ha_pos h.1⟩
      · exact ⟨le_rfl, by positivity⟩⟩
  obtain ⟨_, _, _, hbd⟩ := iterLogIntegral_reg boxes hboxes hm_base hb_base
  have hv_eq : v.dropLast ++ [v.getLastD 0] = v :=
    list_dropLast_append_getLastD (by intro h; subst h; simp at hvp)
  have hnn : 0 ≤ CaiBjsBridge.switchSliceIntegral v 1 := by
    rw [← hv_eq, ← iterLogIntegral_switchBase_eq]; exact (hbd 1).1
  unfold CaiBjsBridge.switchOccJ
  exact div_nonneg hnn (by positivity)

/-- Upper asymptotic for the total short-interval switched mass:
`(4 / θSw) * totalShortSwitchMass N ≤ ((θ / θSw) * realSwitchIntegral + η) * XReal N / log N`. -/
theorem totalShortSwitchMass_upper_asymp (hGRH : GrhPsiHyp) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (4 / θSw) * totalShortSwitchMass N ≤
        ((CaiChenCore.θ / θSw) * CaiBjsBridge.realSwitchIntegral + η) *
          (XReal N / Real.log (N : ℝ)) := by
  have hθ_pos : 0 < CaiChenCore.θ := by unfold CaiChenCore.θ; norm_num
  have hθSw_pos : 0 < θSw := by unfold θSw; norm_num
  obtain ⟨M_J, hMJ_nn, hMJ_le⟩ := exists_list_nonneg_sum_bound posSwitchOccs
    (fun v => CaiChenCore.weightW v * CaiBjsBridge.switchOccJ v)
    (fun v hv => mul_nonneg (posSwitchOccs_weightW_pos hv).le (switchOccJ_nonneg hv))
  obtain ⟨M_W, hMW_nn, hMW_le⟩ := exists_list_nonneg_sum_bound posSwitchOccs
    (fun v => CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ))
    (fun v hv => div_nonneg (posSwitchOccs_weightW_pos hv).le (by positivity))
  set δ : ℝ := min 1 (η / (2 * ((4 / θSw) * M_J + 1)))
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδJ : δ * ((4 / θSw) * M_J) ≤ η / 2 := by
    have h1 : δ ≤ η / (2 * ((4 / θSw) * M_J + 1)) := min_le_right _ _
    have hden_pos : 0 < 2 * ((4 / θSw) * M_J + 1) := by positivity
    calc δ * ((4 / θSw) * M_J)
        ≤ (η / (2 * ((4 / θSw) * M_J + 1))) * ((4 / θSw) * M_J) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (η / (2 * ((4 / θSw) * M_J + 1))) * ((4 / θSw) * M_J + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 2 := by field_simp [show (4 / θSw) * M_J + 1 ≠ 0 by positivity]
  set ε : ℝ := η / (8 * (4 / θSw) * (M_W + 1))
  have hε0 : 0 < ε := by positivity
  set τ : ℝ := min (1 / 100 : ℝ) (ε / (100 * (16 : ℝ) ^ 14))
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have h4τ : 4 * τ ≤ 117 / 1000 := by
    have : τ ≤ 1 / 100 := min_le_left _ _
    linarith
  have hsh_ε : 100 * (16 : ℝ) ^ 14 * τ ≤ ε := by
    have h1 : τ ≤ ε / (100 * (16 : ℝ) ^ 14) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 100 * (16 : ℝ) ^ 14 by positivity)
    have hid : 100 * (16 : ℝ) ^ 14 * (ε / (100 * (16 : ℝ) ^ 14)) = ε := by
      field_simp [show (100 * (16 : ℝ) ^ 14) ≠ 0 by positivity]
    linarith
  obtain ⟨N₁, hN₁_big, hMass⟩ := shortSwitchMass_le_primeIterSumFull hGRH hδ0 hδ1 hτ0 h4τ
  obtain ⟨N₂, hIter⟩ := exists_N_primeIterSumFull_list τ ε hτ0 hε0 posSwitchOccs (fun _ hv => hv)
  refine ⟨max N₁ N₂, hN₁_big.trans (le_max_left _ _), fun N hN => ?_⟩
  have hNbig : 1048576 ≤ N := hN₁_big.trans ((le_max_left _ _).trans hN)
  have hX_pos := XReal_pos (N := N) (by omega : 1 ≤ N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hper_v : ∀ v ∈ posSwitchOccs,
      shortSwitchMass N v ≤
        (1 + δ) * (XReal N / Real.log (N : ℝ)) *
          (CaiBjsBridge.switchOccJ v + (2 * ε) / (CaiChenCore.occFact v : ℝ)) := by
    intro v hv
    have h1 := hMass N ((le_max_left _ _).trans hN) v hv
    have h2 := hIter N ((le_max_right _ _).trans hN) v hv
    have h3 := iterLogIntegral_bump_le hv hτ0 h4τ
    have hfac_pos : (0 : ℝ) < (CaiChenCore.occFact v : ℝ) := by exact_mod_cast CaiChenCore.occFact_pos v
    have hcomb :
        CaiChenMertens.primeIterSumFull N
            (bumpKernel (CaiChenCore.cutR (v.getLastD 0)) (CaiChenCore.cutR (v.getLastD 0 + 1)) τ)
            (v.dropLast.map (fun i => (CaiChenCore.cutR i, CaiChenCore.cutR (i + 1)))) 1 ≤
          CaiBjsBridge.switchSliceIntegral v 1 + 2 * ε := by linarith
    refine h1.trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (div_nonneg hX_pos.le hlogN_pos.le))
    unfold CaiBjsBridge.switchOccJ
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcomb hfac_pos.le
  have hsum_list : ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ posSwitchOccs) →
      (l.map (fun v => CaiChenCore.weightW v * shortSwitchMass N v)).sum ≤
      (1 + δ) * (XReal N / Real.log (N : ℝ)) *
        ((l.map (fun v => CaiChenCore.weightW v * CaiBjsBridge.switchOccJ v)).sum +
         (2 * ε) * (l.map (fun v => CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ))).sum) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons v vs ih =>
      intro hl
      have hv := hl v List.mem_cons_self
      have hvs := ih fun w hw => hl w (List.mem_cons_of_mem v hw)
      have hv_bd := mul_le_mul_of_nonneg_left (hper_v v hv) (posSwitchOccs_weightW_pos hv).le
      simp only [List.map_cons, List.sum_cons]
      have hring :
          CaiChenCore.weightW v * ((1 + δ) * (XReal N / Real.log (N : ℝ)) *
            (CaiBjsBridge.switchOccJ v + 2 * ε / (CaiChenCore.occFact v : ℝ))) +
          (1 + δ) * (XReal N / Real.log (N : ℝ)) *
            ((vs.map (fun w => CaiChenCore.weightW w * CaiBjsBridge.switchOccJ w)).sum +
              2 * ε * (vs.map (fun w => CaiChenCore.weightW w / (CaiChenCore.occFact w : ℝ))).sum) =
          (1 + δ) * (XReal N / Real.log (N : ℝ)) *
            (CaiChenCore.weightW v * CaiBjsBridge.switchOccJ v +
              (vs.map (fun w => CaiChenCore.weightW w * CaiBjsBridge.switchOccJ w)).sum +
              2 * ε * (CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ) +
                (vs.map (fun w => CaiChenCore.weightW w / (CaiChenCore.occFact w : ℝ))).sum)) := by ring
      linarith
  have htot := hsum_list posSwitchOccs (fun _ hv => hv)
  have hreal_eq : (4 / θSw) * (posSwitchOccs.map (fun v => CaiChenCore.weightW v * CaiBjsBridge.switchOccJ v)).sum =
      (CaiChenCore.θ / θSw) * CaiBjsBridge.realSwitchIntegral := by
    rw [CaiBjsBridge.realSwitchIntegral_eq_sum_pos]
    change (4 / θSw) * (posSwitchOccs.map (fun v => CaiChenCore.weightW v * CaiBjsBridge.switchOccJ v)).sum =
      (CaiChenCore.θ / θSw) * ((4 / CaiChenCore.θ) *
        (posSwitchOccs.map (fun v => CaiChenCore.weightW v * CaiBjsBridge.switchOccJ v)).sum)
    field_simp [hθ_pos.ne', hθSw_pos.ne']
  have herr_term : (1 + δ) * (4 / θSw) * ((2 * ε) * M_W) ≤ η / 2 := by
    calc (1 + δ) * (4 / θSw) * ((2 * ε) * M_W)
        ≤ 2 * (4 / θSw) * ((2 * ε) * (M_W + 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity) (by positivity)
      _ = 4 * (4 / θSw) * (M_W + 1) * ε := by ring
      _ = η / 2 := by dsimp only [ε]; field_simp [hθSw_pos.ne', show M_W + 1 ≠ 0 by positivity]; ring
  have hmain_coeff : (1 + δ) * ((CaiChenCore.θ / θSw) * CaiBjsBridge.realSwitchIntegral) +
      (1 + δ) * (4 / θSw) * ((2 * ε) * (posSwitchOccs.map (fun v => CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ))).sum) ≤
      (CaiChenCore.θ / θSw) * CaiBjsBridge.realSwitchIntegral + η := by
    have hJ_bd : δ * ((CaiChenCore.θ / θSw) * CaiBjsBridge.realSwitchIntegral) ≤ η / 2 := by
      rw [← hreal_eq]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMJ_le (by positivity)) hδ0.le).trans hδJ
    have hW_bd : (1 + δ) * (4 / θSw) * ((2 * ε) *
        (posSwitchOccs.map (fun v => CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ))).sum) ≤ η / 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMW_le (by positivity)) (by positivity)).trans herr_term
    linarith
  have hmul_tot := mul_le_mul_of_nonneg_left htot (show 0 ≤ 4 / θSw by positivity)
  have hrew : (4 / θSw) * ((1 + δ) * (XReal N / Real.log (N : ℝ)) *
        ((posSwitchOccs.map (fun v => CaiChenCore.weightW v * CaiBjsBridge.switchOccJ v)).sum +
         2 * ε * (posSwitchOccs.map (fun v => CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ))).sum)) =
      ((1 + δ) * ((CaiChenCore.θ / θSw) * CaiBjsBridge.realSwitchIntegral) +
        (1 + δ) * (4 / θSw) * ((2 * ε) *
          (posSwitchOccs.map (fun v => CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ))).sum)) *
        (XReal N / Real.log (N : ℝ)) := by
    rw [← hreal_eq]; ring
  have hfinal := mul_le_mul_of_nonneg_right hmain_coeff (div_nonneg hX_pos.le hlogN_pos.le)
  unfold totalShortSwitchMass
  linarith

/-- Summed switched bilinear remainder error bound `O(XReal N / (log N)^9)` up to `N^θSw`. -/
theorem shortSwitchRemError_bound (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      shortSwitchRemError N ≤ C * (XReal N / (Real.log (N : ℝ)) ^ 9) := by
  obtain ⟨M_W, hMW_nn, hMW_le⟩ := exists_list_nonneg_sum_bound posSwitchOccs
    (fun v => CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ))
    (fun v hv => div_nonneg (posSwitchOccs_weightW_pos hv).le (by positivity))
  obtain ⟨N₀, hN₀_big, hBV⟩ := short_rect_family_bv hGRH (Nat.factorial 14 : ℝ) (by positivity)
  refine ⟨M_W + 1, by linarith, N₀, hN₀_big, fun N hN => ?_⟩
  have hNbig : 1048576 ≤ N := hN₀_big.trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hX_pos := XReal_pos (N := N) (by omega : 1 ≤ N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hUle : uLoR N ≤ uHiR N := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hswap : ∀ l : List (List ℕ),
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊,
        (l.map (fun v => CaiChenCore.weightW v * shortSwitchError N v q)).sum =
      (l.map (fun v => CaiChenCore.weightW v *
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, shortSwitchError N v q)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ih]
  have hper_v : ∀ v ∈ posSwitchOccs,
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, shortSwitchError N v q ≤
        (1 / (CaiChenCore.occFact v : ℝ)) * (XReal N / (Real.log (N : ℝ)) ^ 9) := by
    intro v hv
    unfold shortSwitchError
    rw [← Finset.sum_div, one_div_mul_eq_div]
    have hfac_pos : (0 : ℝ) < (CaiChenCore.occFact v : ℝ) := by exact_mod_cast CaiChenCore.occFact_pos v
    refine div_le_div_of_nonneg_right ?_ hfac_pos.le
    have hpbd := posSwitchOccs_pLo_pHi_bounds (N := N) (by omega : 1 ≤ N) hv
    exact hBV N hN (uLoR N) (uHiR N) (pLoR N v) (pHiR N v)
      (fun u => (countBinPrimes N v.dropLast u : ℝ))
      le_rfl hUle le_rfl hpbd.1 hpbd.2.1 hpbd.2.2 (countBinPrimes_le_const (by omega) hv)
  have hsum_le : ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ posSwitchOccs) →
      (l.map (fun v => CaiChenCore.weightW v *
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, shortSwitchError N v q)).sum ≤
      (l.map (fun v => CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ))).sum *
        (XReal N / (Real.log (N : ℝ)) ^ 9) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons v vs ih =>
      intro hl
      have hv := hl v List.mem_cons_self
      have hvs := ih fun w hw => hl w (List.mem_cons_of_mem v hw)
      have hv_bd := mul_le_mul_of_nonneg_left (hper_v v hv) (posSwitchOccs_weightW_pos hv).le
      simp only [List.map_cons, List.sum_cons, add_mul]
      linarith [show CaiChenCore.weightW v * (1 / (CaiChenCore.occFact v : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9)) =
        CaiChenCore.weightW v / (CaiChenCore.occFact v : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) by ring]
  unfold shortSwitchRemError shortSwitchErrorSum
  rw [hswap posSwitchOccs]
  refine (hsum_le posSwitchOccs fun _ hv => hv).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hX_pos.le (pow_nonneg hlogN_pos.le 9))

end CaiShortSwitchBoxes
