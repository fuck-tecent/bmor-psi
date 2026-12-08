import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ConvBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxesAux
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxesB

open Finset Filter MeasureTheory intervalIntegral
open scoped BigOperators Classical

namespace SwitchBoxes

/-- Recursive 1D clipped box integral matching the log-coordinate box sum. -/
noncomputable def clippedBoxIntegral (N : ℕ) : List ℕ → ℝ → ℝ
  | [], _ => 0
  | [i], Z => ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
      if x ≤ Z then (N : ℝ) ^ x / x else 0
  | i :: rest, Z => ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
      ((N : ℝ) ^ x / x) * clippedBoxIntegral N rest (Z - x)

private lemma switchSliceIntegral_measurable :
    ∀ v : List ℕ, v ≠ [] → (∀ i ∈ v, i < 9) →
      Measurable (BjsBridge.switchSliceIntegral v) := by
  intro v hne hv
  match v with
  | [] => exact absurd rfl hne
  | [i] =>
    simp only [BjsBridge.switchSliceIntegral]
    have hs : MeasurableSet {z : ℝ | ChenCore.cutR i ≤ z ∧ z ≤ ChenCore.cutR (i + 1)} :=
      (measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const)
    exact (measurable_const.div measurable_id).ite hs measurable_const
  | i :: j :: tl =>
    obtain ⟨K, hK, hLip⟩ := switchSliceIntegral_lipschitz (i :: j :: tl) (by simp) hv
    have hcont : Continuous (BjsBridge.switchSliceIntegral (i :: j :: tl)) := by
      rw [Metric.continuous_iff]
      intro z ε hε
      refine ⟨ε / K, div_pos hε hK, fun w hw => ?_⟩
      rw [Real.dist_eq] at hw ⊢
      have h2 : K * |w - z| < K * (ε / K) := mul_lt_mul_of_pos_left hw hK
      rw [mul_div_cancel₀ _ hK.ne'] at h2
      exact lt_of_le_of_lt (hLip w z) h2
    exact hcont.measurable

private lemma intervalIntegrable_rpow_mul_slice {N : ℕ} (hN : 1 ≤ N)
    {v : List ℕ} (hne : v ≠ []) (hv : ∀ i ∈ v, i < 9) {Z : ℝ} (hZ : 0 ≤ Z) :
    IntervalIntegrable (fun z => (N : ℝ) ^ z * BjsBridge.switchSliceIntegral v z) volume 0 Z := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hZ]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Z)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmeas : Measurable (fun z : ℝ => (N : ℝ) ^ z * BjsBridge.switchSliceIntegral v z) :=
    (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').measurable.mul
      (switchSliceIntegral_measurable v hne hv)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((N : ℝ) ^ Z * (1 / ChenCore.t0) ^ v.length) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hsb := switchSliceIntegral_basic v hne hv z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) hsb.1)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 hz.2) hsb.2.1 hsb.1
    (Real.rpow_nonneg hNpos.le _)

private lemma clippedBoxIntegral_zero_of_nonpos {N : ℕ} :
    ∀ (v : List ℕ) (_hv : ∀ i ∈ v, i < 9) {Z : ℝ}, Z ≤ 0 → clippedBoxIntegral N v Z = 0 := by
  intro v
  induction v with
  | nil => intro _ _ _; rfl
  | cons i rest ih =>
    intro hv Z hZ
    have hi_lo : ChenCore.t0 ≤ ChenCore.cutR i := ChenCore.cutR_ge_t0 i
    have hi_lt : ChenCore.cutR i < ChenCore.cutR (i + 1) :=
      ChenCore.cutR_lt_succ (hv i List.mem_cons_self)
    have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
    cases rest with
    | nil =>
      simp only [clippedBoxIntegral]
      have heq0 : Set.EqOn (fun x => if x ≤ Z then (N : ℝ) ^ x / x else 0) (fun _ => 0)
          (Set.uIcc (ChenCore.cutR i) (ChenCore.cutR (i + 1))) := by
        intro x hx; rw [Set.uIcc_of_le hi_lt.le] at hx
        have hnot : ¬ x ≤ Z := by linarith [hx.1]
        simp [hnot]
      rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
    | cons j tl =>
      simp only [clippedBoxIntegral]
      have hrest : ∀ x ∈ j :: tl, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
      have heq0 : Set.EqOn (fun x => ((N : ℝ) ^ x / x) * clippedBoxIntegral N (j :: tl) (Z - x))
          (fun _ => 0) (Set.uIcc (ChenCore.cutR i) (ChenCore.cutR (i + 1))) := by
        intro x hx; rw [Set.uIcc_of_le hi_lt.le] at hx
        dsimp only
        rw [ih hrest (by linarith [hx.1]), mul_zero]
      rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]

/-- Exact 1D Fubini identity linking `clippedBoxIntegral` to `BjsBridge.switchSliceIntegral`. -/
theorem clippedBoxIntegral_eq_integral_slice {N : ℕ} (hN : 1 ≤ N) :
    ∀ v : List ℕ, v ≠ [] → (∀ i ∈ v, i < 9) → ∀ Z : ℝ, 0 ≤ Z →
      clippedBoxIntegral N v Z =
        ∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * BjsBridge.switchSliceIntegral v z := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  intro v
  induction v with
  | nil => intro hne; exact absurd rfl hne
  | cons i rest ih =>
    intro _ hv Z hZ
    have hi9 : i < 9 := hv i List.mem_cons_self
    have hi_lo : ChenCore.t0 ≤ ChenCore.cutR i := ChenCore.cutR_ge_t0 i
    have hi_lt : ChenCore.cutR i < ChenCore.cutR (i + 1) := ChenCore.cutR_lt_succ hi9
    have hi_pos : 0 < ChenCore.cutR i := lt_of_lt_of_le ht0_pos hi_lo
    cases rest with
    | nil =>
      simp only [clippedBoxIntegral, BjsBridge.switchSliceIntegral]
      rw [intervalIntegral.integral_of_le hi_lt.le, intervalIntegral.integral_of_le hZ]
      have hL : (∫ x in Set.Ioc (ChenCore.cutR i) (ChenCore.cutR (i + 1)),
          if x ≤ Z then (N : ℝ) ^ x / x else 0) =
          ∫ x in Set.Ioc (ChenCore.cutR i) (ChenCore.cutR (i + 1)) ∩ Set.Iic Z, (N : ℝ) ^ x / x := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Iic]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => by simp [Set.indicator]
      have hR : (∫ z in Set.Ioc (0 : ℝ) Z,
          (N : ℝ) ^ z * (if ChenCore.cutR i ≤ z ∧ z ≤ ChenCore.cutR (i + 1) then 1 / z else 0)) =
          ∫ z in Set.Ioc (0 : ℝ) Z ∩ Set.Icc (ChenCore.cutR i) (ChenCore.cutR (i + 1)),
            (N : ℝ) ^ z / z := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Icc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
        by_cases h : ChenCore.cutR i ≤ z ∧ z ≤ ChenCore.cutR (i + 1)
        · simp [h, div_eq_mul_inv]
        · simp [h]
      rw [hL, hR]
      refine MeasureTheory.setIntegral_congr_set ?_
      refine MeasureTheory.ae_iff.mpr
        (measure_mono_null (fun x hx => ?_) (by simp : volume ({ChenCore.cutR i} : Set ℝ) = 0))
      by_contra hne
      have hne' : x ≠ ChenCore.cutR i := by simpa using hne
      apply hx
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by linarith, h3⟩, ⟨h1.le, h2⟩⟩
      · rintro ⟨⟨_, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨lt_of_le_of_ne h3 (Ne.symm hne'), h4⟩, h2⟩
    | cons j tl =>
      have hne' : j :: tl ≠ [] := List.cons_ne_nil j tl
      have hrest : ∀ x ∈ j :: tl, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
      let H : ℝ → ℝ → ℝ := fun z x =>
        ((N : ℝ) ^ z / x) * BjsBridge.switchSliceIntegral (j :: tl) (z - x)
      have hR_eq : (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * BjsBridge.switchSliceIntegral (i :: j :: tl) z) =
          ∫ z in Set.Ioc (0 : ℝ) Z, ∫ x in Set.Ioc (ChenCore.cutR i) (ChenCore.cutR (i + 1)), H z x := by
        rw [intervalIntegral.integral_of_le hZ]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
        simp only [BjsBridge.switchSliceIntegral]
        rw [intervalIntegral.integral_of_le hi_lt.le, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => by dsimp [H]; ring
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Z)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (ChenCore.cutR i) (ChenCore.cutR (i + 1)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have hH_int : Integrable (Function.uncurry H)
          ((volume.restrict (Set.Ioc (0 : ℝ) Z)).prod
           (volume.restrict (Set.Ioc (ChenCore.cutR i) (ChenCore.cutR (i + 1))))) := by
        have hmeas_H : Measurable (Function.uncurry H) := by
          have h1 : Measurable (fun p : ℝ × ℝ => (N : ℝ) ^ p.1) :=
            (continuous_const.rpow continuous_fst fun _ => Or.inl hNpos.ne').measurable
          exact (h1.div measurable_snd).mul
            ((switchSliceIntegral_measurable (j :: tl) hne' hrest).comp (measurable_fst.sub measurable_snd))
        refine Integrable.of_bound hmeas_H.aestronglyMeasurable
          ((N : ℝ) ^ Z * (1 / ChenCore.t0) ^ ((j :: tl).length + 1)) ?_
        rw [MeasureTheory.Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        rcases hp with ⟨hzp, hxp⟩
        rw [Real.norm_eq_abs]; dsimp [Function.uncurry, H]
        have hsb := switchSliceIntegral_basic (j :: tl) hne' hrest (p.1 - p.2)
        have hxp_ge : ChenCore.t0 ≤ p.2 := hi_lo.trans hxp.1.le
        have hxp_pos : 0 < p.2 := lt_of_lt_of_le ht0_pos hxp_ge
        rw [abs_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le _) hxp_pos.le) hsb.1)]
        have hdiv : (N : ℝ) ^ p.1 / p.2 ≤ (N : ℝ) ^ Z * (1 / ChenCore.t0) := by
          rw [div_eq_mul_inv, one_div]
          exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 hzp.2)
            (inv_anti₀ ht0_pos hxp_ge) (by positivity) (Real.rpow_nonneg hNpos.le _)
        calc (N : ℝ) ^ p.1 / p.2 * BjsBridge.switchSliceIntegral (j :: tl) (p.1 - p.2)
            ≤ ((N : ℝ) ^ Z * (1 / ChenCore.t0)) * (1 / ChenCore.t0) ^ (j :: tl).length :=
              mul_le_mul hdiv hsb.2.1 hsb.1 (by positivity)
          _ = (N : ℝ) ^ Z * (1 / ChenCore.t0) ^ ((j :: tl).length + 1) := by rw [pow_succ']; ring
      rw [hR_eq, MeasureTheory.integral_integral_swap hH_int]
      simp only [clippedBoxIntegral]
      rw [intervalIntegral.integral_of_le hi_lt.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hi_pos hx.1.le
      have hinner : (∫ z in Set.Ioc (0 : ℝ) Z, H z x) =
          ((N : ℝ) ^ x / x) * ∫ w in (-x)..(Z - x), (N : ℝ) ^ w * BjsBridge.switchSliceIntegral (j :: tl) w := by
        rw [← intervalIntegral.integral_of_le hZ]
        have hfac : ∀ z : ℝ, H z x =
            ((N : ℝ) ^ x / x) * ((N : ℝ) ^ (z - x) * BjsBridge.switchSliceIntegral (j :: tl) (z - x)) := by
          intro z; dsimp [H]
          have hpow : (N : ℝ) ^ x * (N : ℝ) ^ (z - x) = (N : ℝ) ^ z := by
            rw [← Real.rpow_add hNpos, add_sub_cancel]
          rw [← hpow]; ring
        simp_rw [hfac, intervalIntegral.integral_const_mul]
        apply congrArg (((N : ℝ) ^ x / x) * ·)
        simpa [zero_sub] using intervalIntegral.integral_comp_sub_right
          (fun w => (N : ℝ) ^ w * BjsBridge.switchSliceIntegral (j :: tl) w) x (a := (0 : ℝ)) (b := Z)
      rw [hinner]
      apply congrArg (((N : ℝ) ^ x / x) * ·)
      by_cases hZx : 0 ≤ Z - x
      · rw [ih hne' hrest (Z - x) hZx]
        have heq0 : Set.EqOn (fun w => (N : ℝ) ^ w * BjsBridge.switchSliceIntegral (j :: tl) w)
            (fun _ => 0) (Set.uIcc (-x) 0) := by
          intro w hw; rw [Set.uIcc_of_le (by linarith)] at hw
          dsimp only
          rw [(switchSliceIntegral_basic (j :: tl) hne' hrest w).2.2 hw.2, mul_zero]
        have hzero : ∫ w in (-x)..(0 : ℝ), (N : ℝ) ^ w * BjsBridge.switchSliceIntegral (j :: tl) w = 0 := by
          rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
        have hint_neg : IntervalIntegrable
            (fun w => (N : ℝ) ^ w * BjsBridge.switchSliceIntegral (j :: tl) w) volume (-x) 0 :=
          intervalIntegrable_const.congr fun w hw => (heq0 (Set.uIoc_subset_uIcc hw)).symm
        have hadj := intervalIntegral.integral_add_adjacent_intervals hint_neg
          (intervalIntegrable_rpow_mul_slice hN hne' hrest hZx)
        linarith
      · push Not at hZx
        rw [clippedBoxIntegral_zero_of_nonpos (j :: tl) hrest hZx.le]
        have heq0 : Set.EqOn (fun w => (N : ℝ) ^ w * BjsBridge.switchSliceIntegral (j :: tl) w)
            (fun _ => 0) (Set.uIcc (-x) (Z - x)) := by
          intro w hw; rw [Set.uIcc_of_le (by linarith)] at hw
          dsimp only
          rw [(switchSliceIntegral_basic (j :: tl) hne' hrest w).2.2 (by linarith [hw.2]), mul_zero]
        rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]

private lemma clippedBoxIntegral_nonneg_and_mono {N : ℕ} (hN : 1 ≤ N)
    {v : List ℕ} (hne : v ≠ []) (hv : ∀ i ∈ v, i < 9) :
    (∀ Z : ℝ, 0 ≤ clippedBoxIntegral N v Z) ∧
    (∀ Z₁ Z₂ : ℝ, Z₁ ≤ Z₂ → clippedBoxIntegral N v Z₁ ≤ clippedBoxIntegral N v Z₂) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnn : ∀ Z : ℝ, 0 ≤ clippedBoxIntegral N v Z := by
    intro Z
    by_cases hZ : 0 ≤ Z
    · rw [clippedBoxIntegral_eq_integral_slice hN v hne hv Z hZ]
      exact intervalIntegral.integral_nonneg hZ fun z _ =>
        mul_nonneg (Real.rpow_nonneg hNpos.le _) (switchSliceIntegral_basic v hne hv z).1
    · rw [clippedBoxIntegral_zero_of_nonpos v hv (le_of_not_ge hZ)]
  refine ⟨hnn, fun Z₁ Z₂ h12 => ?_⟩
  by_cases h1 : 0 ≤ Z₁
  · have h2 : 0 ≤ Z₂ := h1.trans h12
    rw [clippedBoxIntegral_eq_integral_slice hN v hne hv Z₁ h1,
      clippedBoxIntegral_eq_integral_slice hN v hne hv Z₂ h2]
    have hi_mid : IntervalIntegrable
        (fun z => (N : ℝ) ^ z * BjsBridge.switchSliceIntegral v z) volume Z₁ Z₂ :=
      (intervalIntegrable_rpow_mul_slice hN hne hv h2).mono_set
        (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h2]; exact ⟨h1, h12⟩) Set.right_mem_uIcc)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rpow_mul_slice hN hne hv h1) hi_mid
    have hmid_nn : 0 ≤ ∫ z in Z₁..Z₂, (N : ℝ) ^ z * BjsBridge.switchSliceIntegral v z :=
      intervalIntegral.integral_nonneg h12 fun z _ =>
        mul_nonneg (Real.rpow_nonneg hNpos.le _) (switchSliceIntegral_basic v hne hv z).1
    linarith
  · rw [clippedBoxIntegral_zero_of_nonpos v hv (le_of_not_ge h1)]
    exact hnn Z₂

private lemma sum_integral_binCellRange {N i : ℕ} (hi : i < 9) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume (ChenCore.cutR i) (ChenCore.cutR (i + 1))) :
    ∑ j ∈ binCellRange (gridScale N) i,
      ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), f x =
    ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1), f x := by
  let M := gridScale N
  let lo := ChenCore.cutsNat.getD i 1000 * M
  let hiN := ChenCore.cutsNat.getD (i + 1) 1000 * M
  have hlo_le : lo ≤ hiN :=
    Nat.mul_le_mul_right M (by interval_cases i <;> decide)
  have hcut_eq : ∀ k : ℕ, ((ChenCore.cutsNat.getD k 1000 * M : ℕ) : ℝ) * gridStep N = ChenCore.cutR k := by
    intro k; unfold gridStep gridDiv ChenCore.cutR ChenCore.cutRat
    have hM0 : (gridScale N : ℝ) ≠ 0 := by have := gridScale_pos N; positivity
    dsimp [M]; push_cast; field_simp [hM0]
  have haux : ∀ n : ℕ, lo + n ≤ hiN →
      ∑ j ∈ Finset.Ico lo (lo + n),
        ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), f x =
      ∫ x in ((lo : ℝ) * gridStep N)..(((lo + n : ℕ) : ℝ) * gridStep N), f x := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : lo + k ∉ Finset.Ico lo (lo + k) := by simp
      rw [hIco, Finset.sum_insert hnot, ih (by omega), add_comm]
      have hstep := gridStep_pos N
      have hpt_mem : ∀ m : ℕ, lo ≤ m → m ≤ hiN →
          (m : ℝ) * gridStep N ∈ Set.uIcc (ChenCore.cutR i) (ChenCore.cutR (i + 1)) := by
        intro m hm1 hm2
        rw [← hcut_eq i, ← hcut_eq (i + 1),
          Set.uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo_le) hstep.le)]
        exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) hstep.le,
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hstep.le⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set (Set.uIcc_subset_uIcc (hpt_mem lo le_rfl hlo_le) (hpt_mem (lo + k) (by omega) (by omega))))
        (hf.mono_set (Set.uIcc_subset_uIcc (hpt_mem (lo + k) (by omega) (by omega))
          (hpt_mem (lo + (k + 1)) (by omega) hk)))
      simpa [Nat.add_assoc] using hadj
  have hres := haux (hiN - lo) (by omega)
  rw [Nat.add_sub_cancel' hlo_le] at hres
  unfold binCellRange
  dsimp [lo, hiN, M] at hres
  rw [hres, hcut_eq i, hcut_eq (i + 1)]

private lemma intervalIntegrable_rpow_div_mul_clipped {N : ℕ} (hN : 1 ≤ N)
    {v : List ℕ} (hne : v ≠ []) (hv : ∀ i ∈ v, i < 9) {a b Z : ℝ}
    (ha : ChenCore.t0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun x => ((N : ℝ) ^ x / x) * clippedBoxIntegral N v (Z - x)) volume a b := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  have hcm := clippedBoxIntegral_nonneg_and_mono hN hne hv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmono_c : Monotone (clippedBoxIntegral N v) := fun _ _ h => hcm.2 _ _ h
  have hmeas : Measurable (fun x : ℝ => ((N : ℝ) ^ x / x) * clippedBoxIntegral N v (Z - x)) :=
    (((continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').measurable).div measurable_id).mul
      (hmono_c.measurable.comp (measurable_const.sub measurable_id))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (((N : ℝ) ^ (1 : ℝ) / ChenCore.t0) * clippedBoxIntegral N v Z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx_ge : ChenCore.t0 ≤ x := ha.trans hx.1.le
  have hx_le1 : x ≤ 1 := hx.2.trans hb
  have hdiv : (N : ℝ) ^ x / x ≤ (N : ℝ) ^ (1 : ℝ) / ChenCore.t0 :=
    div_le_div₀ (Real.rpow_nonneg hNpos.le _)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hx_le1) ht0_pos hx_ge
  have hc_le : clippedBoxIntegral N v (Z - x) ≤ clippedBoxIntegral N v Z :=
    hcm.2 _ _ (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le _)
    (lt_of_lt_of_le ht0_pos hx_ge).le) (hcm.1 _))]
  exact mul_le_mul hdiv hc_le (hcm.1 _) (by positivity)

/-- Upper bound on the sum of log-coordinate box integrals by `clippedBoxIntegral`. -/
theorem sum_boxMassIntegral_le_clipped {N : ℕ} (hN : 1 ≤ N) :
    ∀ (v : List ℕ), v ≠ [] → (∀ i ∈ v, i < 9) → ∀ budget : ℕ,
      ∑ r ∈ switchBoxesBudget (gridScale N) v budget,
        (r.map (fun j : ℕ => ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
          (N : ℝ) ^ x / x)).prod ≤
      clippedBoxIntegral N v (((budget + v.length : ℕ) : ℝ) * gridStep N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  have hstep := gridStep_pos N
  intro v
  induction v with
  | nil => intro hne; exact absurd rfl hne
  | cons i rest ih =>
    intro _ hv budget
    have hi9 : i < 9 := hv i List.mem_cons_self
    have hi_lo : ChenCore.t0 ≤ ChenCore.cutR i := ChenCore.cutR_ge_t0 i
    have hi_lt : ChenCore.cutR i < ChenCore.cutR (i + 1) := ChenCore.cutR_lt_succ hi9
    have hi_hi : ChenCore.cutR (i + 1) ≤ 1 := ChenCore.cutR_le_one (i + 1)
    have hcont_rpow_div : ContinuousOn (fun x : ℝ => (N : ℝ) ^ x / x)
        (Set.Icc (ChenCore.cutR i) (ChenCore.cutR (i + 1))) := by
      intro x hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) hx.1).ne'
      exact ((Continuous.continuousAt (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne')).div
        continuousAt_id hx0).continuousWithinAt
    have hcell_sub : ∀ j ∈ binCellRange (gridScale N) i,
        Set.Icc ((j : ℝ) * gridStep N) (((j + 1 : ℕ) : ℝ) * gridStep N) ⊆
          Set.Icc (ChenCore.cutR i) (ChenCore.cutR (i + 1)) := by
      intro j hj
      have hjI := Finset.mem_Ico.mp hj
      have hcut_eq : ∀ k : ℕ, ((ChenCore.cutsNat.getD k 1000 * gridScale N : ℕ) : ℝ) * gridStep N =
          ChenCore.cutR k := by
        intro k; unfold gridStep gridDiv ChenCore.cutR ChenCore.cutRat
        have hM0 : (gridScale N : ℝ) ≠ 0 := by have := gridScale_pos N; positivity
        push_cast; field_simp
      intro x hx
      refine ⟨?_, ?_⟩
      · rw [← hcut_eq i]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hjI.1) hstep.le).trans hx.1
      · rw [← hcut_eq (i + 1)]
        exact hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjI.2) hstep.le)
    cases rest with
    | nil =>
      rw [sum_switchBoxesBudget_cons]
      have hfilt_le :
          ∑ j ∈ (binCellRange (gridScale N) i).filter (fun j => j ≤ budget),
            ∑ tl ∈ switchBoxesBudget (gridScale N) [] (budget - j),
              ((j :: tl).map (fun k : ℕ => ∫ x in ((k : ℝ) * gridStep N)..(((k + 1 : ℕ) : ℝ) * gridStep N),
                (N : ℝ) ^ x / x)).prod ≤
          ∑ j ∈ binCellRange (gridScale N) i,
            ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
              if x ≤ ((budget + 1 : ℕ) : ℝ) * gridStep N then (N : ℝ) ^ x / x else 0 := by
        have hinner : ∀ j ∈ (binCellRange (gridScale N) i).filter (fun j => j ≤ budget),
            (∑ tl ∈ switchBoxesBudget (gridScale N) [] (budget - j),
              ((j :: tl).map (fun k : ℕ => ∫ x in ((k : ℝ) * gridStep N)..(((k + 1 : ℕ) : ℝ) * gridStep N),
                (N : ℝ) ^ x / x)).prod) =
            ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
              if x ≤ ((budget + 1 : ℕ) : ℝ) * gridStep N then (N : ℝ) ^ x / x else 0 := by
          intro j hj
          have hj_le : j ≤ budget := (Finset.mem_filter.mp hj).2
          have hbox0 : switchBoxesBudget (gridScale N) [] (budget - j) = {[]} := by
            ext l; simp only [switchBoxesBudget, rawBoxGrid, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro h; exact h.1
            · intro h; subst h; simp
          rw [hbox0, Finset.sum_singleton]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          refine intervalIntegral.integral_congr fun x hx => ?_
          have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by push_cast; nlinarith
          rw [Set.uIcc_of_le hle] at hx
          have hxZ : x ≤ ((budget + 1 : ℕ) : ℝ) * gridStep N :=
            hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ budget + 1)) hstep.le)
          simp only [hxZ, ↓reduceIte]
        rw [Finset.sum_congr rfl hinner]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => ?_
        have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by push_cast; nlinarith
        refine intervalIntegral.integral_nonneg hle fun x hx => ?_
        have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) (hcell_sub j hj hx).1
        split_ifs
        · exact div_nonneg (Real.rpow_nonneg hNpos.le _) hx_pos.le
        · exact le_rfl
      have hint_ind : IntervalIntegrable
          (fun x => if x ≤ ((budget + 1 : ℕ) : ℝ) * gridStep N then (N : ℝ) ^ x / x else 0)
          volume (ChenCore.cutR i) (ChenCore.cutR (i + 1)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hi_lt.le]
        have h1 := ((hcont_rpow_div.integrableOn_Icc (μ := volume)).mono_set
            Set.Ioc_subset_Icc_self).indicator
          (measurableSet_Iic (a := ((budget + 1 : ℕ) : ℝ) * gridStep N))
        exact h1.congr_fun (fun x _ => by simp [Set.indicator]) measurableSet_Ioc
      simpa only [clippedBoxIntegral, List.length_singleton] using
        hfilt_le.trans_eq (sum_integral_binCellRange hi9 _ hint_ind)
    | cons k tl =>
      have hne' : k :: tl ≠ [] := List.cons_ne_nil k tl
      have hrest : ∀ x ∈ k :: tl, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
      have hcm := clippedBoxIntegral_nonneg_and_mono hN hne' hrest
      rw [sum_switchBoxesBudget_cons]
      have hZ_eq : ((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N =
          ((budget + 1 + (k :: tl).length : ℕ) : ℝ) * gridStep N := by
        congr 1; simp only [List.length_cons]; push_cast; ring
      have hterm_le : ∀ j ∈ (binCellRange (gridScale N) i).filter (fun j => j ≤ budget),
          (∑ r_tl ∈ switchBoxesBudget (gridScale N) (k :: tl) (budget - j),
            ((j :: r_tl).map (fun m : ℕ => ∫ x in ((m : ℝ) * gridStep N)..(((m + 1 : ℕ) : ℝ) * gridStep N),
              (N : ℝ) ^ x / x)).prod) ≤
          ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
            ((N : ℝ) ^ x / x) * clippedBoxIntegral N (k :: tl)
              (((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N - x) := by
        intro j hj
        have hj_bin : j ∈ binCellRange (gridScale N) i := (Finset.mem_filter.mp hj).1
        have hj_le : j ≤ budget := (Finset.mem_filter.mp hj).2
        have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by push_cast; nlinarith
        have hfact :
            (∑ r_tl ∈ switchBoxesBudget (gridScale N) (k :: tl) (budget - j),
              ((j :: r_tl).map (fun m : ℕ => ∫ x in ((m : ℝ) * gridStep N)..(((m + 1 : ℕ) : ℝ) * gridStep N),
                (N : ℝ) ^ x / x)).prod) =
            (∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x) *
            (∑ r_tl ∈ switchBoxesBudget (gridScale N) (k :: tl) (budget - j),
              (r_tl.map (fun m : ℕ => ∫ x in ((m : ℝ) * gridStep N)..(((m + 1 : ℕ) : ℝ) * gridStep N),
                (N : ℝ) ^ x / x)).prod) := by
          simp only [List.map_cons, List.prod_cons, Finset.mul_sum]
        rw [hfact]
        have hInt_nn : 0 ≤ ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
            (N : ℝ) ^ x / x :=
          intervalIntegral.integral_nonneg hle fun x hx =>
            div_nonneg (Real.rpow_nonneg hNpos.le _)
              (lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) (hcell_sub j hj_bin hx).1).le
        have hstep1 := (mul_le_mul_of_nonneg_left (ih hne' hrest (budget - j)) hInt_nn).trans_eq
          (intervalIntegral.integral_mul_const _ _).symm
        have hint_L := ((hcont_rpow_div.mono (hcell_sub j hj_bin)).intervalIntegrable_of_Icc
          (μ := volume) hle).mul_const
          (clippedBoxIntegral N (k :: tl) (((budget - j + (k :: tl).length : ℕ) : ℝ) * gridStep N))
        have hsub_ends := hcell_sub j hj_bin
        have hint_R := intervalIntegrable_rpow_div_mul_clipped hN hne' hrest
          (hi_lo.trans (hsub_ends ⟨le_rfl, hle⟩).1) hle ((hsub_ends ⟨hle, le_rfl⟩).2.trans hi_hi)
          (Z := ((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N)
        refine hstep1.trans (intervalIntegral.integral_mono_on hle hint_L hint_R fun x hx => ?_)
        have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) (hsub_ends hx).1
        refine mul_le_mul_of_nonneg_left (hcm.2 _ _ ?_) (div_nonneg (Real.rpow_nonneg hNpos.le _) hx_pos.le)
        rw [hZ_eq]
        have hsub_cast : ((budget - j + (k :: tl).length : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) =
            ((budget + 1 + (k :: tl).length : ℕ) : ℝ) := by
          exact_mod_cast (by omega : budget - j + (k :: tl).length + (j + 1) = budget + 1 + (k :: tl).length)
        have hmul_step := congrArg (· * gridStep N) hsub_cast
        rw [add_mul] at hmul_step
        linarith [hx.2]
      have hfull_int := intervalIntegrable_rpow_div_mul_clipped hN hne' hrest hi_lo hi_lt.le hi_hi
        (Z := ((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N)
      calc ∑ j ∈ (binCellRange (gridScale N) i).filter (fun j => j ≤ budget),
              ∑ r_tl ∈ switchBoxesBudget (gridScale N) (k :: tl) (budget - j),
                ((j :: r_tl).map (fun m : ℕ => ∫ x in ((m : ℝ) * gridStep N)..(((m + 1 : ℕ) : ℝ) * gridStep N),
                  (N : ℝ) ^ x / x)).prod
          ≤ ∑ j ∈ (binCellRange (gridScale N) i).filter (fun j => j ≤ budget),
              ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
                ((N : ℝ) ^ x / x) * clippedBoxIntegral N (k :: tl)
                  (((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N - x) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ j ∈ binCellRange (gridScale N) i,
              ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
                ((N : ℝ) ^ x / x) * clippedBoxIntegral N (k :: tl)
                  (((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N - x) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => ?_
            have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by push_cast; nlinarith
            refine intervalIntegral.integral_nonneg hle fun x hx => ?_
            have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) (hcell_sub j hj hx).1
            exact mul_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le _) hx_pos.le) (hcm.1 _)
        _ = clippedBoxIntegral N (i :: k :: tl) (((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N) :=
            sum_integral_binCellRange hi9 _ hfull_int

/-! ### 4. Exponential slice average and asymptotic box mass theorem -/

private lemma integral_rpow_le {N : ℕ} (hN : 2 ≤ N) {Z : ℝ} (_hZ : 0 ≤ Z) :
    ∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z ≤ (N : ℝ) ^ Z / Real.log (N : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) Z,
      HasDerivAt (fun t : ℝ => Real.exp (Real.log (N : ℝ) * t) / Real.log (N : ℝ)) ((N : ℝ) ^ z) z := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ => Real.log (N : ℝ) * t) (Real.log (N : ℝ)) z := by
      simpa using (hasDerivAt_id z).const_mul (Real.log (N : ℝ))
    refine (h1.exp.div_const (Real.log (N : ℝ))).congr_deriv ?_
    rw [Real.rpow_def_of_pos hNpos]; field_simp [hL.ne']
  have hint : IntervalIntegrable (fun z : ℝ => (N : ℝ) ^ z) volume 0 Z :=
    (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').intervalIntegrable 0 Z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero,
    ← Real.rpow_def_of_pos hNpos]
  linarith [show 0 < 1 / Real.log (N : ℝ) by positivity]

private lemma integral_rpow_mul_one_sub_le {N : ℕ} (hN : 2 ≤ N) :
    ∫ z in (0 : ℝ)..(1 : ℝ), (N : ℝ) ^ z * (1 - z) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  let F : ℝ → ℝ := fun t => ((1 - t) / Real.log (N : ℝ) + 1 / (Real.log (N : ℝ)) ^ 2) *
    Real.exp (Real.log (N : ℝ) * t)
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) (1 : ℝ), HasDerivAt F ((N : ℝ) ^ z * (1 - z)) z := by
    intro z _
    have hd1 : HasDerivAt (fun t : ℝ => (1 - t) / Real.log (N : ℝ) + 1 / (Real.log (N : ℝ)) ^ 2)
        (-1 / Real.log (N : ℝ)) z := by
      have h0 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z :=
        (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      simpa using (h0.div_const (Real.log (N : ℝ))).add_const (1 / (Real.log (N : ℝ)) ^ 2)
    have hd2 : HasDerivAt (fun t : ℝ => Real.exp (Real.log (N : ℝ) * t))
        (Real.exp (Real.log (N : ℝ) * z) * Real.log (N : ℝ)) z := by
      have h0 : HasDerivAt (fun t : ℝ => Real.log (N : ℝ) * t) (Real.log (N : ℝ)) z := by
        simpa using (hasDerivAt_id z).const_mul (Real.log (N : ℝ))
      exact h0.exp
    refine (hd1.mul hd2).congr_deriv ?_
    rw [Real.rpow_def_of_pos hNpos]; field_simp [hL.ne']; ring
  have hint : IntervalIntegrable (fun z : ℝ => (N : ℝ) ^ z * (1 - z)) volume 0 1 :=
    ((continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').mul
      (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [mul_one, mul_zero, Real.exp_zero, Real.exp_log hNpos]
  have h1 : 0 ≤ (1 - (0 : ℝ)) / Real.log (N : ℝ) + 1 / (Real.log (N : ℝ)) ^ 2 := by positivity
  ring_nf at h1 ⊢; linarith

/-- Asymptotic upper bound on the switching box total mass for each occupancy `v`, matching
`BjsBridge.switchOccJ v` via PNT and Lipschitz slice convergence. -/
theorem switch_box_total_mass_asymp (v : List ℕ) (hv : v ∈ ChenCore.allSwitchOccs)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      switchBoxTotalMass N v ≤
        (BjsBridge.switchOccJ v + η) * (N : ℝ) / Real.log (N : ℝ) := by
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hne : v ≠ [] := by intro h; subst h; simp at hmem
  have hv9 : ∀ i ∈ v, i < 9 := hmem.2.2.1
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_lip, hKlip, hLip⟩ := switchSliceIntegral_lipschitz v (by have := hmem.1; omega) hv9
  let A_pnt : ℝ := (15 * (gridB + 1) + 2 : ℕ)
  have hApnt_pos : 0 < A_pnt := by dsimp [A_pnt]; positivity
  obtain ⟨C_pnt, hCpnt, hPNT_ev⟩ := PrimeBV.pnt_li2_error A_pnt hApnt_pos
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hPNT_ev
  obtain ⟨C_v, hCv, hcnt_ev⟩ := switch_box_count_polylog v hv
  let C₁ : ℝ := 2 * C_pnt * (ChenCore.t0 / 2) ^ (-A_pnt) + 1
  let C_err : ℝ := C_v * ((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)
  have hN_cast : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hN_t02 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (ChenCore.t0 / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < ChenCore.t0 / 2)).comp hN_cast
  have hlog_atTop : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hN_cast
  have hPNT_small : ∀ᶠ N : ℕ in Filter.atTop,
      (2 / Real.log 2) * (Real.log (N : ℝ)) ^ A_pnt ≤ (N : ℝ) ^ ChenCore.t0 := by
    have h1 := hN_cast.eventually (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A_pnt
      (by positivity : (0 : ℝ) < ChenCore.t0 / 2))
    filter_upwards [Filter.eventually_ge_atTop 2, h1, hN_t02.eventually_ge_atTop (2 / Real.log 2)] with N hN2 hL h2
    have hsq : (N : ℝ) ^ ChenCore.t0 = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [hsq]; exact mul_le_mul h2 hL (by positivity) (by positivity)
  have hε_le1 : ∀ᶠ N : ℕ in Filter.atTop, (C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt) ≤ 1 := by
    have ht : Filter.Tendsto (fun N : ℕ => (C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hApnt_pos).comp hlog_atTop).const_mul (C₁ / 2)
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N h; exact h.le
  have htail_small : ∀ᶠ N : ℕ in Filter.atTop, C_err / Real.log (N : ℝ) ≤ η / 3 := by
    filter_upwards [(tendsto_const_nhds.div_atTop hlog_atTop).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with N h; exact h.le
  have hlip_small : ∀ᶠ N : ℕ in Filter.atTop,
      K_lip / Real.log (N : ℝ) + 450 * K_lip / (Real.log (N : ℝ)) ^ 2 ≤ η / 3 := by
    have ht1 : Filter.Tendsto (fun N : ℕ => K_lip / Real.log (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have ht2 : Filter.Tendsto (fun N : ℕ => 450 * K_lip / (Real.log (N : ℝ)) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_atTop)
    have htsum := ht1.add ht2; rw [add_zero] at htsum
    filter_upwards [htsum.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with N h; exact h.le
  have hexp_small : ∀ᶠ N : ℕ in Filter.atTop,
      BjsBridge.switchOccJ v * (Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) - 1) ≤ η / 3 := by
    have ht0 : Filter.Tendsto (fun N : ℕ => (15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_atTop)
    have hte : Filter.Tendsto (fun N : ℕ =>
        BjsBridge.switchOccJ v * (Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) - 1))
        Filter.atTop (nhds 0) := by
      simpa using (((Real.continuous_exp.tendsto 0).comp ht0).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (BjsBridge.switchOccJ v)
    filter_upwards [hte.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with N h; exact h.le
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 2)),
    hN_t02.eventually_ge_atTop (max X₀ 4), hcnt_ev, hPNT_small, hε_le1, htail_small, hlip_small,
    hexp_small] with N hNe hNt02 hcntN hPNTs hε1 htail hlip hexp
  have hNeR : Real.exp 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hN2 : 2 ≤ N := by
    exact_mod_cast ((by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans hNeR)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) hNeR; rwa [Real.log_exp] at h
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hfact_pos : (0 : ℝ) < (ChenCore.occFact v : ℝ) := by exact_mod_cast ChenCore.occFact_pos v
  have hfact_ge1 : (1 : ℝ) ≤ (ChenCore.occFact v : ℝ) := by exact_mod_cast ChenCore.occFact_pos v
  have hslot_pnt : ∀ (i j : ℕ), i < 9 → j ∈ binCellRange (gridScale N) i →
      (((cellInterval N j).filter Nat.Prime).card : ℝ) ≤
        (∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x) +
        ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) * (2 * cellHiR N j) := by
    intro i j hi9 hj
    have hlo_t0 : (N : ℝ) ^ ChenCore.t0 ≤ cellLoR N j := cellLoR_ge_t0 (by omega) hi9 hj
    have hsq : (N : ℝ) ^ ChenCore.t0 = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hNt02_4 : (4 : ℝ) ≤ (N : ℝ) ^ (ChenCore.t0 / 2) := (le_max_right X₀ 4).trans hNt02
    have hM1_ge : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM1 N j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hNt02_4 (by linarith only [hNt02_4] : 0 ≤ (N : ℝ) ^ (ChenCore.t0 / 2))
      have h2 : (N : ℝ) ^ (ChenCore.t0 / 2) + 1 ≤ cellLoR N j := by linarith only [hmul, hsq, hlo_t0, hNt02_4]
      have hc : (N : ℝ) ^ (ChenCore.t0 / 2) + 1 ≤ (Nat.ceil (cellLoR N j) : ℝ) :=
        h2.trans (Nat.le_ceil _)
      have hc1 : 1 ≤ Nat.ceil (cellLoR N j) := by
        exact_mod_cast (by linarith only [hc, hNt02_4] : (1 : ℝ) ≤ (Nat.ceil (cellLoR N j) : ℝ))
      unfold cellM1; rw [Nat.cast_sub hc1, Nat.cast_one]; linarith only [hc]
    have hlo_lt_hi : cellLoR N j < cellHiR N j := by
      unfold cellLoR cellHiR
      refine Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) ?_
      have hs := gridStep_pos N; push_cast; linarith
    have hlo_pos : 0 < cellLoR N j := Real.rpow_pos_of_pos hNpos _
    have hM1_le_lo : (cellM1 N j : ℝ) ≤ cellLoR N j := by
      have hc1 : 1 ≤ Nat.ceil (cellLoR N j) := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
      by_contra hgt; push Not at hgt
      unfold cellM1 at hgt
      have := Nat.ceil_le.mpr hgt.le; omega
    have hM1_ge_sub1 : cellLoR N j - 1 ≤ (cellM1 N j : ℝ) := by
      have hc1 : 1 ≤ Nat.ceil (cellLoR N j) := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
      unfold cellM1; rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.le_ceil (cellLoR N j)]
    have hM1_le_M2 : cellM1 N j ≤ cellM2 N j := Nat.le_floor (hM1_le_lo.trans hlo_lt_hi.le)
    have hM2_le_hi : (cellM2 N j : ℝ) ≤ cellHiR N j := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
    have hM2_ge : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM2 N j : ℝ) :=
      hM1_ge.trans (by exact_mod_cast hM1_le_M2)
    have hM1_ge2 : (2 : ℝ) ≤ (cellM1 N j : ℝ) := by linarith
    have hM2_ge2 : (2 : ℝ) ≤ (cellM2 N j : ℝ) := by linarith
    have hcard_eq : (((cellInterval N j).filter Nat.Prime).card : ℝ) =
        (((Finset.Icc 1 ⌊(cellM2 N j : ℝ)⌋₊).filter Nat.Prime).card : ℝ) -
        (((Finset.Icc 1 ⌊(cellM1 N j : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hIoc : (cellInterval N j).filter Nat.Prime =
          (Finset.Icc 1 (cellM2 N j)).filter Nat.Prime \ (Finset.Icc 1 (cellM1 N j)).filter Nat.Prime := by
        ext p; simp only [cellInterval, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
        by_cases hp : p.Prime <;> simp [hp]; omega
      have hsub : (Finset.Icc 1 (cellM1 N j)).filter Nat.Prime ⊆ (Finset.Icc 1 (cellM2 N j)).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hM1_le_M2)
      rw [hIoc, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have hpnt_for : ∀ Y : ℝ, (N : ℝ) ^ (ChenCore.t0 / 2) ≤ Y → Y ≤ cellHiR N j →
        |(((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime).card : ℝ) - ChenCore.li2 Y| ≤
          C_pnt * (ChenCore.t0 / 2) ^ (-A_pnt) * cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt) := by
      intro Y hY_ge hY_le
      have h1 := hX₀ Y ((le_max_left X₀ 4).trans (hNt02.trans hY_ge))
      have hlogY : (ChenCore.t0 / 2) * Real.log (N : ℝ) ≤ Real.log Y := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hY_ge
        rwa [Real.log_rpow hNpos] at h
      have hlogY_pos : 0 < Real.log Y :=
        lt_of_lt_of_le (mul_pos (by positivity) hL_pos) hlogY
      have hrp : (Real.log Y) ^ (-A_pnt) ≤ (ChenCore.t0 / 2) ^ (-A_pnt) * (Real.log (N : ℝ)) ^ (-A_pnt) := by
        rw [Real.rpow_neg hlogY_pos.le, Real.rpow_neg (by positivity), Real.rpow_neg hL_pos.le,
          ← mul_inv, ← Real.mul_rpow (by positivity) hL_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlogY hApnt_pos.le)
      calc |(((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime).card : ℝ) - ChenCore.li2 Y|
          ≤ C_pnt * Y * (Real.log Y) ^ (-A_pnt) := h1
        _ ≤ C_pnt * cellHiR N j * ((ChenCore.t0 / 2) ^ (-A_pnt) * (Real.log (N : ℝ)) ^ (-A_pnt)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hY_le hCpnt.le) hrp (by positivity)
              (mul_nonneg hCpnt.le (Real.rpow_nonneg hNpos.le _))
        _ = C_pnt * (ChenCore.t0 / 2) ^ (-A_pnt) * cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt) := by ring
    have hpnt2 := (abs_le.mp (hpnt_for (cellM2 N j : ℝ) hM2_ge hM2_le_hi)).2
    have hpnt1 := (abs_le.mp (hpnt_for (cellM1 N j : ℝ) hM1_ge (hM1_le_lo.trans hlo_lt_hi.le))).1
    have hli_M2 : ChenCore.li2 (cellM2 N j : ℝ) ≤ ChenCore.li2 (cellHiR N j) := by
      rw [PrimeBV.li2_eq_integral (hM2_ge2.trans hM2_le_hi), PrimeBV.li2_eq_integral hM2_ge2]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc (μ := volume) hM2_ge2)
        ((PrimeBV.continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc (μ := volume) hM2_le_hi)
      have hnn2 : 0 ≤ ∫ u in (cellM2 N j : ℝ)..(cellHiR N j), (Real.log u)⁻¹ :=
        intervalIntegral.integral_nonneg hM2_le_hi fun u hu => inv_nonneg.mpr (Real.log_nonneg (by linarith [hu.1]))
      linarith
    have hli_M1 : ChenCore.li2 (cellLoR N j) - ChenCore.li2 (cellM1 N j : ℝ) ≤ 1 / Real.log 2 :=
      (li2_sub_le_div_log_two hM1_ge2 hM1_le_lo).trans
        (div_le_div_of_nonneg_right (by linarith) hlog2_pos.le)
    have h1_log2 : 1 / Real.log 2 ≤ cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt) := by
      rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h1 : (1 / Real.log 2) * (Real.log (N : ℝ)) ^ A_pnt ≤
          (2 / Real.log 2) * (Real.log (N : ℝ)) ^ A_pnt :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hlog2_pos.le) (by positivity)
      exact (h1.trans hPNTs).trans (hlo_t0.trans hlo_lt_hi.le)
    have hj_pos : 0 < (j : ℝ) * gridStep N := by
      have hlo := (Finset.mem_Ico.mp hj).1
      have hcut : 63 ≤ ChenCore.cutsNat.getD i 1000 := by interval_cases i <;> decide
      have hj1 : 1 ≤ j :=
        le_trans (by simpa using Nat.mul_le_mul (by omega : 1 ≤ ChenCore.cutsNat.getD i 1000) (gridScale_pos N)) hlo
      exact mul_pos (by exact_mod_cast (by omega : 0 < j)) (gridStep_pos N)
    have hj_le : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by
      have hs := gridStep_pos N; push_cast; linarith
    have hli_int : ChenCore.li2 (cellHiR N j) - ChenCore.li2 (cellLoR N j) =
        ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x :=
      li2_sub_eq_integral_rpow hN2 hj_pos hj_le (hM1_ge2.trans hM1_le_lo)
    rw [hcard_eq, ← hli_int]
    have hring : ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) * (2 * cellHiR N j) =
        2 * (C_pnt * (ChenCore.t0 / 2) ^ (-A_pnt) * cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt)) +
        cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt) := by dsimp [C₁]; ring
    linarith
  have hbox_step : ∀ r ∈ switchBoxes N v,
      (r.map (fun j : ℕ => (((cellInterval N j).filter Nat.Prime).card : ℝ))).prod ≤
      (r.map (fun j : ℕ => ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
        (N : ℝ) ^ x / x)).prod +
      (((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt) := by
    intro r hr
    have hrraw : r ∈ rawBoxGrid (gridScale N) v := (Finset.mem_filter.mp hr).1
    have hrlen : r.length = v.length := rawBoxGrid_length hrraw
    have hfa : List.Forall₂ (fun j i => j ∈ binCellRange (gridScale N) i) r v :=
      rawBoxGrid_forall₂_binCellRange.mp hrraw
    have hpert := list_prod_perturbation_le
      (fun j : ℕ => (((cellInterval N j).filter Nat.Prime).card : ℝ))
      (fun j : ℕ => ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x)
      (fun j : ℕ => 2 * cellHiR N j)
      (ε := (C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt))
      (by dsimp [C₁]; positivity) hε1 r
      (fun _ _ => Nat.cast_nonneg _)
      (fun j hj => by
        have hj_pos : 0 < (j : ℝ) * gridStep N := lt_of_lt_of_le ht0_pos (box_coord_ge_t0 hv hr hj)
        have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by
          have := gridStep_pos N; push_cast; linarith
        exact intervalIntegral.integral_nonneg hle fun x hx =>
          div_nonneg (Real.rpow_nonneg hNpos.le _) (lt_of_lt_of_le hj_pos hx.1).le)
      (fun j hj => by
        obtain ⟨i, hi_mem, hji⟩ := forall₂_exists_right hfa hj
        exact hslot_pnt i j (hv9 i hi_mem) hji)
      (fun j hj => by
        have hj_pos : 0 < (j : ℝ) * gridStep N := lt_of_lt_of_le ht0_pos (box_coord_ge_t0 hv hr hj)
        have hlo_t0 : (N : ℝ) ^ ChenCore.t0 ≤ cellLoR N j :=
          Real.rpow_le_rpow_of_exponent_le hN1 (box_coord_ge_t0 hv hr hj)
        have hsq : (N : ℝ) ^ ChenCore.t0 = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (ChenCore.t0 / 2) := (le_max_right X₀ 4).trans hNt02
        have hmul4 := mul_le_mul_of_nonneg_right h4 (by linarith only [h4] : 0 ≤ (N : ℝ) ^ (ChenCore.t0 / 2))
        have hlo2 : (2 : ℝ) ≤ cellLoR N j := by linarith only [hmul4, hsq, hlo_t0, h4]
        have hj_le : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by
          have := gridStep_pos N; push_cast; linarith
        have hli_eq : ChenCore.li2 (cellHiR N j) - ChenCore.li2 (cellLoR N j) =
            ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x :=
          li2_sub_eq_integral_rpow hN2 hj_pos hj_le hlo2
        rw [← hli_eq]
        have hhi_nn : 0 ≤ cellHiR N j := Real.rpow_nonneg hNpos.le _
        have hli_le : ChenCore.li2 (cellHiR N j) ≤ cellHiR N j / Real.log 2 :=
          PrimeBV.li2_le_div_log_two hhi_nn
        have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hdiv2 : cellHiR N j / Real.log 2 ≤ 2 * cellHiR N j := by
          rw [div_le_iff₀ hlog2_pos]
          calc cellHiR N j = 2 * cellHiR N j * (1 / 2) := by ring
            _ ≤ 2 * cellHiR N j * Real.log 2 :=
                mul_le_mul_of_nonneg_left hlog2_half.le (by linarith only [hhi_nn])
        linarith only [hli_le, hdiv2, PrimeBV.li2_nonneg (cellLoR N j)])
    have hprod2 : (r.map (fun j => 2 * cellHiR N j)).prod ≤ ((2 : ℝ) ^ 15 * 2) * (N : ℝ) := by
      have hfactor : ∀ l : List ℕ, (l.map (fun j => 2 * cellHiR N j)).prod =
          (2 : ℝ) ^ l.length * (l.map (cellHiR N)).prod := by
        intro l; induction l with
        | nil => simp
        | cons a t iht => simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']; rw [iht]; ring
      rw [hfactor]
      have hmul := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by have := hmem.2.1; omega : r.length ≤ 15))
        (box_prod_cellHiR_le_two_mul N (by omega) hv hr)
        (List.prod_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Real.rpow_nonneg hNpos.le _)
        (by positivity)
      linarith
    have h2r : (2 : ℝ) ^ r.length - 1 ≤ (2 : ℝ) ^ 15 - 1 := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by have := hmem.2.1; omega : r.length ≤ 15)]
    have hprod_nn : 0 ≤ (r.map (fun j => 2 * cellHiR N j)).prod :=
      List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _)
    have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have herr_le : ((2 : ℝ) ^ r.length - 1) * ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) *
        (r.map (fun j => 2 * cellHiR N j)).prod ≤
        (((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt) := by
      calc ((2 : ℝ) ^ r.length - 1) * ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) *
              (r.map (fun j => 2 * cellHiR N j)).prod
          ≤ ((2 : ℝ) ^ 15 - 1) * ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) *
              (((2 : ℝ) ^ 15 * 2) * (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2r (by positivity)) hprod2 hprod_nn (by positivity)
        _ = (((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt) := by ring
    linarith
  let Z : ℝ := ((gridDiv N - 1 + v.length : ℕ) : ℝ) * gridStep N
  have hsum_step : switchBoxTotalMass N v ≤
      clippedBoxIntegral N v Z / (ChenCore.occFact v : ℝ) +
      (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) := by
    rw [switchBoxTotalMass_eq_prod_sum N hv]
    have hsum1 := Finset.sum_le_sum hbox_step
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hclip := sum_boxMassIntegral_le_clipped (N := N) (by omega) v hne hv9 (gridDiv N - 1)
    have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have herr_sum : ((switchBoxes N v).card : ℝ) *
        ((((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt)) ≤
        (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) := by
      calc ((switchBoxes N v).card : ℝ) *
              ((((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt))
          ≤ (C_v * (Real.log (N : ℝ)) ^ (15 * (gridB + 1))) *
              ((((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt)) :=
            mul_le_mul_of_nonneg_right hcntN (by positivity)
        _ = C_err * (N : ℝ) * ((Real.log (N : ℝ)) ^ ((15 * (gridB + 1) : ℕ) : ℝ) *
              (Real.log (N : ℝ)) ^ (-A_pnt)) := by dsimp [C_err]; rw [Real.rpow_natCast]; ring
        _ = C_err * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_add hL_pos]; congr 2; dsimp [A_pnt]; push_cast; ring
        _ = (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) := by
            rw [Real.rpow_neg hL_pos.le, Real.rpow_two]; field_simp [hL_pos.ne']
    have hdiv1 := div_le_div_of_nonneg_right (hsum1.trans (add_le_add hclip herr_sum)) hfact_pos.le
    rw [add_div] at hdiv1
    have hCerr_nn : 0 ≤ C_err := by dsimp [C_err]; positivity
    have hdiv2 := div_le_self (show 0 ≤ (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) by positivity) hfact_ge1
    linarith
  have hZ_ge1 : 1 ≤ Z := by
    dsimp [Z]
    have h1 : gridDiv N ≤ gridDiv N - 1 + v.length := by have := gridDiv_pos N; have := hmem.1; omega
    calc (1 : ℝ) = (gridDiv N : ℝ) * gridStep N := (gridDiv_mul_step N).symm
      _ ≤ ((gridDiv N - 1 + v.length : ℕ) : ℝ) * gridStep N :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (gridStep_pos N).le
  have hZ_le : Z ≤ 1 + 15 * gridStep N := by
    dsimp [Z]
    have h1 : gridDiv N - 1 + v.length ≤ gridDiv N + 15 := by have := gridDiv_pos N; have := hmem.2.1; omega
    calc ((gridDiv N - 1 + v.length : ℕ) : ℝ) * gridStep N
        ≤ ((gridDiv N : ℝ) + 15) * gridStep N :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (gridStep_pos N).le
      _ = 1 + 15 * gridStep N := by rw [add_mul, gridDiv_mul_step N]
  have hstep_L : gridStep N ≤ 1 / (1000 * (Real.log (N : ℝ)) ^ 3) := by
    unfold gridStep gridDiv
    have h1 := gridScale_ge_log_pow N
    change (Real.log (N : ℝ)) ^ 3 ≤ (gridScale N : ℝ) at h1
    have h2 : (1000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤ ((1000 * gridScale N : ℕ) : ℝ) := by
      push_cast; linarith
    exact one_div_le_one_div_of_le (by positivity) h2
  have hNZ : (N : ℝ) ^ Z ≤ (N : ℝ) * Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have h1 : (N : ℝ) ^ Z ≤ (N : ℝ) ^ (1 + 15 * gridStep N) :=
      Real.rpow_le_rpow_of_exponent_le hN1 hZ_le
    rw [Real.rpow_add hNpos, Real.rpow_one, Real.rpow_def_of_pos hNpos (15 * gridStep N)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNpos.le)
    have h2 : Real.log (N : ℝ) * (15 * gridStep N) ≤
        Real.log (N : ℝ) * (15 * (1 / (1000 * (Real.log (N : ℝ)) ^ 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_L (by norm_num)) hL_pos.le
    refine h2.trans_eq ?_; field_simp [hL_pos.ne']
  have hNZ_le2N : (N : ℝ) ^ Z ≤ 2 * (N : ℝ) := by
    refine hNZ.trans ((mul_le_mul_of_nonneg_left ?_ hNpos.le).trans_eq (mul_comm _ _))
    have hle : (15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ Real.log 2 := by
      have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hLsq : (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
        rw [sq]; exact (mul_le_mul hL_ge2 hL_ge2 (by norm_num) hL_pos.le).trans_eq' (by norm_num)
      have hdiv : (15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (15 / 1000 : ℝ) / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLsq
      linarith only [hlog2_half, hdiv]
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (by norm_num))
  have hlip_bound : clippedBoxIntegral N v Z ≤
      BjsBridge.switchSliceIntegral v 1 * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z) +
      K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) := by
    rw [clippedBoxIntegral_eq_integral_slice (by omega) v hne hv9 Z (by linarith)]
    have hdom_int : IntervalIntegrable
        (fun z => (N : ℝ) ^ z * (BjsBridge.switchSliceIntegral v 1 + K_lip * |z - 1|)) volume 0 Z :=
      ((continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').mul
        (continuous_const.add (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))))).intervalIntegrable 0 Z
    have hmono := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ Z)
      (intervalIntegrable_rpow_mul_slice (by omega) hne hv9 (by linarith)) hdom_int
      fun z _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hLip z 1)).2]) (Real.rpow_nonneg hNpos.le _)
    have hsplit : ∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * (BjsBridge.switchSliceIntegral v 1 + K_lip * |z - 1|) =
        BjsBridge.switchSliceIntegral v 1 * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z) +
        K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) := by
      have hrw : ∀ z, (N : ℝ) ^ z * (BjsBridge.switchSliceIntegral v 1 + K_lip * |z - 1|) =
          BjsBridge.switchSliceIntegral v 1 * (N : ℝ) ^ z + K_lip * ((N : ℝ) ^ z * |z - 1|) := fun _ => by ring
      simp_rw [hrw]
      have hi1 : IntervalIntegrable (fun z : ℝ => BjsBridge.switchSliceIntegral v 1 * (N : ℝ) ^ z) volume 0 Z :=
        (continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne')).intervalIntegrable 0 Z
      have hi2 : IntervalIntegrable (fun z : ℝ => K_lip * ((N : ℝ) ^ z * |z - 1|)) volume 0 Z :=
        (continuous_const.mul ((continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').mul
          (continuous_abs.comp (continuous_id.sub continuous_const)))).intervalIntegrable 0 Z
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have habs_int : ∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1| ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 + 450 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
    have hc : Continuous (fun z : ℝ => (N : ℝ) ^ z * |z - 1|) :=
      (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').mul
        (continuous_abs.comp (continuous_id.sub continuous_const))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 Z)
    have h01 : ∫ z in (0 : ℝ)..(1 : ℝ), (N : ℝ) ^ z * |z - 1| ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have heq : ∫ z in (0 : ℝ)..(1 : ℝ), (N : ℝ) ^ z * |z - 1| =
          ∫ z in (0 : ℝ)..(1 : ℝ), (N : ℝ) ^ z * (1 - z) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le zero_le_one] at hz
        rw [abs_of_nonpos (by linarith [hz.2]), neg_sub]
      rw [heq]; exact integral_rpow_mul_one_sub_le hN2
    have h1Z : ∫ z in (1 : ℝ)..Z, (N : ℝ) ^ z * |z - 1| ≤ 450 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
      have hle : ∫ z in (1 : ℝ)..Z, (N : ℝ) ^ z * |z - 1| ≤
          ∫ _z in (1 : ℝ)..Z, (2 * (N : ℝ)) * (15 * gridStep N) := by
        refine intervalIntegral.integral_mono_on hZ_ge1 (hc.intervalIntegrable 1 Z)
          intervalIntegrable_const fun z hz => ?_
        rw [abs_of_nonneg (by linarith [hz.1])]
        exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hN1 hz.2).trans hNZ_le2N)
          (by linarith [hz.2]) (by linarith [hz.1]) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hsq_step : (15 * gridStep N) * (15 * gridStep N) ≤ 225 / (Real.log (N : ℝ)) ^ 3 := by
        have hstep1 : gridStep N ≤ 1 / (Real.log (N : ℝ)) ^ 3 :=
          hstep_L.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hL_pos 3]))
        have hstep2 : gridStep N ≤ 1 := by
          unfold gridStep gridDiv
          have := gridScale_pos N
          exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 1000 * gridScale N)) (by positivity)
        calc (15 * gridStep N) * (15 * gridStep N)
            = 225 * (gridStep N * gridStep N) := by ring
          _ ≤ 225 * ((1 / (Real.log (N : ℝ)) ^ 3) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hstep1 hstep2 (gridStep_pos N).le (by positivity))
                (by norm_num)
          _ = 225 / (Real.log (N : ℝ)) ^ 3 := by ring
      have hstep_pos := gridStep_pos N
      calc ∫ z in (1 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|
          ≤ (Z - 1) * (2 * (N : ℝ) * (15 * gridStep N)) := hle
        _ ≤ (15 * gridStep N) * (2 * (N : ℝ) * (15 * gridStep N)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (N : ℝ) * ((15 * gridStep N) * (15 * gridStep N)) := by ring
        _ ≤ 2 * (N : ℝ) * (225 / (Real.log (N : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hsq_step (by positivity)
        _ = 450 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by ring
    linarith
  have hmain1 : BjsBridge.switchSliceIntegral v 1 * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z) / (ChenCore.occFact v : ℝ) ≤
      (BjsBridge.switchOccJ v + η / 3) * (N : ℝ) / Real.log (N : ℝ) := by
    have h1 := integral_rpow_le hN2 (by linarith : 0 ≤ Z)
    have h2 : (N : ℝ) ^ Z / Real.log (N : ℝ) ≤
        Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [← mul_div_assoc, mul_comm (Real.exp _)]
      exact div_le_div_of_nonneg_right hNZ hL_pos.le
    have h3 : BjsBridge.switchSliceIntegral v 1 * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z) / (ChenCore.occFact v : ℝ) ≤
        BjsBridge.switchOccJ v * Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          ((N : ℝ) / Real.log (N : ℝ)) := by
      unfold BjsBridge.switchOccJ
      rw [mul_div_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans h2)
        (div_nonneg (switchSliceIntegral_basic v hne hv9 1).1 hfact_pos.le)
    have h5 := mul_le_mul_of_nonneg_right (show BjsBridge.switchOccJ v *
        Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ BjsBridge.switchOccJ v + η / 3 by linarith)
      (div_nonneg hNpos.le hL_pos.le)
    exact (h3.trans h5).trans_eq (mul_div_assoc _ _ _).symm
  have hmain2 : K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) / (ChenCore.occFact v : ℝ) ≤
      (η / 3) * (N : ℝ) / Real.log (N : ℝ) := by
    have h1 : K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) / (ChenCore.occFact v : ℝ) ≤
        K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) :=
      div_le_self (mul_nonneg hKlip.le (intervalIntegral.integral_nonneg (by linarith) fun z _ =>
        mul_nonneg (Real.rpow_nonneg hNpos.le _) (abs_nonneg _))) hfact_ge1
    have h2 := mul_le_mul_of_nonneg_left habs_int hKlip.le
    have h3 : K_lip * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2 + 450 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3) =
        (K_lip / Real.log (N : ℝ) + 450 * K_lip / (Real.log (N : ℝ)) ^ 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
      field_simp [hL_pos.ne']
    have h4 := (mul_le_mul_of_nonneg_right hlip (div_nonneg hNpos.le hL_pos.le)).trans_eq
      (mul_div_assoc _ _ _).symm
    linarith
  have hmain3 : (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) ≤
      (η / 3) * (N : ℝ) / Real.log (N : ℝ) := by
    simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_right htail (div_nonneg hNpos.le hL_pos.le)
  have hclip_div := div_le_div_of_nonneg_right hlip_bound hfact_pos.le
  rw [add_div] at hclip_div
  have hsum_eta : (BjsBridge.switchOccJ v + η / 3) * (N : ℝ) / Real.log (N : ℝ) +
      (η / 3) * (N : ℝ) / Real.log (N : ℝ) + (η / 3) * (N : ℝ) / Real.log (N : ℝ) =
      (BjsBridge.switchOccJ v + η) * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private lemma list_switch_mass_asymp (δ : ℝ) (hδ : 0 < δ) :
    ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ ChenCore.allSwitchOccs ∧ 0 < ChenCore.weightW v) →
      ∀ᶠ N : ℕ in Filter.atTop,
        (l.map (fun v => ChenCore.weightW v * switchBoxTotalMass N v)).sum ≤
          ((l.map (fun v => ChenCore.weightW v * BjsBridge.switchOccJ v)).sum +
            δ * (l.map ChenCore.weightW).sum) * (N : ℝ) / Real.log (N : ℝ) := by
  intro l hl
  induction l with
  | nil => filter_upwards with N; simp
  | cons v vs ih =>
    have hv := hl v List.mem_cons_self
    have hev1 := switch_box_total_mass_asymp v hv.1 δ hδ
    have hev2 := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
    filter_upwards [hev1, hev2] with N h1 h2
    simp only [List.map_cons, List.sum_cons]
    have hm1 := mul_le_mul_of_nonneg_left h1 hv.2.le
    have hring : ChenCore.weightW v * ((BjsBridge.switchOccJ v + δ) * (N : ℝ) / Real.log (N : ℝ)) +
        ((vs.map (fun u => ChenCore.weightW u * BjsBridge.switchOccJ u)).sum +
          δ * (vs.map ChenCore.weightW).sum) * (N : ℝ) / Real.log (N : ℝ) =
        (ChenCore.weightW v * BjsBridge.switchOccJ v +
          (vs.map (fun u => ChenCore.weightW u * BjsBridge.switchOccJ u)).sum +
          δ * (ChenCore.weightW v + (vs.map ChenCore.weightW).sum)) * (N : ℝ) / Real.log (N : ℝ) := by ring
    linarith only [hm1, h2, hring]

/-- Combined asymptotic upper bound matching `BjsBridge.realSwitchIntegral` for Track 2B. -/
theorem total_switch_mass_asymp (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (4 / ChenCore.θ) * totalSwitchMass N ≤
        (BjsBridge.realSwitchIntegral + η) * (N : ℝ) / Real.log (N : ℝ) := by
  have hθ_pos : 0 < ChenCore.θ := by unfold ChenCore.θ; norm_num
  have h4θ_pos : 0 < 4 / ChenCore.θ := by positivity
  obtain ⟨Wsum, hWsum_eq, hWsum_nn⟩ : ∃ W : ℝ,
      W = (posSwitchOccs.map ChenCore.weightW).sum ∧ 0 ≤ W :=
    ⟨(posSwitchOccs.map ChenCore.weightW).sum, rfl, List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact (posSwitchOccs_weightW_pos hv).le⟩
  obtain ⟨δ, hδ_eq, hδ⟩ : ∃ δ : ℝ, δ = η / ((4 / ChenCore.θ) * (Wsum + 1)) ∧ 0 < δ :=
    ⟨η / ((4 / ChenCore.θ) * (Wsum + 1)), rfl, by positivity⟩
  have htot_ev := list_switch_mass_asymp δ hδ posSwitchOccs
    fun v hv => ⟨posSwitchOccs_mem_allSwitchOccs hv, posSwitchOccs_weightW_pos hv⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1)), htot_ev] with N hNe htot
  have hNeR : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hL_pos : 0 < Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNeR; rw [Real.log_exp] at h; linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  unfold totalSwitchMass
  rw [BjsBridge.realSwitchIntegral_eq_sum_pos]
  have hpos_def : ChenCore.allSwitchOccs.filter (fun v => decide (0 < ChenCore.weightMilli v)) =
      posSwitchOccs := rfl
  rw [hpos_def]
  rw [← hWsum_eq] at htot
  have hm := mul_le_mul_of_nonneg_left htot h4θ_pos.le
  have h4δ : (4 / ChenCore.θ) * (δ * Wsum) ≤ η := by
    rw [hδ_eq]
    have hne1 : (4 / ChenCore.θ) ≠ 0 := h4θ_pos.ne'
    have hne2 : Wsum + 1 ≠ 0 := by linarith only [hWsum_nn]
    have heq : (4 / ChenCore.θ) * (η / ((4 / ChenCore.θ) * (Wsum + 1)) * Wsum) =
        η * (Wsum / (Wsum + 1)) := by field_simp [hne1, hne2]
    rw [heq]
    have hfrac : Wsum / (Wsum + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith only [hWsum_nn]) (by linarith only [hWsum_nn])
    exact mul_le_of_le_one_right hη.le hfrac
  have hcoef : (4 / ChenCore.θ) *
      ((posSwitchOccs.map (fun v => ChenCore.weightW v * BjsBridge.switchOccJ v)).sum + δ * Wsum) ≤
      (4 / ChenCore.θ) *
        (posSwitchOccs.map (fun v => ChenCore.weightW v * BjsBridge.switchOccJ v)).sum + η := by
    rw [mul_add]; linarith only [h4δ]
  have hscale := mul_le_mul_of_nonneg_right hcoef (div_nonneg hN_nn hL_pos.le)
  have hring1 : (4 / ChenCore.θ) *
      (((posSwitchOccs.map (fun v => ChenCore.weightW v * BjsBridge.switchOccJ v)).sum +
        δ * Wsum) * (N : ℝ) / Real.log (N : ℝ)) =
      ((4 / ChenCore.θ) *
        ((posSwitchOccs.map (fun v => ChenCore.weightW v * BjsBridge.switchOccJ v)).sum + δ * Wsum)) *
        ((N : ℝ) / Real.log (N : ℝ)) := by ring
  have hring2 : ((4 / ChenCore.θ) *
        (posSwitchOccs.map (fun v => ChenCore.weightW v * BjsBridge.switchOccJ v)).sum + η) *
        ((N : ℝ) / Real.log (N : ℝ)) =
      ((4 / ChenCore.θ) *
        (posSwitchOccs.map (fun v => ChenCore.weightW v * BjsBridge.switchOccJ v)).sum + η) *
        (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith only [hm, hring1, hscale, hring2]

end SwitchBoxes
