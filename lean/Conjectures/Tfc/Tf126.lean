import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace Tf126Helpers

abbrev X3 := EuclideanSpace ℝ (Fin 3)

noncomputable abbrev KFun (x : X3) : ℝ :=
  if x = 0 then 0 else (2 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹

noncomputable abbrev rhoFun (u : X3 → ℝ) (x : X3) : ℝ :=
  |u x| ^ ((3 : ℝ) / 2)

noncomputable abbrev IFun (f : X3 → ℝ) (x : X3) : ℝ :=
  ∫ y : X3, KFun (x - y) * f y

noncomputable abbrev DFun (f g : X3 → ℝ) : ℝ :=
  ∫ x : X3, (IFun g x) * f x

noncomputable abbrev KNear (z : X3) : ℝ :=
  if ‖z‖ < 1 then KFun z else 0

noncomputable abbrev KFar (z : X3) : ℝ :=
  if 1 ≤ ‖z‖ then KFun z else 0

lemma KFun_nonneg (z : X3) : 0 ≤ KFun z := by
  dsimp only [KFun]
  split_ifs
  · exact le_refl 0
  · positivity

lemma KFun_pos {z : X3} (hz : z ≠ 0) : 0 < KFun z := by
  dsimp only [KFun]
  rw [if_neg hz]
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  positivity

lemma KFun_neg (z : X3) : KFun (-z) = KFun z := by
  dsimp only [KFun]
  simp only [neg_eq_zero, norm_neg]

lemma KNear_nonneg (z : X3) : 0 ≤ KNear z := by
  dsimp only [KNear]
  split_ifs
  · exact KFun_nonneg z
  · exact le_refl 0

lemma KFar_nonneg (z : X3) : 0 ≤ KFar z := by
  dsimp only [KFar]
  split_ifs
  · exact KFun_nonneg z
  · exact le_refl 0

lemma KFun_eq_add (z : X3) : KFun z = KNear z + KFar z := by
  dsimp only [KNear, KFar]
  by_cases h : ‖z‖ < 1
  · rw [if_pos h, if_neg (not_le.mpr h), add_zero]
  · rw [if_neg h, if_pos (not_lt.mp h), zero_add]

lemma measurable_KFun : Measurable KFun := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

lemma measurable_KNear : Measurable KNear :=
  Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    measurable_KFun measurable_const

lemma measurable_KFar : Measurable KFar :=
  Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable)
    measurable_KFun measurable_const

lemma aesm_abs {f : X3 → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x => |f x|) volume :=
  continuous_abs.comp_aestronglyMeasurable hf

lemma aesm_max {f g : X3 → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun x => max (f x) (g x)) volume :=
  continuous_max.comp_aestronglyMeasurable (hf.prodMk hg)

lemma aesm_min {f g : X3 → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun x => min (f x) (g x)) volume :=
  continuous_min.comp_aestronglyMeasurable (hf.prodMk hg)

lemma amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
  linarith

lemma amgm_442 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) * c ^ ((1 : ℝ) / 2) ≤ a / 4 + b / 4 + c / 2 := by
  have h1 : a ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) * c ^ ((1 : ℝ) / 2) ≤
      ((a ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) ^ 2 + (c ^ ((1 : ℝ) / 2)) ^ 2) / 2 := by
    nlinarith [sq_nonneg (a ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) - c ^ ((1 : ℝ) / 2))]
  have hsq_ab : (a ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) ^ 2 = a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_natCast, ← Real.rpow_mul hb]
    norm_num
  have hsq_c : (c ^ ((1 : ℝ) / 2)) ^ 2 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
  have h2 : a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) ≤ (a + b) / 2 := by
    have hsa : (a ^ ((1 : ℝ) / 2)) ^ 2 = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have hsb : (b ^ ((1 : ℝ) / 2)) ^ 2 = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
    nlinarith [sq_nonneg (a ^ ((1 : ℝ) / 2) - b ^ ((1 : ℝ) / 2))]
  rw [hsq_ab, hsq_c] at h1
  linarith

/-! ### Section 1: Kernel L1 (near) and L2 (far) Bounds via AM-GM Product Separation -/

lemma lintegral_fin3_prod (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : X3, f (x 0) * f (x 1) * f (x 2) ∂volume = (∫⁻ t : ℝ, f t ∂volume) ^ 3 := by
  let e1 : X3 ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  let e2 : (Fin 2 → ℝ) ≃ᵐ (ℝ × (Fin 1 → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  let e3 : (Fin 1 → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.funUnique (Fin 1) ℝ
  let e : X3 ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    e1.trans ((MeasurableEquiv.refl ℝ).prodCongr (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3)))
  have hmp1 : MeasurePreserving e1 (volume : Measure X3)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have hmp2 : MeasurePreserving e2 (volume : Measure (Fin 2 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have hmp3 : MeasurePreserving e3 (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (volume : Measure X3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    hmp1.trans ((MeasurePreserving.id volume).prod (hmp2.trans ((MeasurePreserving.id volume).prod hmp3)))
  let g : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => f p.1 * (f p.2.1 * f p.2.2)
  have hmeas_g : Measurable g :=
    (hf.comp measurable_fst).mul ((hf.comp (measurable_fst.comp measurable_snd)).mul
      (hf.comp (measurable_snd.comp measurable_snd)))
  have hrew : (fun x : X3 => f (x 0) * f (x 1) * f (x 2)) = fun x => g (e x) := by
    ext x
    change f (x 0) * f (x 1) * f (x 2) = f (x 0) * (f (x 1) * f (x 2))
    rw [mul_assoc]
  have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding g
  rw [hrew, hcomp]
  change ∫⁻ p : ℝ × (ℝ × ℝ), f p.1 * (f p.2.1 * f p.2.2) ∂(volume.prod (volume.prod volume)) = _
  have hmeas_g' : Measurable (fun p : ℝ × (ℝ × ℝ) => f p.1 * (f p.2.1 * f p.2.2)) := hmeas_g
  rw [lintegral_prod _ hmeas_g'.aemeasurable]
  have hinner : ∀ a : ℝ, ∫⁻ q : ℝ × ℝ, f a * (f q.1 * f q.2) ∂(volume.prod volume) =
      f a * (∫⁻ t : ℝ, f t ∂volume) ^ 2 := by
    intro a
    have hmq : Measurable (fun q : ℝ × ℝ => f q.1 * f q.2) :=
      (hf.comp measurable_fst).mul (hf.comp measurable_snd)
    rw [lintegral_const_mul _ hmq]
    rw [lintegral_prod _ hmq.aemeasurable]
    simp_rw [lintegral_const_mul _ hf]
    rw [lintegral_mul_const _ hf, sq]
  simp_rw [hinner]
  rw [lintegral_mul_const _ hf]
  ring

lemma lintegral_KNear_lt_top : ∫⁻ z : X3, ENNReal.ofReal (KNear z) ∂volume < ⊤ := by
  let f1 : ℝ → ℝ≥0∞ := fun t =>
    if |t| < 1 then (if t = 0 then ⊤ else ENNReal.ofReal (|t| ^ (-(2 : ℝ) / 3))) else 0
  have hf1_meas : Measurable f1 := by
    dsimp only [f1]
    refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_ measurable_const
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const _))
  have hpt : ∀ z : X3, ENNReal.ofReal (KNear z) ≤ f1 (z 0) * f1 (z 1) * f1 (z 2) := by
    intro z
    dsimp only [KNear]
    by_cases hz1 : ‖z‖ < 1
    · rw [if_pos hz1]
      have hcoord : ∀ i : Fin 3, |z i| < 1 := fun i =>
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) hz1
      by_cases hz0 : z = 0
      · simp [KFun, hz0]
      · dsimp only [f1]
        rw [if_pos (hcoord 0), if_pos (hcoord 1), if_pos (hcoord 2)]
        by_cases h0 : z 0 = 0
        · rw [if_pos h0]
          by_cases h1 : z 1 = 0
          · rw [if_pos h1, ENNReal.top_mul_top]
            by_cases h2 : z 2 = 0
            · rw [if_pos h2, ENNReal.top_mul_top]; exact le_top
            · rw [if_neg h2, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
          · rw [if_neg h1, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']
            by_cases h2 : z 2 = 0
            · rw [if_pos h2, ENNReal.top_mul_top]; exact le_top
            · rw [if_neg h2, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
        · by_cases h1 : z 1 = 0
          · rw [if_neg h0, if_pos h1, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
            by_cases h2 : z 2 = 0
            · rw [if_pos h2, ENNReal.top_mul_top]; exact le_top
            · rw [if_neg h2, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
          · by_cases h2 : z 2 = 0
            · rw [if_neg h0, if_neg h1, if_pos h2]
              have hp : ENNReal.ofReal (|z 0| ^ (-(2 : ℝ) / 3)) * ENNReal.ofReal (|z 1| ^ (-(2 : ℝ) / 3)) ≠ 0 :=
                mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                  (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              rw [ENNReal.mul_top hp]; exact le_top
            · rw [if_neg h0, if_neg h1, if_neg h2]
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [KFun]; rw [if_neg hz0]
              have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 + |z 1| ^ 2 + |z 2| ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                simp only [Real.norm_eq_abs]
              have ha : 0 < |z 0| := abs_pos.mpr h0
              have hb : 0 < |z 1| := abs_pos.mpr h1
              have hc : 0 < |z 2| := abs_pos.mpr h2
              have ham := amgm3 (a := |z 0| ^ ((2 : ℝ) / 3)) (b := |z 1| ^ ((2 : ℝ) / 3))
                (c := |z 2| ^ ((2 : ℝ) / 3)) (by positivity) (by positivity) (by positivity)
              have hc0 : (|z 0| ^ ((2 : ℝ) / 3)) ^ 3 = |z 0| ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
              have hc1 : (|z 1| ^ ((2 : ℝ) / 3)) ^ 3 = |z 1| ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
              have hc2 : (|z 2| ^ ((2 : ℝ) / 3)) ^ 3 = |z 2| ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
              rw [hc0, hc1, hc2, ← hsq] at ham
              have hprod_pos : 0 < |z 0| ^ ((2 : ℝ) / 3) * |z 1| ^ ((2 : ℝ) / 3) * |z 2| ^ ((2 : ℝ) / 3) := by
                positivity
              have hpi_gt : (1 : ℝ) ≤ 6 * Real.pi ^ 2 := by
                have : 3 < Real.pi := Real.pi_gt_three
                nlinarith
              have hlow : |z 0| ^ ((2 : ℝ) / 3) * |z 1| ^ ((2 : ℝ) / 3) * |z 2| ^ ((2 : ℝ) / 3) ≤
                  2 * Real.pi ^ 2 * ‖z‖ ^ 2 := by
                nlinarith [mul_le_mul_of_nonneg_left ham (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2)]
              have hinv : (2 * Real.pi ^ 2 * ‖z‖ ^ 2)⁻¹ ≤
                  (|z 0| ^ ((2 : ℝ) / 3) * |z 1| ^ ((2 : ℝ) / 3) * |z 2| ^ ((2 : ℝ) / 3))⁻¹ :=
                inv_anti₀ hprod_pos hlow
              have heq_neg : (|z 0| ^ ((2 : ℝ) / 3) * |z 1| ^ ((2 : ℝ) / 3) * |z 2| ^ ((2 : ℝ) / 3))⁻¹ =
                  |z 0| ^ (-(2 : ℝ) / 3) * |z 1| ^ (-(2 : ℝ) / 3) * |z 2| ^ (-(2 : ℝ) / 3) := by
                simp only [mul_inv, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (abs_nonneg _)]
              linarith
    · rw [if_neg hz1, ENNReal.ofReal_zero]; exact zero_le
  have hf1_fin : ∫⁻ t : ℝ, f1 t ∂volume < ⊤ := by
    have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
    have hae : f1 =ᵐ[volume] fun t : ℝ =>
        Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun t => ENNReal.ofReal (|t| ^ (-(2 : ℝ) / 3))) t := by
      filter_upwards [hae0] with t ht
      dsimp only [f1]
      by_cases h1 : |t| < 1
      · have h2 : t ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp h1
        rw [if_pos h1, if_neg ht, Set.indicator_of_mem h2]
      · have h2 : t ∉ Set.Ioo (-1 : ℝ) 1 := fun h => h1 (abs_lt.mpr h)
        rw [if_neg h1, Set.indicator_of_notMem h2]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
    have hi : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Set.Ioo (-1 : ℝ) 1) volume := by
      have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(2 : ℝ) / 3)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
        refine (h1.1.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun t ht => ?_) measurableSet_Ioo
        rw [abs_of_pos ht.1]
      have hneg : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Set.Ioo (-1) 0) volume := by
        have hcomp := hpos.comp_neg
        have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
        change IntegrableOn (fun t : ℝ => |-t| ^ (-(2 : ℝ) / 3)) ((fun t : ℝ => -t) ⁻¹' Set.Ioo (0 : ℝ) 1) volume at hcomp
        rw [hpre] at hcomp
        exact hcomp.congr_fun (fun t _ => by simp) measurableSet_Ioo
      have hsub : Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 ∪ {0} ∪ Set.Ioo (0 : ℝ) 1 := by
        ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · intro ⟨h1, h2⟩
          rcases lt_trichotomy t 0 with h | h | h
          · exact Or.inl (Or.inl ⟨h1, h⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨h, h2⟩
        · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hsub]
      have hsing : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) ({0} : Set ℝ) volume := by
        rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
        exact integrable_zero_measure
      exact (hneg.union hsing).union hpos
    refine lt_of_le_of_lt ?_ hi.2
    refine lintegral_mono fun t => ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg t) _)]
  calc
    ∫⁻ z : X3, ENNReal.ofReal (KNear z) ∂volume
      ≤ ∫⁻ z : X3, f1 (z 0) * f1 (z 1) * f1 (z 2) ∂volume := lintegral_mono hpt
    _ = (∫⁻ t : ℝ, f1 t ∂volume) ^ 3 := lintegral_fin3_prod f1 hf1_meas
    _ < ⊤ := ENNReal.pow_lt_top hf1_fin

lemma lintegral_KFar_sq_lt_top : ∫⁻ z : X3, ENNReal.ofReal ((KFar z) ^ 2) ∂volume < ⊤ := by
  let f2 : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 : ℝ) / 3))
  have hf2_cont : Continuous (fun t : ℝ => (1 + t ^ 2) ^ (-(2 : ℝ) / 3)) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const (fun t => Or.inl (by positivity : 1 + t ^ 2 ≠ 0))
  have hf2_meas : Measurable f2 :=
    ENNReal.measurable_ofReal.comp hf2_cont.measurable
  have hpt : ∀ z : X3, ENNReal.ofReal ((KFar z) ^ 2) ≤ f2 (z 0) * f2 (z 1) * f2 (z 2) := by
    intro z
    dsimp only [KFar]
    by_cases hz1 : 1 ≤ ‖z‖
    · rw [if_pos hz1]
      dsimp only [f2]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; norm_num at hz1
      dsimp only [KFun]; rw [if_neg hz0]
      have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      have h4 : 3 + ‖z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
      have ha : 0 < 1 + z 0 ^ 2 := by positivity
      have hb : 0 < 1 + z 1 ^ 2 := by positivity
      have hc : 0 < 1 + z 2 ^ 2 := by positivity
      have ham := amgm3 (a := (1 + z 0 ^ 2) ^ ((1 : ℝ) / 3))
        (b := (1 + z 1 ^ 2) ^ ((1 : ℝ) / 3)) (c := (1 + z 2 ^ 2) ^ ((1 : ℝ) / 3))
        (by positivity) (by positivity) (by positivity)
      have hc0 : ((1 + z 0 ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = 1 + z 0 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
      have hc1 : ((1 + z 1 ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = 1 + z 1 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
      have hc2 : ((1 + z 2 ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = 1 + z 2 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
      rw [hc0, hc1, hc2] at ham
      have h34 : (1 + z 0 ^ 2) ^ ((1 : ℝ) / 3) * (1 + z 1 ^ 2) ^ ((1 : ℝ) / 3) *
          (1 + z 2 ^ 2) ^ ((1 : ℝ) / 3) ≤ 2 * Real.pi ^ 2 * ‖z‖ ^ 2 := by
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have hpi2 : (18 : ℝ) < 2 * Real.pi ^ 2 := by nlinarith
        have hsum : 1 + z 0 ^ 2 + (1 + z 1 ^ 2) + (1 + z 2 ^ 2) = 3 + ‖z‖ ^ 2 := by linarith
        have hle1 : 3 * ((1 + z 0 ^ 2) ^ ((1 : ℝ) / 3) * (1 + z 1 ^ 2) ^ ((1 : ℝ) / 3) *
            (1 + z 2 ^ 2) ^ ((1 : ℝ) / 3)) ≤ 4 * ‖z‖ ^ 2 := by linarith
        have hnorm2 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
        nlinarith
      have hprod_pos : 0 < (1 + z 0 ^ 2) ^ ((1 : ℝ) / 3) * (1 + z 1 ^ 2) ^ ((1 : ℝ) / 3) *
          (1 + z 2 ^ 2) ^ ((1 : ℝ) / 3) := by positivity
      have hinv := inv_anti₀ hprod_pos h34
      have hsq_inv := pow_le_pow_left₀ (by positivity) hinv 2
      have hrhs : (((1 + z 0 ^ 2) ^ ((1 : ℝ) / 3) * (1 + z 1 ^ 2) ^ ((1 : ℝ) / 3) *
          (1 + z 2 ^ 2) ^ ((1 : ℝ) / 3))⁻¹) ^ 2 =
          (1 + z 0 ^ 2) ^ (-(2 : ℝ) / 3) * (1 + z 1 ^ 2) ^ (-(2 : ℝ) / 3) *
          (1 + z 2 ^ 2) ^ (-(2 : ℝ) / 3) := by
        simp only [mul_inv, mul_pow, inv_pow]
        have he : ∀ u : ℝ, 0 < u → ((u ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ = u ^ (-(2 : ℝ) / 3) := fun u hu => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
          congr 1; ring
        rw [he _ ha, he _ hb, he _ hc]
      linarith
    · rw [if_neg hz1, zero_pow two_ne_zero, ENNReal.ofReal_zero]; exact zero_le
  have hf2_fin : ∫⁻ t : ℝ, f2 t ∂volume < ⊤ := by
    have hi : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-(2 : ℝ) / 3)) volume := by
      have hmid : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 : ℝ) / 3)) (Set.Icc (-1 : ℝ) 1) volume :=
        hf2_cont.continuousOn.integrableOn_Icc
      have hpos : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 : ℝ) / 3)) (Set.Ioi 1) volume := by
        have hdom : IntegrableOn (fun t : ℝ => t ^ (-(4 : ℝ) / 3)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
        refine hdom.mono' hf2_cont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hle : t ^ 2 ≤ 1 + t ^ 2 := by linarith
        have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < t ^ 2) hle (by norm_num : -(2 : ℝ) / 3 ≤ 0)
        have heq : (t ^ 2) ^ (-(2 : ℝ) / 3) = t ^ (-(4 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; ring
        linarith
      have hneg : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 : ℝ) / 3)) (Set.Iio (-1)) volume := by
        have hcomp := hpos.comp_neg
        have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
        change IntegrableOn (fun t : ℝ => (1 + (-t) ^ 2) ^ (-(2 : ℝ) / 3)) ((fun t : ℝ => -t) ⁻¹' Set.Ioi (1 : ℝ)) volume at hcomp
        rw [hpre] at hcomp
        exact hcomp.congr_fun (fun t _ => by simp) measurableSet_Iio
      have huniv : (Set.univ : Set ℝ) = Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
        ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
        by_cases h1 : t < -1
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : t ≤ 1
          · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
          · exact Or.inr (not_le.mp h2)
      rw [← integrableOn_univ, huniv]
      exact (hneg.union hmid).union hpos
    refine lt_of_le_of_lt ?_ hi.2
    refine lintegral_mono fun t => ?_
    dsimp only [f2]
    rw [Real.eNorm_eq_ofReal (by positivity)]
  calc
    ∫⁻ z : X3, ENNReal.ofReal ((KFar z) ^ 2) ∂volume
      ≤ ∫⁻ z : X3, f2 (z 0) * f2 (z 1) * f2 (z 2) ∂volume := lintegral_mono hpt
    _ = (∫⁻ t : ℝ, f2 t ∂volume) ^ 3 := lintegral_fin3_prod f2 hf2_meas
    _ < ⊤ := ENNReal.pow_lt_top hf2_fin

/-! ### Section 2: Integrability, Symmetry, and Bilinearity of D -/

lemma integrable_sq_of_memLp2 {u : X3 → ℝ} (hu2 : MemLp u 2 volume) :
    Integrable (fun x => (u x) ^ 2) volume := by
  have h := hu2.integrable_norm_rpow (by norm_num) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, sq_abs]

lemma integrable_pow4_of_memLp4 {u : X3 → ℝ} (hu4 : MemLp u (ENNReal.ofReal 4) volume) :
    Integrable (fun x => (u x) ^ 4) volume := by
  have h := hu4.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4), Real.norm_eq_abs,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |u x| ^ 4 = ((|u x| ^ 2) ^ 2) by ring, sq_abs]
  ring

def GoodRho (f : X3 → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧
  (∫⁻ x : X3, ENNReal.ofReal (|f x| ^ ((4 : ℝ) / 3)) ∂volume < ⊤) ∧
  (∫⁻ x : X3, ENNReal.ofReal (|f x| ^ 2) ∂volume < ⊤)

lemma goodRho_rho_of_memLp {u : X3 → ℝ}
    (hu2 : MemLp u 2 volume) (hu4 : MemLp u (ENNReal.ofReal 4) volume) :
    GoodRho (rhoFun u) := by
  have hm : AEStronglyMeasurable (rhoFun u) volume :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
      (aesm_abs hu2.aestronglyMeasurable)
  have hint2 : Integrable (fun x => (u x) ^ 2) volume := integrable_sq_of_memLp2 hu2
  have hint4 : Integrable (fun x => (u x) ^ 4) volume := integrable_pow4_of_memLp4 hu4
  refine ⟨hm, ?_, ?_⟩
  · have hrew : (fun x => ENNReal.ofReal (|rhoFun u x| ^ ((4 : ℝ) / 3))) =
        fun x => ENNReal.ofReal ((u x) ^ 2) := by
      ext x
      dsimp only [rhoFun]
      rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (abs_nonneg _),
        show (3 : ℝ) / 2 * ((4 : ℝ) / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hrew]
    refine lt_of_le_of_lt ?_ hint2.2
    refine lintegral_mono fun x => ?_
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  · have hpt : ∀ x, ENNReal.ofReal (|rhoFun u x| ^ 2) ≤
        ENNReal.ofReal ((u x) ^ 2 + (u x) ^ 4) := by
      intro x
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [rhoFun]
      rw [abs_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
        show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : |u x| ^ 2 = (u x) ^ 2 := sq_abs (u x)
      have h4 : |u x| ^ 4 = (u x) ^ 4 := by
        calc |u x| ^ 4 = (|u x| ^ 2) ^ 2 := by ring
          _ = ((u x) ^ 2) ^ 2 := by rw [hsq]
          _ = (u x) ^ 4 := by ring
      nlinarith [sq_nonneg (|u x| * (|u x| - 1)), abs_nonneg (u x)]
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hsum := hint2.add hint4
    refine lt_of_le_of_lt ?_ hsum.2
    refine lintegral_mono fun x => ?_
    change ENNReal.ofReal ((u x) ^ 2 + (u x) ^ 4) ≤ ‖(u x) ^ 2 + (u x) ^ 4‖ₑ
    rw [Real.eNorm_eq_ofReal (by positivity)]

lemma goodRho_mono {f g : X3 → ℝ} (hf : GoodRho f)
    (hg_m : AEStronglyMeasurable g volume) (hle : ∀ x, |g x| ≤ |f x|) :
    GoodRho g := by
  refine ⟨hg_m, lt_of_le_of_lt (lintegral_mono fun x => ?_) hf.2.1,
    lt_of_le_of_lt (lintegral_mono fun x => ?_) hf.2.2⟩
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hle x) (by norm_num))
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hle x) 2)

lemma goodRho_add {f g : X3 → ℝ} (hf : GoodRho f) (hg : GoodRho g) :
    GoodRho (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_, ?_⟩
  · have hpt : ∀ x, ENNReal.ofReal (|f x + g x| ^ ((4 : ℝ) / 3)) ≤
        ENNReal.ofReal (4 * |f x| ^ ((4 : ℝ) / 3)) + ENNReal.ofReal (4 * |g x| ^ ((4 : ℝ) / 3)) := by
      intro x
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set m : ℝ := max |f x| |g x|
      have hm_nn : 0 ≤ m := le_trans (abs_nonneg (f x)) (le_max_left |f x| |g x|)
      have htri : |f x + g x| ≤ 2 * m := by
        have := abs_add_le (f x) (g x)
        linarith [le_max_left |f x| |g x|, le_max_right |f x| |g x|]
      have hpow : |f x + g x| ^ ((4 : ℝ) / 3) ≤ (2 * m) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (abs_nonneg _) htri (by norm_num)
      rw [Real.mul_rpow (by norm_num) hm_nn] at hpow
      have h2 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
        calc (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      have hmax : m ^ ((4 : ℝ) / 3) ≤ |f x| ^ ((4 : ℝ) / 3) + |g x| ^ ((4 : ℝ) / 3) := by
        dsimp only [m]
        rcases le_total |f x| |g x| with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (f x)) ((4 : ℝ) / 3)]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (g x)) ((4 : ℝ) / 3)]
      nlinarith [Real.rpow_nonneg hm_nn ((4 : ℝ) / 3)]
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hm1 : AEMeasurable (fun x => ENNReal.ofReal (4 * |f x| ^ ((4 : ℝ) / 3))) volume :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))).comp_aemeasurable
        (aesm_abs hf.1).aemeasurable
    rw [lintegral_add_left' hm1]
    have hf4 : ∫⁻ x, ENNReal.ofReal (4 * |f x| ^ ((4 : ℝ) / 3)) ∂volume < ⊤ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.1
    have hg4 : ∫⁻ x, ENNReal.ofReal (4 * |g x| ^ ((4 : ℝ) / 3)) ∂volume < ⊤ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2.1
    exact ENNReal.add_lt_top.mpr ⟨hf4, hg4⟩
  · have hpt : ∀ x, ENNReal.ofReal (|f x + g x| ^ 2) ≤
        ENNReal.ofReal (2 * |f x| ^ 2) + ENNReal.ofReal (2 * |g x| ^ 2) := by
      intro x
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sq_abs]
      nlinarith [sq_nonneg (f x - g x), sq_abs (f x), sq_abs (g x)]
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hm1 : AEMeasurable (fun x => ENNReal.ofReal (2 * |f x| ^ 2)) volume :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))).comp_aemeasurable
        (aesm_abs hf.1).aemeasurable
    rw [lintegral_add_left' hm1]
    have hf2 : ∫⁻ x, ENNReal.ofReal (2 * |f x| ^ 2) ∂volume < ⊤ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2
    have hg2 : ∫⁻ x, ENNReal.ofReal (2 * |g x| ^ 2) ∂volume < ⊤ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2.2
    exact ENNReal.add_lt_top.mpr ⟨hf2, hg2⟩

lemma lintegral_add_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hft : ∫⁻ a, f a ∂μ < ⊤) (hgt : ∫⁻ a, g a ∂μ < ⊤) :
    ∫⁻ a, (f a + g a) ∂μ < ⊤ := by
  rw [lintegral_add_left' hf]
  exact ENNReal.add_lt_top.mpr ⟨hft, hgt⟩

lemma integrable_prod_K {f g : X3 → ℝ} (hf : GoodRho f) (hg : GoodRho g) :
    Integrable (fun p : X3 × X3 => KFun (p.1 - p.2) * f p.1 * g p.2) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : X3 × X3 => KFun (p.1 - p.2) * f p.1 * g p.2) (volume.prod volume) := by
    have hK : AEStronglyMeasurable (fun p : X3 × X3 => KFun (p.1 - p.2)) (volume.prod volume) :=
      (measurable_KFun.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    exact (hK.mul (hf.1.comp_fst)).mul (hg.1.comp_snd)
  refine ⟨hmeas, ?_⟩
  let T1 : X3 × X3 → ℝ≥0∞ := fun p => ENNReal.ofReal (KNear (p.1 - p.2) * |f p.1| ^ 2)
  let T2 : X3 × X3 → ℝ≥0∞ := fun p => ENNReal.ofReal (KNear (p.1 - p.2) * |g p.2| ^ 2)
  let T3 : X3 × X3 → ℝ≥0∞ := fun p => ENNReal.ofReal ((KFar (p.1 - p.2)) ^ 2 * |f p.1| ^ ((4 : ℝ) / 3))
  let T4 : X3 × X3 → ℝ≥0∞ := fun p => ENNReal.ofReal ((KFar (p.1 - p.2)) ^ 2 * |g p.2| ^ ((4 : ℝ) / 3))
  let T5 : X3 × X3 → ℝ≥0∞ := fun p => ENNReal.ofReal (|f p.1| ^ ((4 : ℝ) / 3) * |g p.2| ^ ((4 : ℝ) / 3))
  have hpt : ∀ p : X3 × X3, ‖KFun (p.1 - p.2) * f p.1 * g p.2‖ₑ ≤
      (((T1 p + T2 p) + T3 p) + T4 p) + T5 p := by
    intro ⟨x, y⟩
    dsimp only [T1, T2, T3, T4, T5]
    rw [Real.eNorm_eq_ofReal_abs]
    have hnn1 : 0 ≤ KNear (x - y) * |f x| ^ 2 := mul_nonneg (KNear_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ KNear (x - y) * |g y| ^ 2 := mul_nonneg (KNear_nonneg _) (sq_nonneg _)
    have hnn3 : 0 ≤ (KFar (x - y)) ^ 2 * |f x| ^ ((4 : ℝ) / 3) := by positivity
    have hnn4 : 0 ≤ (KFar (x - y)) ^ 2 * |g y| ^ ((4 : ℝ) / 3) := by positivity
    have hnn5 : 0 ≤ |f x| ^ ((4 : ℝ) / 3) * |g y| ^ ((4 : ℝ) / 3) := by positivity
    rw [← ENNReal.ofReal_add hnn1 hnn2,
        ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4) hnn5]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (KFun_nonneg _), KFun_eq_add]
    have hnear : KNear (x - y) * |f x| * |g y| ≤
        KNear (x - y) * |f x| ^ 2 + KNear (x - y) * |g y| ^ 2 := by
      have h1 : |f x| * |g y| ≤ |f x| ^ 2 + |g y| ^ 2 := by nlinarith [sq_nonneg (|f x| - |g y|)]
      nlinarith [KNear_nonneg (x - y)]
    have hfar : KFar (x - y) * |f x| * |g y| ≤
        (KFar (x - y)) ^ 2 * |f x| ^ ((4 : ℝ) / 3) +
        (KFar (x - y)) ^ 2 * |g y| ^ ((4 : ℝ) / 3) +
        |f x| ^ ((4 : ℝ) / 3) * |g y| ^ ((4 : ℝ) / 3) := by
      have h := amgm_442 (a := (KFar (x - y)) ^ 2 * |f x| ^ ((4 : ℝ) / 3))
        (b := (KFar (x - y)) ^ 2 * |g y| ^ ((4 : ℝ) / 3))
        (c := |f x| ^ ((4 : ℝ) / 3) * |g y| ^ ((4 : ℝ) / 3))
        hnn3 hnn4 hnn5
      have hlhs : ((KFar (x - y)) ^ 2 * |f x| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4) *
          ((KFar (x - y)) ^ 2 * |g y| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4) *
          (|f x| ^ ((4 : ℝ) / 3) * |g y| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2) =
          KFar (x - y) * |f x| * |g y| := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        have hk : ((KFar (x - y)) ^ 2) ^ ((1 : ℝ) / 4) * ((KFar (x - y)) ^ 2) ^ ((1 : ℝ) / 4) = KFar (x - y) := by
          rw [← Real.rpow_add' (by positivity) (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul (KFar_nonneg _),
            show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4 + (1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one]
        have hfx : (|f x| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4) * (|f x| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2) = |f x| := by
          rw [← Real.rpow_add' (by positivity) (by norm_num), ← Real.rpow_mul (abs_nonneg _)]
          norm_num
        have hgy : (|g y| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4) * (|g y| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2) = |g y| := by
          rw [← Real.rpow_add' (by positivity) (by norm_num), ← Real.rpow_mul (abs_nonneg _)]
          norm_num
        calc
          ((KFar (x - y)) ^ 2) ^ ((1 : ℝ) / 4) * (|f x| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4) *
              (((KFar (x - y)) ^ 2) ^ ((1 : ℝ) / 4) * (|g y| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4)) *
              ((|f x| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2) * (|g y| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2))
            = (((KFar (x - y)) ^ 2) ^ ((1 : ℝ) / 4) * ((KFar (x - y)) ^ 2) ^ ((1 : ℝ) / 4)) *
              ((|f x| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4) * (|f x| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2)) *
              ((|g y| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4) * (|g y| ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2)) := by ring
          _ = KFar (x - y) * |f x| * |g y| := by rw [hk, hfx, hgy]
      rw [hlhs] at h
      linarith
    linarith
  have hconv_x : ∀ (H : X3 → ℝ) (hH : Measurable H) (hHnn : ∀ z, 0 ≤ H z)
      (hHfin : ∫⁻ z : X3, ENNReal.ofReal (H z) ∂volume < ⊤)
      (F : X3 → ℝ) (hF : AEMeasurable (fun x => ENNReal.ofReal (F x)) volume)
      (hFnn : ∀ x, 0 ≤ F x)
      (hFfin : ∫⁻ x : X3, ENNReal.ofReal (F x) ∂volume < ⊤),
      ∫⁻ p : X3 × X3, ENNReal.ofReal (H (p.1 - p.2) * F p.1) ∂(volume.prod volume) < ⊤ := by
    intro H hH _ hHfin F hF hFnn hFfin
    have hrew : (fun p : X3 × X3 => ENNReal.ofReal (H (p.1 - p.2) * F p.1)) =
        fun p => ENNReal.ofReal (F p.1) * ENNReal.ofReal (H (p.1 - p.2)) := by
      ext p; rw [mul_comm, ENNReal.ofReal_mul (hFnn p.1)]
    rw [hrew]
    have hm : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (F p.1) * ENNReal.ofReal (H (p.1 - p.2)))
        (volume.prod volume) :=
      (hF.comp_fst).mul (ENNReal.measurable_ofReal.comp (hH.comp (measurable_fst.sub measurable_snd))).aemeasurable
    rw [lintegral_prod _ hm]
    have hinner : ∀ x : X3, ∫⁻ y : X3, ENNReal.ofReal (F x) * ENNReal.ofReal (H (x - y)) ∂volume =
        ENNReal.ofReal (F x) * ∫⁻ z : X3, ENNReal.ofReal (H z) ∂volume := by
      intro x
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact MeasureTheory.lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (H z)) x
    simp_rw [hinner]
    rw [lintegral_mul_const'' _ hF]
    exact ENNReal.mul_lt_top hFfin hHfin
  have hconv_y : ∀ (H : X3 → ℝ) (hH : Measurable H) (hHnn : ∀ z, 0 ≤ H z)
      (hHfin : ∫⁻ z : X3, ENNReal.ofReal (H z) ∂volume < ⊤)
      (G : X3 → ℝ) (hG : AEMeasurable (fun y => ENNReal.ofReal (G y)) volume)
      (hGnn : ∀ y, 0 ≤ G y)
      (hGfin : ∫⁻ y : X3, ENNReal.ofReal (G y) ∂volume < ⊤),
      ∫⁻ p : X3 × X3, ENNReal.ofReal (H (p.1 - p.2) * G p.2) ∂(volume.prod volume) < ⊤ := by
    intro H hH _ hHfin G hG hGnn hGfin
    have hrew : (fun p : X3 × X3 => ENNReal.ofReal (H (p.1 - p.2) * G p.2)) =
        fun p => ENNReal.ofReal (G p.2) * ENNReal.ofReal (H (p.1 - p.2)) := by
      ext p; rw [mul_comm, ENNReal.ofReal_mul (hGnn p.2)]
    rw [hrew]
    have hm : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (G p.2) * ENNReal.ofReal (H (p.1 - p.2)))
        (volume.prod volume) :=
      (hG.comp_snd).mul (ENNReal.measurable_ofReal.comp (hH.comp (measurable_fst.sub measurable_snd))).aemeasurable
    rw [lintegral_prod_symm _ hm]
    have hinner : ∀ y : X3, ∫⁻ x : X3, ENNReal.ofReal (G y) * ENNReal.ofReal (H (x - y)) ∂volume =
        ENNReal.ofReal (G y) * ∫⁻ z : X3, ENNReal.ofReal (H z) ∂volume := by
      intro y
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact MeasureTheory.lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (H z)) y
    simp_rw [hinner]
    rw [lintegral_mul_const'' _ hG]
    exact ENNReal.mul_lt_top hGfin hHfin
  have hm_f2 : AEMeasurable (fun x => ENNReal.ofReal (|f x| ^ 2)) volume :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).comp_aemeasurable (aesm_abs hf.1).aemeasurable
  have hm_g2 : AEMeasurable (fun y => ENNReal.ofReal (|g y| ^ 2)) volume :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).comp_aemeasurable (aesm_abs hg.1).aemeasurable
  have hm_f43 : AEMeasurable (fun x => ENNReal.ofReal (|f x| ^ ((4 : ℝ) / 3))) volume :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).comp_aemeasurable (aesm_abs hf.1).aemeasurable
  have hm_g43 : AEMeasurable (fun y => ENNReal.ofReal (|g y| ^ ((4 : ℝ) / 3))) volume :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).comp_aemeasurable (aesm_abs hg.1).aemeasurable
  have ht1 : ∫⁻ p, T1 p ∂(volume.prod volume) < ⊤ :=
    hconv_x KNear measurable_KNear KNear_nonneg lintegral_KNear_lt_top
      (fun x => |f x| ^ 2) hm_f2 (fun _ => by positivity) hf.2.2
  have ht2 : ∫⁻ p, T2 p ∂(volume.prod volume) < ⊤ :=
    hconv_y KNear measurable_KNear KNear_nonneg lintegral_KNear_lt_top
      (fun y => |g y| ^ 2) hm_g2 (fun _ => by positivity) hg.2.2
  have ht3 : ∫⁻ p, T3 p ∂(volume.prod volume) < ⊤ :=
    hconv_x (fun z => (KFar z) ^ 2) (measurable_KFar.pow_const 2) (fun _ => by positivity)
      lintegral_KFar_sq_lt_top (fun x => |f x| ^ ((4 : ℝ) / 3)) hm_f43 (fun _ => by positivity) hf.2.1
  have ht4 : ∫⁻ p, T4 p ∂(volume.prod volume) < ⊤ :=
    hconv_y (fun z => (KFar z) ^ 2) (measurable_KFar.pow_const 2) (fun _ => by positivity)
      lintegral_KFar_sq_lt_top (fun y => |g y| ^ ((4 : ℝ) / 3)) hm_g43 (fun _ => by positivity) hg.2.1
  have ht5 : ∫⁻ p, T5 p ∂(volume.prod volume) < ⊤ := by
    have hrew : T5 = fun p => ENNReal.ofReal (|f p.1| ^ ((4 : ℝ) / 3)) * ENNReal.ofReal (|g p.2| ^ ((4 : ℝ) / 3)) := by
      ext p; dsimp only [T5]; exact ENNReal.ofReal_mul (by positivity)
    rw [hrew]
    have hm5 : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (|f p.1| ^ ((4 : ℝ) / 3)) *
        ENNReal.ofReal (|g p.2| ^ ((4 : ℝ) / 3))) (volume.prod volume) :=
      (hm_f43.comp_fst).mul (hm_g43.comp_snd)
    rw [lintegral_prod _ hm5]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_mul_const'' _ hm_f43]
    exact ENNReal.mul_lt_top hf.2.1 hg.2.1
  have ha1 : AEMeasurable T1 (volume.prod volume) := by
    have hrew : T1 = fun p => ENNReal.ofReal (KNear (p.1 - p.2)) * ENNReal.ofReal (|f p.1| ^ 2) := by
      ext p; dsimp only [T1]; exact ENNReal.ofReal_mul (KNear_nonneg _)
    rw [hrew]
    exact (ENNReal.measurable_ofReal.comp (measurable_KNear.comp (measurable_fst.sub measurable_snd))).aemeasurable.mul hm_f2.comp_fst
  have ha2 : AEMeasurable T2 (volume.prod volume) := by
    have hrew : T2 = fun p => ENNReal.ofReal (KNear (p.1 - p.2)) * ENNReal.ofReal (|g p.2| ^ 2) := by
      ext p; dsimp only [T2]; exact ENNReal.ofReal_mul (KNear_nonneg _)
    rw [hrew]
    exact (ENNReal.measurable_ofReal.comp (measurable_KNear.comp (measurable_fst.sub measurable_snd))).aemeasurable.mul hm_g2.comp_snd
  have ha3 : AEMeasurable T3 (volume.prod volume) := by
    have hrew : T3 = fun p => ENNReal.ofReal ((KFar (p.1 - p.2)) ^ 2) * ENNReal.ofReal (|f p.1| ^ ((4 : ℝ) / 3)) := by
      ext p; dsimp only [T3]; exact ENNReal.ofReal_mul (sq_nonneg _)
    rw [hrew]
    exact (ENNReal.measurable_ofReal.comp ((measurable_KFar.pow_const 2).comp (measurable_fst.sub measurable_snd))).aemeasurable.mul hm_f43.comp_fst
  have ha4 : AEMeasurable T4 (volume.prod volume) := by
    have hrew : T4 = fun p => ENNReal.ofReal ((KFar (p.1 - p.2)) ^ 2) * ENNReal.ofReal (|g p.2| ^ ((4 : ℝ) / 3)) := by
      ext p; dsimp only [T4]; exact ENNReal.ofReal_mul (sq_nonneg _)
    rw [hrew]
    exact (ENNReal.measurable_ofReal.comp ((measurable_KFar.pow_const 2).comp (measurable_fst.sub measurable_snd))).aemeasurable.mul hm_g43.comp_snd
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  exact lintegral_add_lt_top (((ha1.add ha2).add ha3).add ha4)
    (lintegral_add_lt_top ((ha1.add ha2).add ha3)
      (lintegral_add_lt_top (ha1.add ha2)
        (lintegral_add_lt_top ha1 ht1 ht2) ht3) ht4) ht5

lemma DFun_eq_prod {f g : X3 → ℝ} (hf : GoodRho f) (hg : GoodRho g) :
    DFun f g = ∫ p : X3 × X3, KFun (p.1 - p.2) * f p.1 * g p.2 ∂(volume.prod volume) := by
  have hint := integrable_prod_K hf hg
  rw [integral_prod _ hint]
  dsimp only [DFun, IFun]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

lemma integrable_IFun_mul {f g : X3 → ℝ} (hf : GoodRho f) (hg : GoodRho g) :
    Integrable (fun x : X3 => IFun g x * f x) volume := by
  have hint := integrable_prod_K hf hg
  have h1 := hint.integral_prod_left
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [IFun]
  rw [← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

lemma DFun_symm {f g : X3 → ℝ} (hf : GoodRho f) (hg : GoodRho g) :
    DFun f g = DFun g f := by
  rw [DFun_eq_prod hf hg, DFun_eq_prod hg hf]
  have hint := integrable_prod_K hf hg
  rw [integral_prod _ hint]
  have hsw : (fun x : X3 => ∫ y : X3, KFun (x - y) * f x * g y) =
      fun x => ∫ y : X3, KFun (y - x) * g y * f x := by
    ext x
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [show y - x = -(x - y) by abel, KFun_neg]; ring
  rw [hsw, ← integral_prod_symm _ (integrable_prod_K hg hf)]

lemma DFun_add_left {f₁ f₂ g : X3 → ℝ} (hf₁ : GoodRho f₁) (hf₂ : GoodRho f₂) (hg : GoodRho g) :
    DFun (fun x => f₁ x + f₂ x) g = DFun f₁ g + DFun f₂ g := by
  rw [DFun_eq_prod (goodRho_add hf₁ hf₂) hg, DFun_eq_prod hf₁ hg, DFun_eq_prod hf₂ hg,
    ← integral_add (integrable_prod_K hf₁ hg) (integrable_prod_K hf₂ hg)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)

lemma DFun_add_right {f g₁ g₂ : X3 → ℝ} (hf : GoodRho f) (hg₁ : GoodRho g₁) (hg₂ : GoodRho g₂) :
    DFun f (fun x => g₁ x + g₂ x) = DFun f g₁ + DFun f g₂ := by
  rw [DFun_symm hf (goodRho_add hg₁ hg₂), DFun_add_left hg₁ hg₂ hf, DFun_symm hg₁ hf, DFun_symm hg₂ hf]

lemma DFun_sub_left {f₁ f₂ g : X3 → ℝ} (hf₁ : GoodRho f₁) (hf₂ : GoodRho f₂) (hg : GoodRho g) :
    DFun (fun x => f₁ x - f₂ x) g = DFun f₁ g - DFun f₂ g := by
  have hneg : GoodRho (fun x => -f₂ x) :=
    goodRho_mono hf₂ hf₂.1.neg (fun x => by simp)
  have h1 := DFun_add_left hf₁ hneg hg
  have h2 : DFun (fun x => -f₂ x) g = -DFun f₂ g := by
    rw [DFun_eq_prod hneg hg, DFun_eq_prod hf₂ hg, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  simpa [sub_eq_add_neg, h2] using h1

lemma DFun_sub_right {f g₁ g₂ : X3 → ℝ} (hf : GoodRho f) (hg₁ : GoodRho g₁) (hg₂ : GoodRho g₂) :
    DFun f (fun x => g₁ x - g₂ x) = DFun f g₁ - DFun f g₂ := by
  have hneg : GoodRho (fun x => -g₂ x) :=
    goodRho_mono hg₂ hg₂.1.neg (fun x => by simp)
  have h1 := DFun_add_right hf hg₁ hneg
  have h2 : DFun f (fun x => -g₂ x) = -DFun f g₂ := by
    rw [DFun_eq_prod hf hneg, DFun_eq_prod hf hg₂, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  simpa [sub_eq_add_neg, h2] using h1

lemma DFun_pos_of_pos_meas {f g : X3 → ℝ} (hf : GoodRho f) (hg : GoodRho g)
    (hfnn : ∀ x, 0 ≤ f x) (hgnn : ∀ x, 0 ≤ g x)
    (hfpos : 0 < volume {x : X3 | 0 < f x}) (hgpos : 0 < volume {y : X3 | 0 < g y}) :
    0 < DFun f g := by
  rw [DFun_eq_prod hf hg]
  have hint := integrable_prod_K hf hg
  have hnn : 0 ≤ᵐ[volume.prod volume] fun p : X3 × X3 => KFun (p.1 - p.2) * f p.1 * g p.2 :=
    Filter.Eventually.of_forall fun p => mul_nonneg (mul_nonneg (KFun_nonneg _) (hfnn p.1)) (hgnn p.2)
  have hge : 0 ≤ ∫ p : X3 × X3, KFun (p.1 - p.2) * f p.1 * g p.2 ∂(volume.prod volume) :=
    integral_nonneg_of_ae hnn
  by_contra hle
  have h0 : ∫ p : X3 × X3, KFun (p.1 - p.2) * f p.1 * g p.2 ∂(volume.prod volume) = 0 :=
    le_antisymm (not_lt.mp hle) hge
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0
  let A : Set X3 := {x | 0 < f x}
  let B : Set X3 := {y | 0 < g y}
  let diag : Set (X3 × X3) := {p | p.1 = p.2}
  have hdiag0 : (volume.prod volume) diag = 0 := by
    have hm : MeasurableSet diag := isClosed_diagonal.measurableSet
    rw [Measure.prod_apply hm]
    have hsec : ∀ x : X3, volume (Prod.mk x ⁻¹' diag) = 0 := by
      intro x
      have : Prod.mk x ⁻¹' diag = {x} := by ext y; simp [diag, eq_comm]
      rw [this, measure_singleton]
    simp [hsec]
  have hsub : (A ×ˢ B) \ diag ⊆ {p : X3 × X3 | KFun (p.1 - p.2) * f p.1 * g p.2 ≠ 0} := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < KFun (x - y) * f x * g y := mul_pos (mul_pos (KFun_pos hxy) hx) hy
    exact hpos.ne'
  have hnull : (volume.prod volume) ((A ×ˢ B) \ diag) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae0)
  have hab : (volume.prod volume) (A ×ˢ B) = 0 := by
    rw [← measure_sdiff_null hdiag0]
    exact hnull
  rw [Measure.prod_prod] at hab
  rcases mul_eq_zero.mp hab with hA | hB
  · exact hfpos.ne' hA
  · exact hgpos.ne' hB

/-! ### Section 3: Scaling and Variational Bound -/

lemma measurePreserving_inv_smul {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun x : X3 => r⁻¹ • x) volume ((ENNReal.ofReal (r ^ 3)) • volume) := by
  refine ⟨(continuous_const_smul r⁻¹).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_const_smul r⁻¹).measurable hs, Measure.smul_apply, smul_eq_mul]
  have h1 := Measure.addHaar_preimage_smul (μ := (volume : Measure X3)) (inv_ne_zero hr.ne') s
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr 3)] at h1
  exact h1

lemma integral_comp_inv_smul (f : X3 → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x : X3, f (r⁻¹ • x) = r ^ 3 * ∫ x : X3, f x := by
  let e : X3 ≃ᵐ X3 := (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).toMeasurableEquiv
  have hmp : MeasurePreserving e volume ((ENNReal.ofReal (r ^ 3)) • volume) :=
    measurePreserving_inv_smul hr
  have h1 := hmp.integral_comp e.measurableEmbedding f
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
  exact h1

lemma memLp_scale {w : X3 → ℝ} {p : ℝ≥0∞} (hw : MemLp w p volume) {μ r : ℝ} (hr : 0 < r) :
    MemLp (fun x : X3 => μ * w (r⁻¹ • x)) p volume := by
  have hw_smul : MemLp w p ((ENNReal.ofReal (r ^ 3)) • volume) :=
    hw.smul_measure ENNReal.ofReal_ne_top
  exact (hw_smul.comp_measurePreserving (measurePreserving_inv_smul hr)).const_mul μ

lemma DFun_scale {w : X3 → ℝ}
    {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    DFun (rhoFun (fun x => μ * w (r⁻¹ • x))) (rhoFun (fun x => μ * w (r⁻¹ • x))) =
      r ^ 4 * μ ^ 3 * DFun (rhoFun w) (rhoFun w) := by
  have hrho_eq : rhoFun (fun x => μ * w (r⁻¹ • x)) =
      fun x => μ ^ ((3 : ℝ) / 2) * rhoFun w (r⁻¹ • x) := by
    ext x
    dsimp only [rhoFun]
    rw [abs_mul, abs_of_pos hμ, Real.mul_rpow hμ.le (abs_nonneg _)]
  rw [hrho_eq]
  dsimp only [DFun, IFun]
  have hI : ∀ x : X3,
      ∫ y : X3, KFun (x - y) * (μ ^ ((3 : ℝ) / 2) * rhoFun w (r⁻¹ • y)) =
        r * μ ^ ((3 : ℝ) / 2) * IFun (rhoFun w) (r⁻¹ • x) := by
    intro x
    have hsubst := integral_comp_inv_smul
      (fun y : X3 => KFun (r⁻¹ • x - y) * rhoFun w y) hr
    have hK : ∀ y : X3, KFun (x - y) * (μ ^ ((3 : ℝ) / 2) * rhoFun w (r⁻¹ • y)) =
        (r ^ 2)⁻¹ * μ ^ ((3 : ℝ) / 2) * (KFun (r⁻¹ • x - r⁻¹ • y) * rhoFun w (r⁻¹ • y)) := by
      intro y
      have hsub : r⁻¹ • x - r⁻¹ • y = r⁻¹ • (x - y) := (smul_sub r⁻¹ x y).symm
      rw [hsub]
      dsimp only [KFun]
      by_cases hxy : x - y = 0
      · simp [hxy]
      · have hsne : r⁻¹ • (x - y) ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hxy
        rw [if_neg hxy, if_neg hsne, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
          mul_pow, inv_pow]
        have hr2 : r ^ 2 ≠ 0 := by positivity
        have hpi : 2 * Real.pi ^ 2 * ‖x - y‖ ^ 2 ≠ 0 := by
          have : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
          positivity
        field_simp [hr2, hpi]
    simp_rw [hK]
    rw [integral_const_mul, hsubst]
    dsimp only [IFun]
    have hr2 : r ^ 2 ≠ 0 := by positivity
    field_simp [hr2]
  simp_rw [hI]
  have hrew : (fun x : X3 =>
      r * μ ^ ((3 : ℝ) / 2) * IFun (rhoFun w) (r⁻¹ • x) * (μ ^ ((3 : ℝ) / 2) * rhoFun w (r⁻¹ • x))) =
      fun x => (r * μ ^ 3) * (IFun (rhoFun w) (r⁻¹ • x) * rhoFun w (r⁻¹ • x)) := by
    ext x
    have hm3 : μ ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) = μ ^ 3 := by
      rw [← Real.rpow_add hμ, show (3 : ℝ) / 2 + (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      r * μ ^ ((3 : ℝ) / 2) * IFun (rhoFun w) (r⁻¹ • x) * (μ ^ ((3 : ℝ) / 2) * rhoFun w (r⁻¹ • x))
        = (r * (μ ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2))) *
          (IFun (rhoFun w) (r⁻¹ • x) * rhoFun w (r⁻¹ • x)) := by ring
      _ = (r * μ ^ 3) * (IFun (rhoFun w) (r⁻¹ • x) * rhoFun w (r⁻¹ • x)) := by rw [hm3]
  rw [hrew, integral_const_mul,
    integral_comp_inv_smul (fun x => IFun (rhoFun w) x * rhoFun w x) hr]
  ring

/-! ### Section 4: Positive Polynomial Factorization for Weighted AM-GM -/

lemma poly_amgm_78 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    8 ^ 8 * x ^ 7 * y ≤ (7 * x + y) ^ 8 ∧
    (8 ^ 8 * x ^ 7 * y = (7 * x + y) ^ 8 ↔ x = y) := by
  set Q : ℝ := y ^ 6 + 58 * y ^ 5 * x + 1487 * y ^ 4 * x ^ 2 + 22124 * y ^ 3 * x ^ 3 +
    210831 * y ^ 2 * x ^ 4 + 1340730 * y * x ^ 5 + 5764801 * x ^ 6
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hid : (7 * x + y) ^ 8 - 8 ^ 8 * x ^ 7 * y = (y - x) ^ 2 * Q := by
    dsimp only [Q]; ring
  constructor
  · have hnn : 0 ≤ (y - x) ^ 2 * Q := mul_nonneg (sq_nonneg _) hQ_pos.le
    linarith
  · constructor
    · intro heq
      have h0 : (y - x) ^ 2 * Q = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hsq | hq
      · have : y - x = 0 := sq_eq_zero_iff.mp hsq
        linarith
      · exact absurd hq hQ_pos.ne'
    · intro hxy
      rw [hxy]; ring

lemma rpow_amgm_76_16 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ ((7 : ℝ) / 6) * y ^ ((1 : ℝ) / 6) ≤ ((7 * x + y) / 8) ^ ((4 : ℝ) / 3) ∧
    (x ^ ((7 : ℝ) / 6) * y ^ ((1 : ℝ) / 6) = ((7 * x + y) / 8) ^ ((4 : ℝ) / 3) ↔ x = y) := by
  obtain ⟨hle, hiff⟩ := poly_amgm_78 hx hy
  have havg_pos : 0 < (7 * x + y) / 8 := by positivity
  have hrhs_pos : 0 < ((7 * x + y) / 8) ^ ((4 : ℝ) / 3) := by positivity
  have hpow6_lhs : (x ^ ((7 : ℝ) / 6) * y ^ ((1 : ℝ) / 6)) ^ 6 = x ^ 7 * y := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  have hpow6_rhs : (((7 * x + y) / 8) ^ ((4 : ℝ) / 3)) ^ 6 = ((7 * x + y) / 8) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul havg_pos.le]
    norm_num
  have hle6 : (x ^ ((7 : ℝ) / 6) * y ^ ((1 : ℝ) / 6)) ^ 6 ≤ (((7 * x + y) / 8) ^ ((4 : ℝ) / 3)) ^ 6 := by
    rw [hpow6_lhs, hpow6_rhs, div_pow]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 ^ 8)]
    linarith
  have hmain : x ^ ((7 : ℝ) / 6) * y ^ ((1 : ℝ) / 6) ≤ ((7 * x + y) / 8) ^ ((4 : ℝ) / 3) := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt hrhs_pos.le (by decide : 6 ≠ 0)
    linarith
  refine ⟨hmain, ?_⟩
  constructor
  · intro heq
    have h6 : (x ^ ((7 : ℝ) / 6) * y ^ ((1 : ℝ) / 6)) ^ 6 = (((7 * x + y) / 8) ^ ((4 : ℝ) / 3)) ^ 6 := by
      rw [heq]
    rw [hpow6_lhs, hpow6_rhs, div_pow, eq_div_iff (by positivity : (8 : ℝ) ^ 8 ≠ 0)] at h6
    exact hiff.mp (by linarith)
  · intro hxy
    rw [hxy, show (7 * y + y) / 8 = y by ring, ← Real.rpow_add hy]
    congr 1; norm_num

lemma exists_ball_pos_of_centered {u : X3 → ℝ}
    (hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x) (hu_nz : ¬ u =ᵐ[volume] fun _ => 0)
    (hu_cen : ∃ w : NNReal → ℝ, Antitone w ∧ u =ᵐ[volume] fun x => w ‖x‖₊) :
    ∃ (r c : ℝ), 0 < r ∧ 0 < c ∧ ∀ᵐ x ∂volume, ‖x‖ < r → c ≤ u x := by
  obtain ⟨w, hw_anti, hw_ae⟩ := hu_cen
  have hex : ∃ r₀ : NNReal, 0 < r₀ ∧ 0 < w r₀ := by
    by_contra hall
    push Not at hall
    apply hu_nz
    have hae0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hu_nn, hw_ae, hae0] with x hx_nn hx_eq hx_ne
    have hnr : (0 : NNReal) < ‖x‖₊ := nnNorm_pos.mpr hx_ne
    have hle : w ‖x‖₊ ≤ 0 := hall ‖x‖₊ hnr
    linarith
  obtain ⟨r₀, hr₀_pos, hwr₀_pos⟩ := hex
  refine ⟨(r₀ : ℝ), w r₀, hr₀_pos, hwr₀_pos, ?_⟩
  filter_upwards [hw_ae] with x hx_eq hx_lt
  rw [hx_eq]
  have hle : ‖x‖₊ ≤ r₀ := by
    change (‖x‖₊ : ℝ) ≤ (r₀ : ℝ)
    exact hx_lt.le
  exact hw_anti hle

/-! ### Section 5: Ground State Identities, Variational Bound, and Bilinear Splits -/

noncomputable abbrev CFun (q : ℝ) (u : X3 → ℝ) : ℝ :=
  (∫ x : X3, |u x| ^ 2) / 2 + (∫ x : X3, |u x| ^ q) / q

noncomputable abbrev EFun (q : ℝ) (u : X3 → ℝ) : ℝ :=
  CFun q u - DFun (rhoFun u) (rhoFun u) / 3

noncomputable abbrev PFun (q : ℝ) (u : X3 → ℝ) : ℝ :=
  3 * CFun q u - 4 * DFun (rhoFun u) (rhoFun u) / 3

abbrev Admissible (q : ℝ) (u : X3 → ℝ) : Prop :=
  MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
    ¬ (u =ᵐ[volume] fun _ => 0) ∧ PFun q u = 0

abbrev Stationary (q : ℝ) (u : X3 → ℝ) : Prop :=
  Admissible q u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂volume, u x + (u x) ^ (q - 1) = IFun (rhoFun u) x * (u x) ^ ((1 : ℝ) / 2))

abbrev Centered (u : X3 → ℝ) : Prop :=
  ∃ w : NNReal → ℝ, Antitone w ∧ u =ᵐ[volume] fun x => w ‖x‖₊

abbrev Ground (q : ℝ) (u : X3 → ℝ) : Prop :=
  Stationary q u ∧ Centered u ∧ ∀ w, Admissible q w → EFun q u ≤ EFun q w

lemma ground_ids {f : X3 → ℝ} (hf : Stationary 4 f) :
    0 < ∫ x, (f x) ^ 2 ∧
    (∫ x, (f x) ^ 4) = 2 * (∫ x, (f x) ^ 2) / 7 ∧
    DFun (rhoFun f) (rhoFun f) = 9 * (∫ x, (f x) ^ 2) / 7 ∧
    EFun 4 f = (∫ x, (f x) ^ 2) / 7 := by
  obtain ⟨⟨hf_lp2, hf_lp4, hfnz, hfP⟩, hfnn, hfeq⟩ := hf
  have hf2 : Integrable (fun x => (f x) ^ 2) volume := integrable_sq_of_memLp2 hf_lp2
  have hf4 : Integrable (fun x => (f x) ^ 4) volume := integrable_pow4_of_memLp4 hf_lp4
  have hA_eq : (∫ x, |f x| ^ 2) = ∫ x, (f x) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => sq_abs (f x))
  have hB_eq : (∫ x, |f x| ^ (4 : ℝ)) = ∫ x, (f x) ^ 4 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hA_pos : 0 < ∫ x, (f x) ^ 2 := by
    have hge : 0 ≤ ∫ x, (f x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    by_contra hle
    have h0 : ∫ x, (f x) ^ 2 = 0 := le_antisymm (not_lt.mp hle) hge
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hf2).mp h0
    apply hfnz
    filter_upwards [hae0] with x hx
    exact sq_eq_zero_iff.mp hx
  have hNehari : (∫ x, (f x) ^ 2) + (∫ x, (f x) ^ 4) = DFun (rhoFun f) (rhoFun f) := by
    rw [← integral_add hf2 hf4]
    dsimp only [DFun]
    refine integral_congr_ae ?_
    filter_upwards [hfnn, hfeq] with x hnn heq
    have h3 : (f x) ^ ((4 : ℝ) - 1) = (f x) ^ 3 := by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hmul := congr_arg (fun z => z * f x) heq
    rw [h3] at hmul
    have hlhs : (f x + (f x) ^ 3) * f x = (f x) ^ 2 + (f x) ^ 4 := by ring
    have hrhs : IFun (rhoFun f) x * (f x) ^ ((1 : ℝ) / 2) * f x =
        IFun (rhoFun f) x * rhoFun f x := by
      dsimp only [rhoFun]
      rw [abs_of_nonneg hnn, mul_assoc]
      congr 1
      by_cases hf0 : f x = 0
      · simp [hf0]
      · have hfpos : 0 < f x := lt_of_le_of_ne hnn (Ne.symm hf0)
        have h1 : f x = (f x) ^ (1 : ℝ) := (Real.rpow_one (f x)).symm
        calc (f x) ^ ((1 : ℝ) / 2) * f x = (f x) ^ ((1 : ℝ) / 2) * (f x) ^ (1 : ℝ) := by rw [← h1]
          _ = (f x) ^ ((1 : ℝ) / 2 + 1) := (Real.rpow_add hfpos _ _).symm
          _ = (f x) ^ ((3 : ℝ) / 2) := by norm_num
    linarith
  dsimp only [PFun, EFun, CFun] at hfP ⊢
  rw [hA_eq, hB_eq] at hfP ⊢
  refine ⟨hA_pos, by linarith, by linarith, by linarith⟩

lemma var_bound {u w : X3 → ℝ} (hu : Ground 4 u)
    (hw2 : MemLp w 2 volume) (hw4 : MemLp w (ENNReal.ofReal 4) volume)
    (hwnz : ¬ (w =ᵐ[volume] fun _ => 0)) :
    DFun (rhoFun w) (rhoFun w) ≤
      DFun (rhoFun u) (rhoFun u) *
        ((∫ x, (w x) ^ 2) / (∫ x, (u x) ^ 2)) ^ ((7 : ℝ) / 6) *
        ((∫ x, (w x) ^ 4) / (∫ x, (u x) ^ 4)) ^ ((1 : ℝ) / 6) := by
  obtain ⟨ha0_pos, hb0_eq, hd0_eq, hEu_eq⟩ := ground_ids hu.1
  have hu_min := hu.2.2
  set a₀ : ℝ := ∫ x, (u x) ^ 2
  set b₀ : ℝ := ∫ x, (u x) ^ 4
  set d₀ : ℝ := DFun (rhoFun u) (rhoFun u)
  have hb0_pos : 0 < b₀ := by linarith
  have hd0_pos : 0 < d₀ := by linarith
  have hw2_int : Integrable (fun x => (w x) ^ 2) volume := integrable_sq_of_memLp2 hw2
  have hw4_int : Integrable (fun x => (w x) ^ 4) volume := integrable_pow4_of_memLp4 hw4
  set Aw : ℝ := ∫ x, (w x) ^ 2
  set Bw : ℝ := ∫ x, (w x) ^ 4
  set Dw : ℝ := DFun (rhoFun w) (rhoFun w)
  have hAw_pos : 0 < Aw := by
    have hge : 0 ≤ Aw := integral_nonneg (fun _ => sq_nonneg _)
    by_contra hle
    have h0 : Aw = 0 := le_antisymm (not_lt.mp hle) hge
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hw2_int).mp h0
    apply hwnz
    filter_upwards [hae0] with x hx
    exact sq_eq_zero_iff.mp hx
  have hBw_pos : 0 < Bw := by
    have hge : 0 ≤ Bw := integral_nonneg (fun _ => by positivity)
    by_contra hle
    have h0 : Bw = 0 := le_antisymm (not_lt.mp hle) hge
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity) hw4_int).mp h0
    apply hwnz
    filter_upwards [hae0] with x hx
    exact eq_zero_of_pow_eq_zero hx
  have hDw_pos : 0 < Dw := by
    have hw_good := goodRho_rho_of_memLp hw2 hw4
    have hpos_m : 0 < volume {x : X3 | 0 < rhoFun w x} := by
      by_contra hle
      have h0 : volume {x : X3 | 0 < rhoFun w x} = 0 := le_antisymm (not_lt.mp hle) zero_le
      apply hwnz
      have hae : ∀ᵐ x ∂volume, ¬ (0 < rhoFun w x) := ae_iff.mpr (by simpa using h0)
      filter_upwards [hae] with x hx
      by_contra hwx
      have : 0 < rhoFun w x := Real.rpow_pos_of_pos (abs_pos.mpr hwx) _
      exact hx this
    exact DFun_pos_of_pos_meas hw_good hw_good
      (fun _ => by dsimp only [rhoFun]; positivity)
      (fun _ => by dsimp only [rhoFun]; positivity) hpos_m hpos_m
  set μ : ℝ := Real.sqrt ((2 / 7 : ℝ) * Aw / Bw)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hμ2 : μ ^ 2 = (2 / 7 : ℝ) * Aw / Bw := Real.sq_sqrt (by positivity)
  set r : ℝ := (9 / 7 : ℝ) * Aw / (μ * Dw)
  have hr_pos : 0 < r := by positivity
  let ws : X3 → ℝ := fun x => μ * w (r⁻¹ • x)
  have hws_lp2 : MemLp ws 2 volume := memLp_scale hw2 hr_pos
  have hws_lp4 : MemLp ws (ENNReal.ofReal 4) volume := memLp_scale hw4 hr_pos
  have hws_nz : ¬ (ws =ᵐ[volume] fun _ => 0) := by
    intro h0
    apply hwnz
    have hcomp := MeasureTheory.Measure.quasiMeasurePreserving_smul (μ := (volume : Measure X3)) hr_pos.ne'
    have hae := hcomp.ae h0
    filter_upwards [hae] with x hx
    dsimp only [ws] at hx
    rw [inv_smul_smul₀ hr_pos.ne'] at hx
    exact (mul_eq_zero.mp hx).resolve_left hμ_pos.ne'
  have hA_ws : (∫ x, |ws x| ^ 2) = r ^ 3 * μ ^ 2 * Aw := by
    have hrew : (fun x => |ws x| ^ 2) = fun x => μ ^ 2 * (w (r⁻¹ • x)) ^ 2 := by
      ext x; dsimp only [ws]; rw [abs_mul, abs_of_pos hμ_pos, mul_pow, sq_abs]
    rw [hrew, integral_const_mul, integral_comp_inv_smul (fun x => (w x) ^ 2) hr_pos]
    ring
  have hB_ws : (∫ x, |ws x| ^ (4 : ℝ)) = r ^ 3 * μ ^ 4 * Bw := by
    have hrew : (fun x => |ws x| ^ (4 : ℝ)) = fun x => μ ^ 4 * (w (r⁻¹ • x)) ^ 4 := by
      ext x; dsimp only [ws]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_mul,
        abs_of_pos hμ_pos, mul_pow, show |w (r⁻¹ • x)| ^ 4 = (|w (r⁻¹ • x)| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [hrew, integral_const_mul, integral_comp_inv_smul (fun x => (w x) ^ 4) hr_pos]
    ring
  have hD_ws : DFun (rhoFun ws) (rhoFun ws) = r ^ 4 * μ ^ 3 * Dw := DFun_scale hμ_pos hr_pos
  have hC_ws : CFun 4 ws = (4 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw := by
    dsimp only [CFun]
    rw [hA_ws, hB_ws]
    have hμ4 : μ ^ 4 * Bw = (2 / 7 : ℝ) * μ ^ 2 * Aw := by
      have h1 : μ ^ 2 * Bw = (2 / 7 : ℝ) * Aw := by rw [hμ2]; field_simp [hBw_pos.ne']
      calc μ ^ 4 * Bw = μ ^ 2 * (μ ^ 2 * Bw) := by ring
        _ = μ ^ 2 * ((2 / 7 : ℝ) * Aw) := by rw [h1]
        _ = (2 / 7 : ℝ) * μ ^ 2 * Aw := by ring
    calc
      r ^ 3 * μ ^ 2 * Aw / 2 + r ^ 3 * μ ^ 4 * Bw / 4
        = r ^ 3 * μ ^ 2 * Aw / 2 + r ^ 3 * (μ ^ 4 * Bw) / 4 := by ring
      _ = r ^ 3 * μ ^ 2 * Aw / 2 + r ^ 3 * ((2 / 7 : ℝ) * μ ^ 2 * Aw) / 4 := by rw [hμ4]
      _ = (4 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw := by ring
  have hP_ws : PFun 4 ws = 0 := by
    dsimp only [PFun]
    rw [hC_ws, hD_ws]
    have hrD : r * μ * Dw = (9 / 7 : ℝ) * Aw := by dsimp only [r]; field_simp [hμ_pos.ne', hDw_pos.ne']
    calc
      3 * ((4 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw) - 4 * (r ^ 4 * μ ^ 3 * Dw) / 3
        = (12 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw - (4 / 3 : ℝ) * r ^ 3 * μ ^ 2 * (r * μ * Dw) := by ring
      _ = (12 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw - (4 / 3 : ℝ) * r ^ 3 * μ ^ 2 * ((9 / 7 : ℝ) * Aw) := by rw [hrD]
      _ = 0 := by ring
  have hE_le : EFun 4 u ≤ EFun 4 ws := hu_min ws ⟨hws_lp2, hws_lp4, hws_nz, hP_ws⟩
  have hE_ws : EFun 4 ws = (1 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw := by
    dsimp only [EFun]
    rw [hC_ws, hD_ws]
    have hrD : r * μ * Dw = (9 / 7 : ℝ) * Aw := by dsimp only [r]; field_simp [hμ_pos.ne', hDw_pos.ne']
    calc
      (4 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw - r ^ 4 * μ ^ 3 * Dw / 3
        = (4 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw - (1 / 3 : ℝ) * r ^ 3 * μ ^ 2 * (r * μ * Dw) := by ring
      _ = (4 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw - (1 / 3 : ℝ) * r ^ 3 * μ ^ 2 * ((9 / 7 : ℝ) * Aw) := by rw [hrD]
      _ = (1 / 7 : ℝ) * r ^ 3 * μ ^ 2 * Aw := by ring
  rw [hEu_eq, hE_ws] at hE_le
  have ha_le : a₀ ≤ r ^ 3 * μ ^ 2 * Aw := by linarith
  have hsq_ineq : a₀ ^ 2 ≤ (r ^ 3 * μ ^ 2 * Aw) ^ 2 := pow_le_pow_left₀ ha0_pos.le ha_le 2
  have hrhs_alg : (r ^ 3 * μ ^ 2 * Aw) ^ 2 * Dw ^ 6 =
      (9 / 7 : ℝ) ^ 6 * (7 / 2 : ℝ) * Aw ^ 7 * Bw := by
    have hr_eq : r ^ 6 * μ ^ 6 * Dw ^ 6 = ((9 / 7 : ℝ) * Aw) ^ 6 := by
      have h1 : r * μ * Dw = (9 / 7 : ℝ) * Aw := by dsimp only [r]; field_simp [hμ_pos.ne', hDw_pos.ne']
      calc r ^ 6 * μ ^ 6 * Dw ^ 6 = (r * μ * Dw) ^ 6 := by ring
        _ = ((9 / 7 : ℝ) * Aw) ^ 6 := by rw [h1]
    have hμ_inv : μ ^ 2 * Bw = (2 / 7 : ℝ) * Aw := by rw [hμ2]; field_simp [hBw_pos.ne']
    have hstep : (r ^ 3 * μ ^ 2 * Aw) ^ 2 * Dw ^ 6 * ((2 / 7 : ℝ) * Aw) =
        (r ^ 6 * μ ^ 6 * Dw ^ 6) * Aw ^ 2 * Bw := by
      calc
        (r ^ 3 * μ ^ 2 * Aw) ^ 2 * Dw ^ 6 * ((2 / 7 : ℝ) * Aw)
          = (r ^ 3 * μ ^ 2 * Aw) ^ 2 * Dw ^ 6 * (μ ^ 2 * Bw) := by rw [← hμ_inv]
        _ = (r ^ 6 * μ ^ 6 * Dw ^ 6) * Aw ^ 2 * Bw := by ring
    rw [hr_eq] at hstep
    have h27 : (2 / 7 : ℝ) * Aw ≠ 0 := by positivity
    apply mul_right_cancel₀ h27
    linarith [show ((9 / 7 : ℝ) * Aw) ^ 6 * Aw ^ 2 * Bw =
      (9 / 7 : ℝ) ^ 6 * (7 / 2 : ℝ) * Aw ^ 7 * Bw * ((2 / 7 : ℝ) * Aw) by ring]
  have hD6_le : Dw ^ 6 ≤ (d₀ * (Aw / a₀) ^ ((7 : ℝ) / 6) * (Bw / b₀) ^ ((1 : ℝ) / 6)) ^ 6 := by
    have hA6 : ((Aw / a₀) ^ ((7 : ℝ) / 6)) ^ 6 = (Aw / a₀) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hB6 : ((Bw / b₀) ^ ((1 : ℝ) / 6)) ^ 6 = Bw / b₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hr6 : (d₀ * (Aw / a₀) ^ ((7 : ℝ) / 6) * (Bw / b₀) ^ ((1 : ℝ) / 6)) ^ 6 =
        d₀ ^ 6 * (Aw / a₀) ^ 7 * (Bw / b₀) := by
      rw [mul_pow, mul_pow, hA6, hB6]
    rw [hr6]
    have hm := mul_le_mul_of_nonneg_right hsq_ineq (pow_nonneg hDw_pos.le 6)
    rw [hrhs_alg] at hm
    have hgoal_eq : d₀ ^ 6 * (Aw / a₀) ^ 7 * (Bw / b₀) * a₀ ^ 2 =
        (9 / 7 : ℝ) ^ 6 * (7 / 2 : ℝ) * Aw ^ 7 * Bw := by
      have hd' : d₀ = 9 * a₀ / 7 := hd0_eq
      have hb' : b₀ = 2 * a₀ / 7 := hb0_eq
      rw [hd', hb']
      field_simp [ha0_pos.ne']
    have hmul_le : Dw ^ 6 * a₀ ^ 2 ≤ d₀ ^ 6 * (Aw / a₀) ^ 7 * (Bw / b₀) * a₀ ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul_le (sq_pos_of_pos ha0_pos)
  by_contra hgt
  push Not at hgt
  have := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ d₀ * (Aw / a₀) ^ ((7 : ℝ) / 6) * (Bw / b₀) ^ ((1 : ℝ) / 6)) (by decide : 6 ≠ 0)
  linarith

lemma xx_pos_of_equal_l2 {u v : X3 → ℝ}
    (hu_good : GoodRho (rhoFun u)) (hv_good : GoodRho (rhoFun v))
    (hu2_int : Integrable (fun x => (u x) ^ 2) volume)
    (hv2_int : Integrable (fun x => (v x) ^ 2) volume)
    (hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x) (hv_nn : ∀ᵐ x ∂volume, 0 ≤ v x)
    (hAv_eq : (∫ x, (v x) ^ 2) = ∫ x, (u x) ^ 2)
    (hne_uv : ¬ (u =ᵐ[volume] v)) :
    let dd : X3 → ℝ := fun x => rhoFun u x - rhoFun v x
    0 < DFun (fun x => max (dd x) 0) (fun x => max (-dd x) 0) := by
  intro dd
  let dpos : X3 → ℝ := fun x => max (dd x) 0
  let dneg : X3 → ℝ := fun x => max (-dd x) 0
  have hsum_good : GoodRho (fun x => rhoFun u x + rhoFun v x) := goodRho_add hu_good hv_good
  have hdd_meas : AEStronglyMeasurable dd volume := hu_good.1.sub hv_good.1
  have hdpos_good : GoodRho dpos :=
    goodRho_mono hsum_good (aesm_max hdd_meas aestronglyMeasurable_const) (fun x => by
      set r1 := rhoFun u x; set r2 := rhoFun v x
      have h1 : 0 ≤ r1 := Real.rpow_nonneg (abs_nonneg _) _
      have h2 : 0 ≤ r2 := Real.rpow_nonneg (abs_nonneg _) _
      change |max (r1 - r2) 0| ≤ |r1 + r2|
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (add_nonneg h1 h2)]
      exact max_le (by linarith) (by linarith))
  have hdneg_good : GoodRho dneg :=
    goodRho_mono hsum_good (aesm_max hdd_meas.neg aestronglyMeasurable_const) (fun x => by
      set r1 := rhoFun u x; set r2 := rhoFun v x
      have h1 : 0 ≤ r1 := Real.rpow_nonneg (abs_nonneg _) _
      have h2 : 0 ≤ r2 := Real.rpow_nonneg (abs_nonneg _) _
      change |max (-(r1 - r2)) 0| ≤ |r1 + r2|
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (add_nonneg h1 h2)]
      exact max_le (by linarith) (by linarith))
  have hpos_uv : 0 < volume {x : X3 | 0 < dpos x} := by
    by_contra hle
    have h0 : volume {x : X3 | 0 < dpos x} = 0 := le_antisymm (not_lt.mp hle) zero_le
    have hae : ∀ᵐ x ∂volume, ¬ (0 < dpos x) := ae_iff.mpr (by simpa using h0)
    have hle_ae : ∀ᵐ x ∂volume, (u x) ^ 2 ≤ (v x) ^ 2 := by
      filter_upwards [hu_nn, hv_nn, hae] with x hun hvn hx
      have hdd_le : dd x ≤ 0 := le_trans (le_max_left _ _) (not_lt.mp hx)
      have hru : rhoFun u x ≤ rhoFun v x := by dsimp only [dd] at hdd_le; linarith
      dsimp only [rhoFun] at hru
      rw [abs_of_nonneg hun, abs_of_nonneg hvn] at hru
      have huv : u x ≤ v x := by
        by_contra hgt; push Not at hgt
        have := Real.rpow_lt_rpow hvn hgt (by norm_num : (0 : ℝ) < 3 / 2)
        linarith
      exact pow_le_pow_left₀ hun huv 2
    have hdiff0 : ∫ x, ((v x) ^ 2 - (u x) ^ 2) = 0 := by
      rw [integral_sub hv2_int hu2_int, hAv_eq, sub_self]
    have hsub_ae := (integral_eq_zero_iff_of_nonneg_ae
      (hle_ae.mono fun x h => sub_nonneg.mpr h) (hv2_int.sub hu2_int)).mp hdiff0
    apply hne_uv
    filter_upwards [hu_nn, hv_nn, hsub_ae] with x hun hvn hx
    have hsq : (v x) ^ 2 = (u x) ^ 2 := sub_eq_zero.mp hx
    nlinarith
  have hpos_vu : 0 < volume {y : X3 | 0 < dneg y} := by
    by_contra hle
    have h0 : volume {y : X3 | 0 < dneg y} = 0 := le_antisymm (not_lt.mp hle) zero_le
    have hae : ∀ᵐ y ∂volume, ¬ (0 < dneg y) := ae_iff.mpr (by simpa using h0)
    have hle_ae : ∀ᵐ y ∂volume, (v y) ^ 2 ≤ (u y) ^ 2 := by
      filter_upwards [hu_nn, hv_nn, hae] with y hun hvn hy
      have hdd_ge : 0 ≤ dd y := by
        have : -dd y ≤ 0 := le_trans (le_max_left _ _) (not_lt.mp hy)
        linarith
      have hrv : rhoFun v y ≤ rhoFun u y := by dsimp only [dd] at hdd_ge; linarith
      dsimp only [rhoFun] at hrv
      rw [abs_of_nonneg hun, abs_of_nonneg hvn] at hrv
      have hvu : v y ≤ u y := by
        by_contra hgt; push Not at hgt
        have := Real.rpow_lt_rpow hun hgt (by norm_num : (0 : ℝ) < 3 / 2)
        linarith
      exact pow_le_pow_left₀ hvn hvu 2
    have hdiff0 : ∫ y, ((u y) ^ 2 - (v y) ^ 2) = 0 := by
      rw [integral_sub hu2_int hv2_int, hAv_eq, sub_self]
    have hsub_ae := (integral_eq_zero_iff_of_nonneg_ae
      (hle_ae.mono fun y h => sub_nonneg.mpr h) (hu2_int.sub hv2_int)).mp hdiff0
    apply hne_uv
    filter_upwards [hu_nn, hv_nn, hsub_ae] with y hun hvn hy
    have hsq : (u y) ^ 2 = (v y) ^ 2 := sub_eq_zero.mp hy
    nlinarith
  exact DFun_pos_of_pos_meas hdpos_good hdneg_good
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hpos_uv hpos_vu

lemma bilinear_identities {u v : X3 → ℝ}
    (hu_good : GoodRho (rhoFun u)) (hv_good : GoodRho (rhoFun v))
    (hDv_eq : DFun (rhoFun v) (rhoFun v) = DFun (rhoFun u) (rhoFun u)) :
    let d₀ := DFun (rhoFun u) (rhoFun u)
    let dd : X3 → ℝ := fun x => rhoFun u x - rhoFun v x
    let XX := DFun (fun x => max (dd x) 0) (fun x => max (-dd x) 0)
    let rp : X3 → ℝ := fun x => max (rhoFun u x) (rhoFun v x)
    let rm : X3 → ℝ := fun x => min (rhoFun u x) (rhoFun v x)
    DFun rp rp = d₀ + DFun (fun x => |dd x|) (fun x => rhoFun u x + rhoFun v x) / 2 + XX ∧
    DFun rm rm = d₀ - DFun (fun x => |dd x|) (fun x => rhoFun u x + rhoFun v x) / 2 + XX := by
  intro d₀ dd XX rp rm
  let dpos : X3 → ℝ := fun x => max (dd x) 0
  let dneg : X3 → ℝ := fun x => max (-dd x) 0
  have hsum_good : GoodRho (fun x => rhoFun u x + rhoFun v x) := goodRho_add hu_good hv_good
  have hdd_meas : AEStronglyMeasurable dd volume := hu_good.1.sub hv_good.1
  have hdpos_good : GoodRho dpos :=
    goodRho_mono hsum_good (aesm_max hdd_meas aestronglyMeasurable_const) (fun x => by
      set r1 := rhoFun u x; set r2 := rhoFun v x
      have h1 : 0 ≤ r1 := Real.rpow_nonneg (abs_nonneg _) _
      have h2 : 0 ≤ r2 := Real.rpow_nonneg (abs_nonneg _) _
      change |max (r1 - r2) 0| ≤ |r1 + r2|
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (add_nonneg h1 h2)]
      exact max_le (by linarith) (by linarith))
  have hdneg_good : GoodRho dneg :=
    goodRho_mono hsum_good (aesm_max hdd_meas.neg aestronglyMeasurable_const) (fun x => by
      set r1 := rhoFun u x; set r2 := rhoFun v x
      have h1 : 0 ≤ r1 := Real.rpow_nonneg (abs_nonneg _) _
      have h2 : 0 ≤ r2 := Real.rpow_nonneg (abs_nonneg _) _
      change |max (-(r1 - r2)) 0| ≤ |r1 + r2|
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (add_nonneg h1 h2)]
      exact max_le (by linarith) (by linarith))
  have hrm_good : GoodRho rm :=
    goodRho_mono hsum_good (aesm_min hu_good.1 hv_good.1) (fun x => by
      set r1 := rhoFun u x; set r2 := rhoFun v x
      have h1 : 0 ≤ r1 := Real.rpow_nonneg (abs_nonneg _) _
      have h2 : 0 ≤ r2 := Real.rpow_nonneg (abs_nonneg _) _
      change |min r1 r2| ≤ |r1 + r2|
      rw [abs_of_nonneg (le_min h1 h2), abs_of_nonneg (add_nonneg h1 h2)]
      exact le_trans (min_le_left _ _) (by linarith))
  have hpt_dd : ∀ x, dpos x - dneg x = dd x := fun x => by
    dsimp only [dpos, dneg]
    rcases le_total (dd x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hpt_abs : ∀ x, dpos x + dneg x = |dd x| := fun x => by
    dsimp only [dpos, dneg]
    rcases le_total (dd x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  have hrp_eq1 : rp = fun x => rhoFun u x + dneg x := by
    ext x; dsimp only [rp, dneg, dd]
    rcases le_total (rhoFun u x) (rhoFun v x) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hrp_eq2 : rp = fun x => rhoFun v x + dpos x := by
    ext x; dsimp only [rp, dpos, dd]
    rcases le_total (rhoFun u x) (rhoFun v x) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  have hrm_eq1 : rm = fun x => rhoFun u x - dpos x := by
    ext x; dsimp only [rm, dpos, dd]
    rcases le_total (rhoFun u x) (rhoFun v x) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hrm_eq2 : rm = fun x => rhoFun v x - dneg x := by
    ext x; dsimp only [rm, dneg, dd]
    rcases le_total (rhoFun u x) (rhoFun v x) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hDdpos : DFun dpos dpos = DFun (rhoFun u) dpos - DFun (rhoFun v) dpos + XX := by
    have hfun : dpos = fun x => (rhoFun u x - rhoFun v x) + dneg x := by
      ext x; linarith [hpt_dd x]
    conv_lhs => arg 1; rw [hfun]
    have hsub_g : GoodRho (fun x => rhoFun u x - rhoFun v x) :=
      goodRho_mono hsum_good hdd_meas (fun x => by
        set r1 := rhoFun u x; set r2 := rhoFun v x
        have h1 : 0 ≤ r1 := Real.rpow_nonneg (abs_nonneg _) _
        have h2 : 0 ≤ r2 := Real.rpow_nonneg (abs_nonneg _) _
        change |r1 - r2| ≤ |r1 + r2|
        rw [abs_of_nonneg (add_nonneg h1 h2), abs_le]; constructor <;> linarith)
    rw [DFun_add_left hsub_g hdneg_good hdpos_good,
      DFun_sub_left hu_good hv_good hdpos_good,
      DFun_symm hdneg_good hdpos_good]
  have hDdneg : DFun dneg dneg = DFun (rhoFun v) dneg - DFun (rhoFun u) dneg + XX := by
    have hfun : dneg = fun x => (rhoFun v x - rhoFun u x) + dpos x := by
      ext x; linarith [hpt_dd x]
    conv_lhs => arg 1; rw [hfun]
    have hsub_g : GoodRho (fun x => rhoFun v x - rhoFun u x) :=
      goodRho_mono hsum_good (hv_good.1.sub hu_good.1) (fun x => by
        set r1 := rhoFun u x; set r2 := rhoFun v x
        have h1 : 0 ≤ r1 := Real.rpow_nonneg (abs_nonneg _) _
        have h2 : 0 ≤ r2 := Real.rpow_nonneg (abs_nonneg _) _
        change |r2 - r1| ≤ |r1 + r2|
        rw [abs_of_nonneg (add_nonneg h1 h2), abs_le]; constructor <;> linarith)
    rw [DFun_add_left hsub_g hdpos_good hdneg_good,
      DFun_sub_left hv_good hu_good hdneg_good]
  have hDabs_sum : DFun (fun x => |dd x|) (fun x => rhoFun u x + rhoFun v x) =
      DFun (rhoFun u) dpos + DFun (rhoFun u) dneg +
      DFun (rhoFun v) dpos + DFun (rhoFun v) dneg := by
    have hfun : (fun x => |dd x|) = fun x => dpos x + dneg x := funext (fun x => (hpt_abs x).symm)
    rw [hfun, DFun_add_left hdpos_good hdneg_good hsum_good,
      DFun_add_right hdpos_good hu_good hv_good,
      DFun_add_right hdneg_good hu_good hv_good,
      DFun_symm hdpos_good hu_good, DFun_symm hdpos_good hv_good,
      DFun_symm hdneg_good hu_good, DFun_symm hdneg_good hv_good]
    ring
  have hDrp_exp : DFun rp rp =
      d₀ + DFun (fun x => |dd x|) (fun x => rhoFun u x + rhoFun v x) / 2 + XX := by
    have h1 : DFun rp rp = d₀ + 2 * DFun (rhoFun u) dneg + DFun dneg dneg := by
      rw [hrp_eq1, DFun_add_left hu_good hdneg_good (goodRho_add hu_good hdneg_good),
        DFun_add_right hu_good hu_good hdneg_good,
        DFun_add_right hdneg_good hu_good hdneg_good,
        DFun_symm hdneg_good hu_good]
      ring
    have h2 : DFun rp rp = d₀ + 2 * DFun (rhoFun v) dpos + DFun dpos dpos := by
      rw [hrp_eq2, DFun_add_left hv_good hdpos_good (goodRho_add hv_good hdpos_good),
        DFun_add_right hv_good hv_good hdpos_good,
        DFun_add_right hdpos_good hv_good hdpos_good,
        DFun_symm hdpos_good hv_good, hDv_eq]
      ring
    linarith [h1, h2, hDdpos, hDdneg, hDabs_sum]
  have hDrm_exp : DFun rm rm =
      d₀ - DFun (fun x => |dd x|) (fun x => rhoFun u x + rhoFun v x) / 2 + XX := by
    have h1 : DFun rm rm = d₀ - 2 * DFun (rhoFun u) dpos + DFun dpos dpos := by
      have hg1 : GoodRho (fun x => rhoFun u x - dpos x) := by rw [← hrm_eq1]; exact hrm_good
      rw [hrm_eq1, DFun_sub_left hu_good hdpos_good hg1,
        DFun_sub_right hu_good hu_good hdpos_good,
        DFun_sub_right hdpos_good hu_good hdpos_good,
        DFun_symm hdpos_good hu_good]
      ring
    have h2 : DFun rm rm = d₀ - 2 * DFun (rhoFun v) dneg + DFun dneg dneg := by
      have hg2 : GoodRho (fun x => rhoFun v x - dneg x) := by rw [← hrm_eq2]; exact hrm_good
      rw [hrm_eq2, DFun_sub_left hv_good hdneg_good hg2,
        DFun_sub_right hv_good hv_good hdneg_good,
        DFun_sub_right hdneg_good hv_good hdneg_good,
        DFun_symm hdneg_good hv_good, hDv_eq]
      ring
    linarith [h1, h2, hDdpos, hDdneg, hDabs_sum]
  exact ⟨hDrp_exp, hDrm_exp⟩

lemma T_identity {u v : X3 → ℝ}
    (hu_good : GoodRho (rhoFun u)) (hv_good : GoodRho (rhoFun v))
    (hu2_int : Integrable (fun x => (u x) ^ 2) volume)
    (hv2_int : Integrable (fun x => (v x) ^ 2) volume)
    (hu4_int : Integrable (fun x => (u x) ^ 4) volume)
    (hv4_int : Integrable (fun x => (v x) ^ 4) volume)
    (hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x) (hv_nn : ∀ᵐ x ∂volume, 0 ≤ v x)
    (ha0_pos : 0 < ∫ x, (u x) ^ 2)
    (hb0_eq : (∫ x, (u x) ^ 4) = 2 * (∫ x, (u x) ^ 2) / 7)
    (hd0_eq : DFun (rhoFun u) (rhoFun u) = 9 * (∫ x, (u x) ^ 2) / 7) :
    let a₀ : ℝ := ∫ x : X3, (u x) ^ 2
    let b₀ : ℝ := ∫ x : X3, (u x) ^ 4
    let d₀ := DFun (rhoFun u) (rhoFun u)
    let a := (∫ x : X3, |(u x) ^ 2 - (v x) ^ 2|) / (2 * a₀)
    let b := (∫ x : X3, |(u x) ^ 4 - (v x) ^ 4|) / (2 * b₀)
    let t := (7 * a + b) / 8
    let dd : X3 → ℝ := fun x => rhoFun u x - rhoFun v x
    let H : ℝ → ℝ := fun s => 3 / 4 * s ^ ((4 : ℝ) / 3) + 3 / 8 * s ^ ((8 : ℝ) / 3)
    (∫ x : X3, if dd x = 0 then 0 else |dd x| * (IFun (rhoFun u) x + IFun (rhoFun v) x -
        2 * (H (rhoFun u x) - H (rhoFun v x)) / dd x)) =
      DFun (fun x => |dd x|) (fun x => rhoFun u x + rhoFun v x) - (8 / 3 : ℝ) * t * d₀ := by
  intro a₀ b₀ d₀ a b t dd H
  have hb0_pos : 0 < b₀ := by linarith
  have hsum_good : GoodRho (fun x => rhoFun u x + rhoFun v x) := goodRho_add hu_good hv_good
  have hdd_meas : AEStronglyMeasurable dd volume := hu_good.1.sub hv_good.1
  have habsdd_good : GoodRho (fun x => |dd x|) :=
    goodRho_mono hsum_good (aesm_abs hdd_meas) (fun x => by
      set r1 := rhoFun u x; set r2 := rhoFun v x
      have h1 : 0 ≤ r1 := Real.rpow_nonneg (abs_nonneg _) _
      have h2 : 0 ≤ r2 := Real.rpow_nonneg (abs_nonneg _) _
      change |(|r1 - r2|)| ≤ |r1 + r2|
      rw [abs_abs, abs_of_nonneg (add_nonneg h1 h2), abs_le]
      constructor <;> linarith)
  have hH_rho : ∀ (f : X3 → ℝ) (x : X3),
      H (rhoFun f x) = (3 / 4 : ℝ) * (f x) ^ 2 + (3 / 8 : ℝ) * (f x) ^ 4 := by
    intro f x
    dsimp only [H, rhoFun]
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    have h2 : |f x| ^ ((3 : ℝ) / 2 * ((4 : ℝ) / 3)) = (f x) ^ 2 := by
      rw [show (3 : ℝ) / 2 * ((4 : ℝ) / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    have h4 : |f x| ^ ((3 : ℝ) / 2 * ((8 : ℝ) / 3)) = (f x) ^ 4 := by
      rw [show (3 : ℝ) / 2 * ((8 : ℝ) / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [h2, h4]
  have hT_ae : (fun x => if dd x = 0 then 0 else |dd x| * (IFun (rhoFun u) x +
      IFun (rhoFun v) x - 2 * (H (rhoFun u x) - H (rhoFun v x)) / dd x)) =ᵐ[volume]
      fun x => (IFun (rhoFun u) x * |dd x| + IFun (rhoFun v) x * |dd x|) -
        ((3 / 2 : ℝ) * |(u x) ^ 2 - (v x) ^ 2| + (3 / 4 : ℝ) * |(u x) ^ 4 - (v x) ^ 4|) := by
    filter_upwards [hu_nn, hv_nn] with x hun hvn
    rw [hH_rho u x, hH_rho v x]
    by_cases hdd0 : dd x = 0
    · rw [if_pos hdd0, hdd0, abs_zero, mul_zero, mul_zero, add_zero]
      have hreq : rhoFun u x = rhoFun v x := sub_eq_zero.mp hdd0
      dsimp only [rhoFun] at hreq
      rw [abs_of_nonneg hun, abs_of_nonneg hvn] at hreq
      have huv : u x = v x := by
        rcases lt_trichotomy (u x) (v x) with h | h | h
        · exfalso; linarith [Real.rpow_lt_rpow hun h (by norm_num : (0 : ℝ) < 3 / 2)]
        · exact h
        · exfalso; linarith [Real.rpow_lt_rpow hvn h (by norm_num : (0 : ℝ) < 3 / 2)]
      simp [huv]
    · rw [if_neg hdd0]
      rcases lt_or_gt_of_ne hdd0 with hlt | hgt
      · have huv : u x < v x := by
          by_contra hge; push Not at hge
          have h1 := Real.rpow_le_rpow hvn hge (by norm_num : (0 : ℝ) ≤ 3 / 2)
          dsimp only [dd, rhoFun] at hlt
          rw [abs_of_nonneg hun, abs_of_nonneg hvn] at hlt
          linarith
        have h2le : (u x) ^ 2 ≤ (v x) ^ 2 := pow_le_pow_left₀ hun huv.le 2
        have h4le : (u x) ^ 4 ≤ (v x) ^ 4 := pow_le_pow_left₀ hun huv.le 4
        rw [abs_of_neg hlt, abs_of_nonpos (sub_nonpos.mpr h2le), abs_of_nonpos (sub_nonpos.mpr h4le)]
        field_simp [hdd0]
        ring
      · have hvu : v x < u x := by
          by_contra hge; push Not at hge
          have h1 := Real.rpow_le_rpow hun hge (by norm_num : (0 : ℝ) ≤ 3 / 2)
          dsimp only [dd, rhoFun] at hgt
          rw [abs_of_nonneg hun, abs_of_nonneg hvn] at hgt
          linarith
        have h2le : (v x) ^ 2 ≤ (u x) ^ 2 := pow_le_pow_left₀ hvn hvu.le 2
        have h4le : (v x) ^ 4 ≤ (u x) ^ 4 := pow_le_pow_left₀ hvn hvu.le 4
        rw [abs_of_pos hgt, abs_of_nonneg (sub_nonneg.mpr h2le), abs_of_nonneg (sub_nonneg.mpr h4le)]
        field_simp [hdd0]
        ring
  have hi_Iu : Integrable (fun x => IFun (rhoFun u) x * |dd x|) volume :=
    integrable_IFun_mul habsdd_good hu_good
  have hi_Iv : Integrable (fun x => IFun (rhoFun v) x * |dd x|) volume :=
    integrable_IFun_mul habsdd_good hv_good
  have hi_2 : Integrable (fun x => (3 / 2 : ℝ) * |(u x) ^ 2 - (v x) ^ 2|) volume :=
    ((hu2_int.sub hv2_int).abs).const_mul (3 / 2 : ℝ)
  have hi_4 : Integrable (fun x => (3 / 4 : ℝ) * |(u x) ^ 4 - (v x) ^ 4|) volume :=
    ((hu4_int.sub hv4_int).abs).const_mul (3 / 4 : ℝ)
  have hi_l : Integrable (fun x => IFun (rhoFun u) x * |dd x| + IFun (rhoFun v) x * |dd x|) volume :=
    hi_Iu.add hi_Iv
  have hi_r : Integrable (fun x => (3 / 2 : ℝ) * |(u x) ^ 2 - (v x) ^ 2| + (3 / 4 : ℝ) * |(u x) ^ 4 - (v x) ^ 4|) volume :=
    hi_2.add hi_4
  rw [integral_congr_ae hT_ae, integral_sub hi_l hi_r,
    integral_add hi_Iu hi_Iv, integral_add hi_2 hi_4,
    integral_const_mul, integral_const_mul]
  have hDadd : DFun (fun x => |dd x|) (fun x => rhoFun u x + rhoFun v x) =
      (∫ x, IFun (rhoFun u) x * |dd x|) + (∫ x, IFun (rhoFun v) x * |dd x|) :=
    DFun_add_right habsdd_good hu_good hv_good
  have ha_int : (∫ x, |(u x) ^ 2 - (v x) ^ 2|) = 2 * a₀ * a := by
    have ha0' : a₀ ≠ 0 := ha0_pos.ne'
    dsimp only [a]; field_simp [ha0']
  have hb_int : (∫ x, |(u x) ^ 4 - (v x) ^ 4|) = 2 * b₀ * b := by
    dsimp only [b]; field_simp [hb0_pos.ne']
  rw [hDadd, ha_int, hb_int]
  dsimp only [t]
  have hb' : b₀ = 2 * a₀ / 7 := hb0_eq
  have hd' : d₀ = 9 * a₀ / 7 := hd0_eq
  rw [hb', hd']
  ring

lemma tf126_main (u v : X3 → ℝ) (hu : Ground 4 u) (hv : Ground 4 v)
    (hne_uv : ¬ (u =ᵐ[volume] v)) :
    let a₀ : ℝ := ∫ x : X3, (u x) ^ 2
    let b₀ : ℝ := ∫ x : X3, (u x) ^ 4
    let d₀ := DFun (rhoFun u) (rhoFun u)
    let a := (∫ x : X3, |(u x) ^ 2 - (v x) ^ 2|) / (2 * a₀)
    let b := (∫ x : X3, |(u x) ^ 4 - (v x) ^ 4|) / (2 * b₀)
    let t := (7 * a + b) / 8
    let dd : X3 → ℝ := fun x => rhoFun u x - rhoFun v x
    let XX := DFun (fun x => max (dd x) 0) (fun x => max (-dd x) 0)
    let H : ℝ → ℝ := fun s => 3 / 4 * s ^ ((4 : ℝ) / 3) + 3 / 8 * s ^ ((8 : ℝ) / 3)
    let T : ℝ := ∫ x : X3,
      if dd x = 0 then 0 else |dd x| * (IFun (rhoFun u) x + IFun (rhoFun v) x -
        2 * (H (rhoFun u x) - H (rhoFun v x)) / dd x)
    let pp := (1 + a) ^ ((7 : ℝ) / 6) * (1 + b) ^ ((1 : ℝ) / 6)
    let pm := (1 - a) ^ ((7 : ℝ) / 6) * (1 - b) ^ ((1 : ℝ) / 6)
    let up := pp - 1 - (4 / 3) * t
    let um := pm - 1 + (4 / 3) * t
    let rp : X3 → ℝ := fun x => max (rhoFun u x) (rhoFun v x)
    let rm : X3 → ℝ := fun x => min (rhoFun u x) (rhoFun v x)
    0 < XX ∧ a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1 ∧
      DFun rp rp ≤ d₀ * pp ∧ DFun rm rm ≤ d₀ * pm ∧
      XX + T / 2 ≤ d₀ * up ∧ XX - T / 2 ≤ d₀ * um ∧ 2 * XX ≤ d₀ * (pp + pm - 2) ∧
      2 < pp + pm ∧
      pp ≤ (1 + t) ^ ((4 : ℝ) / 3) ∧ pm ≤ (1 - t) ^ ((4 : ℝ) / 3) ∧
      (pp = (1 + t) ^ ((4 : ℝ) / 3) ↔ a = b) ∧ (pm = (1 - t) ^ ((4 : ℝ) / 3) ↔ a = b) := by
  intro a₀ b₀ d₀ a b t dd XX H T pp pm up um rp rm
  have hu_lp2 := hu.1.1.1
  have hu_lp4 := hu.1.1.2.1
  have hu_nz := hu.1.1.2.2.1
  have hu_nn := hu.1.2.1
  have hu_cen := hu.2.1
  have hv_lp2 := hv.1.1.1
  have hv_lp4 := hv.1.1.2.1
  have hv_nz := hv.1.1.2.2.1
  have hv_nn := hv.1.2.1
  have hv_cen := hv.2.1
  have hu_good : GoodRho (rhoFun u) := goodRho_rho_of_memLp hu_lp2 hu_lp4
  have hv_good : GoodRho (rhoFun v) := goodRho_rho_of_memLp hv_lp2 hv_lp4
  have hu2_int : Integrable (fun x => (u x) ^ 2) volume := integrable_sq_of_memLp2 hu_lp2
  have hv2_int : Integrable (fun x => (v x) ^ 2) volume := integrable_sq_of_memLp2 hv_lp2
  have hu4_int : Integrable (fun x => (u x) ^ 4) volume := integrable_pow4_of_memLp4 hu_lp4
  have hv4_int : Integrable (fun x => (v x) ^ 4) volume := integrable_pow4_of_memLp4 hv_lp4
  obtain ⟨ha0_pos, hb0_eq, hd0_eq, hEu_eq⟩ := ground_ids hu.1
  obtain ⟨_, hBv_eq, hDv_eq, hEv_eq⟩ := ground_ids hv.1
  have hE_eq : EFun 4 u = EFun 4 v :=
    le_antisymm (hu.2.2 v hv.1.1) (hv.2.2 u hu.1.1)
  have hAv_eq : (∫ x, (v x) ^ 2) = a₀ := by linarith
  have hBv_eq' : (∫ x, (v x) ^ 4) = b₀ := by linarith
  have hDv_eq' : DFun (rhoFun v) (rhoFun v) = d₀ := by linarith
  have hb0_pos : 0 < b₀ := by linarith
  have hd0_pos : 0 < d₀ := by linarith
  have hXX_pos : 0 < XX :=
    xx_pos_of_equal_l2 hu_good hv_good hu2_int hv2_int hu_nn hv_nn hAv_eq hne_uv
  let wp : X3 → ℝ := fun x => max (u x) (v x)
  let wm : X3 → ℝ := fun x => min (u x) (v x)
  obtain ⟨ru, cu, hru_pos, hcu_pos, hball_u⟩ := exists_ball_pos_of_centered hu_nn hu_nz hu_cen
  obtain ⟨rv, cv, hrv_pos, hcv_pos, hball_v⟩ := exists_ball_pos_of_centered hv_nn hv_nz hv_cen
  set r0 : ℝ := min ru rv
  set c0 : ℝ := min cu cv
  have hr0_pos : 0 < r0 := lt_min hru_pos hrv_pos
  have hc0_pos : 0 < c0 := lt_min hcu_pos hcv_pos
  have hball_both : ∀ᵐ x ∂volume, ‖x‖ < r0 → c0 ≤ wm x := by
    filter_upwards [hball_u, hball_v] with x hbu hbv hx
    exact le_min (le_trans (min_le_left _ _) (hbu (lt_of_lt_of_le hx (min_le_left _ _))))
      (le_trans (min_le_right _ _) (hbv (lt_of_lt_of_le hx (min_le_right _ _))))
  have hwm_nz : ¬ (wm =ᵐ[volume] fun _ => 0) := by
    intro h0
    have hball_vol : 0 < volume (Metric.ball (0 : X3) r0) :=
      Metric.measure_ball_pos volume 0 hr0_pos
    have hae_false : ∀ᵐ x ∂volume, x ∉ Metric.ball (0 : X3) r0 := by
      filter_upwards [hball_both, h0] with x hb hwm0 hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have := hb hx
      linarith
    have hvol0 : volume (Metric.ball (0 : X3) r0) = 0 := by
      have h := ae_iff.mp hae_false
      simp only [Classical.not_not] at h
      exact h
    exact hball_vol.ne' hvol0
  have ha_pos : 0 < a := by
    dsimp only [a]
    refine div_pos ?_ (by positivity)
    have hint_ab : Integrable (fun x => |(u x) ^ 2 - (v x) ^ 2|) volume := (hu2_int.sub hv2_int).abs
    have hge : 0 ≤ ∫ x, |(u x) ^ 2 - (v x) ^ 2| := integral_nonneg (fun _ => abs_nonneg _)
    by_contra hle
    have h0 : ∫ x, |(u x) ^ 2 - (v x) ^ 2| = 0 := le_antisymm (not_lt.mp hle) hge
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint_ab).mp h0
    apply hne_uv
    filter_upwards [hu_nn, hv_nn, hae0] with x hun hvn hx
    have hsq : (u x) ^ 2 = (v x) ^ 2 := sub_eq_zero.mp (abs_eq_zero.mp hx)
    nlinarith only [hun, hvn, hsq]
  have hb_pos : 0 < b := by
    dsimp only [b]
    refine div_pos ?_ (by positivity)
    have hint_ab : Integrable (fun x => |(u x) ^ 4 - (v x) ^ 4|) volume := (hu4_int.sub hv4_int).abs
    have hge : 0 ≤ ∫ x, |(u x) ^ 4 - (v x) ^ 4| := integral_nonneg (fun _ => abs_nonneg _)
    by_contra hle
    have h0 : ∫ x, |(u x) ^ 4 - (v x) ^ 4| = 0 := le_antisymm (not_lt.mp hle) hge
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint_ab).mp h0
    apply hne_uv
    filter_upwards [hu_nn, hv_nn, hae0] with x hun hvn hx
    have h4 : (u x) ^ 4 = (v x) ^ 4 := sub_eq_zero.mp (abs_eq_zero.mp hx)
    have hsq : (u x) ^ 2 = (v x) ^ 2 := by nlinarith only [h4, sq_nonneg (u x), sq_nonneg (v x)]
    nlinarith only [hun, hvn, hsq]
  have hwp_bound : ∀ x, ‖wp x‖ ≤ ‖(|u x| + |v x|)‖ := fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (u x)) (abs_nonneg (v x)))]
    dsimp only [wp]
    rcases le_total (u x) (v x) with h | h
    · rw [max_eq_right h]; linarith only [abs_nonneg (u x)]
    · rw [max_eq_left h]; linarith only [abs_nonneg (v x)]
  have hwm_bound : ∀ x, ‖wm x‖ ≤ ‖(|u x| + |v x|)‖ := fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (u x)) (abs_nonneg (v x)))]
    dsimp only [wm]
    rcases le_total (u x) (v x) with h | h
    · rw [min_eq_left h]; linarith only [abs_nonneg (v x)]
    · rw [min_eq_right h]; linarith only [abs_nonneg (u x)]
  have hwp_lp2 : MemLp wp 2 volume :=
    (hu_lp2.abs.add hv_lp2.abs).mono (aesm_max hu_lp2.aestronglyMeasurable hv_lp2.aestronglyMeasurable)
      (Filter.Eventually.of_forall hwp_bound)
  have hwp_lp4 : MemLp wp (ENNReal.ofReal 4) volume :=
    (hu_lp4.abs.add hv_lp4.abs).mono (aesm_max hu_lp4.aestronglyMeasurable hv_lp4.aestronglyMeasurable)
      (Filter.Eventually.of_forall hwp_bound)
  have hwm_lp2 : MemLp wm 2 volume :=
    (hu_lp2.abs.add hv_lp2.abs).mono (aesm_min hu_lp2.aestronglyMeasurable hv_lp2.aestronglyMeasurable)
      (Filter.Eventually.of_forall hwm_bound)
  have hwm_lp4 : MemLp wm (ENNReal.ofReal 4) volume :=
    (hu_lp4.abs.add hv_lp4.abs).mono (aesm_min hu_lp4.aestronglyMeasurable hv_lp4.aestronglyMeasurable)
      (Filter.Eventually.of_forall hwm_bound)
  have hwp_nz : ¬ (wp =ᵐ[volume] fun _ => 0) := by
    intro h0
    apply hu_nz
    filter_upwards [hu_nn, h0] with x hun hwp0
    have : u x ≤ 0 := by rw [← hwp0]; exact le_max_left _ _
    linarith
  have h2s_int : Integrable (fun x => (u x) ^ 2 + (v x) ^ 2) volume := hu2_int.add hv2_int
  have h2d_int : Integrable (fun x => |(u x) ^ 2 - (v x) ^ 2|) volume := (hu2_int.sub hv2_int).abs
  have h4s_int : Integrable (fun x => (u x) ^ 4 + (v x) ^ 4) volume := hu4_int.add hv4_int
  have h4d_int : Integrable (fun x => |(u x) ^ 4 - (v x) ^ 4|) volume := (hu4_int.sub hv4_int).abs
  have ha0_ne : a₀ ≠ 0 := ha0_pos.ne'
  have hb0_ne : b₀ ≠ 0 := hb0_pos.ne'
  have hwp2_eq : (∫ x, (wp x) ^ 2) = a₀ * (1 + a) := by
    have hae : (fun x => (wp x) ^ 2) =ᵐ[volume] fun x => ((u x) ^ 2 + (v x) ^ 2 + |(u x) ^ 2 - (v x) ^ 2|) / 2 := by
      filter_upwards [hu_nn, hv_nn] with x hun hvn
      dsimp only [wp]
      rcases le_total (u x) (v x) with h | h
      · have hsq : (u x) ^ 2 ≤ (v x) ^ 2 := pow_le_pow_left₀ hun h 2
        rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr hsq)]; ring
      · have hsq : (v x) ^ 2 ≤ (u x) ^ 2 := pow_le_pow_left₀ hvn h 2
        rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr hsq)]; ring
    rw [integral_congr_ae hae, integral_div, integral_add h2s_int h2d_int,
      integral_add hu2_int hv2_int, hAv_eq]
    dsimp only [a]; field_simp [ha0_ne]; ring
  have hwm2_eq : (∫ x, (wm x) ^ 2) = a₀ * (1 - a) := by
    have hae : (fun x => (wm x) ^ 2) =ᵐ[volume] fun x => ((u x) ^ 2 + (v x) ^ 2 - |(u x) ^ 2 - (v x) ^ 2|) / 2 := by
      filter_upwards [hu_nn, hv_nn] with x hun hvn
      dsimp only [wm]
      rcases le_total (u x) (v x) with h | h
      · have hsq : (u x) ^ 2 ≤ (v x) ^ 2 := pow_le_pow_left₀ hun h 2
        rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr hsq)]; ring
      · have hsq : (v x) ^ 2 ≤ (u x) ^ 2 := pow_le_pow_left₀ hvn h 2
        rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr hsq)]; ring
    rw [integral_congr_ae hae, integral_div, integral_sub h2s_int h2d_int,
      integral_add hu2_int hv2_int, hAv_eq]
    dsimp only [a]; field_simp [ha0_ne]; ring
  have hwp4_eq : (∫ x, (wp x) ^ 4) = b₀ * (1 + b) := by
    have hae : (fun x => (wp x) ^ 4) =ᵐ[volume] fun x => ((u x) ^ 4 + (v x) ^ 4 + |(u x) ^ 4 - (v x) ^ 4|) / 2 := by
      filter_upwards [hu_nn, hv_nn] with x hun hvn
      dsimp only [wp]
      rcases le_total (u x) (v x) with h | h
      · have h4 : (u x) ^ 4 ≤ (v x) ^ 4 := pow_le_pow_left₀ hun h 4
        rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h4)]; ring
      · have h4 : (v x) ^ 4 ≤ (u x) ^ 4 := pow_le_pow_left₀ hvn h 4
        rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h4)]; ring
    rw [integral_congr_ae hae, integral_div, integral_add h4s_int h4d_int,
      integral_add hu4_int hv4_int, hBv_eq']
    dsimp only [b]; field_simp [hb0_ne]; ring
  have hwm4_eq : (∫ x, (wm x) ^ 4) = b₀ * (1 - b) := by
    have hae : (fun x => (wm x) ^ 4) =ᵐ[volume] fun x => ((u x) ^ 4 + (v x) ^ 4 - |(u x) ^ 4 - (v x) ^ 4|) / 2 := by
      filter_upwards [hu_nn, hv_nn] with x hun hvn
      dsimp only [wm]
      rcases le_total (u x) (v x) with h | h
      · have h4 : (u x) ^ 4 ≤ (v x) ^ 4 := pow_le_pow_left₀ hun h 4
        rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h4)]; ring
      · have h4 : (v x) ^ 4 ≤ (u x) ^ 4 := pow_le_pow_left₀ hvn h 4
        rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h4)]; ring
    rw [integral_congr_ae hae, integral_div, integral_sub h4s_int h4d_int,
      integral_add hu4_int hv4_int, hBv_eq']
    dsimp only [b]; field_simp [hb0_ne]; ring
  have hwm2_pos : 0 < ∫ x, (wm x) ^ 2 := by
    have hwm2_int : Integrable (fun x => (wm x) ^ 2) volume := integrable_sq_of_memLp2 hwm_lp2
    have hge : 0 ≤ ∫ x, (wm x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    by_contra hle
    have h0 : ∫ x, (wm x) ^ 2 = 0 := le_antisymm (not_lt.mp hle) hge
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hwm2_int).mp h0
    apply hwm_nz
    filter_upwards [hae0] with x hx; exact sq_eq_zero_iff.mp hx
  have hwm4_pos : 0 < ∫ x, (wm x) ^ 4 := by
    have hwm4_int : Integrable (fun x => (wm x) ^ 4) volume := integrable_pow4_of_memLp4 hwm_lp4
    have hge : 0 ≤ ∫ x, (wm x) ^ 4 := integral_nonneg (fun _ => by positivity)
    by_contra hle
    have h0 : ∫ x, (wm x) ^ 4 = 0 := le_antisymm (not_lt.mp hle) hge
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity) hwm4_int).mp h0
    apply hwm_nz
    filter_upwards [hae0] with x hx; exact eq_zero_of_pow_eq_zero hx
  have ha_lt1 : a < 1 := by nlinarith only [hwm2_eq, hwm2_pos, ha0_pos]
  have hb_lt1 : b < 1 := by nlinarith only [hwm4_eq, hwm4_pos, hb0_pos]
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [t]; linarith only [ha_pos, hb_pos], by dsimp only [t]; linarith only [ha_lt1, hb_lt1]⟩
  have hrho_wp : rhoFun wp =ᵐ[volume] rp := by
    filter_upwards [hu_nn, hv_nn] with x hun hvn
    dsimp only [rhoFun, wp, rp]
    rcases le_total (u x) (v x) with h | h
    · rw [max_eq_right h, abs_of_nonneg hvn, abs_of_nonneg hun,
        max_eq_right (Real.rpow_le_rpow hun h (by norm_num))]
    · rw [max_eq_left h, abs_of_nonneg hun, abs_of_nonneg hvn,
        max_eq_left (Real.rpow_le_rpow hvn h (by norm_num))]
  have hrho_wm : rhoFun wm =ᵐ[volume] rm := by
    filter_upwards [hu_nn, hv_nn] with x hun hvn
    dsimp only [rhoFun, wm, rm]
    rcases le_total (u x) (v x) with h | h
    · rw [min_eq_left h, abs_of_nonneg hun, abs_of_nonneg hvn,
        min_eq_left (Real.rpow_le_rpow hun h (by norm_num))]
    · rw [min_eq_right h, abs_of_nonneg hvn, abs_of_nonneg hun,
        min_eq_right (Real.rpow_le_rpow hvn h (by norm_num))]
  have hD_congr : ∀ {f₁ f₂ : X3 → ℝ}, f₁ =ᵐ[volume] f₂ → DFun f₁ f₁ = DFun f₂ f₂ := by
    intro f₁ f₂ hfe
    dsimp only [DFun, IFun]
    refine integral_congr_ae ?_
    filter_upwards [hfe] with x hx
    rw [hx]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hfe] with y hy
    rw [hy]
  have hDrp_le : DFun rp rp ≤ d₀ * pp := by
    rw [← hD_congr hrho_wp]
    have hb := var_bound hu hwp_lp2 hwp_lp4 hwp_nz
    rw [hwp2_eq, hwp4_eq, mul_div_cancel_left₀ _ ha0_pos.ne', mul_div_cancel_left₀ _ hb0_pos.ne'] at hb
    simpa [pp, mul_assoc] using hb
  have hDrm_le : DFun rm rm ≤ d₀ * pm := by
    rw [← hD_congr hrho_wm]
    have hb := var_bound hu hwm_lp2 hwm_lp4 hwm_nz
    rw [hwm2_eq, hwm4_eq, mul_div_cancel_left₀ _ ha0_pos.ne', mul_div_cancel_left₀ _ hb0_pos.ne'] at hb
    simpa [pm, mul_assoc] using hb
  obtain ⟨hDrp_exp, hDrm_exp⟩ := bilinear_identities hu_good hv_good hDv_eq'
  have hT_eq : T = DFun (fun x => |dd x|) (fun x => rhoFun u x + rhoFun v x) - (8 / 3 : ℝ) * t * d₀ :=
    T_identity hu_good hv_good hu2_int hv2_int hu4_int hv4_int hu_nn hv_nn ha0_pos hb0_eq hd0_eq
  have h1 : XX + T / 2 ≤ d₀ * up := by dsimp only [up]; linarith only [hDrp_le, hDrp_exp, hT_eq]
  have h2 : XX - T / 2 ≤ d₀ * um := by dsimp only [um]; linarith only [hDrm_le, hDrm_exp, hT_eq]
  have h3 : 2 * XX ≤ d₀ * (pp + pm - 2) := by dsimp only [up, um] at h1 h2; linarith only [h1, h2]
  have h4 : 2 < pp + pm := by nlinarith only [h3, hXX_pos, hd0_pos]
  obtain ⟨hpp_le, hpp_iff⟩ := rpow_amgm_76_16 (by linarith only [ha_pos] : (0 : ℝ) < 1 + a) (by linarith only [hb_pos] : (0 : ℝ) < 1 + b)
  obtain ⟨hpm_le, hpm_iff⟩ := rpow_amgm_76_16 (by linarith only [ha_lt1] : (0 : ℝ) < 1 - a) (by linarith only [hb_lt1] : (0 : ℝ) < 1 - b)
  have ht1_eq : (7 * (1 + a) + (1 + b)) / 8 = 1 + t := by dsimp only [t]; ring
  have ht2_eq : (7 * (1 - a) + (1 - b)) / 8 = 1 - t := by dsimp only [t]; ring
  rw [ht1_eq] at hpp_le hpp_iff
  rw [ht2_eq] at hpm_le hpm_iff
  refine ⟨hXX_pos, ⟨ha_pos, ha_lt1⟩, ⟨hb_pos, hb_lt1⟩, ht_mem,
    hDrp_le, hDrm_le, h1, h2, h3, h4, hpp_le, hpm_le, ?_, ?_⟩
  · exact hpp_iff.trans ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩
  · exact hpm_iff.trans ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

end Tf126Helpers

theorem Conjectures.Tfc.Tf126 : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3)
    let K : X → ℝ := fun x =>
      if x = 0 then 0 else (2 * Real.pi^2 * ‖x‖^2)⁻¹
    let rho : (X → ℝ) → X → ℝ := fun u x => |u x|^((3 : ℝ)/2)
    let I : (X → ℝ) → X → ℝ := fun f x => ∫ y : X, K (x-y) * f y
    let D : (X → ℝ) → (X → ℝ) → ℝ := fun f g =>
      ∫ x : X, (I g x) * f x
    let C : ℝ → (X → ℝ) → ℝ := fun q u =>
      (∫ x : X, |u x|^2)/2 + (∫ x : X, |u x|^q)/q
    let E : ℝ → (X → ℝ) → ℝ := fun q u => C q u - D (rho u) (rho u)/3
    let P : ℝ → (X → ℝ) → ℝ := fun q u => 3*C q u - 4*D (rho u) (rho u)/3
    let admissible : ℝ → (X → ℝ) → Prop := fun q u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] fun _ => 0) ∧ P q u = 0
    let stationary : ℝ → (X → ℝ) → Prop := fun q u =>
      admissible q u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = I (rho u) x * (u x)^((1 : ℝ)/2))
    let centered : (X → ℝ) → Prop := fun u =>
      ∃ w : NNReal → ℝ, Antitone w ∧ u =ᵐ[MeasureTheory.volume] fun x => w ‖x‖₊
    let ground : ℝ → (X → ℝ) → Prop := fun q u =>
      stationary q u ∧ centered u ∧ ∀ w, admissible q w → E q u ≤ E q w
    ∀ (u v : X → ℝ), ground 4 u → ground 4 v → ¬ (u =ᵐ[MeasureTheory.volume] v) →
    let a₀ : ℝ := ∫ x : X, (u x)^2
    let b₀ : ℝ := ∫ x : X, (u x)^4
    let d₀ := D (rho u) (rho u)
    let a := (∫ x : X, |(u x)^2-(v x)^2|)/(2*a₀)
    let b := (∫ x : X, |(u x)^4-(v x)^4|)/(2*b₀)
    let t := (7*a+b)/8
    let dd : X → ℝ := fun x => rho u x-rho v x
    let XX := D (fun x => max (dd x) 0) (fun x => max (-dd x) 0)
    let H : ℝ → ℝ := fun s => 3/4*s^((4 : ℝ)/3) + 3/8*s^((8 : ℝ)/3)
    let T : ℝ := ∫ x : X,
      if dd x = 0 then 0 else |dd x| * (I (rho u) x+I (rho v) x-
        2*(H (rho u x)-H (rho v x))/dd x)
    let pp := (1+a)^((7 : ℝ)/6)*(1+b)^((1 : ℝ)/6)
    let pm := (1-a)^((7 : ℝ)/6)*(1-b)^((1 : ℝ)/6)
    let up := pp-1-(4/3)*t
    let um := pm-1+(4/3)*t
    let rp : X → ℝ := fun x => max (rho u x) (rho v x)
    let rm : X → ℝ := fun x => min (rho u x) (rho v x)
    0 < XX ∧ a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1 ∧
      D rp rp ≤ d₀*pp ∧ D rm rm ≤ d₀*pm ∧
      XX+T/2 ≤ d₀*up ∧ XX-T/2 ≤ d₀*um ∧ 2*XX ≤ d₀*(pp+pm-2) ∧
      2 < pp+pm ∧
      pp ≤ (1+t)^((4 : ℝ)/3) ∧ pm ≤ (1-t)^((4 : ℝ)/3) ∧
      (pp = (1+t)^((4 : ℝ)/3) ↔ a=b) ∧ (pm = (1-t)^((4 : ℝ)/3) ↔ a=b)) := by
  classical
  dsimp only
  exact Tf126Helpers.tf126_main
