import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- From Conjectures.Tfc.V2H1 by coh2noob (f2ac88b83), Apache-2.0. -/

namespace TfcV2H1Aux

open Filter MeasureTheory Set Topology
open scoped ENNReal

private lemma kernel_meas {N : ℕ} {α A : ℝ} :
    Measurable (fun z : EuclideanSpace ℝ (Fin N) =>
      if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α - (N : ℝ))) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin N) =>
      if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α - (N : ℝ))) =
      fun z => if z = 0 then 0 else A * Real.exp (Real.log ‖z‖ * (α - (N : ℝ))) := by
    funext z
    split_ifs with hz
    · rfl
    · rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_const.mul (Real.continuous_exp.measurable.comp
      ((Real.measurable_log.comp continuous_norm.measurable).mul measurable_const)))

private lemma lintegral_kernel_ball_scale {N : ℕ} {α A : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hA : 0 < A) :
    let X := EuclideanSpace ℝ (Fin N)
    let k : X → ℝ := fun z => if z = 0 then 0 else A * ‖z‖ ^ (α - (N : ℝ))
    let cBall : ℝ≥0∞ := ∫⁻ z in Metric.closedBall (0 : X) 1, ENNReal.ofReal (k z) ∂volume
    cBall ≠ ⊤ ∧
    ∀ R : ℝ, 0 < R →
      ∫⁻ z in Metric.closedBall (0 : X) R, ENNReal.ofReal (k z) ∂volume =
        cBall * ENNReal.ofReal (R ^ α) := by
  intro X k cBall
  have hdim : Module.finrank ℝ X = N := by simp [X]
  let : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; exact hN)
  have hk_nonneg : ∀ z : X, 0 ≤ k z := fun z => by
    dsimp only [k]
    split_ifs
    · exact le_rfl
    · positivity
  have hk_meas : Measurable (fun u : X => ENNReal.ofReal (k u)) :=
    ENNReal.measurable_ofReal.comp kernel_meas
  have hcBall_ne_top : cBall ≠ ⊤ := by
    have hint_full : Integrable (fun z : X => if ‖z‖ ≤ 1 then k z else 0) volume := by
      let fr : ℝ → ℝ := fun r => if r ≤ 1 then (if r = 0 then 0 else A * r ^ (α - (N : ℝ))) else 0
      have heq_fn : (fun z : X => if ‖z‖ ≤ 1 then k z else 0) = fun z : X => fr ‖z‖ := by
        funext z
        dsimp only [fr]
        by_cases hz : z = 0
        · subst hz; simp [k]
        · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
          simp [k, hz, hnz]
      rw [heq_fn, integrable_fun_norm_addHaar (μ := (volume : Measure X)) (f := fr)]
      rw [hdim]
      have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, integrableOn_union]
      constructor
      · have heq1 : EqOn (fun y : ℝ => y ^ (N - 1) • fr y)
            (fun y : ℝ => A * y ^ (α - 1)) (Ioc 0 1) := by
          intro y hy
          have hy0 : y ≠ 0 := hy.1.ne'
          dsimp only [fr]
          rw [ite_eq_left hy.2, ite_eq_right hy0, smul_eq_mul,
            ← mul_assoc, mul_comm (y ^ (N - 1)) A, mul_assoc,
            ← Real.rpow_natCast, ← Real.rpow_add hy.1]
          congr 2
          rw [Nat.cast_sub hN, Nat.cast_one]
          ring
        have hi : IntegrableOn (fun y : ℝ => A * y ^ (α - 1)) (Ioc 0 1) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := α - 1)
              (by linarith))).const_mul A
        exact hi.congr_fun heq1.symm measurableSet_Ioc
      · have heq2 : EqOn (fun y : ℝ => y ^ (N - 1) • fr y)
            (fun _ : ℝ => (0 : ℝ)) (Ioi 1) := by
          intro y hy
          have hy1 : ¬ y ≤ 1 := not_le.mpr hy
          dsimp only [fr]
          rw [ite_eq_right hy1, smul_zero]
        exact integrableOn_zero.congr_fun heq2.symm measurableSet_Ioi
    have hlt : ∫⁻ z in Metric.closedBall (0 : X) 1, ENNReal.ofReal (k z) ∂volume < ⊤ := by
      have hfin := hint_full.hasFiniteIntegral
      refine lt_of_le_of_lt ?_ hfin
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ Metric.closedBall (0 : X) 1
      · have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        simp only [indicator_of_mem hz, hle, ↓reduceIte, ← ofReal_norm,
          Real.norm_of_nonneg (hk_nonneg z)]
        exact le_rfl
      · simp only [indicator_of_notMem hz]
        exact zero_le
    exact hlt.ne
  refine ⟨hcBall_ne_top, ?_⟩
  intro R hR
  have hme : MeasurableEmbedding (fun u : X => R • u) :=
    (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding
  have hmap : Measure.map (fun u : X => R • u) (volume : Measure X) =
      ENNReal.ofReal (R ^ (-(N : ℝ))) • (volume : Measure X) := by
    have h1 := Measure.map_addHaar_smul (volume : Measure X) hR.ne'
    have hrpow : |(R ^ N)⁻¹| = R ^ (-(N : ℝ)) := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hR N)), Real.rpow_neg hR.le, Real.rpow_natCast]
    rw [hdim, hrpow] at h1
    exact h1
  have himg : (fun u : X => R • u) ⁻¹' Metric.closedBall (0 : X) R = Metric.closedBall (0 : X) 1 := by
    ext u
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hR.le]
    constructor <;> intro h <;> nlinarith
  have hscale : ∀ u : X,
      ENNReal.ofReal (k (R • u)) = ENNReal.ofReal (R ^ (α - (N : ℝ))) * ENNReal.ofReal (k u) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [k]
    · have hRu : R • u ≠ 0 := smul_ne_zero hR.ne' hu
      dsimp only [k]
      rw [ite_eq_right hRu, ite_eq_right hu, norm_smul, Real.norm_of_nonneg hR.le,
        Real.mul_rpow hR.le (norm_nonneg u), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  have hlint_map :
      ∫⁻ z in Metric.closedBall (0 : X) R, ENNReal.ofReal (k z) ∂(Measure.map (fun u : X => R • u) volume) =
        ∫⁻ u in Metric.closedBall (0 : X) 1, ENNReal.ofReal (k (R • u)) ∂volume := by
    rw [← lintegral_indicator measurableSet_closedBall,
      hme.lintegral_map, ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Metric.closedBall (0 : X) 1
    · have hRu : R • u ∈ Metric.closedBall (0 : X) R := by rwa [← himg] at hu
      simp only [indicator_of_mem hu, indicator_of_mem hRu]
    · have hRu : R • u ∉ Metric.closedBall (0 : X) R := by rwa [← himg] at hu
      simp only [indicator_of_notMem hu, indicator_of_notMem hRu]
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at hlint_map
  have hRHS :
      ∫⁻ u in Metric.closedBall (0 : X) 1, ENNReal.ofReal (k (R • u)) ∂volume =
        ENNReal.ofReal (R ^ (α - (N : ℝ))) * cBall := by
    simp_rw [hscale]
    exact lintegral_const_mul _ hk_meas
  have hmul : ENNReal.ofReal (R ^ (N : ℝ)) * ENNReal.ofReal (R ^ (-(N : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hR, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hmul2 : ENNReal.ofReal (R ^ (N : ℝ)) * ENNReal.ofReal (R ^ (α - (N : ℝ))) =
      ENNReal.ofReal (R ^ α) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hR]
    congr 1
    ring
  calc
    ∫⁻ z in Metric.closedBall (0 : X) R, ENNReal.ofReal (k z) ∂volume
      = ENNReal.ofReal (R ^ (N : ℝ)) *
          (ENNReal.ofReal (R ^ (-(N : ℝ))) *
            ∫⁻ z in Metric.closedBall (0 : X) R, ENNReal.ofReal (k z) ∂volume) := by
          rw [← mul_assoc, hmul, one_mul]
    _ = ENNReal.ofReal (R ^ (N : ℝ)) * (ENNReal.ofReal (R ^ (α - (N : ℝ))) * cBall) := by
          rw [hlint_map, hRHS]
    _ = cBall * ENNReal.ofReal (R ^ α) := by
          rw [← mul_assoc, hmul2, mul_comm]

private lemma lintegral_kernel_set_bound {N : ℕ} {α A : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hαN : α < (N : ℝ)) (hA : 0 < A) :
    let X := EuclideanSpace ℝ (Fin N)
    let k : X → ℝ := fun z => if z = 0 then 0 else A * ‖z‖ ^ (α - (N : ℝ))
    let cBall : ℝ≥0∞ := ∫⁻ z in Metric.closedBall (0 : X) 1, ENNReal.ofReal (k z) ∂volume
    let Cset : ℝ≥0∞ := cBall + ENNReal.ofReal A
    Cset ≠ ⊤ ∧
    ∀ (x : X) (B : Set X), MeasurableSet B →
      ∫⁻ y in B, ENNReal.ofReal (k (x - y)) ∂volume ≤
        Cset * ((volume : Measure X) B) ^ (α / (N : ℝ)) := by
  intro X k cBall Cset
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hθ_pos : 0 < α / (N : ℝ) := div_pos hα hNpos
  obtain ⟨hcBall_ne_top, hball_scale⟩ := lintegral_kernel_ball_scale hN hα hA
  have hCset_ne_top : Cset ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hcBall_ne_top, ENNReal.ofReal_ne_top⟩
  refine ⟨hCset_ne_top, ?_⟩
  intro x B hB
  by_cases hB0 : (volume : Measure X) B = 0
  · rw [Measure.restrict_eq_zero.mpr hB0, lintegral_zero_measure]
    exact zero_le
  by_cases hBtop : (volume : Measure X) B = ⊤
  · rw [hBtop, ENNReal.top_rpow_of_pos hθ_pos]
    have hCpos : Cset ≠ 0 := by
      intro h0
      exact (ENNReal.ofReal_pos.mpr hA).ne' (add_eq_zero.mp h0).2
    rw [ENNReal.mul_top hCpos]
    exact le_top
  have hBreal_pos : 0 < ((volume : Measure X) B).toReal :=
    ENNReal.toReal_pos hB0 hBtop
  let R : ℝ := ((volume : Measure X) B).toReal ^ (1 / (N : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hBreal_pos _
  have hR_pow_α : R ^ α = ((volume : Measure X) B).toReal ^ (α / (N : ℝ)) := by
    dsimp only [R]
    rw [← Real.rpow_mul hBreal_pos.le]
    congr 1
    ring
  have hR_pow_tail : R ^ (α - (N : ℝ)) * ((volume : Measure X) B).toReal =
      ((volume : Measure X) B).toReal ^ (α / (N : ℝ)) := by
    dsimp only [R]
    rw [← Real.rpow_mul hBreal_pos.le]
    conv_lhs =>
      arg 2
      rw [← Real.rpow_one ((volume : Measure X) B).toReal]
    rw [← Real.rpow_add hBreal_pos]
    congr 1
    field_simp
    ring
  have hsplit : B = (B ∩ Metric.closedBall x R) ∪ (B \ Metric.closedBall x R) := by
    ext y
    by_cases hy : y ∈ Metric.closedBall x R <;> simp
  have hpart1 :
      ∫⁻ y in B ∩ Metric.closedBall x R, ENNReal.ofReal (k (x - y)) ∂volume ≤
        cBall * ENNReal.ofReal (R ^ α) := by
    calc
      ∫⁻ y in B ∩ Metric.closedBall x R, ENNReal.ofReal (k (x - y)) ∂volume
        ≤ ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal (k (x - y)) ∂volume :=
          lintegral_mono_set inter_subset_right
      _ = ∫⁻ z in Metric.closedBall (0 : X) R, ENNReal.ofReal (k z) ∂volume := by
          have hme : MeasurableEmbedding (fun y : X => x - y) :=
            (Homeomorph.subLeft x).measurableEmbedding
          have hmp : MeasurePreserving (fun y : X => x - y) (volume : Measure X) (volume : Measure X) :=
            Measure.measurePreserving_sub_left (volume : Measure X) x
          rw [← lintegral_indicator measurableSet_closedBall,
            ← lintegral_indicator measurableSet_closedBall]
          conv_rhs => rw [← hmp.map_eq, hme.lintegral_map]
          refine lintegral_congr fun y => ?_
          have hmem : (x - y ∈ Metric.closedBall (0 : X) R) ↔ (y ∈ Metric.closedBall x R) := by
            simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
          by_cases hy : y ∈ Metric.closedBall x R
          · simp only [indicator_of_mem hy, indicator_of_mem (hmem.mpr hy)]
          · simp only [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mp hy)]
      _ = cBall * ENNReal.ofReal (R ^ α) := hball_scale R hR_pos
  have hpart2 :
      ∫⁻ y in B \ Metric.closedBall x R, ENNReal.ofReal (k (x - y)) ∂volume ≤
        ENNReal.ofReal A * ENNReal.ofReal (R ^ α) := by
    have hpt : ∀ y ∈ B \ Metric.closedBall x R,
        ENNReal.ofReal (k (x - y)) ≤ ENNReal.ofReal (A * R ^ (α - (N : ℝ))) := by
      intro y hy
      have hgt : R < ‖x - y‖ := by
        have h1 : ¬ dist y x ≤ R := hy.2
        rw [dist_eq_norm, norm_sub_rev] at h1
        exact lt_of_not_ge h1
      have hne : x - y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hgt
        linarith
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [k]
      rw [ite_eq_right hne]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR_pos hgt.le (by linarith)) hA.le
    calc
      ∫⁻ y in B \ Metric.closedBall x R, ENNReal.ofReal (k (x - y)) ∂volume
        ≤ ∫⁻ _ in B \ Metric.closedBall x R, ENNReal.ofReal (A * R ^ (α - (N : ℝ))) ∂volume :=
          setLIntegral_mono' (hB.diff measurableSet_closedBall) hpt
      _ = ENNReal.ofReal (A * R ^ (α - (N : ℝ))) * (volume : Measure X) (B \ Metric.closedBall x R) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (A * R ^ (α - (N : ℝ))) * (volume : Measure X) B := by
          gcongr
          exact sdiff_subset
      _ = ENNReal.ofReal (A * R ^ (α - (N : ℝ))) * ENNReal.ofReal ((volume : Measure X) B).toReal := by
          rw [ENNReal.ofReal_toReal hBtop]
      _ = ENNReal.ofReal A * ENNReal.ofReal (R ^ α) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, hR_pow_tail,
            ← hR_pow_α, ENNReal.ofReal_mul hA.le]
  calc
    ∫⁻ y in B, ENNReal.ofReal (k (x - y)) ∂volume
      ≤ (∫⁻ y in B ∩ Metric.closedBall x R, ENNReal.ofReal (k (x - y)) ∂volume) +
        (∫⁻ y in B \ Metric.closedBall x R, ENNReal.ofReal (k (x - y)) ∂volume) := by
          conv_lhs => rw [hsplit]
          exact lintegral_union_le _ _ _
    _ ≤ cBall * ENNReal.ofReal (R ^ α) + ENNReal.ofReal A * ENNReal.ofReal (R ^ α) :=
          by exact add_le_add hpart1 hpart2
    _ = Cset * ((volume : Measure X) B) ^ (α / (N : ℝ)) := by
          rw [← add_mul, hR_pow_α, ← ENNReal.ofReal_rpow_of_pos hBreal_pos,
            ENNReal.ofReal_toReal hBtop]

private lemma lintegral_one_dim_holder {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a b : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    let s := 2 / (1 + θ)
    let Ia := ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1)) * a u ∂volume
    let Ib := ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (s - 1)) * b v ∂volume
    ∫⁻ v in Ioi (0 : ℝ), b v * (∫⁻ u in Ioo (0 : ℝ) v, (a u) ^ θ ∂volume) ∂volume ≤
      ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ia ^ θ * Ib := by
  intro s Ia Ib
  have h1θ : 0 < 1 + θ := by linarith
  have h1mθ : 0 < 1 - θ := by linarith
  have hs_sub : s - 1 = (1 - θ) / (1 + θ) := by
    dsimp only [s]
    field_simp
    ring
  have hpq : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_div]
      exact one_lt_inv_iff₀.mpr ⟨hθ0, hθ1⟩
    · field_simp
      ring
  have hinner : ∀ v : ℝ, 0 < v →
      ∫⁻ u in Ioo (0 : ℝ) v, (a u) ^ θ ∂volume ≤
        ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ia ^ θ * ENNReal.ofReal (v ^ (s - 1)) := by
    intro v hv
    let f₁ : ℝ → ℝ≥0∞ := fun u => (ENNReal.ofReal (u ^ (s - 1)) * a u) ^ θ
    let f₂ : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (u ^ (-(s - 1) * θ))
    have hf₁_meas : Measurable f₁ :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (s - 1))).mul ha).pow_const θ
    have hf₂_meas : Measurable f₂ :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(s - 1) * θ))
    have hmul_eq : EqOn (fun u => (a u) ^ θ) (fun u => f₁ u * f₂ u) (Ioo 0 v) := by
      intro u hu
      have hu0 : 0 < u := hu.1
      dsimp only [f₁, f₂]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, mul_comm ((ENNReal.ofReal (u ^ (s - 1))) ^ θ),
        mul_assoc, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu0 _),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
      have h0 : (s - 1) * θ + -(s - 1) * θ = 0 := by ring
      rw [h0, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) v))
      hpq hf₁_meas.aemeasurable hf₂_meas.aemeasurable
    have hI1 : (∫⁻ u in Ioo (0 : ℝ) v, (f₁ u) ^ (1 / θ) ∂volume) ^ (1 / (1 / θ)) ≤ Ia ^ θ := by
      rw [one_div_one_div]
      refine ENNReal.rpow_le_rpow ?_ hθ0.le
      calc
        ∫⁻ u in Ioo (0 : ℝ) v, (f₁ u) ^ (1 / θ) ∂volume
          = ∫⁻ u in Ioo (0 : ℝ) v, ENNReal.ofReal (u ^ (s - 1)) * a u ∂volume := by
            refine lintegral_congr fun u => ?_
            dsimp only [f₁]
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
        _ ≤ Ia := lintegral_mono_set (fun u hu => hu.1)
    have hexp : (-(s - 1) * θ) * (1 / (1 - θ)) = -θ / (1 + θ) := by
      rw [hs_sub]
      field_simp
    have hI2_eq : ∫⁻ u in Ioo (0 : ℝ) v, (f₂ u) ^ (1 / (1 - θ)) ∂volume =
        ENNReal.ofReal ((1 + θ) * v ^ (1 / (1 + θ))) := by
      have heq_f2 : ∀ u ∈ Ioo (0 : ℝ) v,
          (f₂ u) ^ (1 / (1 - θ)) = ENNReal.ofReal (u ^ (-θ / (1 + θ))) := by
        intro u hu
        dsimp only [f₂]
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu.1 _),
          ← Real.rpow_mul hu.1.le, hexp]
      rw [setLIntegral_congr_fun measurableSet_Ioo heq_f2]
      have hgt : (-1 : ℝ) < -θ / (1 + θ) := by
        rw [lt_div_iff₀ h1θ]
        linarith
      have hint_rpow : IntegrableOn (fun u : ℝ => u ^ (-θ / (1 + θ))) (Ioo 0 v) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := v) hgt)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => Real.rpow_nonneg hu.1.le _)]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le,
        integral_rpow (Or.inl hgt)]
      have hsum : -θ / (1 + θ) + 1 = 1 / (1 + θ) := by field_simp; ring
      rw [hsum, Real.zero_rpow (by positivity), sub_zero]
      field_simp
    have hI2 : (∫⁻ u in Ioo (0 : ℝ) v, (f₂ u) ^ (1 / (1 - θ)) ∂volume) ^ (1 / (1 / (1 - θ))) =
        ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * ENNReal.ofReal (v ^ (s - 1)) := by
      rw [one_div_one_div, hI2_eq,
        ENNReal.ofReal_rpow_of_pos (mul_pos h1θ (Real.rpow_pos_of_pos hv _)),
        Real.mul_rpow h1θ.le (Real.rpow_nonneg hv.le _),
        ← Real.rpow_mul hv.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg h1θ.le _)]
      congr 2
      rw [hs_sub]
      ring
    calc
      ∫⁻ u in Ioo (0 : ℝ) v, (a u) ^ θ ∂volume
        = ∫⁻ u in Ioo (0 : ℝ) v, (f₁ * f₂) u ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioo hmul_eq
      _ ≤ (∫⁻ u in Ioo (0 : ℝ) v, (f₁ u) ^ (1 / θ) ∂volume) ^ (1 / (1 / θ)) *
          (∫⁻ u in Ioo (0 : ℝ) v, (f₂ u) ^ (1 / (1 - θ)) ∂volume) ^ (1 / (1 / (1 - θ))) := hholder
      _ ≤ Ia ^ θ * (ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * ENNReal.ofReal (v ^ (s - 1))) := by
          rw [hI2]
          gcongr
      _ = ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ia ^ θ * ENNReal.ofReal (v ^ (s - 1)) := by
          ring
  have hmeas_b : Measurable (fun v : ℝ => ENNReal.ofReal (v ^ (s - 1)) * b v) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (s - 1))).mul hb
  calc
    ∫⁻ v in Ioi (0 : ℝ), b v * (∫⁻ u in Ioo (0 : ℝ) v, (a u) ^ θ ∂volume) ∂volume
      ≤ ∫⁻ v in Ioi (0 : ℝ),
          b v * (ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ia ^ θ * ENNReal.ofReal (v ^ (s - 1))) ∂volume :=
        setLIntegral_mono' measurableSet_Ioi fun v hv => by
          have := hinner v hv
          gcongr
    _ = ∫⁻ v in Ioi (0 : ℝ),
          (ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ia ^ θ) *
            (ENNReal.ofReal (v ^ (s - 1)) * b v) ∂volume := by
        refine lintegral_congr fun v => ?_
        ring
    _ = ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ia ^ θ * Ib :=
        lintegral_const_mul _ hmeas_b

private lemma lintegral_ofReal_eq_layercake (r : ℝ) :
    ENNReal.ofReal r = ∫⁻ u in Ioi (0 : ℝ), (if u < r then (1 : ℝ≥0∞) else 0) ∂volume := by
  have heq : EqOn (fun u : ℝ => if u < r then (1 : ℝ≥0∞) else 0)
      ((Ioo (0 : ℝ) r).indicator (fun _ => (1 : ℝ≥0∞))) (Ioi 0) := by
    intro u hu
    by_cases hlt : u < r
    · simp only [hlt, ↓reduceIte, indicator_of_mem (show u ∈ Ioo 0 r from ⟨hu, hlt⟩)]
    · simp only [hlt, ↓reduceIte, indicator_of_notMem (show u ∉ Ioo 0 r from fun h => hlt h.2)]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq,
    lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, setLIntegral_one, Real.volume_Ioo, sub_zero]

private lemma layercake_rpow_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : ℝ}
    (hs1 : 1 < s) {h : X → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_le1 : (∫⁻ x, ENNReal.ofReal ((h x) ^ s) ∂μ) ≤ 1) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1)) * μ {x | u < h x} ∂volume) ≤
      ENNReal.ofReal (1 / s) := by
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall hh_nn) hh_meas.aemeasurable
    (g := fun u : ℝ => s * u ^ (s - 1))
    (fun _ _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s - 1)).const_mul s)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      have hu0 : 0 < u := hu
      positivity)
  have hint_eq : ∀ x : X, (∫ u in (0 : ℝ)..h x, s * u ^ (s - 1)) = (h x) ^ s := by
    intro x
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1))]
    have hsum : s - 1 + 1 = s := by ring
    rw [hsum, Real.zero_rpow hs_pos.ne', sub_zero]
    field_simp
  simp_rw [hint_eq] at hlc
  have hm : Measurable (fun u : ℝ => ENNReal.ofReal (u ^ (s - 1)) * μ {x | u < h x}) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (s - 1))).mul
      (Antitone.measurable fun u₁ u₂ hle => measure_mono fun x hx => lt_of_le_of_lt hle hx)
  have hmul_eq :
      (∫⁻ u in Ioi (0 : ℝ), μ {x | u < h x} * ENNReal.ofReal (s * u ^ (s - 1)) ∂volume) =
        ENNReal.ofReal s *
          (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1)) * μ {x | u < h x} ∂volume) := by
    rw [← lintegral_const_mul _ hm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [ENNReal.ofReal_mul hs_pos.le]
    ring
  rw [hmul_eq] at hlc
  have hle : ENNReal.ofReal s *
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1)) * μ {x | u < h x} ∂volume) ≤ 1 := by
    rw [← hlc]
    exact hh_le1
  have hinv : ENNReal.ofReal (1 / s) * ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hs_pos.ne', ENNReal.ofReal_one]
  calc
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1)) * μ {x | u < h x} ∂volume
      = ENNReal.ofReal (1 / s) *
          (ENNReal.ofReal s *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1)) * μ {x | u < h x} ∂volume) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (1 / s) * 1 := by gcongr
    _ = ENNReal.ofReal (1 / s) := mul_one _

private lemma lintegral_prod_layercake_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y) :
    let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    ∫⁻ z : X × X, K z * (ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2)) ∂(μ.prod μ) =
      ∫⁻ uv : ℝ × ℝ,
        (∫⁻ z : X × X, K z * ((if uv.1 < f z.1 then (1 : ℝ≥0∞) else 0) *
          (if uv.2 < g z.2 then (1 : ℝ≥0∞) else 0)) ∂(μ.prod μ)) ∂(ν.prod ν) := by
  intro ν
  let F : (X × X) → (ℝ × ℝ) → ℝ≥0∞ := fun z uv =>
    K z * ((if uv.1 < f z.1 then (1 : ℝ≥0∞) else 0) * (if uv.2 < g z.2 then (1 : ℝ≥0∞) else 0))
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : (X × X) × (ℝ × ℝ) => K p.1) := hK.comp measurable_fst
    have h2 : Measurable (fun p : (X × X) × (ℝ × ℝ) =>
        if p.2.1 < f p.1.1 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_snd)
        (hf.comp (measurable_fst.comp measurable_fst))) measurable_const measurable_const
    have h3 : Measurable (fun p : (X × X) × (ℝ × ℝ) =>
        if p.2.2 < g p.1.2 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_snd)
        (hg.comp (measurable_snd.comp measurable_fst))) measurable_const measurable_const
    exact h1.mul (h2.mul h3)
  have hinner : ∀ z : X × X,
      K z * (ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2)) =
        ∫⁻ uv : ℝ × ℝ, F z uv ∂(ν.prod ν) := by
    intro z
    have hFz : Measurable (fun uv : ℝ × ℝ => F z uv) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hFz.aemeasurable]
    have hstep1 : ∀ u : ℝ,
        ∫⁻ v, F z (u, v) ∂ν =
          (K z * (if u < f z.1 then (1 : ℝ≥0∞) else 0)) * ENNReal.ofReal (g z.2) := by
      intro u
      have hm : Measurable (fun v : ℝ => if v < g z.2 then (1 : ℝ≥0∞) else 0) :=
        Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const
      simp only [F, ← mul_assoc]
      rw [lintegral_const_mul (K z * if u < f z.1 then (1 : ℝ≥0∞) else 0) hm,
        ← lintegral_ofReal_eq_layercake (g z.2)]
    simp_rw [hstep1]
    have hm2 : Measurable (fun u : ℝ => if u < f z.1 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    have heq2 : (fun u : ℝ => (K z * (if u < f z.1 then (1 : ℝ≥0∞) else 0)) * ENNReal.ofReal (g z.2)) =
        fun u => (K z * ENNReal.ofReal (g z.2)) * (if u < f z.1 then (1 : ℝ≥0∞) else 0) := by
      funext u; ring
    rw [heq2, lintegral_const_mul _ hm2, ← lintegral_ofReal_eq_layercake (f z.1)]
    have _ := hf_nn z.1
    have _ := hg_nn z.2
    ring
  simp_rw [hinner]
  exact lintegral_lintegral_swap hF_meas.aemeasurable

private lemma lintegral_prod_sets_bound {N : ℕ} {α A : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hαN : α < (N : ℝ)) (hA : 0 < A)
    {E G : Set (EuclideanSpace ℝ (Fin N))} (hE : MeasurableSet E) (hG : MeasurableSet G) :
    let X := EuclideanSpace ℝ (Fin N)
    let μ : Measure X := volume
    let k : X → ℝ := fun z => if z = 0 then 0 else A * ‖z‖ ^ (α - (N : ℝ))
    let cBall : ℝ≥0∞ := ∫⁻ z in Metric.closedBall (0 : X) 1, ENNReal.ofReal (k z) ∂μ
    let Cset : ℝ≥0∞ := cBall + ENNReal.ofReal A
    let θ : ℝ := α / (N : ℝ)
    ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2)) *
        (E.indicator (fun _ => (1 : ℝ≥0∞)) z.1 * G.indicator (fun _ => (1 : ℝ≥0∞)) z.2) ∂(μ.prod μ) ≤
      Cset * min (μ E * (μ G) ^ θ) (μ G * (μ E) ^ θ) := by
  classical
  intro X μ k cBall Cset θ
  obtain ⟨_, hset_bound⟩ := lintegral_kernel_set_bound hN hα hαN hA
  have hk_symm : ∀ z : X, k (-z) = k z := fun z => by
    dsimp only [k]; by_cases hz : z = 0 <;> simp [hz]
  have hF_meas : Measurable (fun z : X × X =>
      ENNReal.ofReal (k (z.1 - z.2)) *
        (E.indicator (fun _ => (1 : ℝ≥0∞)) z.1 * G.indicator (fun _ => (1 : ℝ≥0∞)) z.2)) :=
    (ENNReal.measurable_ofReal.comp (kernel_meas.comp (measurable_fst.sub measurable_snd))).mul
      (((measurable_const.indicator hE).comp measurable_fst).mul
       ((measurable_const.indicator hG).comp measurable_snd))
  have h1 : ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2)) *
      (E.indicator (fun _ => (1 : ℝ≥0∞)) z.1 * G.indicator (fun _ => (1 : ℝ≥0∞)) z.2) ∂(μ.prod μ) ≤
      Cset * (μ E * (μ G) ^ θ) := by
    rw [lintegral_prod _ hF_meas.aemeasurable]
    have hinner : ∀ x : X,
        (∫⁻ y : X, ENNReal.ofReal (k (x - y)) *
          (E.indicator (fun _ => (1 : ℝ≥0∞)) x * G.indicator (fun _ => (1 : ℝ≥0∞)) y) ∂μ) ≤
        E.indicator (fun _ => (1 : ℝ≥0∞)) x * (Cset * (μ G) ^ θ) := by
      intro x
      by_cases hx : x ∈ E
      · simp only [indicator_of_mem hx, one_mul]
        have heq : (fun y : X => ENNReal.ofReal (k (x - y)) * G.indicator (fun _ => (1 : ℝ≥0∞)) y) =
            G.indicator (fun y => ENNReal.ofReal (k (x - y))) := by
          funext y; by_cases hy : y ∈ G <;> simp [hy]
        rw [heq, lintegral_indicator hG]
        exact hset_bound x G hG
      · simp [indicator_of_notMem hx]
    calc
      ∫⁻ x : X, (∫⁻ y : X, ENNReal.ofReal (k (x - y)) *
          (E.indicator (fun _ => (1 : ℝ≥0∞)) x * G.indicator (fun _ => (1 : ℝ≥0∞)) y) ∂μ) ∂μ
        ≤ ∫⁻ x : X, E.indicator (fun _ => (1 : ℝ≥0∞)) x * (Cset * (μ G) ^ θ) ∂μ :=
          lintegral_mono hinner
      _ = (∫⁻ x : X, E.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) * (Cset * (μ G) ^ θ) :=
          lintegral_mul_const _ (measurable_const.indicator hE)
      _ = μ E * (Cset * (μ G) ^ θ) := by
          rw [lintegral_indicator hE, setLIntegral_one]
      _ = Cset * (μ E * (μ G) ^ θ) := by ring
  have h2 : ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2)) *
      (E.indicator (fun _ => (1 : ℝ≥0∞)) z.1 * G.indicator (fun _ => (1 : ℝ≥0∞)) z.2) ∂(μ.prod μ) ≤
      Cset * (μ G * (μ E) ^ θ) := by
    rw [lintegral_prod_symm _ hF_meas.aemeasurable]
    have hinner : ∀ y : X,
        (∫⁻ x : X, ENNReal.ofReal (k (x - y)) *
          (E.indicator (fun _ => (1 : ℝ≥0∞)) x * G.indicator (fun _ => (1 : ℝ≥0∞)) y) ∂μ) ≤
        G.indicator (fun _ => (1 : ℝ≥0∞)) y * (Cset * (μ E) ^ θ) := by
      intro y
      by_cases hy : y ∈ G
      · simp only [indicator_of_mem hy, mul_one]
        have heq : (fun x : X => ENNReal.ofReal (k (x - y)) * E.indicator (fun _ => (1 : ℝ≥0∞)) x) =
            E.indicator (fun x => ENNReal.ofReal (k (y - x))) := by
          funext x
          have hks : k (x - y) = k (y - x) := by rw [← neg_sub, hk_symm]
          by_cases hx : x ∈ E <;> simp [hx, hks]
        rw [heq, lintegral_indicator hE, one_mul]
        exact hset_bound y E hE
      · simp [indicator_of_notMem hy]
    calc
      ∫⁻ y : X, (∫⁻ x : X, ENNReal.ofReal (k (x - y)) *
          (E.indicator (fun _ => (1 : ℝ≥0∞)) x * G.indicator (fun _ => (1 : ℝ≥0∞)) y) ∂μ) ∂μ
        ≤ ∫⁻ y : X, G.indicator (fun _ => (1 : ℝ≥0∞)) y * (Cset * (μ E) ^ θ) ∂μ :=
          lintegral_mono hinner
      _ = (∫⁻ y : X, G.indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ) * (Cset * (μ E) ^ θ) :=
          lintegral_mul_const _ (measurable_const.indicator hG)
      _ = μ G * (Cset * (μ E) ^ θ) := by
          rw [lintegral_indicator hG, setLIntegral_one]
      _ = Cset * (μ G * (μ E) ^ θ) := by ring
  rw [mul_min_of_nonneg _ _ (zero_le : (0 : ℝ≥0∞) ≤ Cset)]
  exact le_min h1 h2

private lemma hls_lintegral_unit {N : ℕ} {α A : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hαN : α < (N : ℝ)) (hA : 0 < A) :
    let X := EuclideanSpace ℝ (Fin N)
    let μ : Measure X := volume
    let k : X → ℝ := fun z => if z = 0 then 0 else A * ‖z‖ ^ (α - (N : ℝ))
    let cBall : ℝ≥0∞ := ∫⁻ z in Metric.closedBall (0 : X) 1, ENNReal.ofReal (k z) ∂μ
    let Cset : ℝ≥0∞ := cBall + ENNReal.ofReal A
    let θ : ℝ := α / (N : ℝ)
    let s : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
    let Chls : ℝ≥0∞ := Cset * ENNReal.ofReal (2 * (1 + θ) ^ (1 - θ) / s ^ (1 + θ))
    Chls ≠ ⊤ ∧
    ∀ f g : X → ℝ, Measurable f → Measurable g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      (∫⁻ x, ENNReal.ofReal ((f x) ^ s) ∂μ) ≤ 1 →
      (∫⁻ x, ENNReal.ofReal ((g x) ^ s) ∂μ) ≤ 1 →
      ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2) * (f z.1 * g z.2)) ∂(μ.prod μ) ≤ Chls := by
  intro X μ k cBall Cset θ s Chls
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hθ0 : 0 < θ := div_pos hα hNpos
  have hθ1 : θ < 1 := (div_lt_one hNpos).mpr hαN
  have hs_eq : s = 2 / (1 + θ) := by dsimp only [s, θ]; field_simp
  have hs_gt1 : 1 < s := by rw [hs_eq, one_lt_div (by linarith)]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  obtain ⟨hCset_ne_top, _⟩ := lintegral_kernel_set_bound hN hα hαN hA
  have hChls_ne_top : Chls ≠ ⊤ := ENNReal.mul_ne_top hCset_ne_top ENNReal.ofReal_ne_top
  refine ⟨hChls_ne_top, ?_⟩
  intro f g hf_meas hg_meas hf_nn hg_nn hf_le1 hg_le1
  have hk_nonneg : ∀ z : X, 0 ≤ k z := fun z => by
    dsimp only [k]; split_ifs
    · exact le_rfl
    · positivity
  let a : ℝ → ℝ≥0∞ := fun u => μ {x : X | u < f x}
  let b : ℝ → ℝ≥0∞ := fun v => μ {y : X | v < g y}
  have ha_meas : Measurable a :=
    Antitone.measurable fun u₁ u₂ hle => measure_mono fun x hx => lt_of_le_of_lt hle hx
  have hb_meas : Measurable b :=
    Antitone.measurable fun v₁ v₂ hle => measure_mono fun y hy => lt_of_le_of_lt hle hy
  let Ia : ℝ≥0∞ := ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1)) * a u ∂volume
  let Ib : ℝ≥0∞ := ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (s - 1)) * b v ∂volume
  have hIa_le : Ia ≤ ENNReal.ofReal (1 / s) := layercake_rpow_bound hs_gt1 hf_meas hf_nn hf_le1
  have hIb_le : Ib ≤ ENNReal.ofReal (1 / s) := layercake_rpow_bound hs_gt1 hg_meas hg_nn hg_le1
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_meas : Measurable (fun z : X × X => ENNReal.ofReal (k (z.1 - z.2))) :=
    ENNReal.measurable_ofReal.comp (kernel_meas.comp (measurable_fst.sub measurable_snd))
  have hLHS_eq :
      ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2) * (f z.1 * g z.2)) ∂(μ.prod μ) =
        ∫⁻ uv : ℝ × ℝ,
          (∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2)) *
            ((if uv.1 < f z.1 then (1 : ℝ≥0∞) else 0) * (if uv.2 < g z.2 then (1 : ℝ≥0∞) else 0))
            ∂(μ.prod μ)) ∂(ν.prod ν) := by
    have hcongr : (fun z : X × X => ENNReal.ofReal (k (z.1 - z.2) * (f z.1 * g z.2))) =
        fun z => ENNReal.ofReal (k (z.1 - z.2)) * (ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2)) := by
      funext z
      rw [ENNReal.ofReal_mul (hk_nonneg _), ENNReal.ofReal_mul (hf_nn _)]
    rw [hcongr]
    exact lintegral_prod_layercake_eq hK_meas hf_meas hg_meas hf_nn hg_nn
  have hprod_bound : ∀ uv : ℝ × ℝ,
      (∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2)) *
        ((if uv.1 < f z.1 then (1 : ℝ≥0∞) else 0) * (if uv.2 < g z.2 then (1 : ℝ≥0∞) else 0))
        ∂(μ.prod μ)) ≤
      Cset * min (a uv.1 * (b uv.2) ^ θ) (b uv.2 * (a uv.1) ^ θ) := by
    intro uv
    have hcongr_uv :
        (fun z : X × X => ENNReal.ofReal (k (z.1 - z.2)) *
          ((if uv.1 < f z.1 then (1 : ℝ≥0∞) else 0) * (if uv.2 < g z.2 then (1 : ℝ≥0∞) else 0))) =
        fun z => ENNReal.ofReal (k (z.1 - z.2)) *
          ({x : X | uv.1 < f x}.indicator (fun _ => (1 : ℝ≥0∞)) z.1 *
           {y : X | uv.2 < g y}.indicator (fun _ => (1 : ℝ≥0∞)) z.2) := by
      funext z
      by_cases h1 : uv.1 < f z.1 <;> by_cases h2 : uv.2 < g z.2 <;>
        simp [h1, h2, indicator]
    rw [hcongr_uv]
    exact lintegral_prod_sets_bound hN hα hαN hA
      (measurableSet_lt measurable_const hf_meas) (measurableSet_lt measurable_const hg_meas)
  have hm1 : Measurable (fun uv : ℝ × ℝ => if uv.1 < uv.2 then b uv.2 * (a uv.1) ^ θ else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hb_meas.comp measurable_snd).mul ((ha_meas.comp measurable_fst).pow_const θ))
      measurable_const
  have hm2 : Measurable (fun uv : ℝ × ℝ => if uv.2 ≤ uv.1 then a uv.1 * (b uv.2) ^ θ else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((ha_meas.comp measurable_fst).mul ((hb_meas.comp measurable_snd).pow_const θ))
      measurable_const
  have h1d_1 :
      ∫⁻ uv : ℝ × ℝ, (if uv.1 < uv.2 then b uv.2 * (a uv.1) ^ θ else 0) ∂(ν.prod ν) ≤
        ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ia ^ θ * Ib := by
    rw [lintegral_prod_symm _ hm1.aemeasurable]
    have heq_v : ∀ v : ℝ,
        (∫⁻ u, (if u < v then b v * (a u) ^ θ else 0) ∂ν) =
          b v * (∫⁻ u in Ioo (0 : ℝ) v, (a u) ^ θ ∂volume) := by
      intro v
      have heq_u : EqOn (fun u : ℝ => if u < v then b v * (a u) ^ θ else 0)
          (fun u => b v * ((Ioo (0 : ℝ) v).indicator (fun u => (a u) ^ θ) u)) (Ioi 0) := by
        intro u hu
        by_cases hlt : u < v
        · simp only [hlt, ↓reduceIte, indicator_of_mem (show u ∈ Ioo 0 v from ⟨hu, hlt⟩)]
        · simp only [hlt, ↓reduceIte, indicator_of_notMem (show u ∉ Ioo 0 v from fun h => hlt h.2),
            mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi heq_u,
        lintegral_const_mul _ ((ha_meas.pow_const θ).indicator measurableSet_Ioo),
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self]
    simp_rw [heq_v]
    have hres := lintegral_one_dim_holder hθ0 hθ1 ha_meas hb_meas
    simpa only [← hs_eq] using hres
  have h1d_2 :
      ∫⁻ uv : ℝ × ℝ, (if uv.2 ≤ uv.1 then a uv.1 * (b uv.2) ^ θ else 0) ∂(ν.prod ν) ≤
        ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ib ^ θ * Ia := by
    rw [lintegral_prod _ hm2.aemeasurable]
    have heq_u : ∀ u : ℝ,
        (∫⁻ v, (if v ≤ u then a u * (b v) ^ θ else 0) ∂ν) =
          a u * (∫⁻ v in Ioo (0 : ℝ) u, (b v) ^ θ ∂volume) := by
      intro u
      have heq_v : EqOn (fun v : ℝ => if v ≤ u then a u * (b v) ^ θ else 0)
          (fun v => a u * ((Ioc (0 : ℝ) u).indicator (fun v => (b v) ^ θ) v)) (Ioi 0) := by
        intro v hv
        by_cases hle : v ≤ u
        · simp only [hle, ↓reduceIte, indicator_of_mem (show v ∈ Ioc 0 u from ⟨hv, hle⟩)]
        · simp only [hle, ↓reduceIte, indicator_of_notMem (show v ∉ Ioc 0 u from fun h => hle h.2),
            mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi heq_v,
        lintegral_const_mul _ ((hb_meas.pow_const θ).indicator measurableSet_Ioc),
        lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simp_rw [heq_u]
    have hres := lintegral_one_dim_holder hθ0 hθ1 hb_meas ha_meas
    simpa only [← hs_eq] using hres
  have hmin_le : ∀ uv : ℝ × ℝ,
      min (a uv.1 * (b uv.2) ^ θ) (b uv.2 * (a uv.1) ^ θ) ≤
        (if uv.1 < uv.2 then b uv.2 * (a uv.1) ^ θ else 0) +
        (if uv.2 ≤ uv.1 then a uv.1 * (b uv.2) ^ θ else 0) := by
    intro uv
    by_cases hlt : uv.1 < uv.2
    · simp only [hlt, not_le.mpr hlt, ↓reduceIte, add_zero]
      exact min_le_right _ _
    · have hle : uv.2 ≤ uv.1 := not_lt.mp hlt
      simp only [hlt, hle, ↓reduceIte, zero_add]
      exact min_le_left _ _
  have hterm_bound : ∀ X1 X2 : ℝ≥0∞, X1 ≤ ENNReal.ofReal (1 / s) → X2 ≤ ENNReal.ofReal (1 / s) →
      ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * X1 ^ θ * X2 ≤
        ENNReal.ofReal ((1 + θ) ^ (1 - θ) / s ^ (1 + θ)) := by
    intro X1 X2 hX1 hX2
    calc
      ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * X1 ^ θ * X2
        ≤ ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * (ENNReal.ofReal (1 / s)) ^ θ * ENNReal.ofReal (1 / s) := by
          gcongr
      _ = ENNReal.ofReal ((1 + θ) ^ (1 - θ) / s ^ (1 + θ)) := by
          rw [ENNReal.ofReal_rpow_of_pos (one_div_pos.mpr hs_pos),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [one_div, Real.inv_rpow hs_pos.le, Real.rpow_add hs_pos, Real.rpow_one]
          field_simp
  calc
    ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2) * (f z.1 * g z.2)) ∂(μ.prod μ)
      = ∫⁻ uv : ℝ × ℝ,
          (∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2)) *
            ((if uv.1 < f z.1 then (1 : ℝ≥0∞) else 0) * (if uv.2 < g z.2 then (1 : ℝ≥0∞) else 0))
            ∂(μ.prod μ)) ∂(ν.prod ν) := hLHS_eq
    _ ≤ ∫⁻ uv : ℝ × ℝ, Cset * min (a uv.1 * (b uv.2) ^ θ) (b uv.2 * (a uv.1) ^ θ) ∂(ν.prod ν) :=
        lintegral_mono hprod_bound
    _ ≤ ∫⁻ uv : ℝ × ℝ, Cset *
          ((if uv.1 < uv.2 then b uv.2 * (a uv.1) ^ θ else 0) +
           (if uv.2 ≤ uv.1 then a uv.1 * (b uv.2) ^ θ else 0)) ∂(ν.prod ν) :=
        lintegral_mono fun uv => by have := hmin_le uv; gcongr
    _ = Cset *
          ((∫⁻ uv : ℝ × ℝ, (if uv.1 < uv.2 then b uv.2 * (a uv.1) ^ θ else 0) ∂(ν.prod ν)) +
           (∫⁻ uv : ℝ × ℝ, (if uv.2 ≤ uv.1 then a uv.1 * (b uv.2) ^ θ else 0) ∂(ν.prod ν))) := by
        have hm12 : Measurable (fun uv : ℝ × ℝ =>
            (if uv.1 < uv.2 then b uv.2 * (a uv.1) ^ θ else 0) +
            (if uv.2 ≤ uv.1 then a uv.1 * (b uv.2) ^ θ else 0)) := hm1.add hm2
        rw [lintegral_const_mul Cset hm12, lintegral_add_left hm1]
    _ ≤ Cset *
          (ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ia ^ θ * Ib +
           ENNReal.ofReal ((1 + θ) ^ (1 - θ)) * Ib ^ θ * Ia) := by
        gcongr
    _ ≤ Cset *
          (ENNReal.ofReal ((1 + θ) ^ (1 - θ) / s ^ (1 + θ)) +
           ENNReal.ofReal ((1 + θ) ^ (1 - θ) / s ^ (1 + θ))) := by
        gcongr
        · exact hterm_bound Ia Ib hIa_le hIb_le
        · exact hterm_bound Ib Ia hIb_le hIa_le
    _ = Chls := by
        dsimp only [Chls]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

end TfcV2H1Aux

open Filter MeasureTheory Set Topology TfcV2H1Aux
open scoped ENNReal

theorem TF153Continuity.V2H1 : (by
    classical
    exact ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let A : ℝ := Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
      let k := fun z : X => if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α - (N : ℝ))
      let pair := fun (f g : X → ℝ) => MeasureTheory.integral μ (fun x =>
        f x * MeasureTheory.integral μ (fun y => k (x-y) * g y))
      let t := ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) + α))
      let normT := fun f : X → ℝ => (MeasureTheory.eLpNorm f t μ).toReal
      ∃ C : ℝ, 0 < C ∧ ∀ f g : X → ℝ,
        MeasureTheory.MemLp f t μ → MeasureTheory.MemLp g t μ →
        MeasureTheory.Integrable (fun z : X × X => k (z.1-z.2) * (f z.1 * g z.2)) (μ.prod μ) ∧
        |pair f g| ≤ C * normT f * normT g ∧
        |pair f f - pair g g| ≤ C * normT (fun x => f x-g x) * (normT f + normT g)) := by
  classical
  intro N α hN hα hαN X μ A k pair t normT
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hA : 0 < A := by
    dsimp only [A]
    have h1 := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
    have h2 := Real.Gamma_pos_of_pos (show 0 < α / 2 by linarith)
    exact div_pos h1 (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.rpow_pos_of_pos (by norm_num) _)) h2)
  let s : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have ht_top : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have htr : t.toReal = s := ENNReal.toReal_ofReal hs_pos.le
  have hk_nonneg : ∀ z : X, 0 ≤ k z := fun z => by
    dsimp only [k]; split_ifs
    · exact le_rfl
    · positivity
  have hk_meas : Measurable k := kernel_meas
  obtain ⟨hChls_ne_top, hhls_unit⟩ := hls_lintegral_unit hN hα hαN hA
  let θ : ℝ := α / (N : ℝ)
  let cBall : ℝ≥0∞ := ∫⁻ z in Metric.closedBall (0 : X) 1, ENNReal.ofReal (k z) ∂μ
  let Cset : ℝ≥0∞ := cBall + ENNReal.ofReal A
  let Chls : ℝ≥0∞ := Cset * ENNReal.ofReal (2 * (1 + θ) ^ (1 - θ) / s ^ (1 + θ))
  let C : ℝ := Chls.toReal + 1
  have hC_pos : 0 < C := by
    dsimp only [C]
    linarith [ENNReal.toReal_nonneg (a := Chls)]
  have hcore : ∀ f g : X → ℝ, MemLp f t μ → MemLp g t μ →
      Integrable (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) ∧
      |pair f g| ≤ C * normT f * normT g := by
    intro f g hf hg
    have hf_ae : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
    have hg_ae : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
    let f₀ : X → ℝ := hf_ae.mk f
    let g₀ : X → ℝ := hg_ae.mk g
    have hf₀_meas : Measurable f₀ := hf_ae.stronglyMeasurable_mk.measurable
    have hg₀_meas : Measurable g₀ := hg_ae.stronglyMeasurable_mk.measurable
    have hfeq : f =ᵐ[μ] f₀ := hf_ae.ae_eq_mk
    have hgeq : g =ᵐ[μ] g₀ := hg_ae.ae_eq_mk
    have hprod_ae : (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2)) =ᵐ[μ.prod μ]
        (fun z : X × X => k (z.1 - z.2) * (f₀ z.1 * g₀ z.2)) := by
      have h1 : (fun z : X × X => f z.1) =ᵐ[μ.prod μ] (fun z : X × X => f₀ z.1) :=
        Measure.quasiMeasurePreserving_fst.ae_eq_comp hfeq
      have h2 : (fun z : X × X => g z.2) =ᵐ[μ.prod μ] (fun z : X × X => g₀ z.2) :=
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hgeq
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz1, hz2]
    have hprod_meas : AEStronglyMeasurable
        (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) := by
      have hm0 : Measurable (fun z : X × X => k (z.1 - z.2) * (f₀ z.1 * g₀ z.2)) :=
        (hk_meas.comp (measurable_fst.sub measurable_snd)).mul
          ((hf₀_meas.comp measurable_fst).mul (hg₀_meas.comp measurable_snd))
      exact hm0.aestronglyMeasurable.congr hprod_ae.symm
    have hlint_bound :
        ∫⁻ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ ∂(μ.prod μ) ≤
          Chls * eLpNorm f t μ * eLpNorm g t μ := by
      have hcongr :
          ∫⁻ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ ∂(μ.prod μ) =
            ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2) * (|f₀ z.1| * |g₀ z.2|)) ∂(μ.prod μ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hprod_ae] with z hz
        rw [hz, ← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk_nonneg _)]
      rw [hcongr]
      by_cases hnf : eLpNorm f t μ = 0
      · have hf0 : f₀ =ᵐ[μ] 0 := hfeq.symm.trans ((eLpNorm_eq_zero_iff ht0).mp hnf)
        have hz0 : (fun z : X × X => ENNReal.ofReal (k (z.1 - z.2) * (|f₀ z.1| * |g₀ z.2|))) =ᵐ[μ.prod μ]
            fun _ => (0 : ℝ≥0∞) := by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf0] with z hz
          have hz' : f₀ z.1 = 0 := hz
          simp [hz']
        rw [lintegral_congr_ae hz0, lintegral_zero]
        exact zero_le
      by_cases hng : eLpNorm g t μ = 0
      · have hg0 : g₀ =ᵐ[μ] 0 := hgeq.symm.trans ((eLpNorm_eq_zero_iff ht0).mp hng)
        have hz0 : (fun z : X × X => ENNReal.ofReal (k (z.1 - z.2) * (|f₀ z.1| * |g₀ z.2|))) =ᵐ[μ.prod μ]
            fun _ => (0 : ℝ≥0∞) := by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp hg0] with z hz
          have hz' : g₀ z.2 = 0 := hz
          simp [hz']
        rw [lintegral_congr_ae hz0, lintegral_zero]
        exact zero_le
      have hnf_top : eLpNorm f t μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
      have hng_top : eLpNorm g t μ ≠ ⊤ := hg.eLpNorm_lt_top.ne
      have ha_pos : 0 < normT f := ENNReal.toReal_pos hnf hnf_top
      have hb_pos : 0 < normT g := ENNReal.toReal_pos hng hng_top
      let f₁ : X → ℝ := fun x => |f₀ x| / normT f
      let g₁ : X → ℝ := fun y => |g₀ y| / normT g
      have hf₁_meas : Measurable f₁ := (continuous_abs.measurable.comp hf₀_meas).div_const _
      have hg₁_meas : Measurable g₁ := (continuous_abs.measurable.comp hg₀_meas).div_const _
      have hnorm_unit : ∀ (h h₀ : X → ℝ), h =ᵐ[μ] h₀ → MemLp h t μ →
          0 < normT h →
          (∫⁻ x, ENNReal.ofReal ((|h₀ x| / normT h) ^ s) ∂μ) ≤ 1 := by
        intro h h₀ hheq hh hnh
        have hnh_top : eLpNorm h t μ ≠ ⊤ := hh.eLpNorm_lt_top.ne
        have heLp_eq : ∫⁻ x, ‖h x‖ₑ ^ s ∂μ = (eLpNorm h t μ) ^ s := by
          rw [eLpNorm_eq_eLpNorm' ht0 ht_top hh.aestronglyMeasurable, eLpNorm', htr,
            ← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
        have hcongr_h : ∫⁻ x, ENNReal.ofReal ((|h₀ x| / normT h) ^ s) ∂μ =
            ENNReal.ofReal ((normT h) ^ (-s)) * ∫⁻ x, ‖h x‖ₑ ^ s ∂μ := by
          have hstep : (fun x : X => ENNReal.ofReal ((|h₀ x| / normT h) ^ s)) =ᵐ[μ]
              (fun x : X => ENNReal.ofReal ((normT h) ^ (-s)) * ‖h x‖ₑ ^ s) := by
            filter_upwards [hheq] with x hx
            rw [← hx, div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hnh.le),
              Real.inv_rpow hnh.le, ← Real.rpow_neg hnh.le, mul_comm,
              ENNReal.ofReal_mul (by positivity), ← Real.norm_eq_abs,
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs_pos.le, ofReal_norm]
          rw [lintegral_congr_ae hstep,
            lintegral_const_mul'' _ (hh.aestronglyMeasurable.eNorm.pow_const s)]
        rw [hcongr_h, heLp_eq, ← ENNReal.ofReal_toReal hnh_top]
        change ENNReal.ofReal ((normT h) ^ (-s)) * (ENNReal.ofReal (normT h)) ^ s ≤ 1
        rw [ENNReal.ofReal_rpow_of_pos hnh, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add hnh, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      have hunit := hhls_unit f₁ g₁ hf₁_meas hg₁_meas
        (fun x => div_nonneg (abs_nonneg _) ha_pos.le)
        (fun y => div_nonneg (abs_nonneg _) hb_pos.le)
        (hnorm_unit f f₀ hfeq hf ha_pos)
        (hnorm_unit g g₀ hgeq hg hb_pos)
      have hrescale :
          ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2) * (|f₀ z.1| * |g₀ z.2|)) ∂(μ.prod μ) =
            ENNReal.ofReal (normT f * normT g) *
              ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2) * (f₁ z.1 * g₁ z.2)) ∂(μ.prod μ) := by
        have hm1 : Measurable (fun z : X × X =>
            ENNReal.ofReal (k (z.1 - z.2) * (f₁ z.1 * g₁ z.2))) :=
          ENNReal.measurable_ofReal.comp ((hk_meas.comp (measurable_fst.sub measurable_snd)).mul
            ((hf₁_meas.comp measurable_fst).mul (hg₁_meas.comp measurable_snd)))
        rw [← lintegral_const_mul _ hm1]
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg ha_pos.le hb_pos.le)]
        congr 1
        dsimp only [f₁, g₁]
        field_simp [ha_pos.ne', hb_pos.ne']
      rw [hrescale]
      calc
        ENNReal.ofReal (normT f * normT g) *
            ∫⁻ z : X × X, ENNReal.ofReal (k (z.1 - z.2) * (f₁ z.1 * g₁ z.2)) ∂(μ.prod μ)
          ≤ ENNReal.ofReal (normT f * normT g) * Chls := by gcongr
        _ = Chls * eLpNorm f t μ * eLpNorm g t μ := by
          rw [ENNReal.ofReal_mul ha_pos.le, ENNReal.ofReal_toReal hnf_top,
            ENNReal.ofReal_toReal hng_top]
          ring
    have hfin : HasFiniteIntegral (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) := by
      refine lt_of_le_of_lt hlint_bound ?_
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hChls_ne_top.lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top
    have hint : Integrable (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) :=
      ⟨hprod_meas, hfin⟩
    have hpair_eq : pair f g = ∫ z : X × X, k (z.1 - z.2) * (f z.1 * g z.2) ∂(μ.prod μ) := by
      rw [integral_prod _ hint]
      dsimp only [pair]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      ring
    have hpair_le : |pair f g| ≤ C * normT f * normT g := by
      rw [hpair_eq]
      have h1 : |∫ z : X × X, k (z.1 - z.2) * (f z.1 * g z.2) ∂(μ.prod μ)| ≤
          ∫ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ ∂(μ.prod μ) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2))
      have h2 : ∫ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ ∂(μ.prod μ) =
          (∫⁻ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ ∂(μ.prod μ)).toReal := by
        have hcon : (∫⁻ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ ∂(μ.prod μ)) =
            ∫⁻ z : X × X, ENNReal.ofReal ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ ∂(μ.prod μ) := by
          refine lintegral_congr fun z => (ofReal_norm _).symm
        rw [hcon, ← ofReal_integral_eq_lintegral_ofReal hint.norm
          (Eventually.of_forall fun _ => norm_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      have h3 : (∫⁻ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ ∂(μ.prod μ)).toReal ≤
          Chls.toReal * normT f * normT g := by
        have hrhs_top : Chls * eLpNorm f t μ * eLpNorm g t μ ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top hChls_ne_top hf.eLpNorm_lt_top.ne) hg.eLpNorm_lt_top.ne
        have hle := ENNReal.toReal_mono hrhs_top hlint_bound
        simpa only [ENNReal.toReal_mul, normT] using hle
      have h4 : Chls.toReal * normT f * normT g ≤ C * normT f * normT g := by
        have hnf0 : 0 ≤ normT f := ENNReal.toReal_nonneg
        have hng0 : 0 ≤ normT g := ENNReal.toReal_nonneg
        dsimp only [C]
        nlinarith [mul_nonneg hnf0 hng0]
      linarith
    exact ⟨hint, hpair_le⟩
  refine ⟨C, hC_pos, ?_⟩
  intro f g hf hg
  obtain ⟨hint_fg, hbound_fg⟩ := hcore f g hf hg
  refine ⟨hint_fg, hbound_fg, ?_⟩
  have hfg_sub : MemLp (fun x => f x - g x) t μ := hf.sub hg
  obtain ⟨hint_ff, _⟩ := hcore f f hf hf
  obtain ⟨hint_gg, _⟩ := hcore g g hg hg
  obtain ⟨hint_sub_f, hbound_sub_f⟩ := hcore (fun x => f x - g x) f hfg_sub hf
  obtain ⟨hint_g_sub, hbound_g_sub⟩ := hcore g (fun x => f x - g x) hg hfg_sub
  have hpair_eq_prod : ∀ u v : X → ℝ,
      Integrable (fun z : X × X => k (z.1 - z.2) * (u z.1 * v z.2)) (μ.prod μ) →
      pair u v = ∫ z : X × X, k (z.1 - z.2) * (u z.1 * v z.2) ∂(μ.prod μ) := by
    intro u v huv
    rw [integral_prod _ huv]
    dsimp only [pair]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  have hdiff_eq : pair f f - pair g g = pair (fun x => f x - g x) f + pair g (fun x => f x - g x) := by
    rw [hpair_eq_prod f f hint_ff, hpair_eq_prod g g hint_gg,
      hpair_eq_prod (fun x => f x - g x) f hint_sub_f,
      hpair_eq_prod g (fun x => f x - g x) hint_g_sub]
    obtain ⟨hint_gf, _⟩ := hcore g f hg hf
    have hsub1 : (∫ z : X × X, k (z.1 - z.2) * ((f z.1 - g z.1) * f z.2) ∂(μ.prod μ)) =
        (∫ z : X × X, k (z.1 - z.2) * (f z.1 * f z.2) ∂(μ.prod μ)) -
        (∫ z : X × X, k (z.1 - z.2) * (g z.1 * f z.2) ∂(μ.prod μ)) := by
      rw [← integral_sub hint_ff hint_gf]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      ring
    have hsub2 : (∫ z : X × X, k (z.1 - z.2) * (g z.1 * (f z.2 - g z.2)) ∂(μ.prod μ)) =
        (∫ z : X × X, k (z.1 - z.2) * (g z.1 * f z.2) ∂(μ.prod μ)) -
        (∫ z : X × X, k (z.1 - z.2) * (g z.1 * g z.2) ∂(μ.prod μ)) := by
      rw [← integral_sub hint_gf hint_gg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      ring
    rw [hsub1, hsub2]
    ring
  rw [hdiff_eq]
  calc
    |pair (fun x => f x - g x) f + pair g (fun x => f x - g x)|
      ≤ |pair (fun x => f x - g x) f| + |pair g (fun x => f x - g x)| := abs_add_le _ _
    _ ≤ C * normT (fun x => f x - g x) * normT f + C * normT g * normT (fun x => f x - g x) :=
        by exact add_le_add hbound_sub_f hbound_g_sub
    _ = C * normT (fun x => f x - g x) * (normT f + normT g) := by ring
