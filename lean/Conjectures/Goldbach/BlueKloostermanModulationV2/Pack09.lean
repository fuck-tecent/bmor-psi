import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 9 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Copyright 2026 UyNewNas. Licensed under Apache-2.0; see LICENSE in this directory.
-/

-- Source: Erdos287/KuznetsovRadial/VectorODE.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial.VectorODE

noncomputable section

open Set
open scoped NNReal

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma system_lipschitz (Z : H →L[ℝ] H) {C : ℝ} (hC : 1 ≤ C) (hZ : ‖Z‖ ≤ C) :
    LipschitzWith ⟨C, zero_le_one.trans hC⟩ (fun x : H × H => (x.2, Z x.1)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change max (dist x.2 y.2) (dist (Z x.1) (Z y.1)) ≤ C * dist x y
  have hf : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hs : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  apply max_le
  · exact hs.trans (le_mul_of_one_le_left dist_nonneg hC)
  · rw [dist_eq_norm, ← map_sub]
    exact (Z.le_opNorm (x.1 - y.1)).trans
      (mul_le_mul hZ (by simpa only [dist_eq_norm] using hf) (norm_nonneg _) (zero_le_one.trans hC))

theorem eq_of_initial_data {V : ℝ → H →L[ℝ] H} {f f' g g' : ℝ → H} (hV : ContinuousOn V (Ioi (0 : ℝ)))
    (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hf' : ∀ y, 0 < y → HasDerivAt f' (V y (f y)) y)
    (hg : ∀ y, 0 < y → HasDerivAt g (g' y) y)
    (hg' : ∀ y, 0 < y → HasDerivAt g' (V y (g y)) y)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hfg : f t₀ = g t₀) (hfg' : f' t₀ = g' t₀) :
    ∀ y, 0 < y → f y = g y ∧ f' y = g' y := by
  intro y hy
  let lo : ℝ := min t₀ y / 2
  let hi : ℝ := max t₀ y + 1
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have htlo : lo < t₀ := by dsimp [lo]; linarith [min_le_left t₀ y, lt_min ht₀ hy]
  have hylo : lo < y := by dsimp [lo]; linarith [min_le_right t₀ y, lt_min ht₀ hy]
  have hthi : t₀ < hi := by dsimp [hi]; linarith [le_max_left t₀ y]
  have hyhi : y < hi := by dsimp [hi]; linarith [le_max_right t₀ y]
  have hnorm : ContinuousOn (fun t => ‖V t‖) (Icc lo hi) :=
    (hV.mono (fun t (ht : t ∈ Icc lo hi) => hlo.trans_le ht.1)).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  let K : ℝ≥0 := ⟨max 1 C, zero_le_one.trans (le_max_left 1 C)⟩
  have hv (t : ℝ) (ht : t ∈ Ioo lo hi) :
      LipschitzOnWith K (fun x : H × H => (x.2, V t x.1)) univ := by
    apply (system_lipschitz (V t) (le_max_left 1 C) ?_).lipschitzOnWith
    exact (hC (mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩)).trans (le_max_right 1 C)
  have hsolF (t : ℝ) (ht : t ∈ Ioo lo hi) :
      HasDerivAt (fun t => (f t, f' t)) (f' t, V t (f t)) t ∧ (f t, f' t) ∈ univ := by
    exact ⟨(hf t (hlo.trans ht.1)).prodMk (hf' t (hlo.trans ht.1)), mem_univ _⟩
  have hsolG (t : ℝ) (ht : t ∈ Ioo lo hi) :
      HasDerivAt (fun t => (g t, g' t)) (g' t, V t (g t)) t ∧ (g t, g' t) ∈ univ := by
    exact ⟨(hg t (hlo.trans ht.1)).prodMk (hg' t (hlo.trans ht.1)), mem_univ _⟩
  have hEq := ODE_solution_unique_of_mem_Ioo hv ⟨htlo, hthi⟩ hsolF hsolG (Prod.ext hfg hfg')
  exact Prod.mk.inj (hEq ⟨hylo, hyhi⟩)

end

end Erdos287.KuznetsovRadial.VectorODE
end
end

-- Source: Erdos287/HolomorphicSieve/GammaTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set

def powerExp (m : ℕ) (x : ℝ) : ℝ := x ^ m * Real.exp (-x)

lemma powerExp_integrable (m : ℕ) : IntegrableOn (powerExp m) (Ioi (0 : ℝ)) := by
  change Integrable (fun x : ℝ => x ^ m * Real.exp (-x)) (volume.restrict (Ioi (0 : ℝ)))
  have hh := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  change Integrable (fun x : ℝ => Real.exp (-x) * x ^ ((m : ℝ) + 1 - 1))
    (volume.restrict (Ioi (0 : ℝ))) at hh
  simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using hh

lemma powerExp_integral (m : ℕ) : (∫ x in Ioi (0 : ℝ), powerExp m x) = m.factorial := by
  rw [← Real.Gamma_nat_eq_factorial m, Real.Gamma_eq_integral (by positivity : (0 : ℝ) < m + 1)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [powerExp, add_sub_cancel_right, Real.rpow_natCast, mul_comm]

lemma powerExp_tail_one (m : ℕ) :
    Real.exp (-1) * m.factorial ≤ ∫ x in Ioi (1 : ℝ), powerExp m x := by
  have hi : IntegrableOn (powerExp m) (Ioi (1 : ℝ)) :=
    (powerExp_integrable m).mono_set (Ioi_subset_Ioi (by norm_num))
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
    (s := Ioi (1 : ℝ)) measurableSet_Ioi
  have hpre : (fun x : ℝ => x + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro hx <;> linarith
  rw [hpre] at hmp
  have hemb : MeasurableEmbedding (fun x : ℝ => x + 1) := (Homeomorph.addRight (1 : ℝ)).measurableEmbedding
  have his : IntegrableOn (fun x : ℝ => powerExp m (x + 1)) (Ioi (0 : ℝ)) :=
    (hmp.integrable_comp_emb hemb).mpr hi
  have heq := hmp.integral_comp hemb (powerExp m)
  rw [← heq, ← powerExp_integral m, ← integral_const_mul]
  apply integral_mono_ae ((powerExp_integrable m).const_mul _) his
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  unfold powerExp
  have he : Real.exp (-(x + 1)) = Real.exp (-1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hp : x ^ m ≤ (x + 1) ^ m := pow_le_pow_left₀ hx.le (by linarith) m
  convert mul_le_mul_of_nonneg_right hp
    (mul_nonneg (Real.exp_pos (-1)).le (Real.exp_pos (-x)).le) using 1; ring

lemma scaled_powerExp_integrable (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (Ici b) := by
  have his : IntegrableOn (fun y : ℝ => powerExp m (a * y)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff (powerExp m) 0 ha).mpr (by simpa using powerExp_integrable m)
  have hi : IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (Ioi (0 : ℝ)) := by
    change Integrable (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (volume.restrict (Ioi (0 : ℝ)))
    convert his.const_mul (a ^ m)⁻¹ using 1
    funext y
    simp only [powerExp, mul_pow]
    field_simp
  exact hi.mono_set (fun y hy => hb.trans_le hy)

lemma scaled_powerExp_tail_lower (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≤ 1) :
    Real.exp (-1) * m.factorial / a ^ (m + 1) ≤
      ∫ y in Ici b, y ^ m * Real.exp (-(a * y)) := by
  have his : IntegrableOn (powerExp m) (Ioi (a * b)) :=
    (powerExp_integrable m).mono_set (Ioi_subset_Ioi (mul_pos ha hb).le)
  have htail : Real.exp (-1) * m.factorial ≤ ∫ x in Ioi (a * b), powerExp m x := by
    apply (powerExp_tail_one m).trans
    apply setIntegral_mono_set his
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (pow_nonneg ((mul_pos ha hb).trans hx).le _) (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall (Ioi_subset_Ioi hab)
  have heq : (∫ y in Ici b, y ^ m * Real.exp (-(a * y))) =
      (a ^ (m + 1))⁻¹ * ∫ x in Ioi (a * b), powerExp m x := by
    rw [integral_Ici_eq_integral_Ioi]
    calc
      _ = (a ^ m)⁻¹ * ∫ y in Ioi b, powerExp m (a * y) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        simp only [powerExp, mul_pow]
        field_simp
      _ = _ := by
        rw [integral_comp_mul_left_Ioi (powerExp m) b ha, smul_eq_mul, pow_succ]
        ring
  rw [heq, div_eq_mul_inv]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr (pow_nonneg ha.le _))

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/KuznetsovRadial/LogShear.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/SpectralGap/CompactApproximation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open Set Metric

theorem totallyBounded_of_compact_approximations {H : Type*} [PseudoMetricSpace H] {S : Set H}
    (hS : ∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧
      ∀ x ∈ S, ∃ y ∈ K, dist x y < ε) : TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨K, hK, happrox⟩ := hS (ε / 2) (half_pos hε)
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨T, hT, ?_⟩
  intro x hx
  obtain ⟨y, hyK, hxy⟩ := happrox x hx
  obtain ⟨z, hzT, hyz⟩ := mem_iUnion₂.mp (hcover hyK)
  apply mem_iUnion₂.mpr
  refine ⟨z, hzT, ?_⟩
  change dist x z < ε
  have hyz' : dist y z < ε / 2 := hyz
  exact (dist_triangle x y z).trans_lt (by linarith)

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/IntervalH1.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set

noncomputable section

lemma interval_integral_sq_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  by_cases he : a = b
  · subst b
    simp
  have hL : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab he)
  let L := b - a
  let D := ∫ t in a..b, g t
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun t => g t ^ 2) volume a b := (hg.pow 2).intervalIntegrable_of_Icc hab
  have hn : 0 ≤ ∫ t in a..b, (L * g t - D) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)
  have hcalc : (∫ t in a..b, (L * g t - D) ^ 2) =
      L ^ 2 * (∫ t in a..b, g t ^ 2) - L * D ^ 2 := by
    have hp (t : ℝ) : (L * g t - D) ^ 2 = L ^ 2 * g t ^ 2 - (2 * L * D) * g t + D ^ 2 := by ring
    simp_rw [hp]
    rw [intervalIntegral.integral_add (hi2.const_mul _ |>.sub (hi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hi2.const_mul _) (hi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    change L ^ 2 * (∫ t in a..b, g t ^ 2) - (2 * L * D) * D + L * D ^ 2 = _
    ring
  rw [hcalc] at hn
  change D ^ 2 ≤ L * ∫ t in a..b, g t ^ 2
  nlinarith

theorem interval_H1_modulus {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖f' t‖ ^ 2 := by
  have hnorm : ‖f b - f a‖ ≤ ∫ t in a..b, ‖f' t‖ := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hab hf _ _
      (hf'.norm.intervalIntegrable_of_Icc hab)
    · intro t ht
      exact (hder t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · exact Filter.Eventually.of_forall (fun t ht => by
        rw [(hder t ⟨ht.1.le, ht.2.le⟩).deriv])
  have hn : 0 ≤ ∫ t in a..b, ‖f' t‖ :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (interval_integral_sq_le hab hf'.norm)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/IntervalH1Bounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set

noncomputable section

theorem interval_H1_modulus_of_range {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ^ 2 ≤ |x - y| * ∫ t in a..b, ‖f' t‖ ^ 2 := by
  wlog hxy : x ≤ y generalizing x y
  · have hh := this hy hx (le_of_not_ge hxy)
    simpa only [norm_sub_rev, abs_sub_comm] using hh
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hmod := interval_H1_modulus hxy (hf.mono hsub) (hf'.mono hsub)
    (fun t ht => hder t (hsub ht))
  have hmono : (∫ t in x..y, ‖f' t‖ ^ 2) ≤ ∫ t in a..b, ‖f' t‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hx.1 hxy hy.2
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((hf'.norm.pow 2).intervalIntegrable_of_Icc hab)
  rw [norm_sub_rev]
  calc
    _ ≤ (y - x) * ∫ t in x..y, ‖f' t‖ ^ 2 := hmod
    _ ≤ (y - x) * ∫ t in a..b, ‖f' t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hxy)
    _ = _ := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring

theorem interval_H1_value_bound {f f' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (b - a) * ‖f x‖ ^ 2 ≤ 2 * (∫ t in a..b, ‖f t‖ ^ 2) +
      2 * (b - a) ^ 2 * ∫ t in a..b, ‖f' t‖ ^ 2 := by
  let E := ∫ t in a..b, ‖f' t‖ ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ‖f x‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 2 * (b - a) * E := by
    have hmod := interval_H1_modulus_of_range hab.le hf hf' hder hx ht
    have habs : |x - t| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩
    have hmod' : ‖f x - f t‖ ^ 2 ≤ (b - a) * E :=
      hmod.trans (mul_le_mul_of_nonneg_right habs hE)
    have htriangle : ‖f x‖ ≤ ‖f t‖ + ‖f x - f t‖ := by
      simpa only [add_sub_cancel] using norm_add_le (f t) (f x - f t)
    nlinarith [norm_nonneg (f x), norm_nonneg (f t), norm_nonneg (f x - f t),
      sq_nonneg (‖f t‖ - ‖f x - f t‖)]
  have hi : IntervalIntegrable (fun t => 2 * ‖f t‖ ^ 2) volume a b :=
    ((hf.norm.pow 2).intervalIntegrable_of_Icc hab.le).const_mul 2
  have hInt := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hi.add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hInt
  simp only [smul_eq_mul] at hInt
  dsimp only [E] at hInt
  nlinarith

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/IntervalH1Compact.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set Metric

noncomputable section

def intervalH1Family (a b C D : ℝ) : Set (BoundedContinuousFunction (Icc a b) ℂ) :=
  {f | ∃ F F' : ℝ → ℂ, ContinuousOn F (Icc a b) ∧ ContinuousOn F' (Icc a b) ∧
    (∀ t ∈ Icc a b, HasDerivAt F (F' t) t) ∧ (∀ t, f t = F t) ∧
    (∫ t in a..b, ‖F t‖ ^ 2) ≤ C ∧ (∫ t in a..b, ‖F' t‖ ^ 2) ≤ D}

theorem isCompact_closure_intervalH1Family {a b C D : ℝ} (hab : a < b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) : IsCompact (closure (intervalH1Family a b C D)) := by
  let B := 2 * C / (b - a) + 2 * (b - a) * D
  let R := 1 + B
  have hL : 0 < b - a := sub_pos.mpr hab
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hin : ∀ (f : BoundedContinuousFunction (Icc a b) ℂ) (t : Icc a b),
      f ∈ intervalH1Family a b C D → f t ∈ closedBall 0 R := by
    intro f t hf
    obtain ⟨F, F', hF, hF', hder, hval, hmass, henergy⟩ := hf
    have hh := interval_H1_value_bound hab hF hF' hder t.property
    have hnorm : ‖F t‖ ^ 2 ≤ B := by
      apply (mul_le_mul_iff_right₀ hL).mp
      have hLB : (b - a) * B = 2 * C + 2 * (b - a) ^ 2 * D := by
        dsimp only [B]
        field_simp
      rw [hLB]
      nlinarith [mul_le_mul_of_nonneg_left henergy (sq_nonneg (b - a))]
    rw [mem_closedBall, dist_zero_right, hval]
    dsimp only [R]
    nlinarith [norm_nonneg (F t)]
  have hequi : Equicontinuous ((↑) : intervalH1Family a b C D → Icc a b → ℂ) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε ^ 2 / (D + 1), by positivity, ?_⟩
    intro y hxy f
    obtain ⟨F, F', hF, hF', hder, hval, hmass, henergy⟩ := f.property
    have hh := interval_H1_modulus_of_range hab.le hF hF' hder x.property y.property
    have hnorm : ‖F x - F y‖ ^ 2 ≤ |x.val - y.val| * D :=
      hh.trans (mul_le_mul_of_nonneg_left henergy (abs_nonneg _))
    have hdist : |x.val - y.val| < ε ^ 2 / (D + 1) := by
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hxy
    have hscaled := (lt_div_iff₀ (show 0 < D + 1 by linarith)).mp hdist
    change dist (f.val x) (f.val y) < ε
    rw [hval, hval, dist_eq_norm]
    nlinarith [norm_nonneg (F x - F y), abs_nonneg (x.val - y.val)]
  exact BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) R)
    (isCompact_closedBall _ _) (intervalH1Family a b C D) hin hequi

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/TauCetiPort/Smooth/DominatedIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-TauCeti.
Authors: The Tau Ceti contributors

Adapted to an arbitrary measure and an open spatial domain for toolchain 4.35.0.
Source: TauCeti eae3d0281f10c1d28b98a69ddeecec5e0144efb2,
TauCeti/Analysis/Calculus/ParametricIntegral/Basic.lean, IteratedFDeriv section.
Header reproduced with characters removed that this platform's file guard forbids.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {u : α → E → F} {s : Set E} {bound : ℕ → α → ℝ}

theorem integral_jet_hasFDerivAt (hs : IsOpen s)
    (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (hmeas : ∀ k x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ k (u a) x) μ)
    (hb : ∀ k, Integrable (bound k) μ)
    (hub : ∀ k, ∀ᵐ a ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (u a) x‖ ≤ bound k a)
    (m : ℕ) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ m (u a) y ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
        (∫ a, iteratedFDeriv ℝ (m + 1) (u a) x ∂μ)) x := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
  have hi (k : ℕ) : Integrable (fun a => iteratedFDeriv ℝ k (u a) x) μ :=
    (hb k).mono' (hmeas k x) ((hub k).mono fun a ha => ha x hx)
  have he : e (∫ a, iteratedFDeriv ℝ (m + 1) (u a) x ∂μ) =
      ∫ a, e (iteratedFDeriv ℝ (m + 1) (u a) x) ∂μ :=
    (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
      e.toLinearIsometry (fun a => iteratedFDeriv ℝ (m + 1) (u a) x)).symm
  rw [he]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := s)
    (F' := fun y a => e (iteratedFDeriv ℝ (m + 1) (u a) y))
    (bound := bound (m + 1)) (hs.mem_nhds hx) (.of_forall (hmeas m)) (hi m)
    (e.continuous.comp_aestronglyMeasurable (hmeas (m + 1) x)) ?_ (hb (m + 1)) ?_
  · filter_upwards [hub (m + 1)] with a ha y hy
    simpa only [LinearIsometryEquiv.norm_map] using ha y hy
  · exact .of_forall fun a y _ =>
      ((hu a).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top m) y).hasFDerivAt

theorem iteratedFDeriv_integral_of_dominated (hs : IsOpen s)
    (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (hmeas : ∀ k x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ k (u a) x) μ)
    (hb : ∀ k, Integrable (bound k) μ)
    (hub : ∀ k, ∀ᵐ a ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (u a) x‖ ≤ bound k a)
    (k : ℕ) {x : E} (hx : x ∈ s) :
    iteratedFDeriv ℝ k (fun y => ∫ a, u a y ∂μ) x =
      ∫ a, iteratedFDeriv ℝ k (u a) x ∂μ := by
  induction k generalizing x with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.integral_comp_comm
      (fun a => u a x)).symm
  | succ k ih =>
    have he : iteratedFDeriv ℝ k (fun y => ∫ a, u a y ∂μ) =ᶠ[𝓝 x]
        (fun y => ∫ a, iteratedFDeriv ℝ k (u a) y ∂μ) := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq,
      (integral_jet_hasFDerivAt hs hu hmeas hb hub k hx).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

theorem contDiffOn_integral_of_dominated (hs : IsOpen s)
    (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (hmeas : ∀ k x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ k (u a) x) μ)
    (hb : ∀ k, Integrable (bound k) μ)
    (hub : ∀ k, ∀ᵐ a ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (u a) x‖ ≤ bound k a) :
    ContDiffOn ℝ ∞ (fun y => ∫ a, u a y ∂μ) s := by
  apply contDiffOn_of_differentiableOn
  intro k _
  apply DifferentiableOn.congr (f := fun y => ∫ a, iteratedFDeriv ℝ k (u a) y ∂μ)
  · intro x hx
    exact (integral_jet_hasFDerivAt hs hu hmeas hb hub k hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [iteratedFDerivWithin_of_isOpen k hs hx,
      iteratedFDeriv_integral_of_dominated hs hu hmeas hb hub k hx]

end

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/HolomorphicPoincare/NativeBessel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

def besselSeries (ν : ℕ) (u : ℂ) : ℂ :=
  ∑' j : ℕ, u ^ j / ((j.factorial : ℂ) * ((ν + j).factorial : ℂ))

lemma regularizedHGFunCoeff_nat (ν j : ℕ) :
    Complex.regularizedHGFunCoeff 0 {(ν : ℂ) + 1} j =
      1 / ((j.factorial : ℂ) * ((ν + j).factorial : ℂ)) := by
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton]
  rw [show (ν : ℂ) + 1 + j = ((ν + j : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial]

lemma regularizedHGFun_nat_eq_besselSeries (ν : ℕ) (u : ℂ) :
    Complex.regularizedHGFun 0 {(ν : ℂ) + 1} u = besselSeries ν u := by
  change (∑' j : ℕ, Complex.regularizedHGFunSeries 0 {(ν : ℂ) + 1} j (fun _ => u)) = _
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, regularizedHGFunCoeff_nat, besselSeries]
  apply tsum_congr
  intro j
  ring

lemma summable_besselSeries (ν : ℕ) (u : ℂ) :
    Summable (fun j : ℕ => u ^ j / ((j.factorial : ℂ) * ((ν + j).factorial : ℂ))) := by
  have hh : Summable (fun j : ℕ =>
      Complex.regularizedHGFunSeries 0 {(ν : ℂ) + 1} j (fun _ => u)) :=
    (Complex.regularizedHGFunSeries 0 {(ν : ℂ) + 1}).summable
      (by simp [Complex.radius_regularizedHGFunSeries_zero_eq_top])
  apply hh.congr
  intro j
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, regularizedHGFunCoeff_nat]
  ring

theorem besselJ_nat_eq_series (ν : ℕ) (z : ℂ) :
    Complex.besselJ ν (2 * z) = z ^ ν * besselSeries ν (-z ^ 2) := by
  rw [Complex.besselJ, Complex.cpow_natCast, regularizedHGFun_nat_eq_besselSeries]
  congr 2 <;> ring

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/Kloosterman/HarcosPowerSum.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright 2026 UyNewNas. Licensed under Apache-2.0; see LICENSE in this directory.
Adapted from subfish-zhou/goldbach-lean, commit
9d4c3a4010d42aedd9e7231bf94386019cfffccc.
Changes: module paths, namespace, documentation and toolchain 4.35 simplifier names adapted.
Header reproduced with characters removed that this platform's file guard forbids.
-/
section
noncomputable section

namespace Erdos287.Kloosterman

open Filter Finset
open scoped Topology

theorem harcos_cesaro_powers_tendsto_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k)
      atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      ‖((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k‖ ≤
        (n : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), geom_sum_eq hz1, norm_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_pow, norm_one]
        have := pow_le_one₀ (n := n) (norm_nonneg z) hz
        linarith
  apply squeeze_zero_norm hbound
  simpa using
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (2 / ‖z - 1‖))

theorem harcos_cesaro_powers_tendsto {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k)
      atTop (𝓝 (if z = 1 then 1 else 0)) := by
  classical
  by_cases hz1 : z = 1
  · subst z
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1)).cesaro_smul
  · simpa only [ite_eq_right hz1] using harcos_cesaro_powers_tendsto_zero hz hz1

theorem harcos_norm_le_of_finset_power_sum_bound {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {R C : ℝ} (hR : 0 < R)
    (hbound : ∀ᶠ n : ℕ in atTop, ‖∑ i ∈ s, z i ^ n‖ ≤ C * R ^ n) :
    ∀ i ∈ s, ‖z i‖ ≤ R := by
  classical
  intro i hi
  by_contra hbad
  have hiR : R < ‖z i‖ := lt_of_not_ge hbad
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k ↦ ‖z k‖) ⟨i, hi⟩
  have hjR : R < ‖z j‖ := hiR.trans_le (hmax i hi)
  have hjpos : 0 < ‖z j‖ := hR.trans hjR
  have hj0 : z j ≠ 0 := norm_pos_iff.mp hjpos
  have hratio : 0 ≤ R / ‖z j‖ := div_nonneg hR.le (norm_nonneg _)
  have hratio1 : R / ‖z j‖ < 1 := (div_lt_one hjpos).mpr hjR
  have hdecay : Tendsto (fun n : ℕ ↦ C * (R / ‖z j‖) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio hratio1).const_mul C
  have hzero : Tendsto (fun n : ℕ ↦ ∑ k ∈ s, (z k / z j) ^ n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdecay
    filter_upwards [hbound] with n hn
    calc
      ‖∑ k ∈ s, (z k / z j) ^ n‖ = ‖∑ k ∈ s, z k ^ n‖ / ‖z j‖ ^ n := by
        simp_rw [div_pow, div_eq_mul_inv]
        rw [← Finset.sum_mul, norm_mul, norm_inv, norm_pow]
      _ ≤ C * R ^ n / ‖z j‖ ^ n :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = C * (R / ‖z j‖) ^ n := by rw [div_pow]; ring
  have hterm (k : ι) (hk : k ∈ s) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ m ∈ range n, (z k / z j) ^ m)
        atTop (𝓝 (if z k / z j = 1 then 1 else 0)) := by
    apply harcos_cesaro_powers_tendsto
    rw [norm_div]
    exact (div_le_one hjpos).mpr (hmax k hk)
  have hlimit := tendsto_finsetSum s hterm
  have hmeans :
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ m ∈ range n, ∑ k ∈ s, (z k / z j) ^ m) =
      (fun n : ℕ ↦ ∑ k ∈ s, ((n : ℝ)⁻¹) • ∑ m ∈ range n, (z k / z j) ^ m) := by
    funext n
    rw [Finset.sum_comm, Finset.smul_sum]
  have heq := tendsto_nhds_unique (hmeans ▸ hzero.cesaro_smul) hlimit
  rw [Finset.sum_boole] at heq
  have hcard : 0 < (s.filter (fun k ↦ z k / z j = 1)).card :=
    Finset.card_pos.mpr ⟨j, by simp [hj, hj0]⟩
  exact (Nat.ne_of_gt hcard) (by exact_mod_cast heq.symm)

end Erdos287.Kloosterman
end
end

-- Source: Erdos287/SpectralResolution/ComplexLinear.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complexContinuousCalculus_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (z : ℂ) (f : C(spectrum ℝ R, ℂ)) :
    complexContinuousCalculus R hR (z • f) = z • complexContinuousCalculus R hR f := by
  have hre : continuousRealPart (z • f) = z.re • continuousRealPart f - z.im • continuousImaginaryPart f := by
    ext r
    change (z * f r).re = z.re * (f r).re - z.im * (f r).im
    exact Complex.mul_re z (f r)
  have him : continuousImaginaryPart (z • f) = z.im • continuousRealPart f + z.re • continuousImaginaryPart f := by
    ext r
    change (z * f r).im = z.im * (f r).re + z.re * (f r).im
    rw [Complex.mul_im]
    ring
  have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
    simpa only [mul_comm] using (Complex.re_add_im z).symm
  simp only [complexContinuousCalculus, hre, him, map_sub, map_add, map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [hz]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]
  match_scalars <;> ring_nf
  all_goals try rw [Complex.I_sq]
  all_goals simp [sub_eq_add_neg, add_comm]

end Erdos287.SpectralResolution
end
end

-- Source: Erdos287/SpectralResolution/ComplexCommuting.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complexContinuousCalculus_commute (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℂ] H) (hT : Commute R T) (f : C(spectrum ℝ R, ℂ)) :
    Commute (complexContinuousCalculus R hR f) T := by
  have hre := IsSelfAdjoint.commute_cfcHom hR hR hT (continuousRealPart f)
  have him := IsSelfAdjoint.commute_cfcHom hR hR hT (continuousImaginaryPart f)
  exact hre.add_left (him.smul_left Complex.I)

end Erdos287.SpectralResolution
end
end

-- Source: Erdos287/DoubleHeight/SonineBetaMoments.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

def evenBetaMoment (j k : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..1, r ^ (2 * j) * (1 - r ^ 2) ^ k

theorem evenBetaMoment_recurrence (j k : ℕ) :
    ((2 * j : ℕ) + 1 : ℝ) * evenBetaMoment j (k + 1) =
      2 * ((k : ℝ) + 1) * evenBetaMoment (j + 1) k := by
  let f : ℝ → ℝ := fun r ↦ r ^ (2 * j + 1) * (1 - r ^ 2) ^ (k + 1)
  let df : ℝ → ℝ := fun r ↦ ((2 * j : ℕ) + 1 : ℝ) * (r ^ (2 * j) * (1 - r ^ 2) ^ (k + 1)) -
    (2 * ((k : ℝ) + 1)) * (r ^ (2 * (j + 1)) * (1 - r ^ 2) ^ k)
  have hd (r : ℝ) : HasDerivAt f (df r) r := by
    have h₁ := (hasDerivAt_id r).pow (2 * j + 1)
    have h₂ := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)).pow (k + 1)
    convert h₁.mul h₂ using 1
    · funext x
      simp only [f, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq]
    · simp only [df, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        Nat.reduceSub, mul_one, sub_zero, zero_sub]
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      simp only [pow_succ]
      ring
  have hc : Continuous df := by dsimp [df]; fun_prop
  have hftc : (∫ r in (0 : ℝ)..1, df r) = 0 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r) (hc.intervalIntegrable 0 1)
    simpa only [f, one_pow, one_mul, sub_self, pow_succ, zero_mul, mul_zero, sub_zero] using hh
  dsimp only [df] at hftc
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun r : ℝ ↦ ((2 * j : ℕ) + 1 : ℝ) *
      (r ^ (2 * j) * (1 - r ^ 2) ^ (k + 1)))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun r : ℝ ↦ (2 * ((k : ℝ) + 1)) *
      (r ^ (2 * (j + 1)) * (1 - r ^ 2) ^ k))).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

theorem integral_even_pow_one_sub_sq_pow (j k : ℕ) :
    (∫ r in (0 : ℝ)..1, r ^ (2 * j) * (1 - r ^ 2) ^ k) =
      (2 : ℝ) ^ (2 * k + 1) * (Nat.factorial (2 * j) : ℝ) * (Nat.factorial k : ℝ) *
        (Nat.factorial (j + k + 1) : ℝ) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (2 * j + 2 * k + 2) : ℝ)) := by
  change evenBetaMoment j k = _
  induction k generalizing j with
  | zero =>
    simp only [evenBetaMoment, pow_zero, mul_one, integral_pow,
      one_pow, zero_pow (by omega : 2 * j + 1 ≠ 0), sub_zero,
      Nat.mul_zero, Nat.add_zero, pow_one, Nat.factorial_zero, Nat.cast_one]
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega,
      Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j), Nat.factorial_succ j]
    push_cast
    field_simp
    <;> ring
  | succ k ih =>
    apply mul_left_cancel₀ (by positivity : ((2 * j : ℕ) + 1 : ℝ) ≠ 0)
    rw [evenBetaMoment_recurrence, ih (j + 1)]
    rw [show (j + 1) + k + 1 = j + (k + 1) + 1 by omega,
      show 2 * (j + 1) + 2 * k + 2 = 2 * j + 2 * (k + 1) + 2 by omega,
      show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
      Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j),
      Nat.factorial_succ j, Nat.factorial_succ k,
      show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    push_cast
    field_simp
    <;> ring

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/DoubleHeight/SonineScaledMoments.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

theorem integral_even_pow_sub_sq_pow (j k : ℕ) (s : ℝ) :
    (∫ r in (0 : ℝ)..s, r ^ (2 * j) * (s ^ 2 - r ^ 2) ^ k) =
      s ^ (2 * j + 2 * k + 1) * evenBetaMoment j k := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (f := fun r : ℝ ↦ r ^ (2 * j) * (s ^ 2 - r ^ 2) ^ k) (a := 0) (b := 1) s
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [← h]
  have hpoint (r : ℝ) : (s * r) ^ (2 * j) * (s ^ 2 - (s * r) ^ 2) ^ k =
      s ^ (2 * j + 2 * k) * (r ^ (2 * j) * (1 - r ^ 2) ^ k) := by
    rw [show s ^ 2 - (s * r) ^ 2 = s ^ 2 * (1 - r ^ 2) by ring,
      mul_pow, mul_pow, ← pow_mul, pow_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  unfold evenBetaMoment
  rw [pow_succ]
  ring

theorem integral_even_pow_sub_sq_pow_factorial (j k : ℕ) (s : ℝ) :
    (∫ r in (0 : ℝ)..s, r ^ (2 * j) * (s ^ 2 - r ^ 2) ^ k) =
      s ^ (2 * j + 2 * k + 1) *
        ((2 : ℝ) ^ (2 * k + 1) * (Nat.factorial (2 * j) : ℝ) * (Nat.factorial k : ℝ) *
          (Nat.factorial (j + k + 1) : ℝ) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (2 * j + 2 * k + 2) : ℝ))) := by
  rw [integral_even_pow_sub_sq_pow]
  congr 1
  exact integral_even_pow_one_sub_sq_pow j k

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignHankelShiftCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

def hankelShiftRadius (q : ℝ) : ℝ := Real.sqrt (1 + q ^ 2)

lemma hasDerivAt_hankelShiftRadius (q : ℝ) :
    HasDerivAt hankelShiftRadius (q / Real.sqrt (1 + q ^ 2)) q := by
  have hh := ((hasDerivAt_pow 2 q).const_add 1).sqrt (by positivity : 1 + q ^ 2 ≠ 0)
  convert hh using 1
  · funext r
    rfl
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

lemma hankelShiftRadius_injOn : InjOn hankelShiftRadius (Ioi 0) := by
  intro q hq r hr he
  have hs := congrArg (fun t : ℝ => t ^ 2) he
  simp only [hankelShiftRadius, Real.sq_sqrt (by positivity : 0 ≤ 1 + q ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + r ^ 2)] at hs
  exact (sq_eq_sq₀ hq.le hr.le).mp (by linarith only [hs])

lemma hankelShiftRadius_image : hankelShiftRadius '' Ioi 0 = Ioi 1 := by
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    apply (Real.lt_sqrt zero_le_one).mpr
    nlinarith only [sq_pos_of_pos hq]
  · intro ht
    change 1 < t at ht
    have hp : 0 < t ^ 2 - 1 := by nlinarith only [ht]
    refine ⟨Real.sqrt (t ^ 2 - 1), Real.sqrt_pos.mpr hp, ?_⟩
    rw [hankelShiftRadius, Real.sq_sqrt hp.le,
      show 1 + (t ^ 2 - 1) = t ^ 2 by ring,
      Real.sqrt_sq (by linarith only [ht] : 0 ≤ t)]

theorem integral_hankelShiftRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ q in Ioi (0 : ℝ), q • f (hankelShiftRadius q)) =
      ∫ t in Ioi (1 : ℝ), t • f t := by
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun q _ => (hasDerivAt_hankelShiftRadius q).hasDerivWithinAt)
    hankelShiftRadius_injOn (fun t => t • f t)
  rw [hankelShiftRadius_image] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  dsimp only
  rw [abs_of_pos (div_pos hq (Real.sqrt_pos.mpr (by positivity))), smul_smul]
  congr 1
  exact (div_mul_cancel₀ q (Real.sqrt_pos.mpr (by positivity : 0 < 1 + q ^ 2)).ne').symm

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignAngularRational.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

theorem integral_arctan_coordinates (f : ℝ → ℝ) :
    (∫ θ : ℝ in (-(Real.pi / 2))..(Real.pi / 2), f θ) =
      ∫ t : ℝ, (1 / (1 + t ^ 2)) * f (Real.arctan t) := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  have hh := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt)
    Real.arctan_injective.injOn f
  rw [image_univ, Real.range_arctan, setIntegral_univ] at hh
  rw [hh]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    rw [abs_of_pos (by positivity : 0 < 1 / (1 + t ^ 2))]
    rfl)

theorem integral_angular_laplace_cos {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (∫ θ : ℝ in 0..Real.pi, a / (a ^ 2 + q ^ 2 * (Real.cos θ) ^ 2)) =
      Real.pi / Real.sqrt (a ^ 2 + q ^ 2) := by
  let f : ℝ → ℝ := fun θ => a / (a ^ 2 + q ^ 2 * (Real.cos θ) ^ 2)
  let b := Real.sqrt (a ^ 2 + q ^ 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos ha, sq_nonneg q])
  have hb2 : b ^ 2 = a ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hp : Function.Periodic f Real.pi := by
    intro θ
    simp only [f, Real.cos_add_pi, neg_sq]
  have hper := hp.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  rw [zero_add, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at hper
  change (∫ θ : ℝ in 0..Real.pi, f θ) = Real.pi / b
  rw [← hper, integral_arctan_coordinates]
  have he (t : ℝ) : (1 / (1 + t ^ 2)) * f (Real.arctan t) =
      (a / b ^ 2) * (1 + (a / b * t) ^ 2)⁻¹ := by
    dsimp only [f]
    rw [Real.cos_sq_arctan]
    have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hden : a ^ 2 + q ^ 2 / (1 + t ^ 2) ≠ 0 := by positivity
    have hden2 : (1 + (a / b * t) ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [ht, hden, hden2, hb.ne']
    nlinarith [hb2]
  simp_rw [he]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq,
    abs_of_pos (div_pos ha hb)]
  field_simp
  <;> ring

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignMehlerConvolution.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

lemma cosh_sub_inverse_product (v u : ℝ) :
    (1 / Real.cosh (v - u)) * (1 / Real.cosh u) =
      Real.cosh v / ((Real.cosh v) ^ 2 + (Real.sinh u) ^ 2) +
        (Real.sinh v * Real.sinh u) /
          (Real.cosh u * ((Real.cosh v) ^ 2 + (Real.sinh u) ^ 2)) := by
  have hi : (Real.cosh v * Real.cosh u - Real.sinh v * Real.sinh u) *
      (Real.cosh v * Real.cosh u + Real.sinh v * Real.sinh u) =
        (Real.cosh v) ^ 2 + (Real.sinh u) ^ 2 := by
    calc
      _ = (Real.cosh v) ^ 2 * ((Real.cosh u) ^ 2 - (Real.sinh u) ^ 2) +
          ((Real.cosh v) ^ 2 - (Real.sinh v) ^ 2) * (Real.sinh u) ^ 2 := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, Real.cosh_sq_sub_sinh_sq]; ring
  have hden : Real.cosh v * Real.cosh u - Real.sinh v * Real.sinh u ≠ 0 := by
    rw [← Real.cosh_sub]
    exact (Real.cosh_pos _).ne'
  have hq : (Real.cosh v) ^ 2 + (Real.sinh u) ^ 2 ≠ 0 := by positivity
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hh : 1 / (Real.cosh v * Real.cosh u - Real.sinh v * Real.sinh u) =
      (Real.cosh v * Real.cosh u + Real.sinh v * Real.sinh u) /
        ((Real.cosh v) ^ 2 + (Real.sinh u) ^ 2) := by
    apply (eq_div_iff hq).mpr
    rw [← hi]
    field_simp
  rw [Real.cosh_sub, hh]
  field_simp
  <;> ring

def mehlerAngleHeight (A θ : ℝ) : ℝ := Real.arsinh (A * Real.cos θ)

def mehlerAngleWeight (A θ : ℝ) : ℝ := 1 / Real.cosh (mehlerAngleHeight A θ)

def mehlerOddAngle (v A θ : ℝ) : ℝ :=
  (Real.sinh v * (A * Real.cos θ)) /
    (Real.sqrt (1 + (A * Real.cos θ) ^ 2) * ((Real.cosh v) ^ 2 + (A * Real.cos θ) ^ 2))

lemma mehlerAngle_kernel_eq (v A θ : ℝ) :
    (1 / Real.cosh (v - mehlerAngleHeight A θ)) * mehlerAngleWeight A θ =
      Real.cosh v / ((Real.cosh v) ^ 2 + A ^ 2 * (Real.cos θ) ^ 2) + mehlerOddAngle v A θ := by
  rw [mehlerAngleWeight, cosh_sub_inverse_product]
  simp only [mehlerAngleHeight, Real.sinh_arsinh, Real.cosh_arsinh, mehlerOddAngle, mul_pow]

lemma integral_mehlerOddAngle (v A : ℝ) : (∫ θ : ℝ in 0..Real.pi, mehlerOddAngle v A θ) = 0 := by
  have he (θ : ℝ) : mehlerOddAngle v A (Real.pi - θ) = -mehlerOddAngle v A θ := by
    simp only [mehlerOddAngle, Real.cos_pi_sub, mul_neg, neg_sq, mul_neg, neg_div]
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
    (mehlerOddAngle v A) Real.pi
  simp_rw [he] at hh
  rw [intervalIntegral.integral_neg] at hh
  simp only [sub_self, sub_zero] at hh
  linear_combination -hh / 2

lemma continuous_mehlerAngleHeight (A : ℝ) : Continuous (mehlerAngleHeight A) := by
  unfold mehlerAngleHeight
  exact Real.continuous_arsinh.comp
    ((continuous_const : Continuous (fun _ : ℝ => A)).mul Real.continuous_cos)

lemma continuous_mehlerAngleWeight (A : ℝ) : Continuous (mehlerAngleWeight A) :=
  continuous_const.div (Real.continuous_cosh.comp (continuous_mehlerAngleHeight A))
    (fun θ => (Real.cosh_pos _).ne')

lemma continuous_mehlerOddAngle (v A : ℝ) : Continuous (mehlerOddAngle v A) := by
  unfold mehlerOddAngle
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro θ
  have hs : 0 < Real.sqrt (1 + (A * Real.cos θ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < (Real.cosh v) ^ 2 + (A * Real.cos θ) ^ 2 := by positivity
  exact (mul_pos hs hc).ne'

theorem integral_mehlerAngle_sech (v A : ℝ) :
    (∫ θ : ℝ in 0..Real.pi,
      (1 / Real.cosh (v - mehlerAngleHeight A θ)) * mehlerAngleWeight A θ) =
        Real.pi / Real.sqrt (1 + A ^ 2 + (Real.sinh v) ^ 2) := by
  simp_rw [mehlerAngle_kernel_eq]
  have hc : Continuous (fun θ : ℝ =>
      Real.cosh v / ((Real.cosh v) ^ 2 + A ^ 2 * (Real.cos θ) ^ 2)) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro θ
    have hh : 0 < (Real.cosh v) ^ 2 + A ^ 2 * (Real.cos θ) ^ 2 := by positivity
    exact hh.ne'
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((continuous_mehlerOddAngle v A).intervalIntegrable _ _), integral_mehlerOddAngle,
    (add_zero), integral_angular_laplace_cos (Real.cosh_pos v) A]
  congr 2
  nlinarith only [Real.cosh_sq_sub_sinh_sq v]

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/TauCetiPort/Beta/SecondKind.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors, Codex

Adapted from TauCeti at eae3d0281f10c1d28b98a69ddeecec5e0144efb2:
Analysis/Calculus/RealCharts, SpecialFunctions/Beta/Substitution,
and SpecialFunctions/Gamma/MellinBarnes/Basic.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

namespace Erdos287.TauCetiPort.Beta

open Set MeasureTheory Complex

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

lemma strictMonoOn_div_one_sub : StrictMonoOn (fun u : α => u / (1 - u)) (Iio 1) := by
  intro u hu v hv huv
  rw [div_lt_div_iff₀ (sub_pos.2 hu) (sub_pos.2 hv)]
  nlinarith

lemma image_div_one_sub_Ioo {u0 : α} (hu1 : u0 < 1) :
    (fun u : α => u / (1 - u)) '' Ioo u0 1 = Ioi (u0 / (1 - u0)) := by
  have heq : EqOn (fun u : α => u / (1 - u)) ((· - 1) ∘ (·⁻¹) ∘ (1 - ·)) (Ioo u0 1) :=
    fun u hu => by
      have : (1 : α) - u ≠ 0 := (sub_pos.2 hu.2).ne'
      simp only [Function.comp_apply]
      field_simp
      ring
  have h0 : (0 : α) < 1 - u0 := sub_pos.2 hu1
  rw [heq.image_eq, image_comp, image_comp, image_const_sub_Ioo, sub_self, image_inv_eq_inv,
    inv_Ioo_0_left h0, image_sub_const_Ioi]
  congr 1
  field_simp
  ring

lemma hasDerivAt_div_one_sub {u : 𝕜} (hu : u ≠ 1) :
    HasDerivAt (fun t : 𝕜 => t / (1 - t)) ((1 - u) ^ 2)⁻¹ u :=
  ((hasDerivAt_id' u).div ((hasDerivAt_id' u).const_sub 1)
    (sub_ne_zero.2 hu.symm)).congr_deriv (by ring)

theorem integral_Ioi_eq_integral_div_one_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) {ρ : ℝ} (hρ : ρ < 1) :
    ∫ v in Ioi (ρ / (1 - ρ)), f v =
      ∫ u in Ioo ρ 1, ((1 - u) ^ 2)⁻¹ • f (u / (1 - u)) := by
  rw [← image_div_one_sub_Ioo hρ]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_div_one_sub hu.2.ne).hasDerivWithinAt)
    (strictMonoOn_div_one_sub.monotoneOn.mono Ioo_subset_Iio_self) f

theorem integrableOn_Ioi_iff_integrableOn_div_one_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) {ρ : ℝ} (hρ : ρ < 1) :
    IntegrableOn f (Ioi (ρ / (1 - ρ))) ↔
      IntegrableOn (fun u ↦ ((1 - u) ^ 2)⁻¹ • f (u / (1 - u))) (Ioo ρ 1) := by
  rw [← image_div_one_sub_Ioo hρ]
  exact integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_div_one_sub hu.2.ne).hasDerivWithinAt)
    (strictMonoOn_div_one_sub.monotoneOn.mono Ioo_subset_Iio_self) f

theorem inv_sq_smul_div_cpow_smul_one_add_cpow (s a : ℂ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u < 1) :
    ((1 - u) ^ 2)⁻¹ •
        (((u / (1 - u) : ℝ) : ℂ) ^ (s - 1) *
          (1 + ((u / (1 - u) : ℝ) : ℂ)) ^ (-a)) =
      (u : ℂ) ^ (s - 1) * (1 - (u : ℂ)) ^ (a - s - 1) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  have hd : ((1 - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1u.ne'
  have hbase : 1 + ((u / (1 - u) : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ)⁻¹ := by
    have hd' : (1 : ℂ) - (u : ℂ) ≠ 0 := by exact_mod_cast h1u.ne'
    push_cast
    field_simp [hd']
    <;> ring
  have hsq : (((1 - u : ℝ) : ℂ) ^ 2)⁻¹ = ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) := by
    rw [cpow_neg, cpow_two]
  have hdiv : ((u / (1 - u) : ℝ) : ℂ) ^ (s - 1) =
      (u : ℂ) ^ (s - 1) * ((1 - u : ℝ) : ℂ) ^ (-(s - 1)) := by
    rw [ofReal_div, div_eq_mul_inv, ← ofReal_inv,
      mul_cpow_ofReal_nonneg hu0 (inv_nonneg.mpr h1u.le), ofReal_inv,
      inv_cpow_ofReal_nonneg h1u.le, ← cpow_neg]
  rw [real_smul, hbase, ofReal_inv, ofReal_pow, hdiv,
    inv_cpow_ofReal_nonneg h1u.le, hsq, ← cpow_neg, neg_neg]
  calc
    _ = (u : ℂ) ^ (s - 1) *
        (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) * ((1 - u : ℝ) : ℂ) ^ (-(s - 1)) *
          ((1 - u : ℝ) : ℂ) ^ a) := by ring
    _ = _ := by
      rw [← cpow_add _ _ hd, ← cpow_add _ _ hd]
      congr 2
      · push_cast
        ring
      · ring

theorem secondBeta {s a : ℂ} (hs : 0 < s.re) (hsa : s.re < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-a)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-a)) =
        Gamma s * Gamma (a - s) / Gamma a := by
  have has : 0 < (a - s).re := by simpa using hsa
  have hbeta : IntegrableOn (fun u : ℝ =>
      (u : ℂ) ^ (s - 1) * (1 - (u : ℂ)) ^ (a - s - 1)) (Ioo 0 1) := by
    have h := betaIntegral_convergent hs has
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.mono_set Ioo_subset_Ioc_self
  have hchart := integrableOn_Ioi_iff_integrableOn_div_one_sub
    (fun t : ℝ => (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-a))
    (ρ := 0) zero_lt_one
  constructor
  · simpa only [zero_div] using hchart.mpr (hbeta.congr_fun
      (fun u hu => (inv_sq_smul_div_cpow_smul_one_add_cpow s a hu.1.le hu.2).symm)
      measurableSet_Ioo)
  · have heq := integral_Ioi_eq_integral_div_one_sub
      (fun t : ℝ => (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-a))
      (ρ := 0) zero_lt_one
    simp only [zero_div] at heq
    rw [heq, setIntegral_congr_fun measurableSet_Ioo
      (fun u hu => inv_sq_smul_div_cpow_smul_one_add_cpow s a hu.1.le hu.2),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← betaIntegral, betaIntegral_eq_Gamma_mul_div _ _ hs has, add_sub_cancel]

end Erdos287.TauCetiPort.Beta
end
end
end

-- Source: Erdos287/LogTanhFourier/SechAlgebra.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 500000 in
lemma sech_exp_quotient (u : ℝ) :
    2 * Real.exp u / (1 + Real.exp (2 * u)) = (Real.cosh u)⁻¹ := by
  rw [Real.cosh_eq, Real.exp_neg,
    show Real.exp (2 * u) = Real.exp u ^ 2 by rw [two_mul, Real.exp_add, pow_two]]
  have he := Real.exp_pos u
  field_simp
  <;> ring

end
end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/LogTanhFourier/Sech.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology FourierTransform

end
end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignMehlerFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology FourierTransform


set_option maxHeartbeats 700000 in
def mehlerSechJoint (A : ℝ) (vθ : ℝ × ℝ) : ℂ :=
  (Real.cosh (vθ.1 - mehlerAngleHeight A vθ.2) : ℂ)⁻¹ * (mehlerAngleWeight A vθ.2 : ℂ)

set_option maxHeartbeats 700000 in
def mehlerRow (A v : ℝ) : ℂ := ((1 / Real.sqrt (1 + A ^ 2 + (Real.sinh v) ^ 2) : ℝ) : ℂ)

set_option maxHeartbeats 700000 in
lemma integral_mehlerSechJoint (A v : ℝ) :
    (∫ θ : ℝ in Ioc 0 Real.pi, mehlerSechJoint A (v, θ)) = (Real.pi : ℂ) * mehlerRow A v := by
  have he (θ : ℝ) : mehlerSechJoint A (v, θ) =
      (((1 / Real.cosh (v - mehlerAngleHeight A θ)) * mehlerAngleWeight A θ : ℝ) : ℂ) := by
    simp only [mehlerSechJoint, Complex.ofReal_mul, one_div, Complex.ofReal_inv]
  simp_rw [he]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_ofReal,
    integral_mehlerAngle_sech]
  simp only [mehlerRow, Complex.ofReal_div, Complex.ofReal_one]
  ring

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/LogTanhFourier/SechComplex.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

lemma sech_complex_beta_pullback (ν : ℂ) (u : ℝ) :
    (2 * Real.exp (2 * u)) •
        ((Real.exp (2 * u) : ℂ) ^ ((1 + ν) / 2 - 1) *
          (1 + (Real.exp (2 * u) : ℂ)) ^ (-1 : ℂ)) =
      Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ) := by
  have he : (Real.exp (2 * u) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_ne_zero (2 * u))
  have hp : ((2 * u : ℝ) : ℂ) * ((1 + ν) / 2 - 1) =
      ((-u : ℝ) : ℂ) + ν * (u : ℂ) := by push_cast; ring
  rw [Complex.cpow_def_of_ne_zero he, ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp, hp, Complex.exp_add, ← Complex.ofReal_exp, Complex.cpow_neg_one,
    Complex.real_smul]
  have hreal : 2 * Real.exp (2 * u) * Real.exp (-u) /
      (1 + Real.exp (2 * u)) = (Real.cosh u)⁻¹ := by
    rw [mul_assoc, ← Real.exp_add, show 2 * u + -u = u by ring]
    exact sech_exp_quotient u
  have hq : (2 * Real.exp (2 * u) : ℂ) * ↑(Real.exp (-u)) *
      (1 + (Real.exp (2 * u) : ℂ))⁻¹ = (Real.cosh u : ℂ)⁻¹ := by
    calc
      _ = ((2 * Real.exp (2 * u) * Real.exp (-u) /
          (1 + Real.exp (2 * u)) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hreal, Complex.ofReal_inv]
  calc
    _ = Complex.exp (ν * (u : ℂ)) *
        ((2 * Real.exp (2 * u) : ℂ) * ↑(Real.exp (-u)) *
          (1 + (Real.exp (2 * u) : ℂ))⁻¹) := by push_cast; ring
    _ = _ := by rw [hq, div_eq_mul_inv]

theorem sech_complex_integral (ν : ℂ) (hν : |ν.re| < 1) :
    Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ)) ∧
      (∫ u : ℝ, Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ)) =
        (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * ν / 2) := by
  let s : ℂ := (1 + ν) / 2
  let G : ℝ → ℂ := fun y => (y : ℂ) ^ (s - 1) * (1 + (y : ℂ)) ^ (-1 : ℂ)
  let F : ℝ → ℂ := fun v => Real.exp v • G (Real.exp v)
  have hs : s.re = (1 + ν.re) / 2 := by simp [s, Complex.add_re]
  have hb := TauCetiPort.Beta.secondBeta (s := s) (a := 1)
    (by rw [hs]; have := (abs_lt.mp hν).1; linarith)
    (by rw [hs]; have := (abs_lt.mp hν).2; norm_num; linarith)
  have hi : Integrable F := (integrable_comp_exp G).mpr hb.1
  have hpoint (u : ℝ) : (2 : ℝ) • F (2 * u) =
      Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ) := by
    dsimp only [F, G, s]
    rw [smul_smul]
    exact sech_complex_beta_pullback ν u
  constructor
  · exact ((hi.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).smul (2 : ℝ)).congr
      (Filter.Eventually.of_forall hpoint)
  · calc
      _ = ∫ u : ℝ, (2 : ℝ) • F (2 * u) := integral_congr_ae
        (Filter.Eventually.of_forall (fun u => (hpoint u).symm))
      _ = (2 : ℝ) • (|(2 : ℝ)⁻¹| • ∫ v : ℝ, F v) := by
        rw [integral_smul, Measure.integral_comp_mul_left]
      _ = ∫ v : ℝ, F v := by norm_num [smul_smul]; ring
      _ = ∫ y in Ioi (0 : ℝ), G y := integral_comp_exp G
      _ = Complex.Gamma s * Complex.Gamma (1 - s) := by
        simpa only [Complex.Gamma_one, div_one] using hb.2
      _ = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) :=
        Complex.Gamma_mul_Gamma_one_sub s
      _ = _ := by
        have hs' : (Real.pi : ℂ) * s =
            (Real.pi : ℂ) * ν / 2 + (Real.pi : ℂ) / 2 := by dsimp [s]; ring
        rw [hs', Complex.sin_add_pi_div_two]

end
end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/TauCetiPort/Smooth/InverseMoment/MultiplierEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory SpectralResolution
open scoped CompactlySupported


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma real_multiplier_energy_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t) (q : C(spectrum ℝ M, ℝ)) (x : H) :
    (inner ℂ (cfcHom hM q x) (M (cfcHom hM q x))).re ≤
      ‖q‖ ^ 2 * (inner ℂ x (M x)).re := by
  let μ := scalarMeasure M hM x
  let idf : C(spectrum ℝ M, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ M)
  have hi := integral_scalarMeasure M hM x idf
  rw [show cfcHom hM idf = M from cfcHom_id hM] at hi
  rw [continuous_multiplier_energy, ← hi, ← integral_const_mul]
  apply integral_mono
  · exact (show C_c(spectrum ℝ M, ℝ) from
      ⟨⟨_, continuous_subtype_val.mul (q.continuous.pow 2)⟩,
        HasCompactSupport.of_compactSpace _⟩).integrable
  · exact (show C_c(spectrum ℝ M, ℝ) from
      ⟨⟨_, continuous_const.mul continuous_subtype_val⟩,
        HasCompactSupport.of_compactSpace _⟩).integrable
  · intro t
    change (t : ℝ) * q t ^ 2 ≤ ‖q‖ ^ 2 * (t : ℝ)
    have hq : q t ^ 2 ≤ ‖q‖ ^ 2 := by
      have h := q.norm_coe_le_norm t
      rw [Real.norm_eq_abs] at h
      nlinarith [sq_abs (q t), abs_nonneg (q t), norm_nonneg q]
    simpa only [mul_comm (‖q‖ ^ 2)] using mul_le_mul_of_nonneg_left hq (hpos t t.prop)

theorem energy_dual_real_multiplier (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t) (g : H) (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ x : H, ‖inner ℂ x g‖ ^ 2 ≤ C * (inner ℂ x (M x)).re)
    (q : C(spectrum ℝ M, ℝ)) (x : H) :
    ‖inner ℂ x (cfcHom hM q g)‖ ^ 2 ≤
      (C * ‖q‖ ^ 2) * (inner ℂ x (M x)).re := by
  have hs := (real_cfcHom_isSelfAdjoint M hM q).isSymmetric x g
  change inner ℂ (cfcHom hM q x) g = inner ℂ x (cfcHom hM q g) at hs
  rw [← hs]
  exact (hdual _).trans ((mul_le_mul_of_nonneg_left
    (real_multiplier_energy_le M hM hpos q x) hC).trans_eq (mul_assoc _ _ _).symm)

end Erdos287.TauCetiPort.Smooth
end
end
end

-- Source: Erdos287/ClassicalDI/Selberg/Quadratic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma polarized_integral_self (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : spectrum ℝ M → ℝ) (u : H) :
    polarizedValue (fun w => ∫ t, F t ∂scalarMeasure M hM w) u u =
      ((∫ t, F t ∂scalarMeasure M hM u : ℝ) : ℂ) := by
  have hs (a : ℂ) : (∫ t, F t ∂scalarMeasure M hM (a • u)) =
      ‖a‖^2 * ∫ t, F t ∂scalarMeasure M hM u := by
    rw [scalarMeasure_smul, integral_smul_nnreal_measure]
    rfl
  have h₁ : u+u = (2 : ℂ) • u := by module
  have h₂ : u-u = (0 : ℂ) • u := by simp
  have h₃ : u+Complex.I • u = (1+Complex.I) • u := by module
  have h₄ : u-Complex.I • u = (1-Complex.I) • u := by module
  simp only [polarizedValue, h₁, h₂, h₃, h₄]
  rw [hs, hs, hs, hs]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

lemma spectrumMatrixSpectralIntegral_self_re (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : spectrum ℝ M → ℂ) (u : H) :
    (spectrumMatrixSpectralIntegral M hM F u u).re = ∫ t, (F t).re ∂scalarMeasure M hM u := by
  simp only [spectrumMatrixSpectralIntegral, polarized_integral_self,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/SpectralProbe/ExceptionalBalance.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/ExceptionalSingleBalance.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

end Erdos287.SpectralProbe
end
end

