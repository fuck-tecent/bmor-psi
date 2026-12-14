import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack43
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack48

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 49 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Adapted from Erdos287/KuznetsovRadial/SameSignNeumannIntegral.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest budget)
open Erdos287.KuznetsovRadial (weightedJProduct norm_weightedJProduct_le nAtiveJNat neumannKernel
  neumannKernel_eq_lommel)
open BlueMod.SearsW.BesselTransform (besselIntegral_integrable holomorphicTransform_eq_logIntegral
  derivativeBudget_nonneg integral_norm_le_derivativeBudget)


set_option maxHeartbeats 800000 in
def neumannKernelSourceTerm {a b : ℝ} (g : WinTest a b) (z : ℂ) (k : ℕ) (u : ℝ) : ℂ :=
  2 * weightedJProduct (2 * k + 1) z (Real.exp u) * g.profile u

set_option maxHeartbeats 800000 in
def neumannKernelSourceMajorant {a b : ℝ} (_g : WinTest a b) (z : ℂ) (n : ℕ) : ℝ :=
  (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp (b ^ 2 / 3)) *
    (‖z‖ * |b| / 2) ^ n / (n.factorial : ℝ)

set_option maxHeartbeats 800000 in
lemma neumannKernelSourceMajorant_nonneg {a b : ℝ} (g : WinTest a b) (z : ℂ) (n : ℕ) :
    0 ≤ neumannKernelSourceMajorant g z n := by
  unfold neumannKernelSourceMajorant
  positivity

set_option maxHeartbeats 800000 in
lemma summable_neumannKernelSourceMajorant {a b : ℝ} (g : WinTest a b) (z : ℂ) :
    Summable (fun k : ℕ => neumannKernelSourceMajorant g z (2 * k + 1)) := by
  have hs : Summable (neumannKernelSourceMajorant g z) := by
    change Summable (fun n : ℕ =>
      (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp (b ^ 2 / 3)) *
        (‖z‖ * |b| / 2) ^ n / (n.factorial : ℝ))
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (‖z‖ * |b| / 2)).mul_left
      (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp (b ^ 2 / 3))
  exact hs.comp_injective (by intro m₁ m₂ h; change 2 * m₁ + 1 = 2 * m₂ + 1 at h; omega)

set_option maxHeartbeats 800000 in
lemma norm_neumannKernelSourceTerm_le {a b : ℝ} (g : WinTest a b) (z : ℂ) (k : ℕ) (u : ℝ) :
    ‖neumannKernelSourceTerm g z k u‖ ≤
      neumannKernelSourceMajorant g z (2 * k + 1) * ‖g.profile u‖ := by
  by_cases hu : g.profile u = 0
  · simp only [neumannKernelSourceTerm, hu, mul_zero, norm_zero, le_refl]
  have hu' : Real.exp u ≤ b := (g.window u hu).2
  have hy : ‖((Real.exp u : ℝ) : ℂ)‖ ≤ |b| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
    exact hu'.trans (le_abs_self b)
  have hy2 : ‖((Real.exp u : ℝ) : ℂ)‖ ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hE : Real.exp (‖((Real.exp u : ℝ) : ℂ)‖ ^ 2 / 3) ≤ Real.exp (b ^ 2 / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  have hzy : ‖z‖ * ‖((Real.exp u : ℝ) : ℂ)‖ / 2 ≤ ‖z‖ * |b| / 2 := by gcongr
  have hh := norm_weightedJProduct_le (2 * k + 1) z (Real.exp u)
  rw [neumannKernelSourceTerm, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left hh (by norm_num)).trans
  unfold neumannKernelSourceMajorant
  calc
    _ ≤ 2 * ((Real.exp (‖z‖ ^ 2 / 3) * Real.exp (b ^ 2 / 3)) *
        (‖z‖ * |b| / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma neumannKernelSourceTerm_eq_const {a b : ℝ} (g : WinTest a b) (z : ℂ) (k : ℕ) :
    neumannKernelSourceTerm g z k = fun u : ℝ =>
      (2 * ((2 * k + 1 : ℕ) : ℂ) * nAtiveJNat (2 * k + 1) z) *
        (Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) (Real.exp u) * g.profile u) := by
  funext u
  unfold neumannKernelSourceTerm weightedJProduct nAtiveJNat
  ring

set_option maxHeartbeats 800000 in
lemma integrable_neumannKernelSourceTerm {a b : ℝ} (g : WinTest a b) (z : ℂ) (k : ℕ) :
    Integrable (neumannKernelSourceTerm g z k) := by
  rw [neumannKernelSourceTerm_eq_const]
  exact (besselIntegral_integrable g _).const_mul _

set_option maxHeartbeats 800000 in
lemma integral_neumannKernelSourceTerm {a b : ℝ} (g : WinTest a b) (z : ℂ) (k : ℕ) :
    (∫ u : ℝ, neumannKernelSourceTerm g z k u) = neumannTerm g (2 * k + 1) z := by
  rw [neumannKernelSourceTerm_eq_const, integral_const_mul, ← holomorphicTransform_eq_logIntegral]
  unfold neumannTerm nAtiveJNat
  ring

set_option maxHeartbeats 800000 in
lemma summable_integral_norm_neumannKernelSourceTerm {a b : ℝ} (g : WinTest a b) (z : ℂ) :
    Summable (fun k : ℕ => ∫ u : ℝ, ‖neumannKernelSourceTerm g z k u‖) := by
  have hD := derivativeBudget_nonneg g
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) _
    ((summable_neumannKernelSourceMajorant g z).mul_right (budget g))
  intro k
  have hM := neumannKernelSourceMajorant_nonneg g z (2 * k + 1)
  calc
    _ ≤ ∫ u : ℝ, neumannKernelSourceMajorant g z (2 * k + 1) * ‖g.profile u‖ := by
      exact integral_mono_ae (integrable_neumannKernelSourceTerm g z k).norm
        (g.integrable.norm.const_mul _) (Eventually.of_forall (norm_neumannKernelSourceTerm_le g z k))
    _ = neumannKernelSourceMajorant g z (2 * k + 1) * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hM

set_option maxHeartbeats 800000 in
theorem neumannProjection_eq_kernelIntegral {a b : ℝ} (g : WinTest a b) (z : ℂ) :
    neumannProjection g z = ∫ u : ℝ, neumannKernel z (Real.exp u) * g.profile u := by
  unfold neumannProjection
  simp_rw [← integral_neumannKernelSourceTerm g z]
  rw [integral_tsum_of_summable_integral_norm
    (integrable_neumannKernelSourceTerm g z) (summable_integral_norm_neumannKernelSourceTerm g z)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [neumannKernelSourceTerm, neumannKernel, tsum_mul_right]

set_option maxHeartbeats 800000 in
theorem neumannProjection_eq_lommelIntegral {a b : ℝ} (g : WinTest a b) {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = ∫ u : ℝ,
      (((x : ℂ) * (Real.exp u : ℂ) *
          ((x : ℂ) * nAtiveJNat 1 x * nAtiveJNat 0 (Real.exp u) -
            (Real.exp u : ℂ) * nAtiveJNat 0 x * nAtiveJNat 1 (Real.exp u))) /
        ((x : ℂ) ^ 2 - (Real.exp u : ℂ) ^ 2)) * g.profile u := by
  rw [neumannProjection_eq_kernelIntegral]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (Real.log x)] with u hu
  have hxy : (x : ℂ) ^ 2 ≠ (Real.exp u : ℂ) ^ 2 := by
    intro h
    have hR : x ^ 2 = (Real.exp u) ^ 2 := by exact_mod_cast h
    have he : Real.exp u = x := by nlinarith [Real.exp_pos u]
    have hh := congrArg Real.log he
    exact hu (by simpa only [Real.log_exp] using hh)
  rw [neumannKernel_eq_lommel (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne') hxy]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignHankelProjection.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
theorem neumannProjection_eq_hankelZeroLowIntegral {Y Y' : ℝ} (g : WinTest Y Y') {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = ∫ u : ℝ,
      ((x : ℂ) * (Real.exp u : ℂ) * hankelZeroLowKernel x (Real.exp u)) * g.profile u := by
  rw [neumannProjection_eq_kernelIntegral]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (Real.log x)] with u hu
  have hxy : (x : ℂ) ^ 2 ≠ (Real.exp u : ℂ) ^ 2 := by
    intro h
    have hR : x ^ 2 = (Real.exp u) ^ 2 := by exact_mod_cast h
    have he : Real.exp u = x := by nlinarith [Real.exp_pos u]
    have hh := congrArg Real.log he
    exact hu (by simpa only [Real.log_exp] using hh)
  rw [neumannKernel_eq_hankelZeroLowKernel (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne') hxy]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignHankelLowIntegral.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_logIntegral {Y Y' : ℝ} (g : WinTest Y Y') (s : ℝ) :
    hankelSourceTransform g s = ∫ u : ℝ,
      (Real.exp u : ℂ) * nAtiveJNat 0 ((s * Real.exp u : ℝ) : ℂ) * g.profile u := by
  rw [hankelSourceTransform, ← integral_comp_exp]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [WinTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Algebra.smul_def]
  change (Real.exp u : ℂ) * (nAtiveJNat 0 ((s : ℂ) * (Real.exp u : ℂ)) * g.profile u) = _
  push_cast
  ring

set_option maxHeartbeats 800000 in
def lowHankelSourceKernel {Y Y' : ℝ} (g : WinTest Y Y') (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * nAtiveJNat 0 ((x * p.1 : ℝ) : ℂ) *
    ((Real.exp p.2 : ℂ) * nAtiveJNat 0 ((p.1 * Real.exp p.2 : ℝ) : ℂ) * g.profile p.2)

set_option maxHeartbeats 800000 in
lemma norm_lowHankelSourceKernel_le {Y Y' : ℝ} (g : WinTest Y Y') (x : ℝ) (p : ℝ × ℝ) :
    ‖lowHankelSourceKernel g x p‖ ≤ |p.1| * (Real.exp p.2 * ‖g.profile p.2‖) := by
  have hx := norm_nAtiveJNat_zero_real_le_one (x * p.1)
  have hy := norm_nAtiveJNat_zero_real_le_one (p.1 * Real.exp p.2)
  rw [lowHankelSourceKernel, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos p.2)]
  calc
    _ ≤ |p.1| * 1 * (Real.exp p.2 * 1 * ‖g.profile p.2‖) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma integrable_lowHankelSourceKernel {Y Y' : ℝ} (g : WinTest Y Y') (x : ℝ) :
    Integrable (lowHankelSourceKernel g x)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  have hr : IntegrableOn (fun r : ℝ => |r|) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (continuous_abs.intervalIntegrable 0 1)
  have hu : Integrable (fun u : ℝ => Real.exp u * ‖g.profile u‖) := by
    have hc : Continuous (fun u : ℝ => Real.exp u * ‖g.profile u‖) := by
      have hgc := g.smooth.continuous
      fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  have hc : Continuous (lowHankelSourceKernel g x) := by
    unfold lowHankelSourceKernel
    have hgc := g.smooth.continuous
    exact ((Complex.continuous_ofReal.comp continuous_fst).mul ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))).mul (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_fst.mul (Real.continuous_exp.comp continuous_snd))))).mul (hgc.comp continuous_snd))
  exact (hr.mul_prod hu).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (norm_lowHankelSourceKernel_le g x))

set_option maxHeartbeats 800000 in
lemma integral_lowHankelSourceKernel_left {Y Y' : ℝ} (g : WinTest Y Y') (x u : ℝ) :
    (∫ r : ℝ in Ioc 0 1, lowHankelSourceKernel g x (r, u)) =
      ((Real.exp u : ℂ) * hankelZeroLowKernel x (Real.exp u)) * g.profile u := by
  rw [hankelZeroLowKernel, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [mul_comm (Real.exp u : ℂ), ← integral_mul_const, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  simp only [lowHankelSourceKernel, Prod.fst, Prod.snd, Complex.ofReal_mul]
  rw [mul_comm (r : ℂ) (Real.exp u : ℂ)]
  ring

set_option maxHeartbeats 800000 in
lemma integral_lowHankelSourceKernel_right {Y Y' : ℝ} (g : WinTest Y Y') (x r : ℝ) :
    (∫ u : ℝ, lowHankelSourceKernel g x (r, u)) =
      (r : ℂ) * nAtiveJNat 0 ((x * r : ℝ) : ℂ) * hankelSourceTransform g r := by
  rw [hankelSourceTransform_logIntegral, ← integral_const_mul]
  rfl

set_option maxHeartbeats 800000 in
theorem neumannProjection_eq_lowHankelIntegral {Y Y' : ℝ} (g : WinTest Y Y') {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = (x : ℂ) * ∫ r : ℝ in 0..1,
      nAtiveJNat 0 ((x * r : ℝ) : ℂ) * ((r : ℂ) * hankelSourceTransform g r) := by
  rw [neumannProjection_eq_hankelZeroLowIntegral g hx]
  calc
    _ = (x : ℂ) * ∫ u : ℝ, ∫ r : ℝ in Ioc 0 1, lowHankelSourceKernel g x (r, u) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by dsimp only; rw [integral_lowHankelSourceKernel_left]; ring)
    _ = (x : ℂ) * ∫ r : ℝ in Ioc 0 1, ∫ u : ℝ, lowHankelSourceKernel g x (r, u) := by
      rw [integral_integral_swap (f := fun r u : ℝ => lowHankelSourceKernel g x (r, u))
        (integrable_lowHankelSourceKernel g x)]
    _ = _ := by
      simp_rw [integral_lowHankelSourceKernel_right]
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by ring)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignHankelComplement.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def hankelContinuousComplement {Y Y' : ℝ} (g : WinTest Y Y') (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ s : ℝ in Ioi 1,
    nAtiveJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s)

set_option maxHeartbeats 800000 in
lemma integrable_hankelInverse_kernel {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (x : ℝ) :
    IntegrableOn (fun s : ℝ => nAtiveJNat 0 ((x * s : ℝ) : ℂ) *
      ((s : ℂ) * hankelSourceTransform g s)) (Ioi 0) := by
  have hc : Continuous (fun s : ℝ => nAtiveJNat 0 ((x * s : ℝ) : ℂ)) := by exact (continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  exact (integrable_hankelSourceTransform_weight g hY).bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (fun s => norm_nAtiveJNat_zero_real_le_one (x * s)))

set_option maxHeartbeats 800000 in
theorem physical_eq_neumannProjection_add_hankelContinuousComplement {Y Y' : ℝ} (g : WinTest Y Y')
    (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    g.physical x = neumannProjection g x + hankelContinuousComplement g x := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (integrable_hankelInverse_kernel g hY x)
    (by norm_num : (0 : ℝ) ≤ 1)
  have hi := hankelSourceTransform_inverse g hY hx
  have hl := neumannProjection_eq_lowHankelIntegral g hx
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [hankelContinuousComplement, hl]
  calc
    _ = (x : ℂ) * ∫ s : ℝ in Ioi 0,
        nAtiveJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s) := by
      rw [← hi]
      field_simp
    _ = _ := by linear_combination (x : ℂ) * hsplit

set_option maxHeartbeats 800000 in
theorem hankelContinuousComplement_eq_physical_sub_neumannProjection {Y Y' : ℝ} (g : WinTest Y Y')
    (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    hankelContinuousComplement g x = g.physical x - neumannProjection g x := by
  rw [physical_eq_neumannProjection_add_hankelContinuousComplement g hY hx]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/SameCont.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Set Filter
open scoped Topology
open Erdos287.BesselTransform (sameSignTransform sameSignKernel sameSignKernelSlabBudget
  sameSignKernelSlabBudget_nonneg norm_sameSignKernel_slab continuousAt_sameSignKernel_zero_pos
  continuousAt_sameSignKernel_nonzero_pos)
open BlueMod.SearsW.BesselTransform (integrable_sameSignKernel_nonzero aestronglyMeasurable_sameSignKernel_zero
  sameSignTransform_eq_logIntegral continuous_sameSignTransform_real)


set_option maxHeartbeats 800000 in
lemma continuous_sameSignKernel_exceptional_quarter {x : ℝ} (hx : 0 < x) :
    Continuous (fun r : Icc (0 : ℝ) (1 / 4) => sameSignKernel ((r.val : ℂ) * Complex.I) x) := by
  have hi : Continuous (fun r : Icc (0 : ℝ) (1 / 4) => (r.val : ℂ) * Complex.I) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r.val = 0
  · have hh := continuousAt_sameSignKernel_zero_pos hx
    exact ContinuousAt.comp_of_eq hh hi.continuousAt (by simp [hr])
  · have hrpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    have hsin : 0 < Real.sin (Real.pi * r.val) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, r.property.2])
    have hs : Complex.sinh ((Real.pi : ℂ) * ((r.val : ℂ) * Complex.I)) ≠ 0 := by
      rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin.ne') Complex.I_ne_zero
    exact (continuousAt_sameSignKernel_nonzero_pos hx
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero) hs).comp
        (f := fun s : Icc (0 : ℝ) (1 / 4) => (s.val : ℂ) * Complex.I) (x := r) hi.continuousAt

set_option maxHeartbeats 800000 in
theorem continuous_sameSignTransform_exceptional_quarter {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Continuous (fun r : Icc (0 : ℝ) (1 / 4) =>
      sameSignTransform g.physical ((r.val : ℂ) * Complex.I)) := by
  simp_rw [sameSignTransform_eq_logIntegral]
  let C := c4Const a b + sameSignKernelSlabBudget a b
  have hc4 := SearsW.BesselTransform.c4Const_nonneg a b
  have hS := sameSignKernelSlabBudget_nonneg a b
  apply continuous_of_dominated (bound := fun u => C * ‖g.profile u‖)
  · intro r
    by_cases hr : r.val = 0
    · simpa only [hr, Complex.ofReal_zero, zero_mul] using aestronglyMeasurable_sameSignKernel_zero g
    · exact (integrable_sameSignKernel_nonzero g
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)).aestronglyMeasurable
  · intro r
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hw := g.window u hu
      by_cases hr : r.val = 0
      · have hh := norm_sameSignKernel_slab ha ⟨hw.1, hw.2⟩ 0
        simp only [hr, Complex.ofReal_zero, zero_mul] at hh ⊢
        dsimp only [C]
        linarith
      · have hpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
        have hh := (norm_sameSignKernel_exc_le (Real.exp_pos u) hpos r.property.2).trans
          (jDerivBudget_le_window ha ⟨hw.1, hw.2⟩)
        dsimp only [C]
        linarith
  · exact g.integrable.norm.const_mul C
  · apply Eventually.of_forall
    intro u
    exact (continuous_sameSignKernel_exceptional_quarter (Real.exp_pos u)).mul continuous_const

set_option maxHeartbeats 800000 in
theorem continuousOn_crkMult_one {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    ContinuousOn (crkMult 1 g.physical) (Ici (3 / 16)) := by
  set A : ℝ → ℂ := fun e => sameSignTransform g.physical (Real.sqrt (e - 1 / 4) : ℂ) /
    (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ) with hA
  set B : ℝ → ℂ := fun e => sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
    (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ) with hB
  have hcA : Continuous A := by
    refine ((continuous_sameSignTransform_real g ha).comp (by fun_prop)).div (by fun_prop) fun e => ?_
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hsq : ∀ e ∈ Icc (3 / 16 : ℝ) (1 / 4), Real.sqrt (1 / 4 - e) ∈ Icc (0 : ℝ) (1 / 4) := by
    intro e he
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [he.1])
  have hcB : ContinuousOn B (Icc (3 / 16) (1 / 4)) := by
    have h1 : ContinuousOn (fun e => sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I))
        (Icc (3 / 16) (1 / 4)) := by
      have hc := (continuous_sameSignTransform_exceptional_quarter g ha).comp
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1 / 4) (h := by norm_num)).comp
          (show Continuous (fun e : ℝ => Real.sqrt (1 / 4 - e)) by fun_prop))
      refine hc.continuousOn.congr fun e he => ?_
      simp only [Function.comp_apply, Set.projIcc_of_mem _ (hsq e he)]
    refine h1.div (by fun_prop) fun e he => ?_
    have hs := (hsq e he).2
    have hc : 0 < Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, Real.sqrt_nonneg (1 / 4 - e)],
        by nlinarith [Real.pi_pos]⟩
    exact Complex.ofReal_ne_zero.mpr hc.ne'
  have hf : crkMult 1 g.physical = fun e => if 1 / 4 ≤ e then A e else B e := by
    funext e
    rw [crkMult_one_eq]
  have hunion : Ici (3 / 16 : ℝ) = Icc (3 / 16) (1 / 4) ∪ Ici (1 / 4) := by
    ext e
    simp only [mem_Ici, mem_union, mem_Icc]
    constructor
    · intro h
      by_cases h' : e ≤ 1 / 4
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (le_of_lt (lt_of_not_ge h'))
    · rintro (h | h)
      · exact h.1
      · linarith
  rw [hunion, hf]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
  · refine hcB.congr fun e he => ?_
    by_cases h : 1 / 4 ≤ e
    · have he' : e = 1 / 4 := le_antisymm he.2 h
      subst he'
      simp only [if_pos h, hA, hB, sub_self, Real.sqrt_zero, mul_zero, Complex.ofReal_zero, zero_mul,
        Real.cosh_zero, Real.cos_zero]
    · simp only [if_neg h]
  · exact hcA.continuousOn.congr fun e he => by simp only [if_pos (show 1 / 4 ≤ e from he)]

end BlueMod.CRK
end

