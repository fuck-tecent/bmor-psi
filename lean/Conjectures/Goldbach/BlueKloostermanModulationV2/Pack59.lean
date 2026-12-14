import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack32
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack44
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack45
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack46
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack48
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack49
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack57

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 59 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainKuzOpp3.lean (this project)
section
namespace BlueMod.FI.KuzOpp

noncomputable section

open Erdos287 Erdos287.MaassPoincare Erdos287.DoubleHeight Erdos287.KuznetsovRadial

lemma S_star_swap (N : ℕ) [NeZero N] (j m : ZMod N) (W : (ZMod N)ˣ) :
    star (BlueMod.S N j (-m * (W : ZMod N))) = BlueMod.S N m (-j * (W : ZMod N)) := by
  unfold BlueMod.S
  rw [star_sum]
  apply Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft W))
  intro u
  rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj]
  congr 1
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev,
    inv_inv]
  linear_combination (j * (u : ZMod N)) * Units.inv_mul W

lemma kl_dict_aux (N : ℕ) [NeZero N] (R m j : ℕ) (W : (ZMod N)ˣ) (hW : (R : ZMod N) * W = 1) :
    star (kloostermanSum N (j : ℤ) (-(m : ℤ) * (((W : ZMod N).val : ℕ) : ℤ))) =
      klR R m ((-1 : ℤ) * j) N := by
  have hk : kloostermanSum N (j : ℤ) (-(m : ℤ) * (((W : ZMod N).val : ℕ) : ℤ)) =
      BlueMod.S N (j : ZMod N) (-(m : ZMod N) * (W : ZMod N)) := by
    unfold kloostermanSum BlueMod.S
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold klR
  rw [dite_eq_right (NeZero.ne N), hk, S_star_swap, ZMod.inv_eq_of_mul_eq_one N _ _ hW]
  congr 1
  push_cast; ring

lemma mixedKl_dict (R m j : ℕ) (q : MixedModulus R 1) :
    star (mixedKloostermanSum q (-(m : ℤ)) (j : ℤ)) = klR R m ((-1 : ℤ) * j) q.val := by
  have hW : ((R : ℕ) : ZMod (1 * q.val)) *
      (((ZMod.unitOfIsCoprime (R : ℤ) q.property.2)⁻¹ : (ZMod (1 * q.val))ˣ) : ZMod (1 * q.val)) = 1 := by
    have h := Units.mul_inv (ZMod.unitOfIsCoprime (R : ℤ) q.property.2)
    rwa [ZMod.coe_unitOfIsCoprime, Int.cast_natCast] at h
  calc star (mixedKloostermanSum q (-(m : ℤ)) (j : ℤ))
      = klR R m ((-1 : ℤ) * j) (1 * q.val) := kl_dict_aux (1 * q.val) R m j _ hW
    _ = klR R m ((-1 : ℤ) * j) q.val := by rw [one_mul]

lemma ordKl_dict (m j c : ℕ) [NeZero c] :
    (starRingEnd ℂ) (Kloosterman.sum c (((j : ℤ) : ℤ) : ZMod c) ((-(m : ℤ) : ℤ) : ZMod c)) =
      klR 1 m ((-1 : ℤ) * j) c := by
  have hk : Kloosterman.sum c (((j : ℤ) : ℤ) : ZMod c) ((-(m : ℤ) : ℤ) : ZMod c) =
      BlueMod.S c (j : ZMod c) (-(m : ZMod c) * ((1 : (ZMod c)ˣ) : ZMod c)) := by
    unfold Kloosterman.sum BlueMod.S
    simp only [Int.cast_natCast, Int.cast_neg, Units.val_one, mul_one]
  rw [starRingEnd_apply, hk, S_star_swap]
  unfold klR
  rw [dite_eq_right (NeZero.ne c), Nat.cast_one, ZMod.inv_eq_of_mul_eq_one c 1 1 (mul_one 1)]
  congr 1
  push_cast; ring

lemma xarg_eq_mixed {R m j : ℕ} (q : MixedModulus R 1) :
    xarg R m j q.val = mixedPhysicalArgument (j : ℤ) (-(m : ℤ)) q := by
  unfold xarg mixedPhysicalArgument mixedRealModulus
  rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, one_mul,
    mul_comm ((m : ℕ) : ℝ) ((j : ℕ) : ℝ), mul_comm ((q.val : ℕ) : ℝ) (Real.sqrt (R : ℝ))]

lemma weight_eq_mixed {R : ℕ} (q : MixedModulus R 1) :
    (1 / ((q.val : ℝ) * Real.sqrt R) : ℝ) = 1 / mixedRealModulus q := by
  unfold mixedRealModulus
  rw [one_mul, mul_comm]

lemma xarg_eq_ord {m j : ℕ} (q : Modulus 1) :
    xarg 1 m j q.val = ordinaryPhysicalArgument (j : ℤ) (-(m : ℤ)) q := by
  unfold xarg ordinaryPhysicalArgument
  rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, Nat.cast_one, Real.sqrt_one, mul_one,
    mul_comm ((m : ℕ) : ℝ) ((j : ℕ) : ℝ)]

def mixedValEmb (R : ℕ) : MixedModulus R 1 ↪ ℕ := ⟨fun q => q.val, fun _ _ h => Subtype.ext h⟩

lemma mixedValEmb_apply {R : ℕ} (q : MixedModulus R 1) : mixedValEmb R q = q.val := rfl

def ordValEmb : Modulus 1 ↪ ℕ := ⟨fun q => q.val, fun _ _ h => Subtype.ext h⟩

lemma ordValEmb_apply (q : Modulus 1) : ordValEmb q = q.val := rfl

theorem geoJ_eq_mixed {R m j : ℕ} (hR : 0 < R) (hm : (-(m : ℤ)) ≠ 0) (hj : (j : ℤ) ≠ 0)
    {φ : ℝ → ℂ} {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    geoJ (-1) R m j φ = mixedPhysicalGeometricSum hR one_pos hj hm hl φ := by
  unfold geoJ mixedPhysicalGeometricSum
  rw [tsum_eq_sum (s := (mixedPhysicalModuli hR one_pos hj hm hl).map (mixedValEmb R))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro q _
    have hq0 : q.val ≠ 0 := by have := q.property.1; omega
    have hcop : q.val.Coprime R := by
      have h := Nat.isCoprime_iff_coprime.mp q.property.2
      rw [one_mul] at h
      exact h.symm
    rw [mixedValEmb_apply, if_pos (And.intro hq0 hcop), Complex.real_smul, ← mul_assoc, mixedKl_dict, xarg_eq_mixed,
      weight_eq_mixed]
  · intro c hc
    split_ifs with h
    · have hpos : 0 < 1 * c := by have := Nat.pos_of_ne_zero h.1; omega
      have hcop : IsCoprime (R : ℤ) ((1 * c : ℕ) : ℤ) := by
        rw [Nat.isCoprime_iff_coprime, one_mul]; exact h.2.symm
      let q : MixedModulus R 1 := Subtype.mk c ⟨hpos, hcop⟩
      have hq : q ∉ mixedPhysicalModuli hR one_pos hj hm hl :=
        fun hq => hc (Finset.mem_map_of_mem _ hq)
      rw [mem_mixedPhysicalModuli_iff] at hq
      have hx : φ (xarg R m j c) = 0 := by
        by_contra hne
        apply hq
        have h1 := (hcut _ hne).1
        rwa [show c = q.val from rfl, xarg_eq_mixed] at h1
      rw [hx, mul_zero]
    · rfl

theorem geoJ_eq_ord {m j : ℕ} (hm : (-(m : ℤ)) ≠ 0) (hj : (j : ℤ) ≠ 0)
    {φ : ℝ → ℂ} {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    geoJ (-1) 1 m j φ = ordinaryPhysicalGeometricSum 1 hj hm hl φ := by
  unfold geoJ ordinaryPhysicalGeometricSum
  rw [tsum_eq_sum (s := (ordinaryPhysicalModuli 1 hj hm hl).map ordValEmb)]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro q _
    have hq0 : q.val ≠ 0 := by have := q.property.1; omega
    rw [ordValEmb_apply, if_pos (And.intro hq0 (Nat.coprime_one_right _)), Complex.real_smul, ← mul_assoc, ordKl_dict,
      xarg_eq_ord, Nat.cast_one, Real.sqrt_one, mul_one]
  · intro c hc
    split_ifs with h
    · let q : Modulus 1 := Subtype.mk c ⟨Nat.pos_of_ne_zero h.1, one_dvd c⟩
      have hq : q ∉ ordinaryPhysicalModuli 1 hj hm hl :=
        fun hq => hc (Finset.mem_map_of_mem _ hq)
      rw [mem_ordinaryPhysicalModuli_iff] at hq
      have hx : φ (xarg 1 m j c) = 0 := by
        by_contra hne
        apply hq
        have h1 := (hcut _ hne).1
        rwa [show c = q.val from rfl, xarg_eq_ord] at h1
      rw [hx, mul_zero]
    · rfl

end

end BlueMod.FI.KuzOpp
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignHeatDerivative.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform ContDiff


set_option maxHeartbeats 800000 in
def cosineHeatDerivative {Y Y' : ℝ} (g : WinTest Y Y') (u : ℝ) : ℂ :=
  Real.sinh u • deriv (physicalCosineSource g) (Real.cosh u)

set_option maxHeartbeats 800000 in
lemma hasDerivAt_cosineHeatProfile {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (u : ℝ) :
    HasDerivAt (cosineHeatProfile g) (cosineHeatDerivative g u) u := by
  exact (((physicalCosineSource_contDiff g hY).differentiable (by simp) (Real.cosh u)).hasDerivAt).scomp u
    (Real.hasDerivAt_cosh u)

set_option maxHeartbeats 800000 in
lemma deriv_cosineHeatProfile {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    deriv (cosineHeatProfile g) = cosineHeatDerivative g :=
  funext (fun u => (hasDerivAt_cosineHeatProfile g hY u).deriv)

set_option maxHeartbeats 800000 in
lemma continuous_cosineHeatDerivative {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Continuous (cosineHeatDerivative g) := by
  have he : deriv (physicalCosineSource g) = (physicalCosineDerivativeSchwartz g hY : ℝ → ℂ) :=
    (funext (physicalCosineDerivativeSchwartz_apply g hY)).symm
  unfold cosineHeatDerivative
  rw [he]
  exact Real.continuous_sinh.smul ((physicalCosineDerivativeSchwartz g hY).continuous.comp Real.continuous_cosh)

set_option maxHeartbeats 800000 in
lemma cosineHeatDerivative_neg {Y Y' : ℝ} (g : WinTest Y Y') (u : ℝ) :
    cosineHeatDerivative g (-u) = -cosineHeatDerivative g u := by
  simp only [cosineHeatDerivative, Real.sinh_neg, Real.cosh_neg, neg_smul]

set_option maxHeartbeats 800000 in
theorem norm_cosineHeatDerivative_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (u : ℝ) :
    ‖cosineHeatDerivative g u‖ ≤
      (2 * (SchwartzMap.seminorm ℂ 2 0) (physicalCosineDerivativeSchwartz g hY)) * Real.exp (-|u|) := by
  let F := physicalCosineDerivativeSchwartz g hY
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)] at hs
  have hsc : |Real.sinh u| ≤ Real.cosh u := by
    have hsq := Real.cosh_sq_sub_sinh_sq u
    nlinarith [Real.cosh_pos u, abs_nonneg (Real.sinh u), sq_abs (Real.sinh u)]
  have hn : ‖cosineHeatDerivative g u‖ = |Real.sinh u| * ‖F (Real.cosh u)‖ := by
    rw [cosineHeatDerivative, ← physicalCosineDerivativeSchwartz_apply g hY, norm_smul, Real.norm_eq_abs]
  have hm : ‖cosineHeatDerivative g u‖ * Real.cosh u ≤ (SchwartzMap.seminorm ℂ 2 0) F := by
    rw [hn]
    calc
      _ ≤ Real.cosh u * ‖F (Real.cosh u)‖ * Real.cosh u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (norm_nonneg _)) (Real.cosh_pos u).le
      _ = (Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖ := by ring
      _ ≤ _ := hs
  have he : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [← Real.cosh_abs u, Real.cosh_eq]
    linarith [Real.exp_pos (-|u|)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ ‖cosineHeatDerivative g u‖ * (2 * Real.cosh u) :=
      mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 800000 in
theorem integrable_cosineHeatDerivative {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Integrable (cosineHeatDerivative g) := by
  let C := 2 * (SchwartzMap.seminorm ℂ 2 0) (physicalCosineDerivativeSchwartz g hY)
  have hm : IntegrableOn (cosineHeatDerivative g) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul C).mono'
      (continuous_cosineHeatDerivative g hY).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    have hu' : u ≤ 0 := hu
    simpa only [one_mul, abs_of_nonpos hu', neg_neg] using norm_cosineHeatDerivative_le g hY u
  have hp : IntegrableOn (cosineHeatDerivative g) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C).mono'
      (continuous_cosineHeatDerivative g hY).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    simpa only [neg_one_mul, abs_of_pos hu'] using norm_cosineHeatDerivative_le g hY u
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

set_option maxHeartbeats 800000 in
theorem cosineHeatDerivative_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (w : ℝ) :
    𝓕 (cosineHeatDerivative g) w =
      -(2 * Real.pi * Complex.I * (w : ℂ)) * sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
  have hYp : 0 < Y := hY
  have hh := Real.fourier_deriv (integrable_cosineHeatProfile g hYp)
    (fun u => (hasDerivAt_cosineHeatProfile g hYp u).differentiableAt)
    (by rw [deriv_cosineHeatProfile g hYp]; exact integrable_cosineHeatDerivative g hYp)
  rw [deriv_cosineHeatProfile g hYp] at hh
  rw [congrFun hh w, cosineHeatProfile_fourier g hY w]
  simp only [smul_eq_mul, mul_neg, neg_mul]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignHeatFourierIntegrable.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform hiding continuous_sameSignTransform_real sameSignTransform_real_upper
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
theorem integrable_mul_sameSignTransform_real {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Integrable (fun t : ℝ => (t : ℂ) * sameSignTransform g.physical (t : ℂ)) := by
  let C : ℝ := sameSignRealConst Y Y' * budget g
  have hC : 0 ≤ C := mul_nonneg (sameSignRealConst_nonneg Y Y') (budget_nonneg g)
  have hc : Continuous (fun t : ℝ => (t : ℂ) * sameSignTransform g.physical (t : ℂ)) :=
    Complex.continuous_ofReal.mul (continuous_sameSignTransform_real g hY)
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hr : 0 ≤ |t| := abs_nonneg t
    have hden : |t| * (1 + t ^ 2) ≤ (1 + |t|) ^ 4 := by
      calc
        _ ≤ (1 + |t|) * (1 + |t|) ^ 2 :=
          mul_le_mul (by linarith) (by nlinarith [sq_abs t]) (by positivity) (by positivity)
        _ = (1 + |t|) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + |t|) (by norm_num : 3 ≤ 4)
    apply (mul_le_mul_of_nonneg_left (sameSignTransform_real_upper g hY) hr).trans
    change |t| * (C / (1 + |t|) ^ 4) ≤ C * (1 + t ^ 2)⁻¹
    rw [← div_eq_mul_inv]
    calc
      _ = (|t| * C) / (1 + |t|) ^ 4 := by ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4) (by positivity)).mpr
        (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hden)]))

set_option maxHeartbeats 800000 in
theorem integrable_cosineHeatDerivative_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Integrable (𝓕 (cosineHeatDerivative g)) := by
  have hi := ((integrable_mul_sameSignTransform_real g hY).comp_mul_left' Real.pi_ne_zero).const_mul
    (-2 * Complex.I)
  apply hi.congr
  exact Eventually.of_forall (fun w => by
    dsimp only
    rw [cosineHeatDerivative_fourier g hY]
    push_cast
    ring)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignInverseKernel.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform hiding continuous_sameSignTransform_real
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
def sameSignSearsWeight {Y Y' : ℝ} (g : WinTest Y Y') (t : ℝ) : ℂ :=
  ((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform g.physical (t : ℂ)

set_option maxHeartbeats 800000 in
lemma continuous_sameSignSearsWeight {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Continuous (sameSignSearsWeight g) := by
  have hT : Continuous (fun t : ℝ => Real.tanh (Real.pi * t)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  exact (Complex.continuous_ofReal.comp (continuous_id.mul hT)).mul (continuous_sameSignTransform_real g hY)

set_option maxHeartbeats 800000 in
theorem integrable_sameSignSearsWeight {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Integrable (sameSignSearsWeight g) := by
  have hT : Continuous (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  have hi := (integrable_mul_sameSignTransform_real g hY).mul_bdd hT.aestronglyMeasurable
    (Eventually.of_forall (fun t => by simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_tanh_le_one (Real.pi * t)))
  exact hi.congr (Eventually.of_forall (fun t => by dsimp only [sameSignSearsWeight]; push_cast; ring))

set_option maxHeartbeats 800000 in
def sameSignSearsInverseLog {Y Y' : ℝ} (g : WinTest Y Y') (u : ℝ) : ℂ :=
  (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * sameSignRegularLogKernel t u

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignInverseRegularity.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
theorem integrable_sameSignInverseIntegrand {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (u : ℝ) :
    IntegrableOn (fun t : ℝ => sameSignSearsWeight g t * sameSignRegularLogKernel t u) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t : ℝ => sameSignSearsWeight g t * sameSignRegularLogKernel t u)
      (volume.restrict (Ioi 0)) :=
    (continuous_sameSignSearsWeight g hY).aestronglyMeasurable.mul
      (measurable_sameSignRegularLogKernel u).aestronglyMeasurable
  apply ((integrable_sameSignSearsWeight g hY).norm.integrableOn.const_mul
    (sameSignKernelSlabBudget (Real.exp u) (Real.exp u))).mono' hm
  exact Eventually.of_forall (fun t => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_sameSignRegularLogKernel_slab (A := u) (B := u) ⟨le_rfl, le_rfl⟩ t)
      (norm_nonneg _)).trans_eq (mul_comm _ _))

set_option maxHeartbeats 800000 in
theorem continuous_sameSignSearsInverseLog {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Continuous (sameSignSearsInverseLog g) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro u
  let B := sameSignKernelSlabBudget (Real.exp (u - 1)) (Real.exp (u + 1))
  apply continuousAt_of_dominated (bound := fun t : ℝ => B * ‖sameSignSearsWeight g t‖)
  · exact Eventually.of_forall (fun v => (integrable_sameSignInverseIntegrand g hY v).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ v : ℝ in 𝓝 u, v ∈ Icc (u - 1) (u + 1) from
      Icc_mem_nhds (by linarith) (by linarith)] with v hv
    exact Eventually.of_forall (fun t => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_sameSignRegularLogKernel_slab hv t) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · exact (integrable_sameSignSearsWeight g hY).norm.integrableOn.const_mul B
  · exact Eventually.of_forall (fun t =>
      (continuous_const.mul (continuous_sameSignRegularLogKernel t)).continuousAt)

set_option maxHeartbeats 800000 in
def sameSignInversePairKernel {Y Y' : ℝ} (g : WinTest Y Y') (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (sameSignSearsWeight g p.1 * sameSignRegularLogKernel p.1 p.2) * φ p.2

set_option maxHeartbeats 800000 in
theorem integrable_sameSignInversePairKernel {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    Integrable (sameSignInversePairKernel g φ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨R, hR⟩ := hcφ.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := sameSignKernelSlabBudget (Real.exp (-R)) (Real.exp R)
  have hm : Measurable (sameSignInversePairKernel g φ) :=
    (((continuous_sameSignSearsWeight g hY).measurable.comp measurable_fst).mul
      measurable_sameSignRegularLogKernel_joint).mul (hφ.measurable.comp measurable_snd)
  apply (((integrable_sameSignSearsWeight g hY).norm.integrableOn).mul_prod
    ((hφ.integrable_of_hasCompactSupport hcφ).norm.const_mul B)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    by_cases hp : φ p.2 = 0
    · simp only [sameSignInversePairKernel, hp, mul_zero, norm_zero, le_refl]
    · have hbound : |p.2| ≤ R := by
        simpa only [id_eq, Real.norm_eq_abs] using hR p.2 (subset_tsupport φ hp)
      have hh := norm_sameSignRegularLogKernel_slab (A := -R) (B := R) (abs_le.mp hbound) p.1
      rw [sameSignInversePairKernel, norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))

set_option maxHeartbeats 800000 in
theorem sameSignSearsInverseLog_pairing {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    (∫ u : ℝ, sameSignSearsInverseLog g u * φ u) = (4 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * (∫ u : ℝ, sameSignRegularLogKernel t u * φ u) := by
  have hh := integral_integral_swap (f := fun t u : ℝ => sameSignInversePairKernel g φ (t, u))
    (integrable_sameSignInversePairKernel g hY hφ hcφ)
  simp only [sameSignInversePairKernel] at hh
  simp_rw [mul_assoc, integral_const_mul] at hh
  simp_rw [sameSignSearsInverseLog, mul_assoc, ← integral_mul_const, integral_const_mul]
  rw [hh]
  simp only [mul_assoc]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignAbelClassical.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def abelSourceInverseDensity {Y Y' : ℝ} (g : WinTest Y Y') (q t : ℝ) : ℂ :=
  (1 / Real.sqrt (q ^ 2 + t ^ 2)) • deriv (physicalCosineSource g) (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 800000 in
lemma abelRowSourceDerivative_eq_inverseDensity {Y Y' : ℝ} (g : WinTest Y Y') (q t : ℝ) :
    abelRowSourceDerivative g q t = q • abelSourceInverseDensity g q t := by
  rw [abelRowSourceDerivative, abelSourceInverseDensity, smul_smul]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem integrable_abelSourceInverseDensity {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) : Integrable (abelSourceInverseDensity g q) := by
  have hq0 : q ≠ 0 := (lt_trans zero_lt_one hq).ne'
  have hi := (hasDerivAt_twiceAbelSource_integral g hY hq).1.smul (1 / q : ℝ)
  apply hi.congr
  exact Eventually.of_forall (fun t => by
    dsimp only [Pi.smul_apply]
    rw [abelRowSourceDerivative_eq_inverseDensity, smul_smul]
    simp only [one_div, inv_mul_cancel₀ hq0, one_smul])

set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_inverseDerivativeWhole {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(1 / Real.pi : ℂ) * ∫ t : ℝ, abelSourceInverseDensity g q t := by
  have hh := hankelSourceTransform_abel_derivative_integral g hY hq
  have he : abelRowSourceDerivative g q = fun t : ℝ => q • abelSourceInverseDensity g q t :=
    funext (abelRowSourceDerivative_eq_inverseDensity g q)
  rw [he, integral_smul, Complex.real_smul] at hh
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (fun z : ℂ => -(1 / ((Real.pi : ℂ) * (q : ℂ))) * z) hh
  convert! hmul using 1 <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
lemma abelSourceInverseDensity_neg {Y Y' : ℝ} (g : WinTest Y Y') (q t : ℝ) :
    abelSourceInverseDensity g q (-t) = abelSourceInverseDensity g q t := by
  simp only [abelSourceInverseDensity, neg_sq]

set_option maxHeartbeats 800000 in
lemma integral_abelSourceInverseDensity_positive {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    (∫ t : ℝ, abelSourceInverseDensity g q t) = 2 * ∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q t := by
  have hi := integrable_abelSourceInverseDensity g hY hq
  have hn : (∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q (-t)) =
      ∫ t : ℝ in Iic 0, abelSourceInverseDensity g q t := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (abelSourceInverseDensity g q)
  simp only [abelSourceInverseDensity_neg] at hn
  have hh := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [← hn] at hh
  linear_combination -hh

set_option maxHeartbeats 800000 in
lemma integral_abelSourceInverseDensity_change {Y Y' : ℝ} (g : WinTest Y Y') {q : ℝ} (hq : 0 < q) :
    (∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q t) =
      ∫ s : ℝ in Ioi q, (1 / Real.sqrt (s ^ 2 - q ^ 2)) • deriv (physicalCosineSource g) s := by
  have hh := integral_abelSquareRadius hq (fun s : ℝ => (1 / s) • deriv (physicalCosineSource g) s)
  calc
    _ = ∫ s : ℝ in Ioi q, (s / abelSquareRadius q s) • ((1 / s) • deriv (physicalCosineSource g) s) := hh
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [smul_smul]
      congr 1
      have hs0 : s ≠ 0 := (hq.trans hs).ne'
      have hrad : abelSquareRadius q s ≠ 0 := (abelSquareRadius_pos hq hs).ne'
      change (s / abelSquareRadius q s) * (1 / s) = 1 / abelSquareRadius q s
      field_simp

set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_classical_abel_inverse {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(2 / Real.pi : ℂ) *
      ∫ s : ℝ in Ioi q, (1 / Real.sqrt (s ^ 2 - q ^ 2)) • deriv (physicalCosineSource g) s := by
  rw [hankelSourceTransform_inverseDerivativeWhole g hY hq,
    integral_abelSourceInverseDensity_positive g hY hq,
    integral_abelSourceInverseDensity_change g (lt_trans zero_lt_one hq)]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignGreenEnergy.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_abelKernel {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(2 / Real.pi : ℂ) *
      ∫ s : ℝ in Ioi q, schwartzAbelKernel (physicalCosineDerivativeSchwartz g hY) q s := by
  rw [hankelSourceTransform_classical_abel_inverse g hY hq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [schwartzAbelKernel]
  rw [physicalCosineDerivativeSchwartz_apply]

set_option maxHeartbeats 800000 in
def highHankelEnergy {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z') : ℂ :=
  ∫ q : ℝ in Ioi 1, (q : ℂ) * (hankelSourceTransform g q * conj (hankelSourceTransform h q))

set_option maxHeartbeats 800000 in
theorem highHankelEnergy_eq_green {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) :
    highHankelEnergy g h = (4 / Real.pi ^ 2 : ℂ) *
      ∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel
        (physicalCosineDerivativeSchwartz g hY) (physicalCosineDerivativeSchwartz h hZ) p
        ∂volume.prod volume := by
  rw [← schwartzAbelEnergy_eq_green, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  dsimp only [highHankelEnergy]
  rw [hankelSourceTransform_abelKernel g hY hq, hankelSourceTransform_abelKernel h hZ hq,
    map_mul]
  have hc : conj (-(2 / Real.pi : ℂ)) = -(2 / Real.pi : ℂ) := by
    simp only [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal]
  rw [hc]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledAbel.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def dilatedPhysical {Y Y' : ℝ} (g : WinTest Y Y') (a x : ℝ) : ℂ := g.physical (x / a)

set_option maxHeartbeats 800000 in
def dilatedHankelSource {Y Y' : ℝ} (g : WinTest Y Y') (a q : ℝ) : ℂ :=
  (a : ℂ) * hankelSourceTransform g (a * q)

set_option maxHeartbeats 800000 in
def dilatedCosineSource {Y Y' : ℝ} (g : WinTest Y Y') (a q : ℝ) : ℂ :=
  physicalCosineSource g (a * q)

set_option maxHeartbeats 800000 in
theorem hasDerivAt_dilatedCosineSource {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a q : ℝ) :
    HasDerivAt (dilatedCosineSource g a)
      (a • deriv (physicalCosineSource g) (a * q)) q := by
  have hd : HasDerivAt (fun r : ℝ => a * r) a q := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id q).const_mul a
  exact (((physicalCosineSource_contDiff g hY).differentiable (by simp) (a * q)).hasDerivAt).scomp q hd

set_option maxHeartbeats 800000 in
theorem dilatedHankelSource_abel_inverse {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {a q : ℝ} (ha : 1 ≤ a) (hq : 1 < q) :
    dilatedHankelSource g a q = -(2 / Real.pi : ℂ) * ∫ s : ℝ in Ioi q,
      schwartzAbelKernel (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a
        (lt_of_lt_of_le zero_lt_one ha)) q s := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have haq : 1 < a * q := by nlinarith
  rw [integral_schwartzAbelKernel_dilated _ ha0 (zero_lt_one.trans hq), dilatedHankelSource,
    hankelSourceTransform_abelKernel g hY haq]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledBoundary.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
theorem sameSignTransform_dilated_logIntegral {Y Y' : ℝ} (g : WinTest Y Y') {a : ℝ} (ha : 0 < a) (t : ℂ) :
    sameSignTransform (dilatedPhysical g a) t =
      ∫ u : ℝ, sameSignKernel t (a * Real.exp u) * g.profile u := by
  rw [sameSignTransform_eq_physicalKernel]
  have hh := integral_comp_mul_left_Ioi' (fun x : ℝ => sameSignKernel t x *
    (dilatedPhysical g a x / (x : ℂ))) 0 ha
  rw [mul_zero] at hh
  rw [← hh, ← integral_smul]
  trans ∫ y : ℝ in Ioi 0, sameSignKernel t (a * y) * (g.physical y / (y : ℂ))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [dilatedPhysical]
    rw [mul_div_cancel_left₀ y ha.ne', Complex.real_smul, Complex.ofReal_mul]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
  · rw [← integral_comp_exp]
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by
      dsimp only
      rw [WinTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Complex.real_smul]
      have hu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
      field_simp)

set_option maxHeartbeats 800000 in
def nAtiveDilatedKAbelAverage {Y Y' : ℝ} (g : WinTest Y Y') (a : ℝ) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, dilatedKBoundaryKernel ν a (ε, u) * g.profile u

set_option maxHeartbeats 800000 in
lemma integrable_nAtiveDilatedKAbelAverage {Y Y' : ℝ} (g : WinTest Y Y') (a : ℝ) (ν : ℂ) (ε : ℝ) :
    Integrable (fun u : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) := by
  have hc : Continuous (fun u : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) :=
    ((continuous_dilatedKBoundaryKernel ν a).comp (continuous_const.prodMk continuous_id)).mul g.smooth.continuous
  exact hc.integrable_of_hasCompactSupport g.compact.mul_left

set_option maxHeartbeats 800000 in
theorem continuousAt_nAtiveDilatedKAbelAverage_zero {Y Y' : ℝ} (g : WinTest Y Y') (a : ℝ) (ν : ℂ) :
    ContinuousAt (nAtiveDilatedKAbelAverage g a ν) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod g.compact).exists_bound_of_continuousOn
    (continuous_dilatedKBoundaryKernel ν a).continuousOn
  unfold nAtiveDilatedKAbelAverage
  apply continuousAt_of_dominated (bound := fun u : ℝ => C * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ε => (integrable_nAtiveDilatedKAbelAverage g a ν ε).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝 0, ε ∈ Icc (-1 : ℝ) 1 from Icc_mem_nhds (by norm_num) (by norm_num)] with ε hε
    exact Eventually.of_forall (fun u => by
      by_cases hu : g.profile u = 0
      · simp only [hu, mul_zero, norm_zero, le_refl]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC (ε, u) ⟨hε, subset_tsupport _ hu⟩) (norm_nonneg _))
  · exact g.integrable.norm.const_mul C
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun ε : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) :=
        ((continuous_dilatedKBoundaryKernel ν a).comp (continuous_id.prodMk continuous_const)).mul continuous_const
      exact hc.continuousAt)

set_option maxHeartbeats 800000 in
lemma nAtiveDilatedKAbelAverage_zero {Y Y' : ℝ} (g : WinTest Y Y') {a : ℝ} (ha : 0 < a) {t : ℂ}
    (ht : t ≠ 0) (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    nAtiveDilatedKAbelAverage g a (2 * Complex.I * t) 0 = -sameSignTransform (dilatedPhysical g a) t := by
  rw [nAtiveDilatedKAbelAverage, sameSignTransform_dilated_logIntegral g ha, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKBoundaryKernel, nAtiveKBoundaryKernel]
    simp only [Complex.ofReal_zero, zero_add, zero_sub]
    rw [nAtiveKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos (u + Real.log a)),
      Real.exp_add, Real.exp_log ha, mul_comm (Real.exp u) a]
    ring)

set_option maxHeartbeats 800000 in
def complexDilatedKAbelAverage {Y Y' : ℝ} (g : WinTest Y Y') (a : ℝ) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)) +
    complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ))) * g.profile u

set_option maxHeartbeats 800000 in
theorem complexDilatedKAbelAverage_eq_nAtive {Y Y' : ℝ} (g : WinTest Y Y') (a : ℝ) {ν : ℂ}
    (hν : ν ∈ Erdos287.BesselConnection.orderStrip) (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    complexDilatedKAbelAverage g a ν ε = nAtiveDilatedKAbelAverage g a ν ε := by
  unfold complexDilatedKAbelAverage nAtiveDilatedKAbelAverage
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKBoundaryKernel, nAtiveKBoundaryKernel]
    have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
      simpa only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
        Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero] using
        mul_pos hε (Real.exp_pos _)
    have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
      simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
        Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero] using
        mul_pos hε (Real.exp_pos _)
    rw [complexKIntegral_eq_nAtiveKContinuation hν hs hp, complexKIntegral_eq_nAtiveKContinuation hν hs hm])

set_option maxHeartbeats 800000 in
theorem complexDilatedKAbelAverage_tendsto {Y Y' : ℝ} (g : WinTest Y Y') {a : ℝ} (ha : 0 < a) {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ Erdos287.BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Tendsto (complexDilatedKAbelAverage g a (2 * Complex.I * t)) (𝓝[>] (0 : ℝ))
      (𝓝 (-sameSignTransform (dilatedPhysical g a) t)) := by
  have hh := (continuousAt_nAtiveDilatedKAbelAverage_zero g a (2 * Complex.I * t)).tendsto
  rw [nAtiveDilatedKAbelAverage_zero g ha ht hs] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (complexDilatedKAbelAverage_eq_nAtive g a hν hs hε).symm

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledKSource.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def dilatedKSourceJoint {Y Y' : ℝ} (g : WinTest Y Y') (a : ℝ) (ν : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  (complexKIntegrand ν (((ε : ℂ) + Complex.I) * (Real.exp (p.2 + Real.log a) : ℂ)) p.1 +
    complexKIntegrand ν (((ε : ℂ) - Complex.I) * (Real.exp (p.2 + Real.log a) : ℂ)) p.1) * g.profile p.2

set_option maxHeartbeats 800000 in
lemma norm_dilatedKSourceJoint_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {a : ℝ} (ha : 0 < a)
    (ν : ℂ) {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖dilatedKSourceJoint g a ν ε p‖ ≤
      (2 * Erdos287.SpectralKernel.integrand ν.re (ε * (a * Y)) p.1) * ‖g.profile p.2‖ := by
  by_cases hu : g.profile p.2 = 0
  · simp only [dilatedKSourceJoint, hu, mul_zero, norm_zero, le_refl]
  have hl : Y ≤ Real.exp p.2 := (g.window p.2 hu).1
  have hl' : a * (Y) ≤ Real.exp (p.2 + Real.log a) := by
    rw [Real.exp_add, Real.exp_log ha, mul_comm (Real.exp p.2) a]
    exact mul_le_mul_of_nonneg_left hl ha.le
  have hheight : Erdos287.SpectralKernel.integrand ν.re (ε * Real.exp (p.2 + Real.log a)) p.1 ≤
      Erdos287.SpectralKernel.integrand ν.re (ε * (a * Y)) p.1 := by
    unfold Erdos287.SpectralKernel.integrand
    apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hl' hε.le)) (Real.cosh_pos _).le
  have hp := norm_shiftedComplexKIntegrand_le ν ε 1 (Real.exp (p.2 + Real.log a)) p.1
  have hm := norm_shiftedComplexKIntegrand_le ν ε (-1) (Real.exp (p.2 + Real.log a)) p.1
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [dilatedKSourceJoint, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans ((add_le_add (hp.trans hheight) (hm.trans hheight)).trans_eq (by ring))) (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem integrable_dilatedKSourceJoint {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {a : ℝ} (ha : 0 < a)
    (ν : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (dilatedKSourceJoint g a ν ε) ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  have hl : 0 < ε * (a * Y) := by positivity
  have hc : Continuous (dilatedKSourceJoint g a ν ε) := by
    unfold dilatedKSourceJoint complexKIntegrand
    have hg := g.smooth.continuous
    fun_prop
  exact (((Erdos287.SpectralKernel.integrable_integrand ν.re hl).const_mul 2).mul_prod g.integrable.norm).mono'
    hc.aestronglyMeasurable (Eventually.of_forall (norm_dilatedKSourceJoint_le g hY ha ν hε))

set_option maxHeartbeats 800000 in
lemma dilatedKSourceJoint_integral_v {Y Y' : ℝ} (g : WinTest Y Y') (a : ℝ) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (∫ v : ℝ in Ici 0, dilatedKSourceJoint g a ν ε (v, u)) =
      (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)) +
        complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ))) * g.profile u := by
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
    simpa only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero] using
      mul_pos hε (Real.exp_pos (u + Real.log a))
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
    simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
      Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero] using
      mul_pos hε (Real.exp_pos (u + Real.log a))
  simp only [dilatedKSourceJoint, Prod.fst, Prod.snd]
  rw [integral_mul_const, integral_add (integrable_complexKIntegrand ν hp) (integrable_complexKIntegrand ν hm)]
  rfl

set_option maxHeartbeats 800000 in
lemma dilatedKSourceJoint_integral_u {Y Y' : ℝ} (g : WinTest Y Y') {a : ℝ} (ha : 0 < a) (ν : ℂ) (ε v : ℝ) :
    (∫ u : ℝ, dilatedKSourceJoint g a ν ε (v, u)) =
      2 * Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v) := by
  rw [physicalDampedCosine_logIntegral, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKSourceJoint, complexKIntegrand]
    rw [Real.exp_add, Real.exp_log ha]
    have hh := dampedCosine_exp_pair ε (a * Real.cosh v * Real.exp u)
    simp only [Complex.ofReal_mul] at hh
    have hp : -(((ε : ℂ) + Complex.I) * ((Real.exp u * a : ℝ) : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) + Complex.I) * (((a * Real.cosh v * Real.exp u : ℝ) : ℂ)) := by push_cast; ring
    have hm : -(((ε : ℂ) - Complex.I) * ((Real.exp u * a : ℝ) : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) - Complex.I) * (((a * Real.cosh v * Real.exp u : ℝ) : ℂ)) := by push_cast; ring
    rw [hp, hm]
    simp only [Complex.ofReal_mul,
      show -ε * (a * Real.cosh v * Real.exp u) = -ε * (a * Real.cosh v) * Real.exp u by ring] at hh ⊢
    linear_combination (2 * Complex.cosh (ν * (v : ℂ)) * g.profile u) * hh)

set_option maxHeartbeats 800000 in
theorem complexDilatedKAbelAverage_eq_orderCosine {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {a : ℝ} (ha : 0 < a) (ν : ℂ) {ε : ℝ} (hε : 0 < ε) :
    complexDilatedKAbelAverage g a ν ε = 2 * ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v) := by
  unfold complexDilatedKAbelAverage
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ in Ici 0, dilatedKSourceJoint g a ν ε (v, u) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => (dilatedKSourceJoint_integral_v g a ν hε u).symm)
    _ = ∫ v : ℝ in Ici 0, ∫ u : ℝ, dilatedKSourceJoint g a ν ε (v, u) :=
      (integral_integral_swap (f := fun v u : ℝ => dilatedKSourceJoint g a ν ε (v, u))
        (integrable_dilatedKSourceJoint g hY ha ν hε)).symm
    _ = _ := by
      simp_rw [dilatedKSourceJoint_integral_u g ha]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (fun v => by dsimp only; ring))

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledOrderCosine.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
lemma continuous_physicalDampedCosine_scaled_cosh {Y Y' : ℝ} (g : WinTest Y Y') {a ε : ℝ}
    (ha : 0 < a) (hε : 0 ≤ ε) :
    Continuous (fun v : ℝ => physicalDampedCosine g ε (a * Real.cosh v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  simp_rw [physicalDampedCosine_logIntegral]
  apply continuousAt_of_dominated (bound := fun u : ℝ => ‖g.profile u‖)
  · exact Eventually.of_forall (fun w => by
      have hg := g.smooth.continuous
      exact (by fun_prop : Continuous (fun u : ℝ =>
        ((Real.exp (-ε * (a * Real.cosh w * Real.exp u)) : ℂ) *
          Complex.cos ((a * Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun w => Eventually.of_forall
      (norm_dampedCosine_log_integrand_le g hε (mul_pos ha (Real.cosh_pos w)).le))
  · exact g.integrable.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun w : ℝ => ((Real.exp (-ε * (a * Real.cosh w * Real.exp u)) : ℂ) *
        Complex.cos ((a * Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u) := by fun_prop
      exact hc.continuousAt)

set_option maxHeartbeats 800000 in
lemma norm_scaledOrderCosine_integrand_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {a : ℝ}
    (ha : 1 ≤ a) {ν : ℂ} (hν : |ν.re| ≤ 1) {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ v) :
    ‖Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v)‖ ≤
      (4 * physicalDensitySecondBudget g) * Real.exp (-v) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hB : 0 ≤ physicalDensitySecondBudget g := integral_nonneg (fun _ => norm_nonneg _)
  have hden : Real.cosh v ^ 2 ≤ (a * Real.cosh v) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos v).le (le_mul_of_one_le_left (Real.cosh_pos v).le ha) 2
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_physicalDampedCosine_le g hY hε (mul_pos ha0 (Real.cosh_pos v)))
    (norm_nonneg _)).trans
  calc
    _ ≤ ‖Complex.cosh (ν * (v : ℂ))‖ * (physicalDensitySecondBudget g / Real.cosh v ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB (sq_pos_of_pos (Real.cosh_pos _)) hden) (norm_nonneg _)
    _ = physicalDensitySecondBudget g * (‖Complex.cosh (ν * (v : ℂ))‖ / Real.cosh v ^ 2) := by ring
    _ ≤ physicalDensitySecondBudget g * (4 * Real.exp (-v)) :=
      mul_le_mul_of_nonneg_left (cosh_order_quadratic_majorant hν hv) hB
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem scaledOrderCosine_integral_tendsto_zero {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v)) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ in Ici 0, Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g 0 (a * Real.cosh v))) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hi : IntegrableOn (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) (Ici 0) := by
    have he : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    exact he.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((by fun_prop : Continuous (fun v : ℝ => Complex.cosh (ν * (v : ℂ)))).mul
      (continuous_physicalDampedCosine_scaled_cosh g ha0 hε.le)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact norm_scaledOrderCosine_integrand_le g hY ha hν hε.le hv
  · exact Eventually.of_forall (fun v =>
      (physicalDampedCosine_tendsto_zero g (mul_pos ha0 (Real.cosh_pos v)).le).const_mul _)

set_option maxHeartbeats 800000 in
theorem sameSignTransform_dilated_eq_orderCosine {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {t : ℂ} (ht : t ≠ 0)
    (hν : 2 * Complex.I * t ∈ Erdos287.BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform (dilatedPhysical g a) t = -2 * ∫ v : ℝ in Ici 0,
      Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalCosineSource g (a * Real.cosh v) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hν' : |(2 * Complex.I * t).re| ≤ 1 := by
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hν
    exact abs_le.mpr ⟨by linarith [hν.1], by linarith [hν.2]⟩
  have hlim := (scaledOrderCosine_integral_tendsto_zero g hY ha hν').const_mul (2 : ℂ)
  have hlim' : Tendsto (complexDilatedKAbelAverage g a (2 * Complex.I * t)) (𝓝[>] 0)
      (𝓝 (2 * ∫ v : ℝ in Ici 0,
        Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalDampedCosine g 0 (a * Real.cosh v))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (complexDilatedKAbelAverage_eq_orderCosine g hY ha0 (2 * Complex.I * t) hε).symm
  have hh := tendsto_nhds_unique (complexDilatedKAbelAverage_tendsto g ha0 ht hν hs) hlim'
  simp only [physicalDampedCosine_zero] at hh
  linear_combination -hh

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledFourier.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
def dilatedCosineSchwartz {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a : ℝ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (positiveScaleEquiv a ha) (physicalCosineSchwartz g hY)

set_option maxHeartbeats 800000 in
lemma dilatedCosineSchwartz_apply {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (q : ℝ) :
    dilatedCosineSchwartz g hY a ha q = physicalCosineSource g (a * q) := by
  change physicalCosineSchwartz g hY (positiveScaleEquiv a ha q) = _
  rw [positiveScaleEquiv_apply, physicalCosineSchwartz_apply]

set_option maxHeartbeats 800000 in
lemma dilatedCosineSchwartz_deriv {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a : ℝ) (ha : 0 < a) :
    SchwartzMap.derivCLM ℂ ℂ (dilatedCosineSchwartz g hY a ha) =
      dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a ha := by
  ext q
  rw [SchwartzMap.derivCLM_apply]
  have he : (dilatedCosineSchwartz g hY a ha : ℝ → ℂ) = dilatedCosineSource g a :=
    funext (dilatedCosineSchwartz_apply g hY a ha)
  rw [he, (hasDerivAt_dilatedCosineSource g hY a q).deriv,
    dilatedSchwartzDerivative_apply, physicalCosineDerivativeSchwartz_apply, Complex.real_smul]

set_option maxHeartbeats 800000 in
theorem dilatedCosineSchwartz_heat_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {w : ℝ} (hw : w ≠ 0) :
    𝓕 (schwartzCoshVector (dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha))) w =
      -sameSignTransform (dilatedPhysical g a) ((Real.pi * w : ℝ) : ℂ) := by
  let F := dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)
  have he : ∀ u : ℝ, schwartzCoshVector F (-u) = schwartzCoshVector F u := by
    intro u
    simp only [schwartzCoshVector, Real.cosh_neg]
  rw [fourier_even_eq_cosine (integrable_schwartzCoshVector F) (continuous_schwartzCoshVector F) he]
  have ht : Real.pi * w ≠ 0 := mul_ne_zero Real.pi_ne_zero hw
  have hν : 2 * Complex.I * ((Real.pi * w : ℝ) : ℂ) ∈ Erdos287.BesselConnection.orderStrip := by
    norm_num [Erdos287.BesselConnection.orderStrip, Complex.mul_re]
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * ((Real.pi * w : ℝ) : ℂ))) ≠ 0 := by
    rw [show 2 * Complex.I * ((Real.pi * w : ℝ) : ℂ) = ((2 * (Real.pi * w) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Erdos287.BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)
  rw [sameSignTransform_dilated_eq_orderCosine g hY ha (Complex.ofReal_ne_zero.mpr ht) hν hs]
  simp only [neg_mul, neg_neg]
  refine congrArg (HMul.hMul _) ?_
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [schwartzCoshVector, F]
    rw [dilatedCosineSchwartz_apply,
      show (2 * Complex.I * ((Real.pi * w : ℝ) : ℂ)) * (u : ℂ) =
        (((2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.cosh_mul_I])

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledHeatFourier.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
theorem dilatedHeatDerivative_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {w : ℝ} (hw : w ≠ 0) :
    𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a
      (lt_of_lt_of_le zero_lt_one ha))) w =
      -(2 * Real.pi * Complex.I * (w : ℂ)) *
        sameSignTransform (dilatedPhysical g a) ((Real.pi * w : ℝ) : ℂ) := by
  let F := dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)
  have hh := Real.fourier_deriv (integrable_schwartzCoshVector F)
    (fun u => (hasDerivAt_schwartzCoshVector F u).differentiableAt)
    (by rw [deriv_schwartzCoshVector]; exact integrable_schwartzHeatVector _)
  rw [deriv_schwartzCoshVector] at hh
  change 𝓕 (schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ
    (dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)))) = _ at hh
  rw [dilatedCosineSchwartz_deriv] at hh
  rw [congrFun hh w]
  change (2 * Real.pi * Complex.I * (w : ℂ)) • 𝓕 (schwartzCoshVector F) w = _
  rw [dilatedCosineSchwartz_heat_fourier g hY ha hw]
  simp only [smul_eq_mul, mul_neg, neg_mul]

set_option maxHeartbeats 800000 in
theorem dilatedSameSignTransform_fourier_ae {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) :
    (fun t : ℝ => sameSignTransform (dilatedPhysical g a) (t : ℂ)) =ᵐ[volume]
      fun t : ℝ => -𝓕 (schwartzCoshVector (dilatedCosineSchwartz g hY a
        (lt_of_lt_of_le zero_lt_one ha))) (t / Real.pi) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  have hw : t / Real.pi ≠ 0 := div_ne_zero ht Real.pi_ne_zero
  have hh := dilatedCosineSchwartz_heat_fourier g hY ha hw
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hh
  exact (neg_eq_iff_eq_neg.mpr hh).symm

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledEnergy.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
def highDilatedHankelEnergy {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z') (a : ℝ) : ℂ :=
  ∫ q : ℝ in Ioi 1, (q : ℂ) * (hankelSourceTransform g q * conj (dilatedHankelSource h a q))

set_option maxHeartbeats 800000 in
lemma schwartzHeatVector_physicalCosineDerivative {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    schwartzHeatVector (physicalCosineDerivativeSchwartz g hY) = cosineHeatDerivative g := by
  funext u
  rw [schwartzHeatVector, physicalCosineDerivativeSchwartz_apply]
  rfl

set_option maxHeartbeats 800000 in
theorem highDilatedHankelEnergy_eq_fourierPair {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = -(1 / Real.pi ^ 2 : ℂ) * ∫ w : ℝ,
      (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
        conj (𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a
          (lt_of_lt_of_le zero_lt_one ha))) w) := by
  let F := physicalCosineDerivativeSchwartz g hY
  let G := dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a (lt_of_lt_of_le zero_lt_one ha)
  have hh : highDilatedHankelEnergy g h a = (4 / Real.pi ^ 2 : ℂ) * ∫ q : ℝ in Ioi 1,
      (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
        conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    dsimp only [highDilatedHankelEnergy]
    rw [hankelSourceTransform_abelKernel g hY hq, dilatedHankelSource_abel_inverse h hZ ha hq,
      map_mul]
    have hc : conj (-(2 / Real.pi : ℂ)) = -(2 / Real.pi : ℂ) := by
      simp only [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal]
    rw [hc]
    change _ = (4 / Real.pi ^ 2 : ℂ) * ((q : ℂ) *
      ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) * conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)))
    ring
  rw [hh, schwartzAbelEnergy_eq_fourierPair]
  change _ = -(1 / Real.pi ^ 2 : ℂ) * ∫ w : ℝ,
    (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) * conj (𝓕 (schwartzHeatVector G) w)
  have he : schwartzHeatVector F = cosineHeatDerivative g := schwartzHeatVector_physicalCosineDerivative g hY
  rw [he]
  ring

set_option maxHeartbeats 800000 in
def sameSignDilatedFourierEnergyDensity {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z') (a w : ℝ) : ℂ :=
  ((w ^ 2 : ℝ) : ℂ) * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w *
    sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) ((Real.pi * w : ℝ) : ℂ))

set_option maxHeartbeats 800000 in
theorem highDilatedHankelEnergy_eq_fourierEnergy {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (-4 : ℂ) * ∫ w : ℝ, sameSignDilatedFourierEnergyDensity g h a w := by
  rw [highDilatedHankelEnergy_eq_fourierPair g h (hY) hZ ha]
  have he : (fun w : ℝ =>
      (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
        conj (𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz h hZ) a
          (lt_of_lt_of_le zero_lt_one ha))) w)) =ᵐ[volume]
      fun w : ℝ => (4 * Real.pi ^ 2 : ℂ) * sameSignDilatedFourierEnergyDensity g h a w := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with w hw
    rw [cosineHeatDerivative_fourier g hY, dilatedHeatDerivative_fourier h hZ ha hw]
    simp only [sameSignDilatedFourierEnergyDensity, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_pow]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [integral_congr_ae he, integral_const_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
def sameSignDilatedEnergyDensity {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z') (a t : ℝ) : ℂ :=
  ((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform g.physical (t : ℂ) *
    conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))

set_option maxHeartbeats 800000 in
lemma sameSignDilatedFourierEnergyDensity_scaled {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z') (a w : ℝ) :
    sameSignDilatedFourierEnergyDensity g h a w =
      -(1 / (2 * Real.pi) : ℂ) * sameSignDilatedEnergyDensity g h a (Real.pi * w) := by
  by_cases hw : w = 0
  · subst w
    simp only [sameSignDilatedFourierEnergyDensity, sameSignDilatedEnergyDensity,
      zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, zero_mul, mul_zero, Real.tanh_zero]
  · rw [sameSignDilatedFourierEnergyDensity, fourier_logTanhKernel hw, sameSignDilatedEnergyDensity,
      show Real.pi * (Real.pi * w) = Real.pi ^ 2 * w by ring]
    push_cast
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> ring

set_option maxHeartbeats 800000 in
theorem highDilatedHankelEnergy_eq_sears_full {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (2 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ, sameSignDilatedEnergyDensity g h a t := by
  rw [highDilatedHankelEnergy_eq_fourierEnergy g h hY hZ ha]
  simp_rw [sameSignDilatedFourierEnergyDensity_scaled g h a]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr Real.pi_pos), Complex.real_smul]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignInversePairing.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
lemma dilatedPhysical_exp {Z Z' : ℝ} (h : WinTest Z Z') {a : ℝ} (ha : 0 < a) (u : ℝ) :
    dilatedPhysical h a (Real.exp u) = h.profile (u - Real.log a) := by
  simp only [dilatedPhysical, WinTest.physical, ite_eq_left (div_pos (Real.exp_pos u) ha)]
  rw [Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]

set_option maxHeartbeats 800000 in
def dilatedLogDual {Z Z' : ℝ} (h : WinTest Z Z') (a u : ℝ) : ℂ := conj (h.profile (u - Real.log a))

set_option maxHeartbeats 800000 in
lemma continuous_dilatedLogDual {Z Z' : ℝ} (h : WinTest Z Z') (a : ℝ) : Continuous (dilatedLogDual h a) :=
  Complex.continuous_conj.comp (h.smooth.continuous.comp (continuous_id.sub continuous_const))

set_option maxHeartbeats 800000 in
lemma compact_dilatedLogDual {Z Z' : ℝ} (h : WinTest Z Z') (a : ℝ) : HasCompactSupport (dilatedLogDual h a) := by
  have hh : HasCompactSupport (fun u : ℝ => h.profile (u - Real.log a)) := by
    have hc := h.compact.comp_homeomorph (Homeomorph.addRight (-Real.log a))
    change HasCompactSupport (fun u : ℝ => h.profile (u + -Real.log a)) at hc
    simpa only [sub_eq_add_neg] using hc
  exact hh.comp_left (map_zero _)

set_option maxHeartbeats 800000 in
lemma sameSignRegularLogKernel_dual {Z Z' : ℝ} (h : WinTest Z Z') {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : t ≠ 0) :
    (∫ u : ℝ, sameSignRegularLogKernel t u * dilatedLogDual h a u) =
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ)) := by
  rw [sameSignTransform_eq_fullLogKernel, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedLogDual]
    rw [sameSignRegularLogKernel_eq ht, map_mul,
      conj_sameSignKernel_real_nonzero ht (Real.exp_pos u), dilatedPhysical_exp h ha])

set_option maxHeartbeats 800000 in
theorem sameSignSearsInverseLog_dilated_pairing {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, sameSignSearsInverseLog g u * conj (dilatedPhysical h a (Real.exp u))) =
      (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  simp_rw [dilatedPhysical_exp h ha]
  change (∫ u : ℝ, sameSignSearsInverseLog g u * dilatedLogDual h a u) = _
  rw [sameSignSearsInverseLog_pairing g hY (continuous_dilatedLogDual h a) (compact_dilatedLogDual h a)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [sameSignRegularLogKernel_dual h ha ht.ne']
  rfl

set_option maxHeartbeats 800000 in
lemma dilated_physical_pairing_log (f : ℝ → ℂ) {Z Z' : ℝ} (h : WinTest Z Z') {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, f x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      ∫ u : ℝ, f (Real.exp u) * dilatedLogDual h a u := by
  rw [← integral_comp_exp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedLogDual]
    rw [dilatedPhysical_exp h ha, Complex.real_smul]
    have hu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    field_simp)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledRadial.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
def dilatedRadialSchwartz {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a : ℝ) (ha : 0 < a) : SchwartzMap ℂ ℂ :=
  (a : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv a⁻¹ (inv_pos.mpr ha)) (radialHankelSchwartz g hY)

set_option maxHeartbeats 800000 in
lemma dilatedRadialSchwartz_apply {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (z : ℂ) :
    dilatedRadialSchwartz g hY a ha z = dilatedPhysical g a ‖z‖ / (‖z‖ : ℂ) := by
  change (a : ℂ)⁻¹ * radialHankelSchwartz g hY (a⁻¹ • z) = _
  rw [radialHankelSchwartz_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  by_cases hz : ‖z‖ = 0
  · simp only [hz, mul_zero, Complex.ofReal_zero, div_zero, mul_zero]
  · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    simp only [dilatedPhysical, ← div_eq_inv_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp

set_option maxHeartbeats 800000 in
lemma dilatedRadialSchwartz_real {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a : ℝ) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) :
    dilatedRadialSchwartz g hY a ha r = dilatedPhysical g a r / (r : ℂ) := by
  rw [dilatedRadialSchwartz_apply, Complex.norm_of_nonneg hr]

set_option maxHeartbeats 800000 in
lemma dilatedRadialSchwartz_norm {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (z : ℂ) :
    dilatedRadialSchwartz g hY a ha z = dilatedRadialSchwartz g hY a ha (‖z‖ : ℝ) := by
  rw [dilatedRadialSchwartz_real g hY a ha (norm_nonneg z), dilatedRadialSchwartz_apply]

set_option maxHeartbeats 800000 in
theorem dilatedHankelSource_eq_integral {Y Y' : ℝ} (g : WinTest Y Y') {a : ℝ} (ha : 0 < a) (q : ℝ) :
    dilatedHankelSource g a q =
      ∫ r : ℝ in Ioi 0, nAtiveJNat 0 ((q * r : ℝ) : ℂ) * dilatedPhysical g a r := by
  have hh := integral_comp_mul_left_Ioi' (fun r : ℝ =>
    nAtiveJNat 0 ((q * r : ℝ) : ℂ) * dilatedPhysical g a r) 0 ha
  rw [mul_zero] at hh
  rw [← hh, dilatedHankelSource, hankelSourceTransform, Complex.real_smul]
  refine congrArg (HMul.hMul _) ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only [dilatedPhysical]
  rw [mul_div_cancel_left₀ r ha.ne']
  congr 2
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem dilatedRadialSchwartz_fourier_real {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (𝓕 (dilatedRadialSchwartz g hY a ha) : SchwartzMap ℂ ℂ) ξ =
      (2 * Real.pi : ℂ) * dilatedHankelSource g a (2 * Real.pi * ξ) := by
  rw [radialSchwartz_fourier_real _ (dilatedRadialSchwartz_norm g hY a ha),
    dilatedHankelSource_eq_integral g ha]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [dilatedRadialSchwartz_real g hY a ha hr.le]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledHankelPairing.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
lemma continuous_dilatedPhysical {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (a : ℝ) :
    Continuous (dilatedPhysical g a) :=
  (logTest_physical_contDiff g hY).continuous.comp (continuous_id.div_const a)

set_option maxHeartbeats 800000 in
theorem integrable_dilatedPhysical {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {a : ℝ} (ha : 0 < a) :
    Integrable (dilatedPhysical g a) := by
  have hi := ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
    (logTest_physical_hasCompactSupport g hY)).comp_mul_left' (inv_ne_zero ha.ne')
  change Integrable (fun x : ℝ => g.physical (x / a))
  simpa only [div_eq_mul_inv, mul_comm] using hi

set_option maxHeartbeats 800000 in
def dilatedHankelEnergyIntegrand {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z') (a r : ℝ) : ℂ :=
  (r : ℂ) * (hankelSourceTransform g r * conj (dilatedHankelSource h a r))

set_option maxHeartbeats 800000 in
lemma dilatedHankelEnergy_fourier_weight {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (r : ℂ) * ((𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) r *
      conj ((𝓕 (dilatedRadialSchwartz h hZ a ha) : SchwartzMap ℂ ℂ) r)) =
      (2 * Real.pi : ℂ) * dilatedHankelEnergyIntegrand g h a (2 * Real.pi * r) := by
  rw [radialHankelSchwartz_fourier_real, dilatedRadialSchwartz_fourier_real h hZ ha]
  simp only [dilatedHankelEnergyIntegrand, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

set_option maxHeartbeats 800000 in
theorem integrable_dilatedHankelEnergyIntegrand {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) : Integrable (dilatedHankelEnergyIntegrand g h a) := by
  let F := 𝓕 (radialHankelSchwartz g hY)
  let G := 𝓕 (dilatedRadialSchwartz h hZ a ha)
  have hi := (integrable_realAxisSchwartz_mul (schwartzProductConj F G)).const_mul ((2 * Real.pi : ℂ)⁻¹)
  have he : (fun r : ℝ => (2 * Real.pi : ℂ)⁻¹ * ((r : ℂ) * schwartzProductConj F G r)) =
      fun r : ℝ => dilatedHankelEnergyIntegrand g h a (2 * Real.pi * r) := by
    funext r
    rw [schwartzProductConj_apply, dilatedHankelEnergy_fourier_weight g h hY hZ ha]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)), one_mul]
  rw [he] at hi
  exact (integrable_comp_mul_left_iff (dilatedHankelEnergyIntegrand g h a)
    (by positivity : 2 * Real.pi ≠ 0)).mp hi

set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_dilated_parseval {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    (∫ r : ℝ in Ioi 0, g.physical r * conj (dilatedPhysical h a r) / (r : ℂ)) =
      ∫ r : ℝ in Ioi 0, dilatedHankelEnergyIntegrand g h a r := by
  have hh := radialSchwartzPair_plancherel (radialHankelSchwartz g hY) (dilatedRadialSchwartz h hZ a ha)
    (fun z => (radialHankelSchwartz_norm g hY z).symm) (dilatedRadialSchwartz_norm h hZ a ha)
    (radialHankelSchwartz_fourier_norm g hY)
    (radialSchwartz_fourier_norm _ (dilatedRadialSchwartz_norm h hZ a ha))
  have hs : (∫ r : ℝ in Ioi 0, (r : ℂ) *
      (radialHankelSchwartz g hY r * conj (dilatedRadialSchwartz h hZ a ha r))) =
      ∫ r : ℝ in Ioi 0, g.physical r * conj (dilatedPhysical h a r) / (r : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [radialHankelSchwartz_real g hY hr.le, dilatedRadialSchwartz_real h hZ a ha hr.le,
      map_div₀, Complex.conj_ofReal]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  rw [hs] at hh
  rw [hh]
  simp_rw [dilatedHankelEnergy_fourier_weight g h hY hZ ha]
  rw [integral_const_mul, integral_comp_mul_left_Ioi _ 0 (by positivity : 0 < 2 * Real.pi),
    mul_zero, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_inv_cancel₀ (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)), one_mul]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledSearsEnergy.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
theorem integrable_sameSignDilatedEnergyDensity {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) : Integrable (sameSignDilatedEnergyDensity g h a) := by
  let F := dilatedCosineSchwartz h hZ a (lt_of_lt_of_le zero_lt_one ha)
  let P := schwartzCoshVector F
  let B : ℝ := ∫ u : ℝ, ‖P u‖
  have he := dilatedSameSignTransform_fourier_ae h hZ ha
  have hc : Continuous (fun t : ℝ => -𝓕 P (t / Real.pi)) := by
    have hFT : Continuous (𝓕 P) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        (integrable_schwartzCoshVector F)
    exact (hFT.comp (continuous_id.div_const Real.pi)).neg
  have hm : AEStronglyMeasurable (fun t : ℝ => sameSignTransform (dilatedPhysical h a) (t : ℂ)) :=
    hc.aestronglyMeasurable.congr he.symm
  have hb : ∀ᵐ t : ℝ, ‖sameSignTransform (dilatedPhysical h a) (t : ℂ)‖ ≤ B := by
    filter_upwards [he] with t ht
    rw [ht, norm_neg]
    exact Real.norm_fourier_le_integral_norm P _
  have hTc : Continuous (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  have hfactor : AEStronglyMeasurable (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))) :=
    hTc.aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable hm)
  have hfactorB : ∀ᵐ t : ℝ, ‖(Real.tanh (Real.pi * t) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))‖ ≤ B := by
    filter_upwards [hb] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_le_one _)).trans ht
  have hi := (integrable_mul_sameSignTransform_real g hY).mul_bdd hfactor hfactorB
  exact hi.congr (Eventually.of_forall (fun t => by
    dsimp only [sameSignDilatedEnergyDensity]
    push_cast
    ring))

set_option maxHeartbeats 800000 in
lemma sameSignDilatedEnergyDensity_neg {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z') (a t : ℝ) :
    sameSignDilatedEnergyDensity g h a (-t) = sameSignDilatedEnergyDensity g h a t := by
  simp only [sameSignDilatedEnergyDensity, Complex.ofReal_neg, sameSignTransform_fun_neg,
    mul_neg, Real.tanh_neg]
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem highDilatedHankelEnergy_eq_sears_positive {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (4 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  rw [highDilatedHankelEnergy_eq_sears_full g h hY hZ ha,
    integral_eq_positive_pair (integrable_sameSignDilatedEnergyDensity g h hY hZ ha)]
  simp_rw [sameSignDilatedEnergyDensity_neg, ← two_mul]
  rw [integral_const_mul]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignScaledPairing.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
def lowDilatedPairKernel {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z') (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) * hankelSourceTransform g p.1) *
    nAtiveJNat 0 ((p.2 * p.1 : ℝ) : ℂ) * conj (dilatedPhysical h a p.2)

set_option maxHeartbeats 800000 in
theorem integrable_lowDilatedPairKernel {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    Integrable (lowDilatedPairKernel g h a)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hR := (integrable_hankelSourceTransform_weight g hY).mono_set
    (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun r hr => hr.1)
  have hX := (integrable_dilatedPhysical h hZ ha).integrableOn (s := Ioi 0)
  have hc : Continuous (lowDilatedPairKernel g h a) := by
    unfold lowDilatedPairKernel
    have hgc := continuous_hankelSourceTransform g hY
    have hhc := continuous_dilatedPhysical h hZ a
    exact (((Complex.continuous_ofReal.comp continuous_fst).mul (hgc.comp continuous_fst)).mul ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_snd.mul continuous_fst)))).mul (Complex.continuous_conj.comp (hhc.comp continuous_snd))
  apply (hR.norm.mul_prod hX.norm).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    rw [lowDilatedPairKernel, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (norm_nAtiveJNat_zero_real_le_one (p.2 * p.1))) (norm_nonneg _))

set_option maxHeartbeats 800000 in
lemma integral_lowDilatedPairKernel_right {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (∫ x : ℝ in Ioi 0, lowDilatedPairKernel g h a (r, x)) = dilatedHankelEnergyIntegrand g h a r := by
  have hh : (∫ x : ℝ in Ioi 0, nAtiveJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) =
      conj (dilatedHankelSource h a r) := by
    rw [dilatedHankelSource_eq_integral h ha, ← integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [map_mul, conj_nAtiveJNat_zero_real]
      congr 2
      ring)
  change (∫ x : ℝ in Ioi 0, ((r : ℂ) * hankelSourceTransform g r) *
    nAtiveJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) = _
  simp_rw [mul_assoc, integral_const_mul]
  rw [hh]
  rfl

set_option maxHeartbeats 800000 in
lemma integral_lowDilatedPairKernel_left {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ r : ℝ in Ioc 0 1, lowDilatedPairKernel g h a (r, x)) =
      neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ) := by
  have hh := neumannProjection_eq_lowHankelIntegral g hx
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  rw [hh]
  change (∫ r : ℝ in Ioc 0 1, ((r : ℂ) * hankelSourceTransform g r) *
    nAtiveJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) = _
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  calc
    _ = (∫ r : ℝ in Ioc 0 1, nAtiveJNat 0 ((x * r : ℝ) : ℂ) *
        ((r : ℂ) * hankelSourceTransform g r)) * conj (dilatedPhysical h a x) := by
      rw [integral_mul_const]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by dsimp only; ring)
    _ = _ := by field_simp

set_option maxHeartbeats 800000 in
theorem neumannProjection_dilated_pairing_eq_lowHankel {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      ∫ r : ℝ in Ioc 0 1, dilatedHankelEnergyIntegrand g h a r := by
  have hh := integral_integral_swap (f := fun r x : ℝ => lowDilatedPairKernel g h a (r, x))
    (integrable_lowDilatedPairKernel g h hY hZ ha)
  simp_rw [integral_lowDilatedPairKernel_right g h ha] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  exact (integral_lowDilatedPairKernel_left g h a hx).symm

set_option maxHeartbeats 800000 in
theorem physical_dilated_pairing_eq_neumann_add_sears {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    (∫ x : ℝ in Ioi 0, g.physical x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      (∫ x : ℝ in Ioi 0, neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ)) +
        (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  have hYp : 0 < Y := hY
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rw [hankelSourceTransform_dilated_parseval g h hYp hZ ha0,
    neumannProjection_dilated_pairing_eq_lowHankel g h hYp hZ ha0,
    ← highDilatedHankelEnergy_eq_sears_positive g h hY hZ ha]
  have hh := intervalIntegral.integral_Ioi_sub_Ioi
    (integrable_dilatedHankelEnergyIntegrand g h hYp hZ ha0).integrableOn (by norm_num : (0 : ℝ) ≤ 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  change (∫ x : ℝ in Ioi 0, dilatedHankelEnergyIntegrand g h a x) - highDilatedHankelEnergy g h a =
    ∫ x : ℝ in Ioc 0 1, dilatedHankelEnergyIntegrand g h a x at hh
  linear_combination hh

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignLocalTests.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ContDiff

def localLogTest (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) :
    WinTest (Real.exp (-10) / localTestScale c) (1 / 100) :=
  ofLogTest (Erdos287.KuznetsovRadial.localLogTest c φ hφ hs) (localTestScale_pos c)

lemma localLogTest_lower_pos (c : ℝ) : 0 < Real.exp (-10) / localTestScale c :=
  div_pos (Real.exp_pos _) (localTestScale_pos c)

theorem localLogTest_dilatedPhysical (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) {x : ℝ} (hx : 0 < x) :
    dilatedPhysical (localLogTest c φ hφ hs) (localTestDilation c) x = (φ (Real.log x) : ℂ) :=
  Erdos287.KuznetsovRadial.localLogTest_dilatedPhysical c φ hφ hs hx

theorem localLogTest_dilatedPhysical_exp (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) (u : ℝ) :
    dilatedPhysical (localLogTest c φ hφ hs) (localTestDilation c) (Real.exp u) = (φ u : ℂ) := by
  rw [localLogTest_dilatedPhysical c φ hφ hs (Real.exp_pos u), Real.log_exp]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSeparation.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ContDiff ComplexConjugate


set_option maxHeartbeats 800000 in
theorem continuous_eq_zero_of_dilatedLogTests {f : ℝ → ℂ} (hf : Continuous f)
    (hpair : ∀ {Z Z' : ℝ} (h : WinTest Z Z'), 0 < Z → ∀ a : ℝ, 1 ≤ a →
      (∫ u : ℝ, f u * conj (dilatedPhysical h a (Real.exp u))) = 0) :
    ∀ c : ℝ, f c = 0 := by
  intro c
  have hzero : ∀ᵐ u : ℝ, u ∈ Ioo (c - 1) (c + 1) → f u = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrable.locallyIntegrableOn (Ioo (c - 1) (c + 1)))
    intro φ hφ hcφ hsφ
    have hs : Function.support φ ⊆ Ioo (c - 1) (c + 1) :=
      (subset_tsupport φ).trans hsφ
    have hh := hpair (localLogTest c φ hφ hs) (localLogTest_lower_pos c)
      (localTestDilation c) (localTestDilation_one_le c)
    calc
      _ = ∫ u : ℝ, f u * conj (dilatedPhysical (localLogTest c φ hφ hs)
          (localTestDilation c) (Real.exp u)) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun u => by
          dsimp only
          rw [localLogTest_dilatedPhysical_exp, Complex.conj_ofReal, Complex.real_smul]
          ring)
      _ = 0 := hh
  have hre : f =ᵐ[volume.restrict (Ioo (c - 1) (c + 1))] (0 : ℝ → ℂ) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hzero
  exact Measure.eqOn_open_of_ae_eq hre isOpen_Ioo hf.continuousOn continuousOn_const ⟨by linarith, by linarith⟩

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSearsInversion.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
def sameSignSearsResidual {Y Y' : ℝ} (g : WinTest Y Y') (u : ℝ) : ℂ :=
  g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u

set_option maxHeartbeats 800000 in
lemma continuous_sameSignSearsResidual {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Continuous (sameSignSearsResidual g) := by
  have hN : Continuous (fun u : ℝ => neumannProjection g (Real.exp u)) :=
    (differentiable_neumannProjection g).continuous.comp (Complex.continuous_ofReal.comp Real.continuous_exp)
  exact (g.smooth.continuous.sub hN).sub (continuous_sameSignSearsInverseLog g hY)

set_option maxHeartbeats 800000 in
theorem sameSignSearsResidual_pairing_zero {Y Y' Z Z' : ℝ} (g : WinTest Y Y') (h : WinTest Z Z')
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    (∫ u : ℝ, sameSignSearsResidual g u * conj (dilatedPhysical h a (Real.exp u))) = 0 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let φ := dilatedLogDual h a
  have hφ : Continuous φ := continuous_dilatedLogDual h a
  have hcφ : HasCompactSupport φ := compact_dilatedLogDual h a
  have hN : Continuous (fun u : ℝ => neumannProjection g (Real.exp u)) :=
    (differentiable_neumannProjection g).continuous.comp (Complex.continuous_ofReal.comp Real.continuous_exp)
  have hG : Integrable (fun u : ℝ => g.profile u * φ u) :=
    (g.smooth.continuous.mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hNP : Integrable (fun u : ℝ => neumannProjection g (Real.exp u) * φ u) :=
    (hN.mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hI : Integrable (fun u : ℝ => sameSignSearsInverseLog g u * φ u) :=
    ((continuous_sameSignSearsInverseLog g hY).mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hw := physical_dilated_pairing_eq_neumann_add_sears g h hY hZ ha
  rw [dilated_physical_pairing_log g.physical h ha0,
    dilated_physical_pairing_log (fun x : ℝ => neumannProjection g x) h ha0] at hw
  simp only [WinTest.physical, ite_eq_left (Real.exp_pos _), Real.log_exp] at hw
  have hi : (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t =
      ∫ u : ℝ, sameSignSearsInverseLog g u * φ u := by
    symm
    have hh := sameSignSearsInverseLog_dilated_pairing g h hY ha0
    simpa only [dilatedPhysical_exp h ha0, dilatedLogDual, φ] using hh
  rw [hi] at hw
  simp_rw [dilatedPhysical_exp h ha0]
  change (∫ u : ℝ, (g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u) * φ u) = 0
  have he : (fun u : ℝ => (g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u) * φ u) =
      fun u : ℝ => (g.profile u * φ u - neumannProjection g (Real.exp u) * φ u) - sameSignSearsInverseLog g u * φ u :=
    funext (fun u => by ring)
  have hsub := integral_sub (hG.sub hNP) hI
  have hsub' := integral_sub hG hNP
  simp only [Pi.sub_apply] at hsub hsub'
  rw [he, hsub, hsub']
  change (∫ u : ℝ, g.profile u * φ u) =
    (∫ u : ℝ, neumannProjection g (Real.exp u) * φ u) + ∫ u : ℝ, sameSignSearsInverseLog g u * φ u at hw
  linear_combination hw

set_option maxHeartbeats 800000 in
theorem profile_eq_neumann_add_searsInverseLog {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (u : ℝ) :
    g.profile u = neumannProjection g (Real.exp u) + sameSignSearsInverseLog g u := by
  have hh := continuous_eq_zero_of_dilatedLogTests (continuous_sameSignSearsResidual g hY)
    (fun h hZ a ha => sameSignSearsResidual_pairing_zero g h hY hZ ha) u
  dsimp only [sameSignSearsResidual] at hh
  linear_combination hh

set_option maxHeartbeats 800000 in
def sameSignSearsInverse {Y Y' : ℝ} (g : WinTest Y Y') (x : ℝ) : ℂ :=
  (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * sameSignKernel (t : ℂ) x

set_option maxHeartbeats 800000 in
lemma sameSignSearsInverseLog_eq {Y Y' : ℝ} (g : WinTest Y Y') {x : ℝ} (hx : 0 < x) :
    sameSignSearsInverseLog g (Real.log x) = sameSignSearsInverse g x := by
  unfold sameSignSearsInverseLog sameSignSearsInverse
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [sameSignRegularLogKernel_eq ht.ne', Real.exp_log hx]

set_option maxHeartbeats 800000 in
theorem physical_eq_neumann_add_searsInverse {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {x : ℝ} (hx : 0 < x) :
    g.physical x = neumannProjection g x + sameSignSearsInverse g x := by
  have hh := profile_eq_neumann_add_searsInverseLog g hY (Real.log x)
  rw [Real.exp_log hx, sameSignSearsInverseLog_eq g hx] at hh
  simpa only [WinTest.physical, ite_eq_left hx] using hh

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseI1.lean (this project)
section
namespace BlueMod.FI

noncomputable section

open MeasureTheory Set Filter

def SlabTest.toWin (φ : SlabTest) : BlueMod.CRK.WinTest φ.a φ.b where
  profile := fun u => φ.f (Real.exp u)
  smooth := φ.smooth.comp Real.contDiff_exp
  compact := by
    apply HasCompactSupport.intro (isCompact_Icc (a := Real.log φ.a) (b := Real.log φ.b))
    intro u hu
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · exact φ.f_eq_zero_of_lt ((Real.lt_log_iff_exp_lt φ.ha).mp hu)
    · exact φ.f_eq_zero_of_gt ((Real.log_lt_iff_lt_exp φ.b_pos).mp hu)
  window := fun u hu => φ.supp _ hu

lemma SlabTest.toWin_physical (φ : SlabTest) : (φ.toWin).physical = φ.f := by
  funext y
  unfold CRK.WinTest.physical
  split_ifs with hy
  · simp [SlabTest.toWin, Real.exp_log hy]
  · exact (φ.f_eq_zero_of_lt (lt_of_le_of_lt (not_lt.mp hy) φ.ha)).symm

theorem slabInversion_proof : SlabInversion := by
  intro φ x hx
  have h := BlueMod.SearsW.KuznetsovRadial.physical_eq_neumann_add_searsInverse φ.toWin φ.ha hx
  have hp := φ.toWin_physical
  rw [hp] at h
  have hN : BlueMod.SearsW.KuznetsovRadial.neumannProjection φ.toWin (x : ℂ) = neumannPart φ.f x := by
    simp only [BlueMod.SearsW.KuznetsovRadial.neumannProjection, BlueMod.SearsW.KuznetsovRadial.neumannTerm, hp,
      neumannPart, neumannTerm]
  have hS : BlueMod.SearsW.KuznetsovRadial.sameSignSearsInverse φ.toWin x = searsPart φ.f x := by
    simp only [BlueMod.SearsW.KuznetsovRadial.sameSignSearsInverse,
      BlueMod.SearsW.KuznetsovRadial.sameSignSearsWeight, hp, searsPart, searsWeight]
  rw [h, hN, hS]

end

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseCS.lean (this project)
section
namespace BlueMod.FI

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform (holomorphicTransform)
open scoped ContDiff

def KuzSameCSNN (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (ρ : ℝ → ℝ) (w : ℕ → ℝ)
      (B BH ΛM ΛV ΛMh ΛVh : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → ContDiff ℝ ∞ φ →
    (∃ l u : ℝ, 0 < l ∧ Function.support φ ⊆ Set.Icc l u) →
    Measurable ρ → (∀ r, 0 ≤ ρ r) → (∀ r, ρ r ≤ 1) → (∀ k, 0 ≤ w k) → (∀ k, w k ≤ 1) →
    0 ≤ B → 0 ≤ BH →
    (∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame (dil lam φ) r‖ ≤ B * lam ^ 6 * ρ r) →
    (∀ k : ℕ, 2 ≤ k → ‖multHol φ k‖ ≤ BH * w k) →
    (∀ U : ℝ, ∫ r, ρ r ∂(Mo.μ R {(m : ℤ)} one U) ≤ ΛM) →
    (∀ U : ℝ, ∫ r, ρ r ∂(Mo.μ R (jSet I) (jCoef b) U) ≤ ΛV) →
    (∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, w k * Mo.hol R {(m : ℤ)} one k ≤ ΛMh) →
    (∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, w k * Mo.hol R (jSet I) (jCoef b) k ≤ ΛVh) →
    ‖geo 1 R m I b φ‖ ≤ K * (B * Real.sqrt ΛM * Real.sqrt ΛV + BH * Real.sqrt ΛMh * Real.sqrt ΛVh)

def geoTerm (s : ℤ) (R m j : ℕ) (φ : ℝ → ℂ) (c : ℕ) : ℂ :=
  if c ≠ 0 ∧ c.Coprime R then
    klR R m (s * j) c * ((1 / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) * φ (xarg R m j c) else 0

lemma geoJ_eq_tsum (s : ℤ) (R m j : ℕ) (φ : ℝ → ℂ) : geoJ s R m j φ = ∑' c, geoTerm s R m j φ c := rfl

lemma xarg_pos {R m j c : ℕ} (hR : 0 < R) (hm : 0 < m) (hj : 0 < j) (hc : c ≠ 0) : 0 < xarg R m j c := by
  unfold xarg
  have hmj : (0 : ℝ) < (m : ℝ) * j := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < j := by exact_mod_cast hj
    positivity
  have hc' : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hR' : (0 : ℝ) < Real.sqrt R := Real.sqrt_pos.mpr (by exact_mod_cast hR)
  have := Real.sqrt_pos.mpr hmj
  positivity

lemma summable_geoTerm_of_support {R m j : ℕ} (hR : 0 < R) (s : ℤ) {φ : ℝ → ℂ} {l u : ℝ} (hl : 0 < l)
    (hsu : Function.support φ ⊆ Set.Icc l u) : Summable (geoTerm s R m j φ) := by
  set A : ℝ := 4 * Real.pi * Real.sqrt ((m : ℝ) * j) with hA
  have hA0 : 0 ≤ A := by positivity
  apply summable_of_ne_finset_zero (s := Finset.range (⌈A / l⌉₊ + 1))
  intro c hc
  simp only [Finset.mem_range, not_lt] at hc
  unfold geoTerm
  split_ifs with h
  · have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.1
    have hcA : A / l < c := by
      have h1 : ((⌈A / l⌉₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast hc
      have h2 := Nat.le_ceil (A / l)
      linarith
    have hR1 : (1 : ℝ) ≤ Real.sqrt R := Real.one_le_sqrt.mpr (by exact_mod_cast hR)
    have hx : xarg R m j c < l := by
      have hle : xarg R m j c ≤ A / c := by
        unfold xarg
        rw [← hA]
        exact div_le_div_of_nonneg_left hA0 hc0 (le_mul_of_one_le_right hc0.le hR1)
      have hlt : A / c < l := by
        rw [div_lt_iff₀ hc0]
        rw [div_lt_iff₀ hl] at hcA
        linarith
      linarith
    have hz : φ (xarg R m j c) = 0 := by
      by_contra hne
      exact absurd (hsu (Function.mem_support.mpr hne)).1 (not_le.mpr hx)
    rw [hz, mul_zero]
  · rfl

def diagHol (f : ℝ → ℂ) : ℂ :=
  (1 / Real.pi : ℂ) * ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ k * holomorphicTransform f (2 * k + 1)

def diagTerm (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (f : ℝ → ℂ) : ℂ :=
  if R = 1 ∧ m ∈ I then b m * diagHol f else 0

def HolPartCS (Mo : SpecModel) : Prop :=
  ∃ Ch : ℝ, 0 < Ch ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : SlabTest),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) →
    (∀ j ∈ I, Summable (geoTerm 1 R m j (fun x : ℝ => neumannPart φ.f (x : ℂ)))) ∧
    ∀ S : ℝ, (∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, ‖multHol φ.f (2 * k + 2)‖ *
        (Real.sqrt (Mo.hol R {(m : ℤ)} one (2 * k + 2)) *
          Real.sqrt (Mo.hol R (jSet I) (jCoef b) (2 * k + 2))) ≤ S) →
      ‖geo 1 R m I b (fun x : ℝ => neumannPart φ.f (x : ℂ)) - diagTerm R m I b φ.f‖ ≤ Ch * S

def MaassPartCS (Mo : SpecModel) : Prop :=
  ∃ Km : ℝ, 0 < Km ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : SlabTest) (ρ : ℝ → ℝ) (B ΛM ΛV : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → Measurable ρ → (∀ r, 0 ≤ ρ r) → (∀ r, ρ r ≤ 1) → 0 ≤ B →
    (∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame (dil lam φ.f) r‖ ≤ B * lam ^ 6 * ρ r) →
    (∀ U : ℝ, ∫ r, ρ r ∂(Mo.μ R {(m : ℤ)} one U) ≤ ΛM) →
    (∀ U : ℝ, ∫ r, ρ r ∂(Mo.μ R (jSet I) (jCoef b) U) ≤ ΛV) →
    ‖geo 1 R m I b (fun x : ℝ => searsPart φ.f x) + diagTerm R m I b φ.f‖ ≤ Km * B * Real.sqrt ΛM * Real.sqrt ΛV

lemma sum_range_comp_le {F : ℕ → ℝ} (hF : ∀ k, 0 ≤ F k) (Kh : ℕ) :
    ∑ k ∈ Finset.range Kh, F (2 * k + 2) ≤ ∑ k ∈ Finset.range (2 * Kh + 2), F k := by
  let e : ℕ ↪ ℕ := ⟨fun k => 2 * k + 2, fun a b h => by simp only at h; omega⟩
  have hmap : ∑ k ∈ Finset.range Kh, F (2 * k + 2) = ∑ k ∈ (Finset.range Kh).map e, F k := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_map, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    show 2 * k + 2 < 2 * Kh + 2
    omega
  · intro i _ _
    exact hF i

lemma weighted_cs_partial {g a c w : ℕ → ℝ} {BH Λ1 Λ2 : ℝ} (hBH : 0 ≤ BH)
    (hg : ∀ k, 2 ≤ k → g k ≤ BH * w k) (ha : ∀ k, 0 ≤ a k) (hc : ∀ k, 0 ≤ c k) (hw : ∀ k, 0 ≤ w k)
    (h1 : ∀ Kh, ∑ k ∈ Finset.range Kh, w k * a k ≤ Λ1) (h2 : ∀ Kh, ∑ k ∈ Finset.range Kh, w k * c k ≤ Λ2)
    (Kh : ℕ) :
    ∑ k ∈ Finset.range Kh, g (2 * k + 2) * (Real.sqrt (a (2 * k + 2)) * Real.sqrt (c (2 * k + 2))) ≤
      BH * Real.sqrt Λ1 * Real.sqrt Λ2 := by
  have hwa : ∀ k, 0 ≤ w k * a k := fun k => mul_nonneg (hw k) (ha k)
  have hwc : ∀ k, 0 ≤ w k * c k := fun k => mul_nonneg (hw k) (hc k)
  calc
    _ ≤ ∑ k ∈ Finset.range Kh, BH * w (2 * k + 2) *
          (Real.sqrt (a (2 * k + 2)) * Real.sqrt (c (2 * k + 2))) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (hg _ (by omega)) (by positivity)
    _ = BH * ∑ k ∈ Finset.range Kh, Real.sqrt (w (2 * k + 2) * a (2 * k + 2)) *
          Real.sqrt (w (2 * k + 2) * c (2 * k + 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Real.sqrt_mul (hw _), Real.sqrt_mul (hw _)]
      have hs := Real.mul_self_sqrt (hw (2 * k + 2))
      calc
        _ = BH * ((Real.sqrt (w (2 * k + 2)) * Real.sqrt (w (2 * k + 2))) *
              (Real.sqrt (a (2 * k + 2)) * Real.sqrt (c (2 * k + 2)))) := by rw [hs]; ring
        _ = _ := by ring
    _ ≤ BH * (Real.sqrt (∑ k ∈ Finset.range Kh, w (2 * k + 2) * a (2 * k + 2)) *
          Real.sqrt (∑ k ∈ Finset.range Kh, w (2 * k + 2) * c (2 * k + 2))) := by
      apply mul_le_mul_of_nonneg_left _ hBH
      exact Real.sum_sqrt_mul_sqrt_le _ (fun k => hwa _) (fun k => hwc _)
    _ ≤ BH * (Real.sqrt Λ1 * Real.sqrt Λ2) := by
      apply mul_le_mul_of_nonneg_left _ hBH
      apply mul_le_mul
      · exact Real.sqrt_le_sqrt ((sum_range_comp_le hwa Kh).trans (h1 _))
      · exact Real.sqrt_le_sqrt ((sum_range_comp_le hwc Kh).trans (h2 _))
      · exact Real.sqrt_nonneg _
      · exact Real.sqrt_nonneg _
    _ = _ := by ring

theorem kuzSameCSNN_of (Mo : SpecModel) (h1 : SlabInversion) (h2 : HolPartCS Mo) (h3 : MaassPartCS Mo) :
    KuzSameCSNN Mo := by
  obtain ⟨Ch, hCh, hH⟩ := h2
  obtain ⟨Km, hKm, hM⟩ := h3
  refine ⟨Ch + Km, by positivity, ?_⟩
  intro R m I b φ ρ w B BH ΛM ΛV ΛMh ΛVh hR hm hI hφ hsupp hρm hρ0 hρ1 hw0 hw1 hB hBH hmult hhol
    hΛM hΛV hΛMh hΛVh
  obtain ⟨l, u, hl, hsu⟩ := hsupp
  let ψ : SlabTest :=
    { f := φ, a := l, b := max l u, ha := hl, hab := le_max_left l u, smooth := hφ
      supp := fun x hx => by
        have h := hsu (Function.mem_support.mpr hx)
        exact ⟨h.1, h.2.trans (le_max_right l u)⟩ }
  set N : ℝ → ℂ := fun x : ℝ => neumannPart ψ.f (x : ℂ) with hN
  set S : ℝ → ℂ := fun x : ℝ => searsPart ψ.f x with hS
  obtain ⟨hsumN, hHb⟩ := hH R m I b ψ hR hm hI

  have hpt : ∀ j ∈ I, ∀ c, geoTerm 1 R m j φ c = geoTerm 1 R m j N c + geoTerm 1 R m j S c := by
    intro j hj c
    unfold geoTerm
    split_ifs with hc
    · rw [← mul_add]
      congr 1
      exact h1 ψ _ (xarg_pos hR hm (hI j hj) hc.1)
    · simp
  have hcol : ∀ j ∈ I, geoJ 1 R m j φ = geoJ 1 R m j N + geoJ 1 R m j S := by
    intro j hj
    have hφs : Summable (geoTerm 1 R m j φ) := summable_geoTerm_of_support hR 1 hl hsu
    have hSs : Summable (geoTerm 1 R m j S) :=
      (hφs.sub (hsumN j hj)).congr (fun c => by rw [hpt j hj c]; ring)
    rw [geoJ_eq_tsum, geoJ_eq_tsum, geoJ_eq_tsum, ← (hsumN j hj).tsum_add hSs]
    exact tsum_congr (hpt j hj)
  have hgeo : geo 1 R m I b φ = geo 1 R m I b N + geo 1 R m I b S := by
    unfold geo
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcol j hj, mul_add]

  set P : ℝ := B * Real.sqrt ΛM * Real.sqrt ΛV with hP
  set Q : ℝ := BH * Real.sqrt ΛMh * Real.sqrt ΛVh with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hHol : ‖geo 1 R m I b N - diagTerm R m I b φ‖ ≤ Ch * Q := by
    apply hHb Q
    intro Kh
    exact weighted_cs_partial hBH (fun k hk => hhol k hk) (fun k => Mo.hol_nonneg _ _ _ _)
      (fun k => Mo.hol_nonneg _ _ _ _) hw0 hΛMh hΛVh Kh
  have hMaass : ‖geo 1 R m I b S + diagTerm R m I b φ‖ ≤ Km * B * Real.sqrt ΛM * Real.sqrt ΛV :=
    hM R m I b ψ ρ B ΛM ΛV hR hm hI hρm hρ0 hρ1 hB hmult hΛM hΛV
  have hKmP : Km * B * Real.sqrt ΛM * Real.sqrt ΛV = Km * P := by rw [hP]; ring
  rw [hKmP] at hMaass
  calc
    ‖geo 1 R m I b φ‖
        = ‖(geo 1 R m I b N - diagTerm R m I b φ) + (geo 1 R m I b S + diagTerm R m I b φ)‖ := by
          rw [hgeo]; ring_nf
    _ ≤ ‖geo 1 R m I b N - diagTerm R m I b φ‖ + ‖geo 1 R m I b S + diagTerm R m I b φ‖ := norm_add_le _ _
    _ ≤ Ch * Q + Km * P := add_le_add hHol hMaass
    _ ≤ (Ch + Km) * (P + Q) := by nlinarith [mul_nonneg hCh.le hP0, mul_nonneg hKm.le hQ0]

end

end BlueMod.FI
end

