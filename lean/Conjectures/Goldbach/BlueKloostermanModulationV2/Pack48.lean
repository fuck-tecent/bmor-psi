import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack37
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack43
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 48 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/WeightedCS.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

theorem maass_bound (D : SpecData) (hC : SpecCauchy D) (hS : SpecSupport D) (hP : SpecProfile D)
    (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (X₁ X₂ : ℝ)
    (hpt : TracePt R m s J Y) (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) :
    ‖D.maass R m s J β Y g U‖ ≤ Dg g * max 1 (Y ^ 2 / (X₁ * X₂)) ^ (1/4 : ℝ) *
      Real.sqrt (∫ r in excBand, excW X₁ r ∂D.μ R m U + ∫ r in regBand, regW 1 r ∂D.μ R m U) *
      Real.sqrt (∫ r in excBand, excW X₂ r ∂D.ν R s J β U + ∫ r in regBand, regW 1 r ∂D.ν R s J β U) :=
  maass_bound' D hC hS hP R m s J β Y g U X₁ X₂ hpt hX₁ hX₂

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/ExcKernelSame.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Set Filter Topology
open Erdos287.BesselTransform (sameSignTransform sameSignKernel)

lemma besselJ_eq_ofReal_half {x z : ℝ} (hx : 0 ≤ x) (hz : -(1 / 2 : ℝ) ≤ z) :
    Complex.besselJ (z : ℂ) (x : ℂ) = (Erdos287.BesselOrder.J x z : ℂ) := by
  rw [Erdos287.BesselSeries.besselJ_eq_prefactor_mul_remainder (by simpa using hz)]
  have hR : Erdos287.BesselSeries.remainder (-((x : ℂ) / 2) ^ 2) (z : ℂ) =
      (Erdos287.BesselOrder.realR x z : ℂ) := Erdos287.BesselOrder.R_eq_ofReal x z
  rw [hR]
  have hpow := Complex.ofReal_cpow (show 0 ≤ x / 2 by positivity) z
  push_cast at hpow
  rw [← hpow]
  simp only [Erdos287.BesselOrder.J, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one]
  rw [show (z : ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]

lemma hasDerivAt_realR_half (x : ℝ) {z : ℝ} (hz : -(1 / 2 : ℝ) < z) :
    HasDerivAt (Erdos287.BesselOrder.realR x)
      (Erdos287.BesselSeries.remainderDeriv (-((x : ℂ) / 2) ^ 2) (z : ℂ)).re z := by
  have h : HasDerivAt (fun w : ℂ => Erdos287.BesselSeries.remainder (-((x : ℂ) / 2) ^ 2) w)
      (Erdos287.BesselSeries.remainderDeriv (-((x : ℂ) / 2) ^ 2) (z : ℂ)) (z : ℂ) :=
    Erdos287.BesselSeries.hasDerivAt_remainder_all_argument
      (show -(1 / 2 : ℝ) < ((z : ℂ)).re by simpa using hz)
  exact h.real_of_complex

lemma norm_sq_arg (x : ℝ) (hx : 0 ≤ x) : ‖-((x : ℂ) / 2) ^ 2‖ = x ^ 2 / 4 := by
  rw [norm_neg, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  norm_num
  ring

lemma norm_one_add_remainder_le {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    ‖1 + Erdos287.BesselSeries.remainder w z‖ ≤ Real.exp (2 * ‖w‖) := by
  rw [← Erdos287.BesselSeries.tsum_term_eq_one_add_remainder hz w]
  have hs := Real.summable_pow_div_factorial (2 * ‖w‖)
  have hn : Summable (fun n : ℕ => ‖Erdos287.BesselSeries.term w z n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (Erdos287.BesselSeries.norm_term_le_exponential hz w) hs
  calc ‖∑' n : ℕ, Erdos287.BesselSeries.term w z n‖ ≤ ∑' n : ℕ, ‖Erdos287.BesselSeries.term w z n‖ :=
        norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (2 * ‖w‖) ^ n / (n.factorial : ℝ) :=
        hn.tsum_le_tsum (Erdos287.BesselSeries.norm_term_le_exponential hz w) hs
    _ = Real.exp (2 * ‖w‖) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma abs_one_add_realR_le {x z : ℝ} (hx : 0 ≤ x) (hz : -(1 / 2 : ℝ) ≤ z) :
    |1 + Erdos287.BesselOrder.realR x z| ≤ Real.exp (x ^ 2) := by
  have h := norm_one_add_remainder_le (z := (z : ℂ)) (w := -((x : ℂ) / 2) ^ 2) (by simpa using hz)
  rw [norm_sq_arg x hx] at h
  have he : (1 + Erdos287.BesselOrder.realR x z : ℝ) =
      (1 + Erdos287.BesselSeries.remainder (-((x : ℂ) / 2) ^ 2) (z : ℂ)).re := by
    simp [Erdos287.BesselOrder.realR, Erdos287.BesselSeries.R]
  rw [he]
  refine (Complex.abs_re_le_norm _).trans (h.trans (Real.exp_le_exp.mpr ?_))
  nlinarith [sq_nonneg x]

lemma abs_remainderDeriv_re_le {x z : ℝ} (hx : 0 ≤ x) (hz : -(1 / 2 : ℝ) ≤ z) :
    |(Erdos287.BesselSeries.remainderDeriv (-((x : ℂ) / 2) ^ 2) (z : ℂ)).re| ≤ 2 * Real.exp (x ^ 2) := by
  have h := Erdos287.BesselSeries.norm_remainderDeriv_all_argument (z := (z : ℂ))
    (by simpa using hz) (-((x : ℂ) / 2) ^ 2)
  rw [norm_sq_arg x hx, show 4 * (x ^ 2 / 4) = x ^ 2 by ring] at h
  exact (Complex.abs_re_le_norm _).trans h

lemma abs_logGamma_le {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 3 / 2) :
    |Erdos287.BesselOrder.logGamma s| ≤ 3 / 2 := by
  have hd : ∀ y ∈ Icc (1 / 2 : ℝ) 2, DifferentiableAt ℝ Erdos287.BesselOrder.logGamma y :=
    fun y hy => Erdos287.BesselOrder.differentiableAt_logGamma (by linarith [hy.1])
  have hb : ∀ y ∈ Icc (1 / 2 : ℝ) 2, ‖deriv Erdos287.BesselOrder.logGamma y‖ ≤ 3 :=
    fun y hy => by
      rw [Real.norm_eq_abs]
      exact Erdos287.BesselOrder.abs_psi_le_three hy.1 hy.2
  have h := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le hd hb
    (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by norm_num) (show s ∈ Icc (1 / 2 : ℝ) 2 from ⟨hs, by linarith⟩)
  have h1 : Erdos287.BesselOrder.logGamma 1 = 0 := by
    simp [Erdos287.BesselOrder.logGamma]
  rw [h1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have : |s - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

lemma inv_Gamma_le {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 3 / 2) :
    (Real.Gamma s)⁻¹ ≤ Real.exp (3 / 2) := by
  have hpos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
  have hl := abs_logGamma_le hs hs'
  have he : Real.Gamma s = Real.exp (Erdos287.BesselOrder.logGamma s) := by
    rw [Erdos287.BesselOrder.logGamma, Real.exp_log hpos]
  rw [he, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (Erdos287.BesselOrder.logGamma s)])

noncomputable def jDerivBudget (x : ℝ) : ℝ :=
  Real.exp (3 / 2) * Real.exp (|Real.log (x / 2)| / 2) * (|Real.log (x / 2)| + 5) * Real.exp (x ^ 2)

lemma jDerivBudget_nonneg (x : ℝ) : 0 ≤ jDerivBudget x := by
  unfold jDerivBudget; positivity

lemma rpow_half_arg_le {x z : ℝ} (hx : 0 < x) (hz : |z| ≤ 1 / 2) :
    (x / 2) ^ z ≤ Real.exp (|Real.log (x / 2)| / 2) := by
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  calc Real.log (x / 2) * z ≤ |Real.log (x / 2) * z| := le_abs_self _
    _ = |Real.log (x / 2)| * |z| := abs_mul _ _
    _ ≤ |Real.log (x / 2)| * (1 / 2) := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ = |Real.log (x / 2)| / 2 := by ring

lemma exists_deriv_J_bound {x z : ℝ} (hx : 0 < x) (hz : -(1 / 2 : ℝ) < z) (hz' : z ≤ 1 / 2) :
    ∃ Dv : ℝ, HasDerivAt (Erdos287.BesselOrder.J x) Dv z ∧ |Dv| ≤ jDerivBudget x := by
  have hx2 : 0 < x / 2 := by positivity
  have hs0 : 0 < z + 1 := by linarith
  have hA := (Real.hasStrictDerivAt_const_rpow hx2 z).hasDerivAt
  have hΓd : DifferentiableAt ℝ Real.Gamma (z + 1) :=
    Real.differentiableAt_Gamma (fun n => by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have hΓ : HasDerivAt (fun y : ℝ => Real.Gamma (y + 1)) (deriv Real.Gamma (z + 1)) z :=
    HasDerivAt.comp_add_const z 1 hΓd.hasDerivAt
  have hΓpos : 0 < Real.Gamma (z + 1) := Real.Gamma_pos_of_pos hs0
  have hB := hΓ.inv hΓpos.ne'
  have hC := (hasDerivAt_realR_half x hz).const_add 1
  have hJ := (hA.mul hB).mul hC
  refine ⟨_, hJ.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp only [Erdos287.BesselOrder.J, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply]), ?_⟩

  set L : ℝ := |Real.log (x / 2)| with hL
  set E : ℝ := Real.exp (L / 2) with hE
  set G : ℝ := Real.exp (3 / 2) with hG
  set X : ℝ := Real.exp (x ^ 2) with hX
  have hzabs : |z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hz'⟩
  have hAz : (x / 2) ^ z ≤ E := rpow_half_arg_le hx hzabs
  have hAz0 : 0 ≤ (x / 2) ^ z := Real.rpow_nonneg hx2.le z
  have hBz : (Real.Gamma (z + 1))⁻¹ ≤ G := inv_Gamma_le (by linarith) (by linarith)
  have hBz0 : 0 ≤ (Real.Gamma (z + 1))⁻¹ := inv_nonneg.mpr hΓpos.le
  have hpsi : |Erdos287.BesselOrder.psi (z + 1)| ≤ 3 :=
    Erdos287.BesselOrder.abs_psi_le_three (by linarith) (by linarith)
  have hB' : |-deriv Real.Gamma (z + 1) / Real.Gamma (z + 1) ^ 2| ≤ 3 * G := by
    have hpe := Erdos287.BesselOrder.psi_eq hs0
    have hdg : deriv Real.Gamma (z + 1) = Erdos287.BesselOrder.psi (z + 1) * Real.Gamma (z + 1) := by
      rw [hpe]; field_simp
    rw [hdg, show -(Erdos287.BesselOrder.psi (z + 1) * Real.Gamma (z + 1)) / Real.Gamma (z + 1) ^ 2 =
      -(Erdos287.BesselOrder.psi (z + 1)) * (Real.Gamma (z + 1))⁻¹ by field_simp, abs_mul, abs_neg,
      abs_of_nonneg hBz0]
    exact mul_le_mul hpsi hBz hBz0 (by norm_num)
  have hCz : |1 + Erdos287.BesselOrder.realR x z| ≤ X := abs_one_add_realR_le hx.le hz.le
  have hC' : |(Erdos287.BesselSeries.remainderDeriv (-((x : ℂ) / 2) ^ 2) (z : ℂ)).re| ≤ 2 * X :=
    abs_remainderDeriv_re_le hx.le hz.le
  have hA' : |(x / 2) ^ z * Real.log (x / 2)| ≤ E * L := by
    rw [abs_mul, abs_of_nonneg hAz0]
    exact mul_le_mul hAz le_rfl (abs_nonneg _) (by positivity)
  have hE0 : 0 ≤ E := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hL0 : 0 ≤ L := abs_nonneg _

  have t1 : |(x / 2) ^ z * Real.log (x / 2) * (Real.Gamma (z + 1))⁻¹| ≤ E * L * G := by
    rw [abs_mul, abs_of_nonneg hBz0]; exact mul_le_mul hA' hBz hBz0 (by positivity)
  have t2 : |(x / 2) ^ z * (-deriv Real.Gamma (z + 1) / Real.Gamma (z + 1) ^ 2)| ≤ E * (3 * G) := by
    rw [abs_mul, abs_of_nonneg hAz0]; exact mul_le_mul hAz hB' (abs_nonneg _) hE0
  have t3 : |(x / 2) ^ z * (Real.Gamma (z + 1))⁻¹| ≤ E * G := by
    rw [abs_mul, abs_of_nonneg hAz0, abs_of_nonneg hBz0]; exact mul_le_mul hAz hBz hBz0 hE0
  have hsum := abs_add_le ((x / 2) ^ z * Real.log (x / 2) * (Real.Gamma (z + 1))⁻¹)
    ((x / 2) ^ z * (-deriv Real.Gamma (z + 1) / Real.Gamma (z + 1) ^ 2))
  calc |((x / 2) ^ z * Real.log (x / 2) * (Real.Gamma (z + 1))⁻¹ +
          (x / 2) ^ z * (-deriv Real.Gamma (z + 1) / Real.Gamma (z + 1) ^ 2)) *
          (1 + Erdos287.BesselOrder.realR x z) +
        (x / 2) ^ z * (Real.Gamma (z + 1))⁻¹ *
          (Erdos287.BesselSeries.remainderDeriv (-((x : ℂ) / 2) ^ 2) (z : ℂ)).re|
      ≤ (E * L * G + E * (3 * G)) * X + E * G * (2 * X) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (hsum.trans (add_le_add t1 t2)) hCz (abs_nonneg _) (by positivity)
        · rw [abs_mul]
          exact mul_le_mul t3 hC' (abs_nonneg _) (by positivity)
    _ = jDerivBudget x := by rw [jDerivBudget, ← hL, ← hE, ← hG, ← hX]; ring

lemma norm_besselJ_order_sub_le {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖Complex.besselJ ((-2 * r : ℝ) : ℂ) (x : ℂ) - Complex.besselJ ((2 * r : ℝ) : ℂ) (x : ℂ)‖ ≤
      jDerivBudget x * (4 * r) := by
  set e : ℂ → ℂ := fun ν => Complex.besselJ ν (x : ℂ) with he
  have hent : Differentiable ℂ e := Erdos287.KuznetsovRadial.differentiable_nAtiveJ_order_pos hx
  set f : ℝ → ℂ := fun s => e ((-s : ℝ) : ℂ) with hf
  have hfd : ∀ s : ℝ, HasDerivAt f (-(deriv e ((-s : ℝ) : ℂ))) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ => e (y : ℂ)) (deriv e ((-s : ℝ) : ℂ)) (-s) :=
      ((hent ((-s : ℝ) : ℂ)).hasDerivAt).comp_ofReal
    have h2 := h1.scomp s (hasDerivAt_neg s)
    have h3 : HasDerivAt f ((-1 : ℝ) • deriv e ((-s : ℝ) : ℂ)) s :=
      h2.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
    rwa [neg_one_smul] at h3
  have hcont : ContinuousOn f (Icc (-2 * r) (2 * r)) :=
    fun s _ => (hfd s).continuousAt.continuousWithinAt
  have hbound : ∀ s ∈ Ico (-2 * r) (2 * r), ‖-(deriv e ((-s : ℝ) : ℂ))‖ ≤ jDerivBudget x := by
    intro s hs
    have hz : -(1 / 2 : ℝ) < -s := by linarith [hs.2]
    have hz' : -s ≤ 1 / 2 := by linarith [hs.1]
    obtain ⟨Dv, hDv, hDb⟩ := exists_deriv_J_bound hx hz hz'
    have hloc : HasDerivAt (fun y : ℝ => e (y : ℂ)) (Dv : ℂ) (-s) := by
      apply hDv.ofReal_comp.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hz] with y hy
      exact besselJ_eq_ofReal_half hx.le (le_of_lt hy)
    have hcomp : HasDerivAt (fun y : ℝ => e (y : ℂ)) (deriv e ((-s : ℝ) : ℂ)) (-s) :=
      ((hent ((-s : ℝ) : ℂ)).hasDerivAt).comp_ofReal
    rw [hcomp.unique hloc, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact hDb
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
    (fun s _ => (hfd s).hasDerivWithinAt) hbound (2 * r) (right_mem_Icc.mpr (by linarith))
  have hf1 : f (2 * r) = Complex.besselJ ((-2 * r : ℝ) : ℂ) (x : ℂ) := by
    simp only [hf, he]; congr 1; push_cast; ring
  have hf2 : f (-2 * r) = Complex.besselJ ((2 * r : ℝ) : ℂ) (x : ℂ) := by
    simp only [hf, he]; congr 1; push_cast; ring
  rw [hf1, hf2] at h
  calc _ ≤ jDerivBudget x * (2 * r - -2 * r) := h
    _ = jDerivBudget x * (4 * r) := by ring

lemma two_mul_le_sin_pi_mul {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) : 2 * r ≤ Real.sin (Real.pi * r) := by
  have h := Real.mul_le_sin (show 0 ≤ Real.pi * r by positivity)
    (show Real.pi * r ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
  have he : 2 / Real.pi * (Real.pi * r) = 2 * r := by field_simp
  rwa [he] at h

lemma sameSignKernel_exc_eq {x r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    sameSignKernel ((r : ℂ) * Complex.I) x =
      -(((Real.pi / (2 * Real.sin (Real.pi * r)) : ℝ)) : ℂ) *
        (Complex.besselJ ((-2 * r : ℝ) : ℂ) (x : ℂ) - Complex.besselJ ((2 * r : ℝ) : ℂ) (x : ℂ)) := by
  have hord₁ : 2 * Complex.I * ((r : ℂ) * Complex.I) = ((-2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2 * Complex.I * ((r : ℂ) * Complex.I) = ((2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.sin (Real.pi * r) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hspos : 0 < Real.sin (Real.pi * r) :=
    lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi_mul hr.le (by linarith))
  have hsin : (Real.sin (Real.pi * r) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have ht0 : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
  rw [sameSignKernel, ite_eq_right ht0, hord₁, hord₂, hsinh, div_mul_div_comm,
    show (Real.sin (Real.pi * r) : ℂ) * Complex.I * (2 * Complex.I) =
      -(2 * (Real.sin (Real.pi * r) : ℂ)) by ring_nf; rw [Complex.I_sq]; ring]
  push_cast
  field_simp

theorem norm_sameSignKernel_exc_le {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖sameSignKernel ((r : ℂ) * Complex.I) x‖ ≤ Real.pi * jDerivBudget x := by
  have hs := two_mul_le_sin_pi_mul hr.le (by linarith)
  have hspos : 0 < Real.sin (Real.pi * r) := lt_of_lt_of_le (by linarith) hs
  have hc : 0 < Real.pi / (2 * Real.sin (Real.pi * r)) := by positivity
  rw [sameSignKernel_exc_eq hr hr', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc]
  have hd := norm_besselJ_order_sub_le hx hr hr'
  have hB := jDerivBudget_nonneg x
  calc Real.pi / (2 * Real.sin (Real.pi * r)) *
        ‖Complex.besselJ ((-2 * r : ℝ) : ℂ) (x : ℂ) - Complex.besselJ ((2 * r : ℝ) : ℂ) (x : ℂ)‖
      ≤ Real.pi / (2 * Real.sin (Real.pi * r)) * (jDerivBudget x * (4 * r)) :=
        mul_le_mul_of_nonneg_left hd hc.le
    _ = Real.pi * jDerivBudget x * (4 * r / (2 * Real.sin (Real.pi * r))) := by
        field_simp
    _ ≤ Real.pi * jDerivBudget x * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one (by positivity)]
        linarith
    _ = Real.pi * jDerivBudget x := mul_one _

theorem sameSignTransform_eq_logIntegral_win {a b : ℝ} (g : WinTest a b) (t : ℂ) :
    sameSignTransform g.physical t =
      ∫ u : ℝ, sameSignKernel t (Real.exp u) * (g.profile u : ℂ) := by
  by_cases ht0 : t = 0
  · subst t
    simp only [sameSignTransform, sameSignKernel, ite_true]
    calc
      _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
          (2 * deriv (fun z : ℂ ↦ Complex.besselJ z (Real.exp (Real.log x))) 0 *
            g.profile (Real.log x)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hxp : 0 < x := hx
        simp only [WinTest.physical, ite_eq_left hxp, Real.exp_log hxp, Algebra.smul_def]
        push_cast
        ring_nf; rfl
      _ = _ := by
        convert! integral_comp_log_Ioi_zero
          (fun u ↦ 2 * deriv (fun z : ℂ ↦ Complex.besselJ z (Real.exp u)) 0 * g.profile u) using 1
  · rw [sameSignTransform, ite_eq_right ht0, ← integral_const_mul]
    calc
      _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
          (sameSignKernel t (Real.exp (Real.log x)) * (g.profile (Real.log x) : ℂ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hxp : 0 < x := hx
        simp only [WinTest.physical, ite_eq_left hxp, Real.exp_log hxp, sameSignKernel,
          ite_eq_right ht0, Algebra.smul_def]
        push_cast
        ring_nf; rfl
      _ = _ := by
        convert! integral_comp_log_Ioi_zero
          (fun u ↦ sameSignKernel t (Real.exp u) * (g.profile u : ℂ)) using 1

theorem sameSignTransform_norm_le_win {a b : ℝ} (g : WinTest a b) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile, ‖sameSignKernel t (Real.exp u)‖ ≤ C) :
    ‖sameSignTransform g.physical t‖ ≤ C * budget g := by
  rw [sameSignTransform_eq_logIntegral_win]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * budget g := mul_le_mul_of_nonneg_left (integral_norm_le_budget g) hC

noncomputable def c4Const (a b : ℝ) : ℝ :=
  Real.pi * (Real.exp (3 / 2) * Real.exp ((|Real.log (a / 2)| + |Real.log (b / 2)|) / 2) *
    ((|Real.log (a / 2)| + |Real.log (b / 2)|) + 5) * Real.exp (b ^ 2))

lemma jDerivBudget_le_window {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    Real.pi * jDerivBudget x ≤ c4Const a b := by
  have hx0 := ha.trans_le hx.1
  have hsq : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
  have hlo := Real.log_le_log (div_pos ha (by norm_num))
    (div_le_div_of_nonneg_right hx.1 (by norm_num : (0 : ℝ) ≤ 2))
  have hhi := Real.log_le_log (div_pos hx0 (by norm_num))
    (div_le_div_of_nonneg_right hx.2 (by norm_num : (0 : ℝ) ≤ 2))
  have hlog : |Real.log (x / 2)| ≤ |Real.log (a / 2)| + |Real.log (b / 2)| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log (a / 2)), abs_nonneg (Real.log (b / 2))]
    · linarith [le_abs_self (Real.log (b / 2)), abs_nonneg (Real.log (a / 2))]
  unfold jDerivBudget c4Const
  gcongr

theorem sameTransform_exc_bound {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) : ∃ K : ℝ, 0 < K ∧
    ∀ (g : WinTest a b) (θ : ℝ), 0 < θ → θ ≤ 1 / 4 →
      ‖sameSignTransform g.physical ((θ : ℂ) * Complex.I)‖ ≤ K * budget g := by
  refine ⟨c4Const a b, by unfold c4Const; positivity, ?_⟩
  intro g θ hθ hθ'
  apply sameSignTransform_norm_le_win g _ (by unfold c4Const; positivity)
  intro u hu
  have hw := g.window u hu
  exact (norm_sameSignKernel_exc_le (Real.exp_pos u) hθ hθ').trans
    (jDerivBudget_le_window ha ⟨hw.1, hw.2⟩)

end BlueMod.CRK
end

-- Adapted from Erdos287/BesselTransform/Basic.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

open MeasureTheory
open BlueMod.CRK (WinTest budget)

lemma derivativeBudget_nonneg {a b : ℝ} (g : WinTest a b) : 0 ≤ budget g :=
  BlueMod.CRK.budget_nonneg g

lemma integral_norm_le_derivativeBudget {a b : ℝ} (g : WinTest a b) :
    (∫ u : ℝ, ‖g.profile u‖) ≤ budget g :=
  BlueMod.CRK.integral_norm_le_budget g

end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/Kernel.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology
open BlueMod.CRK (WinTest budget)
open Erdos287.BesselTransform (sameSignTransform sameSignKernel)

theorem sameSignTransform_eq_logIntegral {a b : ℝ} (g : WinTest a b) (t : ℂ) :
    sameSignTransform g.physical t =
      ∫ u : ℝ, sameSignKernel t (Real.exp u) * (g.profile u : ℂ) :=
  BlueMod.CRK.sameSignTransform_eq_logIntegral_win g t

theorem sameSignTransform_norm_le {a b : ℝ} (g : WinTest a b) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile,
      ‖sameSignKernel t (Real.exp u)‖ ≤ C) :
    ‖sameSignTransform g.physical t‖ ≤ C * budget g :=
  BlueMod.CRK.sameSignTransform_norm_le_win g t hC hK

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/Exceptional.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology
open BlueMod.CRK (WinTest budget c4Const)
open Erdos287.BesselTransform (sameSignTransform sameSignKernel)

lemma c4Const_nonneg (a b : ℝ) : 0 ≤ c4Const a b := by
  unfold c4Const
  positivity

theorem sameSignTransform_exceptional_upper {a b r : ℝ} (g : WinTest a b) (ha : 0 < a)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    ‖sameSignTransform g.physical ((r : ℂ) * Complex.I)‖ ≤ c4Const a b * budget g := by
  apply sameSignTransform_norm_le g _ (c4Const_nonneg a b)
  intro u hu
  have hw := g.window u hu
  exact (BlueMod.CRK.norm_sameSignKernel_exc_le (Real.exp_pos u) hr (by linarith)).trans
    (BlueMod.CRK.jDerivBudget_le_window ha ⟨hw.1, hw.2⟩)

end
end BlueMod.SearsW.BesselTransform
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/SameRegular.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Set Filter Topology
open Erdos287.BesselTransform (sameSignTransform sameSignKernel exponentialTerm laplaceCoefficient
  exponentialTerm_eq_phase_mul_term besselJ_log_series diCoefficient norm_diCoefficient_div_Gamma_le_two
  hasDerivAt_exp_linear norm_sameSignKernel_slab sameSignKernelSlabBudget sameSignKernelSlabBudget_nonneg
  continuous_besselJ_exp)
open Erdos287.BesselSeries (norm_term_le_exponential norm_square_argument)

namespace SameReg

variable {a b : ℝ}

noncomputable def lapW (g : WinTest a b) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u

lemma lapW_integrable (g : WinTest a b) (j : ℕ) (z : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u) := by
  have hc : Continuous (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) := by fun_prop
  have hf := ContDiff.continuous_iteratedDeriv j g.smooth (by simp)
  exact (hc.mul hf).integrable_of_hasCompactSupport (g.iteratedDeriv_compact j).mul_left

lemma hasDerivAt_iteratedDeriv_win (g : WinTest a b) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ iteratedDeriv j g.profile u) (iteratedDeriv (j + 1) g.profile u) u := by
  have hd := (ContDiff.differentiable_iteratedDeriv j g.smooth
    (by exact_mod_cast ENat.natCast_lt_top j) u).hasDerivAt
  rw [iteratedDeriv_succ]
  exact hd

theorem lapW_succ (g : WinTest a b) (j : ℕ) (z : ℂ) :
    lapW g (j + 1) z = -z * lapW g j z := by
  have hu : ∀ u ∈ tsupport (fun u : ℝ ↦ iteratedDeriv j g.profile u),
      HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) (z * Complex.exp (z * (u : ℂ))) u :=
    fun u _ ↦ hasDerivAt_exp_linear z u
  have hv : ∀ u ∈ tsupport (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))),
      HasDerivAt (fun u : ℝ ↦ iteratedDeriv j g.profile u) (iteratedDeriv (j + 1) g.profile u) u :=
    fun u _ ↦ hasDerivAt_iteratedDeriv_win g j u
  have hmul : Integrable (fun u : ℝ ↦ (z * Complex.exp (z * (u : ℂ))) *
      iteratedDeriv j g.profile u) := by
    refine ((lapW_integrable g j z).const_mul z).congr (Eventually.of_forall fun u => ?_)
    simp only
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (lapW_integrable g (j + 1) z) hmul (lapW_integrable g j z)
  change lapW g (j + 1) z = -∫ u : ℝ,
    (z * Complex.exp (z * (u : ℂ))) * iteratedDeriv j g.profile u at h
  rw [show (fun u : ℝ ↦ (z * Complex.exp (z * (u : ℂ))) * iteratedDeriv j g.profile u) =
    (fun u : ℝ ↦ z * (Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u)) by
      funext u; ring, integral_const_mul] at h
  simpa only [lapW, neg_mul] using h

lemma lapW_eq_power (g : WinTest a b) (j : ℕ) (z : ℂ) :
    lapW g j z = (-z) ^ j * lapW g 0 z := by
  induction j with
  | zero => simp
  | succ j ih => rw [lapW_succ, ih, pow_succ]; ring

theorem lapW_four (g : WinTest a b) {z : ℂ} (hz : z ≠ 0) :
    lapW g 0 z = z⁻¹ ^ 4 * lapW g 4 z := by
  have h1 : z⁻¹ ^ 4 * (-z) ^ 4 = 1 := by
    rw [← mul_pow, mul_neg, inv_mul_cancel₀ hz]; norm_num
  rw [lapW_eq_power g 4 z, ← mul_assoc, h1, one_mul]

lemma norm_exponentialTerm_le_win {z : ℂ} (hz : z.re = 0) {u : ℝ} (hu : Real.exp u ≤ b) (m : ℕ) :
    ‖exponentialTerm z m u‖ ≤ (b ^ 2 / 2) ^ m / (m.factorial : ℝ) := by
  rw [exponentialTerm_eq_phase_mul_term, norm_mul, Complex.norm_exp]
  have he : (z * (u : ℂ)).re = 0 := by simp [Complex.mul_re, hz]
  rw [he, Real.exp_zero, one_mul]
  refine (norm_term_le_exponential (show -(1 / 2 : ℝ) ≤ z.re by rw [hz]; norm_num) _ m).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [norm_neg, norm_square_argument (Real.exp_pos _).le]
  have h0 := Real.exp_pos u
  nlinarith [mul_le_mul hu hu h0.le (h0.le.trans hu)]

lemma expTerm_mul_integrable (g : WinTest a b) (z : ℂ) (m j : ℕ) :
    Integrable (fun u : ℝ ↦ exponentialTerm z m u * iteratedDeriv j g.profile u) := by
  have hc : Continuous (exponentialTerm z m) := by unfold exponentialTerm; fun_prop
  exact (hc.mul (ContDiff.continuous_iteratedDeriv j g.smooth (by simp))).integrable_of_hasCompactSupport
    (g.iteratedDeriv_compact j).mul_left

lemma norm_expTerm_mul_le (g : WinTest a b) {z : ℂ} (hz : z.re = 0) (m j : ℕ) (u : ℝ) :
    ‖exponentialTerm z m u * iteratedDeriv j g.profile u‖ ≤
      (b ^ 2 / 2) ^ m / (m.factorial : ℝ) * ‖iteratedDeriv j g.profile u‖ := by
  by_cases hu : iteratedDeriv j g.profile u = 0
  · simp [hu]
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact norm_exponentialTerm_le_win hz
      (g.window_on_tsupport (g.tsupport_iteratedDeriv_subset j (subset_tsupport _ hu))).2 m

noncomputable def expMaj (b : ℝ) : ℝ := ∑' m : ℕ, (b ^ 2 / 2) ^ m / (m.factorial : ℝ)

lemma summable_maj (b : ℝ) : Summable (fun m : ℕ ↦ (b ^ 2 / 2) ^ m / (m.factorial : ℝ)) :=
  Real.summable_pow_div_factorial _

lemma expMaj_nonneg (b : ℝ) : 0 ≤ expMaj b := tsum_nonneg fun m => by positivity

lemma summable_integral_norm_expTerm (g : WinTest a b) {z : ℂ} (hz : z.re = 0) (j : ℕ) :
    Summable (fun m : ℕ ↦ ∫ u : ℝ, ‖exponentialTerm z m u * iteratedDeriv j g.profile u‖) := by
  have hmaj : Summable (fun m : ℕ ↦ (b ^ 2 / 2) ^ m / (m.factorial : ℝ) *
      (∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)) := (summable_maj b).mul_right _
  refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m => ?_) hmaj
  calc
    _ ≤ ∫ u : ℝ, (b ^ 2 / 2) ^ m / (m.factorial : ℝ) * ‖iteratedDeriv j g.profile u‖ :=
      integral_mono (expTerm_mul_integrable g z m j).norm
        ((g.iteratedDeriv_integrable j).norm.const_mul _) (norm_expTerm_mul_le g hz m j)
    _ = _ := integral_const_mul _ _

theorem integral_tsum_expTerm_mul (g : WinTest a b) {z : ℂ} (hz : z.re = 0) (j : ℕ) :
    (∫ u : ℝ, ∑' m : ℕ, exponentialTerm z m u * iteratedDeriv j g.profile u) =
      ∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * iteratedDeriv j g.profile u :=
  (integral_tsum_of_summable_integral_norm (fun m ↦ expTerm_mul_integrable g z m j)
    (summable_integral_norm_expTerm g hz j)).symm

lemma integral_expTerm_eq_lapW (g : WinTest a b) (z : ℂ) (m j : ℕ) :
    (∫ u : ℝ, exponentialTerm z m u * iteratedDeriv j g.profile u) =
      laplaceCoefficient z m * lapW g j (((2 * m : ℕ) : ℂ) + z) := by
  unfold exponentialTerm lapW
  simp_rw [add_mul, mul_assoc]
  rw [integral_const_mul]

lemma integral_expTerm_four_parts (g : WinTest a b) {z : ℂ} (m : ℕ)
    (hz : ((2 * m : ℕ) : ℂ) + z ≠ 0) :
    (∫ u : ℝ, exponentialTerm z m u * g.profile u) =
      ((((2 * m : ℕ) : ℂ) + z)⁻¹ ^ 4) *
        ∫ u : ℝ, exponentialTerm z m u * iteratedDeriv 4 g.profile u := by
  have h₀ := integral_expTerm_eq_lapW g z m 0
  simp only [iteratedDeriv_zero] at h₀
  rw [h₀, lapW_four g hz, integral_expTerm_eq_lapW g z m 4]
  ring

lemma norm_integral_expTerm_decay (g : WinTest a b) {z : ℂ}
    (hz : z.re = 0) (hzi : 0 < |z.im|) (m : ℕ) :
    ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖ ≤
      |z.im|⁻¹ ^ 4 * ((b ^ 2 / 2) ^ m / (m.factorial : ℝ) *
        (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) := by
  let freq : ℂ := ((2 * m : ℕ) : ℂ) + z
  have hfreq : |z.im| ≤ ‖freq‖ := by
    simpa only [freq, Complex.add_im, Complex.natCast_im, zero_add] using Complex.abs_im_le_norm freq
  have hfreqp : 0 < ‖freq‖ := hzi.trans_le hfreq
  have hfreq0 : freq ≠ 0 := norm_ne_zero_iff.mp hfreqp.ne'
  have hi : ‖freq‖⁻¹ ≤ |z.im|⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hzi hfreq
  have hint : ‖∫ u : ℝ, exponentialTerm z m u * iteratedDeriv 4 g.profile u‖ ≤
      (b ^ 2 / 2) ^ m / (m.factorial : ℝ) * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
    calc
      _ ≤ ∫ u : ℝ, (b ^ 2 / 2) ^ m / (m.factorial : ℝ) * ‖iteratedDeriv 4 g.profile u‖ :=
        norm_integral_le_of_norm_le ((g.iteratedDeriv_integrable 4).norm.const_mul _)
          (Filter.Eventually.of_forall (norm_expTerm_mul_le g hz m 4))
      _ = _ := integral_const_mul _ _
  rw [integral_expTerm_four_parts g m hfreq0, norm_mul, norm_pow, norm_inv]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi 4) hint (norm_nonneg _) (by positivity)

lemma norm_tsum_integral_expTerm_decay (g : WinTest a b) {z : ℂ}
    (hz : z.re = 0) (hzi : 0 < |z.im|) :
    ‖∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * g.profile u‖ ≤
      expMaj b * |z.im|⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hs₀ := summable_integral_norm_expTerm g hz 0
  simp only [iteratedDeriv_zero] at hs₀
  have hs : Summable (fun m : ℕ ↦ ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _) hs₀
  have hmaj : Summable (fun m : ℕ ↦ |z.im|⁻¹ ^ 4 * ((b ^ 2 / 2) ^ m / (m.factorial : ℝ) *
      (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖))) :=
    ((summable_maj b).mul_right _).mul_left _
  calc
    _ ≤ ∑' m : ℕ, ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' m : ℕ, |z.im|⁻¹ ^ 4 * ((b ^ 2 / 2) ^ m / (m.factorial : ℝ) *
        (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) :=
      hs.tsum_le_tsum (norm_integral_expTerm_decay g hz hzi) hmaj
    _ = _ := by rw [tsum_mul_left, tsum_mul_right, expMaj]; ring

noncomputable def besselIntegralW (g : WinTest a b) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.besselJ z (Real.exp u) * g.profile u

lemma besselIntegralW_eq_series (g : WinTest a b) {z : ℂ} (hz : z.re = 0) :
    besselIntegralW g z = Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1) *
      ∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * g.profile u := by
  unfold besselIntegralW
  simp_rw [besselJ_log_series (show -(1 / 2 : ℝ) ≤ z.re by rw [hz]; norm_num),
    mul_assoc, ← tsum_mul_right]
  rw [integral_const_mul]
  have h := integral_tsum_expTerm_mul g hz 0
  simp only [iteratedDeriv_zero] at h
  rw [h]

lemma norm_diCoefficient_mul_besselIntegralW (g : WinTest a b) {t : ℝ} {z : ℂ}
    (ht : 1 ≤ |t|) (hz : z.re = 0) (hzi : |z.im| = 2 * |t|) :
    ‖diCoefficient t * besselIntegralW g z‖ ≤
      2 * expMaj b * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hzimp : 0 < |z.im| := by rw [hzi]; linarith
  have hphase : ‖Complex.exp (-z * (Real.log 2 : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, hz, Complex.neg_im, Complex.ofReal_im]
    simp only [neg_zero, zero_mul, mul_zero, sub_self, Real.exp_zero]
  have hconst : ‖diCoefficient t * (Complex.exp (-z * (Real.log 2 : ℂ)) /
      Complex.Gamma (z + 1))‖ ≤ 2 := by
    have he : diCoefficient t * (Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1)) =
        (diCoefficient t / Complex.Gamma (z + 1)) * Complex.exp (-z * (Real.log 2 : ℂ)) := by ring
    rw [he, norm_mul, hphase, mul_one]
    exact norm_diCoefficient_div_Gamma_le_two ht hz hzi
  rw [besselIntegralW_eq_series g hz, ← mul_assoc, norm_mul]
  have hs := norm_tsum_integral_expTerm_decay g hz hzimp
  rw [hzi] at hs
  calc
    _ ≤ 2 * (expMaj b * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) :=
      mul_le_mul hconst hs (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma besselIntegralW_integrable (g : WinTest a b) (z : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.besselJ z (Real.exp u) * g.profile u) :=
  ((continuous_besselJ_exp z).mul g.smooth.continuous).integrable_of_hasCompactSupport
    g.compact.mul_left

lemma sameSignTransform_eq_besselIntegralW (g : WinTest a b) (t : ℝ) (ht : t ≠ 0) :
    sameSignTransform g.physical t = diCoefficient t *
      (besselIntegralW g (2 * Complex.I * (t : ℂ)) -
        besselIntegralW g (-2 * Complex.I * (t : ℂ))) := by
  rw [sameSignTransform_eq_logIntegral_win]
  calc
    _ = ∫ u : ℝ, diCoefficient t *
        (Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u -
          Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u) := by
      congr 1
      funext u
      unfold sameSignKernel diCoefficient
      rw [ite_eq_right (show (t : ℂ) ≠ 0 by exact_mod_cast ht)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub (besselIntegralW_integrable g _)
        (besselIntegralW_integrable g _)]
      rfl

lemma integral_four_le_budget (g : WinTest a b) :
    (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) ≤ budget g :=
  Finset.single_le_sum (s := Finset.range 7)
    (f := fun j : ℕ ↦ ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)
    (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num : 4 ∈ Finset.range 7)

theorem sameSignTransform_largeFrequency_decay_win (g : WinTest a b) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖sameSignTransform g.physical t‖ ≤
      4 * expMaj b * (1 + |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hz₁ : (2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hz₂ : (-2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hi₁ : |(2 * Complex.I * (t : ℂ)).im| = 2 * |t| := by
    simp [Complex.mul_im, Complex.mul_re, abs_mul]
  have hi₂ : |(-2 * Complex.I * (t : ℂ)).im| = 2 * |t| := by
    simp [Complex.mul_im, Complex.mul_re, abs_mul]
  have h₁ := norm_diCoefficient_mul_besselIntegralW g ht hz₁ hi₁
  have h₂ := norm_diCoefficient_mul_besselIntegralW g ht hz₂ hi₂
  have hinv : (2 * |t|)⁻¹ ^ 4 ≤ (1 + |t|)⁻¹ ^ 4 := by
    apply pow_le_pow_left₀ (by positivity) _ 4
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < 1 + |t| by positivity) (show 1 + |t| ≤ 2 * |t| by linarith)
  have hE := expMaj_nonneg b
  have hI : 0 ≤ ∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hEI : 0 ≤ 4 * expMaj b * ∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖ := by positivity
  rw [sameSignTransform_eq_besselIntegralW g t (by intro h; norm_num [h] at ht), mul_sub]
  calc
    _ ≤ ‖diCoefficient t * besselIntegralW g (2 * Complex.I * (t : ℂ))‖ +
        ‖diCoefficient t * besselIntegralW g (-2 * Complex.I * (t : ℂ))‖ := norm_sub_le _ _
    _ ≤ (4 * expMaj b * ∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) * (2 * |t|)⁻¹ ^ 4 := by
      linarith
    _ ≤ (4 * expMaj b * ∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) * (1 + |t|)⁻¹ ^ 4 :=
      mul_le_mul_of_nonneg_left hinv hEI
    _ = _ := by ring

end SameReg

theorem sameTransform_reg_bound {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) : ∃ K : ℝ, 0 < K ∧
    ∀ (g : WinTest a b) (t : ℝ), 0 ≤ t →
      ‖sameSignTransform g.physical (t : ℂ)‖ ≤ K * budget g / (1 + t) ^ 4 := by
  set S := sameSignKernelSlabBudget a b with hSdef
  have hS : 0 ≤ S := sameSignKernelSlabBudget_nonneg a b
  have hE := SameReg.expMaj_nonneg b
  refine ⟨16 * S + 4 * SameReg.expMaj b + 1, by linarith, ?_⟩
  intro g t ht
  have hB : 0 ≤ budget g := budget_nonneg g
  have h1t : 0 < 1 + t := by linarith
  have hpow : 0 < (1 + t) ^ 4 := by positivity
  rw [le_div_iff₀ hpow]
  rcases le_total t 1 with ht1 | ht1
  · have hsmall : ‖sameSignTransform g.physical (t : ℂ)‖ ≤ S * budget g := by
      apply sameSignTransform_norm_le_win g _ hS
      intro u hu
      have hw := g.window u hu
      exact norm_sameSignKernel_slab ha ⟨hw.1, hw.2⟩ t
    have h16 : (1 + t) ^ 4 ≤ 16 := by
      calc (1 + t) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h1t.le (by linarith) 4
        _ = 16 := by norm_num
    calc ‖sameSignTransform g.physical (t : ℂ)‖ * (1 + t) ^ 4 ≤ (S * budget g) * 16 :=
          mul_le_mul hsmall h16 hpow.le (by positivity)
      _ ≤ (16 * S + 4 * SameReg.expMaj b + 1) * budget g := by nlinarith
  · have habs : 1 ≤ |t| := by rw [abs_of_nonneg ht]; exact ht1
    have h := SameReg.sameSignTransform_largeFrequency_decay_win g habs
    rw [abs_of_nonneg ht] at h
    have hI := SameReg.integral_four_le_budget g
    have hinv : (1 + t)⁻¹ ^ 4 * (1 + t) ^ 4 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h1t.ne']; norm_num
    calc ‖sameSignTransform g.physical (t : ℂ)‖ * (1 + t) ^ 4
        ≤ (4 * SameReg.expMaj b * (1 + t)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) *
            (1 + t) ^ 4 := mul_le_mul_of_nonneg_right h hpow.le
      _ = 4 * SameReg.expMaj b * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
          rw [show 4 * SameReg.expMaj b * (1 + t)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) *
              (1 + t) ^ 4 = 4 * SameReg.expMaj b * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) *
                ((1 + t)⁻¹ ^ 4 * (1 + t) ^ 4) by ring, hinv, mul_one]
      _ ≤ 4 * SameReg.expMaj b * budget g := mul_le_mul_of_nonneg_left hI (by positivity)
      _ ≤ (16 * S + 4 * SameReg.expMaj b + 1) * budget g := by nlinarith

end BlueMod.CRK
end

-- Adapted from Erdos287/BesselTransform/FourierParts.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology
open BlueMod.CRK (WinTest)

def laplaceMoment {a b : ℝ} (g : WinTest a b) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u

lemma laplaceMoment_integrable {a b : ℝ} (g : WinTest a b) (j : ℕ) (z : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u) :=
  BlueMod.CRK.SameReg.lapW_integrable g j z

theorem laplaceMoment_succ {a b : ℝ} (g : WinTest a b) (j : ℕ) (z : ℂ) :
    laplaceMoment g (j + 1) z = -z * laplaceMoment g j z :=
  BlueMod.CRK.SameReg.lapW_succ g j z

lemma laplaceMoment_eq_power {a b : ℝ} (g : WinTest a b) (j : ℕ) (z : ℂ) :
    laplaceMoment g j z = (-z) ^ j * laplaceMoment g 0 z :=
  BlueMod.CRK.SameReg.lapW_eq_power g j z

theorem laplaceMoment_four {a b : ℝ} (g : WinTest a b) {z : ℂ} (hz : z ≠ 0) :
    laplaceMoment g 0 z = z⁻¹ ^ 4 * laplaceMoment g 4 z :=
  BlueMod.CRK.SameReg.lapW_four g hz

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/LogSeries.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology BigOperators
open BlueMod.CRK (WinTest)
open Erdos287.BesselTransform (exponentialTerm laplaceCoefficient)

lemma exponentialTerm_mul_integrable {a b : ℝ} (g : WinTest a b) (z : ℂ) (m j : ℕ) :
    Integrable (fun u : ℝ ↦ exponentialTerm z m u * iteratedDeriv j g.profile u) :=
  BlueMod.CRK.SameReg.expTerm_mul_integrable g z m j

lemma norm_exponentialTerm_mul_le {a b : ℝ} (g : WinTest a b) {z : ℂ} (hz : z.re = 0)
    (m j : ℕ) (u : ℝ) :
    ‖exponentialTerm z m u * iteratedDeriv j g.profile u‖ ≤
      (b ^ 2 / 2) ^ m / (m.factorial : ℝ) * ‖iteratedDeriv j g.profile u‖ :=
  BlueMod.CRK.SameReg.norm_expTerm_mul_le g hz m j u

lemma summable_integral_norm_exponentialTerm_mul {a b : ℝ} (g : WinTest a b)
    {z : ℂ} (hz : z.re = 0) (j : ℕ) :
    Summable (fun m : ℕ ↦ ∫ u : ℝ, ‖exponentialTerm z m u * iteratedDeriv j g.profile u‖) :=
  BlueMod.CRK.SameReg.summable_integral_norm_expTerm g hz j

theorem integral_tsum_exponentialTerm_mul {a b : ℝ} (g : WinTest a b)
    {z : ℂ} (hz : z.re = 0) (j : ℕ) :
    (∫ u : ℝ, ∑' m : ℕ, exponentialTerm z m u * iteratedDeriv j g.profile u) =
      ∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * iteratedDeriv j g.profile u :=
  BlueMod.CRK.SameReg.integral_tsum_expTerm_mul g hz j

lemma integral_exponentialTerm_eq_laplaceMoment {a b : ℝ} (g : WinTest a b)
    (z : ℂ) (m j : ℕ) :
    (∫ u : ℝ, exponentialTerm z m u * iteratedDeriv j g.profile u) =
      laplaceCoefficient z m * laplaceMoment g j (((2 * m : ℕ) : ℂ) + z) :=
  BlueMod.CRK.SameReg.integral_expTerm_eq_lapW g z m j

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/LargeFrequency.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology BigOperators
open BlueMod.CRK (WinTest budget)
open BlueMod.CRK.SameReg (expMaj)
open Erdos287.BesselTransform (sameSignTransform exponentialTerm diCoefficient)

lemma integral_exponentialTerm_four_parts {a b : ℝ} (g : WinTest a b) {z : ℂ}
    (m : ℕ) (hz : ((2 * m : ℕ) : ℂ) + z ≠ 0) :
    (∫ u : ℝ, exponentialTerm z m u * g.profile u) =
      ((((2 * m : ℕ) : ℂ) + z)⁻¹ ^ 4) *
        ∫ u : ℝ, exponentialTerm z m u * iteratedDeriv 4 g.profile u :=
  BlueMod.CRK.SameReg.integral_expTerm_four_parts g m hz

lemma norm_integral_exponentialTerm_decay {a b : ℝ} (g : WinTest a b) {z : ℂ}
    (hz : z.re = 0) (hzi : 0 < |z.im|) (m : ℕ) :
    ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖ ≤
      |z.im|⁻¹ ^ 4 * ((b ^ 2 / 2) ^ m / (m.factorial : ℝ) *
        (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) :=
  BlueMod.CRK.SameReg.norm_integral_expTerm_decay g hz hzi m

lemma norm_tsum_integral_exponentialTerm_decay {a b : ℝ} (g : WinTest a b) {z : ℂ}
    (hz : z.re = 0) (hzi : 0 < |z.im|) :
    ‖∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * g.profile u‖ ≤
      expMaj b * |z.im|⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) :=
  BlueMod.CRK.SameReg.norm_tsum_integral_expTerm_decay g hz hzi

def besselIntegral {a b : ℝ} (g : WinTest a b) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.besselJ z (Real.exp u) * g.profile u

lemma besselIntegral_eq_series {a b : ℝ} (g : WinTest a b) {z : ℂ} (hz : z.re = 0) :
    besselIntegral g z = Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1) *
      ∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * g.profile u :=
  BlueMod.CRK.SameReg.besselIntegralW_eq_series g hz

lemma norm_diCoefficient_mul_besselIntegral {a b t : ℝ} (g : WinTest a b) {z : ℂ}
    (ht : 1 ≤ |t|) (hz : z.re = 0) (hzi : |z.im| = 2 * |t|) :
    ‖diCoefficient t * besselIntegral g z‖ ≤
      2 * expMaj b * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) :=
  BlueMod.CRK.SameReg.norm_diCoefficient_mul_besselIntegralW g ht hz hzi

lemma besselIntegral_integrable {a b : ℝ} (g : WinTest a b) (z : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.besselJ z (Real.exp u) * g.profile u) :=
  BlueMod.CRK.SameReg.besselIntegralW_integrable g z

lemma sameSignTransform_eq_besselIntegral {a b : ℝ} (g : WinTest a b) (t : ℝ) (ht : t ≠ 0) :
    sameSignTransform g.physical t = diCoefficient t *
      (besselIntegral g (2 * Complex.I * (t : ℂ)) - besselIntegral g (-2 * Complex.I * (t : ℂ))) :=
  BlueMod.CRK.SameReg.sameSignTransform_eq_besselIntegralW g t ht

lemma integral_four_norm_le_budget {a b : ℝ} (g : WinTest a b) :
    (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) ≤ budget g :=
  BlueMod.CRK.SameReg.integral_four_le_budget g

theorem sameSignTransform_largeFrequency_decay {a b t : ℝ} (g : WinTest a b) (ht : 1 ≤ |t|) :
    ‖sameSignTransform g.physical t‖ ≤
      4 * expMaj b * (1 + |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) :=
  BlueMod.CRK.SameReg.sameSignTransform_largeFrequency_decay_win g ht

theorem sameSignTransform_largeFrequency_upper {a b t : ℝ} (g : WinTest a b)
    (ht : 1 ≤ |t|) :
    ‖sameSignTransform g.physical t‖ ≤ 4 * expMaj b * budget g / (1 + |t|) ^ 4 := by
  have hE := BlueMod.CRK.SameReg.expMaj_nonneg b
  have hb := integral_four_norm_le_budget g
  calc
    _ ≤ 4 * expMaj b * (1 + |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) :=
      sameSignTransform_largeFrequency_decay g ht
    _ = (4 * expMaj b * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) * (1 + |t|)⁻¹ ^ 4 := by ring
    _ ≤ (4 * expMaj b * budget g) * (1 + |t|)⁻¹ ^ 4 := by gcongr
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow]

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/SmallFrequency.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology
open BlueMod.CRK (WinTest budget)
open BlueMod.CRK.SameReg (expMaj)
open Erdos287.BesselTransform (sameSignTransform sameSignKernel sameSignKernelSlabBudget
  sameSignKernelSlabBudget_nonneg norm_sameSignKernel_slab)

def sameSignRealConst (a b : ℝ) : ℝ :=
  16 * sameSignKernelSlabBudget a b + 4 * expMaj b

lemma sameSignRealConst_nonneg (a b : ℝ) : 0 ≤ sameSignRealConst a b := by
  have h1 := sameSignKernelSlabBudget_nonneg a b
  have h2 := BlueMod.CRK.SameReg.expMaj_nonneg b
  unfold sameSignRealConst
  positivity

theorem sameSignTransform_smallFrequency_upper {a b t : ℝ} (g : WinTest a b) (ha : 0 < a)
    (ht : |t| ≤ 1) :
    ‖sameSignTransform g.physical t‖ ≤ sameSignRealConst a b * budget g / (1 + |t|) ^ 4 := by
  have hS := sameSignKernelSlabBudget_nonneg a b
  have hE := BlueMod.CRK.SameReg.expMaj_nonneg b
  have hB := derivativeBudget_nonneg g
  have hsmall : ‖sameSignTransform g.physical (t : ℂ)‖ ≤ sameSignKernelSlabBudget a b * budget g := by
    apply sameSignTransform_norm_le g _ hS
    intro u hu
    have hw := g.window u hu
    exact norm_sameSignKernel_slab ha ⟨hw.1, hw.2⟩ t
  have h1t : 0 < 1 + |t| := by positivity
  have hpow : 0 < (1 + |t|) ^ 4 := by positivity
  have h16 : (1 + |t|) ^ 4 ≤ 16 := by
    calc (1 + |t|) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h1t.le (by linarith) 4
      _ = 16 := by norm_num
  rw [le_div_iff₀ hpow]
  calc ‖sameSignTransform g.physical (t : ℂ)‖ * (1 + |t|) ^ 4
      ≤ (sameSignKernelSlabBudget a b * budget g) * 16 :=
        mul_le_mul hsmall h16 hpow.le (by positivity)
    _ ≤ sameSignRealConst a b * budget g := by
        unfold sameSignRealConst
        nlinarith

theorem sameSignTransform_real_upper {a b t : ℝ} (g : WinTest a b) (ha : 0 < a) :
    ‖sameSignTransform g.physical t‖ ≤ sameSignRealConst a b * budget g / (1 + |t|) ^ 4 := by
  rcases le_total |t| 1 with ht | ht
  · exact sameSignTransform_smallFrequency_upper g ha ht
  · refine (sameSignTransform_largeFrequency_upper g ht).trans ?_
    have hS := sameSignKernelSlabBudget_nonneg a b
    have hB := derivativeBudget_nonneg g
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hB
    unfold sameSignRealConst
    linarith

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/RealContinuity.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest budget)
open Erdos287.BesselTransform (sameSignTransform sameSignKernel diCoefficient sameSignKernel_eq_diCoefficient
  sameSignKernelSlabBudget sameSignKernelSlabBudget_nonneg norm_sameSignKernel_slab
  continuousAt_sameSignKernel_zero_pos)

lemma norm_besselJ_le_global {x : ℝ} {ν : ℂ} (hx : 0 ≤ x) (hν : -(1 / 2 : ℝ) ≤ ν.re) :
    ‖Complex.besselJ ν (x : ℂ)‖ ≤
      ‖((x : ℂ) / 2) ^ ν‖ * ‖(Complex.Gamma (ν + 1))⁻¹‖ * Real.exp (x ^ 2 / 2) := by
  rw [Erdos287.BesselSeries.besselJ_eq_prefactor_mul_remainder hν, div_eq_mul_inv, norm_mul, norm_mul]
  have h := BlueMod.CRK.norm_one_add_remainder_le (z := ν) (w := -((x : ℂ) / 2) ^ 2) hν
  rw [BlueMod.CRK.norm_sq_arg x hx, show 2 * (x ^ 2 / 4) = x ^ 2 / 2 by ring] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma norm_besselJ_imag_win {x : ℝ} {z : ℂ} (hx : 0 < x) (hz : z.re = 0) :
    ‖Complex.besselJ z x‖ ≤ Real.exp (x ^ 2 / 2) * ‖Complex.Gamma (z + 1)‖⁻¹ := by
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have h := norm_besselJ_le_global hx.le (ν := z) (by rw [hz]; norm_num)
  rw [hp, one_mul, norm_inv] at h
  linarith

lemma continuous_besselIntegral_imag {a b : ℝ} (g : WinTest a b) (z : ℝ → ℂ)
    (hz : Continuous z) (hzre : ∀ t, (z t).re = 0) : Continuous (fun t => besselIntegral g (z t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hΓnAtive : ContinuousAt Complex.Gamma (z t₀ + 1) :=
    (Complex.hasDerivAt_Gamma_of_re_pos (s := z t₀ + 1) (by simp [hzre])).continuousAt
  have hΓ : ContinuousAt (fun t => Complex.Gamma (z t + 1)) t₀ :=
    ContinuousAt.comp (f := fun t : ℝ => z t + 1) (x := t₀) hΓnAtive (hz.continuousAt.add_const 1)
  have hΓ0 : Complex.Gamma (z t₀ + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hzre])
  have hi := hΓ.norm.inv₀ (norm_ne_zero_iff.mpr hΓ0)
  have hb : ∀ᶠ t in 𝓝 t₀, ‖Complex.Gamma (z t + 1)‖⁻¹ < ‖Complex.Gamma (z t₀ + 1)‖⁻¹ + 1 :=
    hi.eventually (gt_mem_nhds (lt_add_one _))
  unfold besselIntegral
  apply continuousAt_of_dominated
    (bound := fun u => (Real.exp (b ^ 2 / 2) * (‖Complex.Gamma (z t₀ + 1)‖⁻¹ + 1)) * ‖g.profile u‖)
  · exact Eventually.of_forall (fun t => (besselIntegral_integrable g (z t)).aestronglyMeasurable)
  · filter_upwards [hb] with t ht
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hx := Real.exp_pos u
      have hxb : Real.exp u ≤ b := (g.window u hu).2
      have hsq : Real.exp u ^ 2 / 2 ≤ b ^ 2 / 2 := by
        have := pow_le_pow_left₀ hx.le hxb 2
        linarith
      exact (norm_besselJ_imag_win hx (hzre t)).trans
        (mul_le_mul (Real.exp_le_exp.mpr hsq) ht.le (by positivity) (by positivity))
  · exact g.integrable.norm.const_mul _
  · apply Eventually.of_forall
    intro u
    exact (((Erdos287.KuznetsovRadial.differentiable_nAtiveJ_order_pos (Real.exp_pos u)).continuous.continuousAt.comp
      (f := z) (x := t₀) hz.continuousAt)).mul continuousAt_const

theorem continuous_sameSignTransform_real {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Continuous (fun t : ℝ => sameSignTransform g.physical (t : ℂ)) := by
  have hcpos := continuous_besselIntegral_imag g (fun t => 2 * Complex.I * (t : ℂ))
    (by fun_prop) (by intro t; simp [Complex.mul_re])
  have hcneg := continuous_besselIntegral_imag g (fun t => -2 * Complex.I * (t : ℂ))
    (by fun_prop) (by intro t; simp [Complex.mul_re])
  apply continuous_iff_continuousAt.mpr
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst t₀
    rw [continuousAt_iff_punctured_nhds]
    let C := sameSignKernelSlabBudget a b
    have hC : 0 ≤ C := sameSignKernelSlabBudget_nonneg a b
    have hm : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable
        (fun u => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have he : (fun u => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u) =
          (fun u => diCoefficient t * (Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u -
            Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u)) := by
        funext u
        rw [sameSignKernel_eq_diCoefficient t _ ht0]
        ring
      rw [he]
      exact (((besselIntegral_integrable g _).sub (besselIntegral_integrable g _)).const_mul _).aestronglyMeasurable
    have hd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ u : ℝ,
        ‖sameSignKernel (t : ℂ) (Real.exp u) * g.profile u‖ ≤ C * ‖g.profile u‖ := by
      apply Eventually.of_forall
      intro t
      apply Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp only [hu, mul_zero, norm_zero, le_refl]
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hw := g.window u hu
        exact norm_sameSignKernel_slab ha ⟨hw.1, hw.2⟩ t
    have hl : ∀ᵐ u : ℝ, Tendsto (fun t : ℝ => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u)
        (𝓝[≠] 0) (𝓝 (sameSignKernel 0 (Real.exp u) * g.profile u)) := by
      apply Eventually.of_forall
      intro u
      have hh := (continuousAt_sameSignKernel_zero_pos (Real.exp_pos u)).comp (f := fun t : ℝ => (t : ℂ))
        (x := 0) (Complex.continuous_ofReal.continuousAt : ContinuousAt (fun t : ℝ => (t : ℂ)) 0)
      exact (hh.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have hh := tendsto_integral_filter_of_dominated_convergence (fun u => C * ‖g.profile u‖)
      hm hd (g.integrable.norm.const_mul C) hl
    simpa only [← sameSignTransform_eq_logIntegral, Complex.ofReal_zero] using hh
  · have hs0 : Complex.sinh ((Real.pi : ℂ) * (t₀ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht₀))
    have hc : ContinuousAt diCoefficient t₀ := by
      unfold diCoefficient
      have hd : Continuous (fun t : ℝ => (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ))) := by
        fun_prop
      exact ContinuousAt.div (f := fun _ : ℝ => (Real.pi : ℂ))
        (g := fun t : ℝ => (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ)))
        continuousAt_const hd.continuousAt
        (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero) hs0)
    apply (hc.mul (hcpos.continuousAt.sub hcneg.continuousAt)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht₀] with t ht
    exact sameSignTransform_eq_besselIntegral g t ht

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/ExceptionalContinuity.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest budget c4Const)
open Erdos287.BesselTransform (sameSignTransform sameSignKernel sameSignKernelSlabBudget
  sameSignKernelSlabBudget_nonneg norm_sameSignKernel_slab continuousAt_sameSignKernel_zero_pos
  continuousAt_sameSignKernel_nonzero_pos)

lemma integrable_sameSignKernel_nonzero {a b : ℝ} (g : WinTest a b) {t : ℂ} (ht : t ≠ 0) :
    Integrable (fun u : ℝ => sameSignKernel t (Real.exp u) * g.profile u) := by
  have he : (fun u : ℝ => sameSignKernel t (Real.exp u) * g.profile u) =
      (fun u => ((Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) / (2 * Complex.I)) *
        (Complex.besselJ (2 * Complex.I * t) (Real.exp u) * g.profile u -
          Complex.besselJ (-2 * Complex.I * t) (Real.exp u) * g.profile u)) := by
    funext u
    rw [sameSignKernel, ite_eq_right ht]
    ring
  rw [he]
  exact ((besselIntegral_integrable g _).sub (besselIntegral_integrable g _)).const_mul _

lemma aestronglyMeasurable_sameSignKernel_zero {a b : ℝ} (g : WinTest a b) :
    AEStronglyMeasurable (fun u : ℝ => sameSignKernel 0 (Real.exp u) * g.profile u) := by
  let F : ℝ → ℝ → ℂ := fun t u => if t = 0 then 0 else sameSignKernel (t : ℂ) (Real.exp u) * g.profile u
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ)) (f := F)
  · intro t
    by_cases ht : t = 0
    · simpa only [F, ht, ite_true] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ)))
    · simpa only [F, ite_eq_right ht] using
        (integrable_sameSignKernel_nonzero g (Complex.ofReal_ne_zero.mpr ht)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro u
    have hc := (continuousAt_sameSignKernel_zero_pos (Real.exp_pos u)).comp
      (f := fun t : ℝ => (t : ℂ)) (x := 0) Complex.continuous_ofReal.continuousAt
    apply ((hc.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [F, ite_eq_right (show t ≠ 0 from ht), Function.comp_apply, Pi.mul_apply]

lemma continuous_sameSignKernel_exceptional_pos {x : ℝ} (hx : 0 < x) :
    Continuous (fun r : Icc (0 : ℝ) (7 / 64) => sameSignKernel ((r.val : ℂ) * Complex.I) x) := by
  have hi : Continuous (fun r : Icc (0 : ℝ) (7 / 64) => (r.val : ℂ) * Complex.I) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r.val = 0
  · have hh := continuousAt_sameSignKernel_zero_pos hx
    exact ContinuousAt.comp_of_eq hh hi.continuousAt (by simp [hr])
  · have hrpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    have hs : Complex.sinh ((Real.pi : ℂ) * ((r.val : ℂ) * Complex.I)) ≠ 0 := by
      rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
        (Erdos287.BesselOrder.sin_exceptional_pos hrpos r.property.2).ne') Complex.I_ne_zero
    exact (continuousAt_sameSignKernel_nonzero_pos hx
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero) hs).comp
        (f := fun s : Icc (0 : ℝ) (7 / 64) => (s.val : ℂ) * Complex.I) (x := r) hi.continuousAt

theorem continuous_sameSignTransform_exceptional {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Continuous (fun r : Icc (0 : ℝ) (7 / 64) =>
      sameSignTransform g.physical ((r.val : ℂ) * Complex.I)) := by
  simp_rw [sameSignTransform_eq_logIntegral]
  let C := c4Const a b + sameSignKernelSlabBudget a b
  have hc4 := c4Const_nonneg a b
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
        have hh := (BlueMod.CRK.norm_sameSignKernel_exc_le (Real.exp_pos u) hpos
          (by linarith [r.property.2])).trans (BlueMod.CRK.jDerivBudget_le_window ha ⟨hw.1, hw.2⟩)
        dsimp only [C]
        linarith
  · exact g.integrable.norm.const_mul C
  · apply Eventually.of_forall
    intro u
    exact (continuous_sameSignKernel_exceptional_pos (Real.exp_pos u)).mul continuous_const

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/Holomorphic.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology
open BlueMod.CRK (WinTest budget)
open Erdos287.BesselTransform (holomorphicTransform)

lemma holomorphicTransform_eq_logIntegral {a b : ℝ} (g : WinTest a b) (n : ℕ) :
    holomorphicTransform g.physical n =
      ∫ u : ℝ, Complex.besselJ (n : ℂ) (Real.exp u) * g.profile u := by
  unfold holomorphicTransform
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (Complex.besselJ (n : ℂ) (Real.exp (Real.log x)) * g.profile (Real.log x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp only [WinTest.physical, ite_eq_left hxp, Real.exp_log hxp, Algebra.smul_def]
      push_cast
      ring_nf; rfl
    _ = _ := by
      convert! integral_comp_log_Ioi_zero (fun u ↦ Complex.besselJ (n : ℂ) (Real.exp u) * g.profile u) using 1

theorem holomorphicTransform_upper {a b : ℝ} (g : WinTest a b) (n : ℕ) :
    ‖holomorphicTransform g.physical n‖ ≤
      Real.exp (b ^ 2 / 3) * budget g * (|b| / 2) ^ n / (n.factorial : ℝ) := by
  let C : ℝ := (|b| / 2) ^ n / (n.factorial : ℝ) * Real.exp (b ^ 2 / 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [holomorphicTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hx := Real.exp_pos u
        have hxb : Real.exp u ≤ |b| := (g.window u hu).2.trans (le_abs_self b)
        have hJ := BlueMod.FI.norm_besselJ_nat_le n ((Real.exp u : ℝ) : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at hJ
        apply hJ.trans
        dsimp only [C]
        have hsq : Real.exp u ^ 2 ≤ b ^ 2 := by
          rw [← sq_abs b]
          exact pow_le_pow_left₀ hx.le hxb 2
        gcongr
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * budget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC
    _ = _ := by dsimp [C]; ring

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignTestOrder.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (nAtiveJ_order_recurrence differentiable_nAtiveJ_order_pos)
open BlueMod.SearsW.BesselTransform (besselIntegral besselIntegral_integrable norm_besselJ_le_global)


set_option maxHeartbeats 800000 in
lemma norm_nAtiveJ_log_uniform {a b : ℝ} (g : WinTest a b) {ν : ℂ} {A B : ℝ}
    (hν : -(1 / 4 : ℝ) ≤ ν.re) (hA : ‖ν‖ ≤ A) (hB : ‖(Complex.Gamma (ν + 1))⁻¹‖ ≤ B)
    {u : ℝ} (hu : g.profile u ≠ 0) :
    ‖Complex.besselJ ν (Real.exp u)‖ ≤ Real.exp (b ^ 2 / 2) * B * Real.exp (A * |u - Real.log 2|) := by
  have hx := Real.exp_pos u
  have hx' := (g.window u hu).2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hp : ‖(((Real.exp u : ℝ) : ℂ) / 2) ^ ν‖ = Real.exp (ν.re * (u - Real.log 2)) := by
    rw [show ((Real.exp u : ℂ) / 2) = ((Real.exp u / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.log_div hx.ne' (by norm_num), Real.log_exp]
    congr 1
    ring
  have hexp : Real.exp (ν.re * (u - Real.log 2)) ≤ Real.exp (A * |u - Real.log 2|) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |ν.re * (u - Real.log 2)| := le_abs_self _
      _ = |ν.re| * |u - Real.log 2| := abs_mul _ _
      _ ≤ ‖ν‖ * |u - Real.log 2| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm ν) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  have hsq : Real.exp (Real.exp u ^ 2 / 2) ≤ Real.exp (b ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have := pow_le_pow_left₀ hx.le hx' 2
    linarith
  have hJ := norm_besselJ_le_global hx.le (ν := ν) (by linarith)
  rw [hp] at hJ
  calc
    _ ≤ Real.exp (ν.re * (u - Real.log 2)) * ‖(Complex.Gamma (ν + 1))⁻¹‖ *
        Real.exp (Real.exp u ^ 2 / 2) := hJ
    _ ≤ Real.exp (A * |u - Real.log 2|) * B * Real.exp (b ^ 2 / 2) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma continuousAt_besselIntegral_order_strip {a b : ℝ} (g : WinTest a b) {ν₀ : ℂ}
    (hν₀ : -(1 / 4 : ℝ) < ν₀.re) : ContinuousAt (besselIntegral g) ν₀ := by
  let A := ‖ν₀‖ + 1
  let B := ‖(Complex.Gamma (ν₀ + 1))⁻¹‖ + 1
  have hi : ContinuousAt (fun ν : ℂ => ‖(Complex.Gamma (ν + 1))⁻¹‖) ν₀ :=
    ((Complex.differentiable_one_div_Gamma.continuous.comp (continuous_id.add_const 1)).norm).continuousAt
  have hb : ∀ᶠ ν : ℂ in 𝓝 ν₀, ‖(Complex.Gamma (ν + 1))⁻¹‖ ≤ B :=
    (hi.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  have ha : ∀ᶠ ν : ℂ in 𝓝 ν₀, ‖ν‖ ≤ A :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  have hre : ∀ᶠ ν : ℂ in 𝓝 ν₀, -(1 / 4 : ℝ) < ν.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hν₀
  unfold besselIntegral
  apply continuousAt_of_dominated
    (bound := fun u : ℝ => (Real.exp (b ^ 2 / 2) * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ν => (besselIntegral_integrable g ν).aestronglyMeasurable)
  · filter_upwards [ha, hb, hre] with ν hνA hνB hνre
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_nAtiveJ_log_uniform g hνre.le hνA hνB hu) (norm_nonneg _)
  · have hg := g.smooth.continuous
    have hc : Continuous (fun u : ℝ =>
        (Real.exp (b ^ 2 / 2) * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖) := by fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  · apply Eventually.of_forall
    intro u
    exact ((differentiable_nAtiveJ_order_pos (Real.exp_pos u)).continuous.continuousAt).mul
      continuousAt_const

set_option maxHeartbeats 800000 in
def inversePhysicalLogTest {a b : ℝ} (g : WinTest a b) : WinTest a b where
  profile u := (Real.exp (-u) : ℂ) * g.profile u
  smooth := (Complex.ofRealCLM.contDiff.comp (contDiff_id.neg.exp)).mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (by intro h; exact hu (by simp only [h, mul_zero]))

set_option maxHeartbeats 800000 in
lemma besselIntegral_order_recurrence {a b : ℝ} (g : WinTest a b) (ν : ℂ) :
    besselIntegral g ν = (2 * (ν + 1)) * besselIntegral (inversePhysicalLogTest g) (ν + 1) -
      besselIntegral g (ν + 2) := by
  unfold besselIntegral
  rw [← integral_const_mul, ← integral_sub
    ((besselIntegral_integrable (inversePhysicalLogTest g) (ν + 1)).const_mul (2 * (ν + 1)))
      (besselIntegral_integrable g (ν + 2))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [inversePhysicalLogTest]
  rw [nAtiveJ_order_recurrence ν (Real.exp u) (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    Real.exp_neg, Complex.ofReal_inv]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 800000 in
lemma continuousAt_besselIntegral_order_lower (N : ℕ) :
    ∀ {a b : ℝ} (g : WinTest a b) (ν : ℂ), -(N : ℝ) - 1 / 4 < ν.re →
      ContinuousAt (besselIntegral g) ν := by
  induction N with
  | zero =>
    intro a b g ν hν
    exact continuousAt_besselIntegral_order_strip g
      (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)
  | succ N ih =>
    intro a b g ν hν
    have hν1 : -(N : ℝ) - 1 / 4 < (ν + 1).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 1
      push_cast at hν
      linarith
    have hν2 : -(N : ℝ) - 1 / 4 < (ν + 2).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 2
      push_cast at hν
      linarith
    have hp := (ih (inversePhysicalLogTest g) (ν + 1) hν1).comp (f := fun z : ℂ => z + 1) (x := ν)
      (by fun_prop)
    have hm := (ih g (ν + 2) hν2).comp (f := fun z : ℂ => z + 2) (x := ν) (by fun_prop)
    have hc : ContinuousAt (fun z : ℂ => 2 * (z + 1)) ν := by fun_prop
    have he : besselIntegral g = fun z : ℂ => 2 * (z + 1) *
        besselIntegral (inversePhysicalLogTest g) (z + 1) - besselIntegral g (z + 2) :=
      funext (besselIntegral_order_recurrence g)
    rw [he]
    exact (hc.mul hp).sub hm

set_option maxHeartbeats 800000 in
theorem continuous_besselIntegral_order {a b : ℝ} (g : WinTest a b) :
    Continuous (besselIntegral g) := by
  apply continuous_iff_continuousAt.mpr
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact continuousAt_besselIntegral_order_lower N g ν (by linarith)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignTestResidues.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.BesselTransform (sameSignTransform holomorphicTransform)
open Erdos287.KuznetsovRadial (normalizedSameSignKernel normalizedSameSignKernel_eq holomorphicPole
  nAtiveJ_difference_holomorphicPole tendsto_holomorphicPole_reciprocal)
open BlueMod.SearsW.BesselTransform (besselIntegral besselIntegral_integrable holomorphicTransform_eq_logIntegral
  sameSignTransform_eq_logIntegral)


set_option maxHeartbeats 800000 in
def normalizedSameSignTransform {a b : ℝ} (g : WinTest a b) (t : ℂ) : ℂ :=
  (Real.pi : ℂ) / (Complex.I * Complex.sinh (2 * (Real.pi : ℂ) * t)) *
    (besselIntegral g (2 * Complex.I * t) - besselIntegral g (-2 * Complex.I * t))

set_option maxHeartbeats 800000 in
lemma normalizedSameSignTransform_eq_integral {a b : ℝ} (g : WinTest a b) (t : ℂ) :
    normalizedSameSignTransform g t =
      ∫ u : ℝ, normalizedSameSignKernel t (Real.exp u) * g.profile u := by
  unfold normalizedSameSignTransform besselIntegral normalizedSameSignKernel
  rw [← integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by dsimp only; ring)

set_option maxHeartbeats 800000 in
lemma normalizedSameSignTransform_eq {a b : ℝ} (g : WinTest a b) {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0) (hc : Complex.cosh ((Real.pi : ℂ) * t) ≠ 0) :
    normalizedSameSignTransform g t =
      sameSignTransform g.physical t / Complex.cosh ((Real.pi : ℂ) * t) := by
  rw [normalizedSameSignTransform_eq_integral, sameSignTransform_eq_logIntegral,
    div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [normalizedSameSignKernel_eq ht hs hc]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 800000 in
lemma besselIntegral_difference_holomorphicPole {a b : ℝ} (g : WinTest a b) (k : ℕ) :
    besselIntegral g (2 * Complex.I * holomorphicPole k) -
      besselIntegral g (-2 * Complex.I * holomorphicPole k) =
        -2 * holomorphicTransform g.physical (2 * k + 1) := by
  rw [holomorphicTransform_eq_logIntegral]
  unfold besselIntegral
  rw [← integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [← sub_mul, nAtiveJ_difference_holomorphicPole]
  ring

set_option maxHeartbeats 800000 in
theorem normalizedSameSignTransform_holomorphicPole_limit {a b : ℝ} (g : WinTest a b) (k : ℕ) :
    Tendsto (fun t : ℂ => (t - holomorphicPole k) * normalizedSameSignTransform g t)
      (𝓝[≠] (holomorphicPole k)) (𝓝 (-Complex.I * holomorphicTransform g.physical (2 * k + 1))) := by
  have hJ := continuous_besselIntegral_order g
  have hp : Continuous (fun t : ℂ => besselIntegral g (2 * Complex.I * t)) := hJ.comp (by fun_prop)
  have hm : Continuous (fun t : ℂ => besselIntegral g (-2 * Complex.I * t)) := hJ.comp (by fun_prop)
  have hh := ((tendsto_holomorphicPole_reciprocal k).mul_const ((Real.pi : ℂ) / Complex.I)).mul
    ((hp.sub hm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [Pi.sub_apply] at hh
  rw [besselIntegral_difference_holomorphicPole] at hh
  have hconst : ((-2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.I)) * (-2) = -Complex.I := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    simp [Complex.I_sq]
  have hv : ((-2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.I)) *
      (-2 * holomorphicTransform g.physical (2 * k + 1)) =
        -Complex.I * holomorphicTransform g.physical (2 * k + 1) := by rw [← mul_assoc, hconst]
  rw [hv] at hh
  convert hh using 1
  funext t
  unfold normalizedSameSignTransform
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignNeumann.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest budget)
open Erdos287.BesselTransform (holomorphicTransform)
open Erdos287.KuznetsovRadial (norm_nAtiveJ_nat_argument)
open BlueMod.SearsW.BesselTransform (derivativeBudget_nonneg holomorphicTransform_upper)


set_option maxHeartbeats 800000 in
def neumannTerm {a b : ℝ} (g : WinTest a b) (n : ℕ) (z : ℂ) : ℂ :=
  (2 * (n : ℂ)) * holomorphicTransform g.physical n * Complex.besselJ (n : ℂ) z

set_option maxHeartbeats 800000 in
def neumannProjection {a b : ℝ} (g : WinTest a b) (z : ℂ) : ℂ :=
  ∑' k : ℕ, neumannTerm g (2 * k + 1) z

set_option maxHeartbeats 800000 in
lemma norm_holomorphicTransform_le_budget {a b : ℝ} (g : WinTest a b) (n : ℕ) :
    ‖holomorphicTransform g.physical n‖ ≤ Real.exp (b ^ 2 / 3 + |b| / 2) * budget g := by
  apply (holomorphicTransform_upper g n).trans
  have hD := derivativeBudget_nonneg g
  have hf := Real.pow_div_factorial_le_exp (|b| / 2) (by positivity) n
  calc
    _ = Real.exp (b ^ 2 / 3) * budget g * ((|b| / 2) ^ n / (n.factorial : ℝ)) := by ring
    _ ≤ Real.exp (b ^ 2 / 3) * budget g * Real.exp (|b| / 2) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

set_option maxHeartbeats 800000 in
lemma norm_neumannTerm_le {a b : ℝ} (g : WinTest a b) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖neumannTerm g n z‖ ≤
      (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (R ^ 2 / 3)) *
        (2 * R) ^ n / (n.factorial : ℝ) := by
  have hD := derivativeBudget_nonneg g
  have hJ : ‖Complex.besselJ (n : ℂ) z‖ ≤ R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3) := by
    apply (norm_nAtiveJ_nat_argument n z).trans
    gcongr
    · exact (div_le_self (norm_nonneg z) (by norm_num : (1 : ℝ) ≤ 2)).trans hz
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [neumannTerm, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
  norm_num only [show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (2 * (n : ℝ)) * (Real.exp (b ^ 2 / 3 + |b| / 2) * budget g) *
        (R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3)) := by
      gcongr
      exact norm_holomorphicTransform_le_budget g n
    _ ≤ (2 * (2 : ℝ) ^ n) * (Real.exp (b ^ 2 / 3 + |b| / 2) * budget g) *
        (R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 800000 in
theorem summable_norm_neumannProjection {a b : ℝ} (g : WinTest a b) (z : ℂ) :
    Summable (fun k : ℕ => ‖neumannTerm g (2 * k + 1) z‖) := by
  have hs : Summable (fun n : ℕ =>
      (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (‖z‖ ^ 2 / 3)) *
        (2 * ‖z‖) ^ n / (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * ‖z‖)).mul_left
      (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (‖z‖ ^ 2 / 3))
  have hodd : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro m₁ m₂ h
    change 2 * m₁ + 1 = 2 * m₂ + 1 at h
    omega
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_neumannTerm_le g (norm_nonneg z) _ le_rfl) (hs.comp_injective hodd)

set_option maxHeartbeats 800000 in
theorem summableLocallyUniformly_neumannProjection {a b : ℝ} (g : WinTest a b) :
    SummableLocallyUniformlyOn (fun k : ℕ => neumannTerm g (2 * k + 1)) (univ : Set ℂ) := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_univ
  intro K _ hK
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let bd : ℕ → ℝ := fun n => (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (R ^ 2 / 3)) *
    (2 * R) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)
  have hs : Summable bd := by
    have hh : Summable (fun n : ℕ => (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g *
        Real.exp (R ^ 2 / 3)) * (2 * R) ^ n / (n.factorial : ℝ)) := by
      simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * R)).mul_left
        (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (R ^ 2 / 3))
    exact hh.comp_injective (by intro m₁ m₂ h; change 2 * m₁ + 1 = 2 * m₂ + 1 at h; omega)
  exact ⟨bd, hs, fun n z hz => norm_neumannTerm_le g hR.le _ (hbound z hz)⟩

set_option maxHeartbeats 800000 in
theorem differentiable_neumannProjection {a b : ℝ} (g : WinTest a b) :
    Differentiable ℂ (neumannProjection g) := by
  apply differentiableOn_univ.mp
  apply (summableLocallyUniformly_neumannProjection g).differentiableOn isOpen_univ
  intro k z _
  have hJ : DifferentiableAt ℂ (Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)) z := by
    simpa only [Int.cast_natCast] using (Complex.analyticAt_besselJ_int (2 * k + 1 : ℕ) z).differentiableAt
  exact hJ.const_mul _

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignNeumannArithmetic.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287.MaassPoincare Erdos287.HolomorphicPoincare
open scoped Topology
open BlueMod.CRK (WinTest budget)


set_option maxHeartbeats 800000 in
def neumannMajorant {a b : ℝ} (g : WinTest a b) (R : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (R ^ 2 / 3)) * (2 * R) ^ n /
    (n.factorial : ℝ)

set_option maxHeartbeats 800000 in
lemma neumannMajorant_nonneg {a b : ℝ} (g : WinTest a b) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ neumannMajorant g R n := by
  unfold neumannMajorant
  have hD := BlueMod.CRK.budget_nonneg g
  positivity

set_option maxHeartbeats 800000 in
lemma summable_neumannMajorant_odd {a b : ℝ} (g : WinTest a b) (R : ℝ) :
    Summable (fun k : ℕ => neumannMajorant g R (2 * k + 1)) := by
  have hh : Summable (neumannMajorant g R) := by
    change Summable (fun n : ℕ => (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g *
      Real.exp (R ^ 2 / 3)) * (2 * R) ^ n / (n.factorial : ℝ))
    simpa only [neumannMajorant, mul_div_assoc] using
      (Real.summable_pow_div_factorial (2 * R)).mul_left
        (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (R ^ 2 / 3))
  exact hh.comp_injective (by intro x y h; change 2 * x + 1 = 2 * y + 1 at h; omega)

set_option maxHeartbeats 800000 in
lemma norm_neumannTerm_div_le {a b : ℝ} (g : WinTest a b) {R c : ℝ}
    (hR : 0 ≤ R) (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖neumannTerm g n (z / (c : ℂ))‖ ≤ neumannMajorant g R n / c := by
  have hcp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hrc : 0 ≤ R / c := div_nonneg hR hcp.le
  have hz' : ‖z / (c : ℂ)‖ ≤ R / c := by
    simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcp] using
      div_le_div_of_nonneg_right hz hcp.le
  apply (norm_neumannTerm_le g hrc n hz').trans
  have he : Real.exp ((R / c) ^ 2 / 3) ≤ Real.exp (R ^ 2 / 3) := by
    gcongr
    exact div_le_self hR hc
  have hpow : c ≤ c ^ n := by simpa only [pow_one] using pow_le_pow_right₀ hc hn
  have hD := BlueMod.CRK.budget_nonneg g
  calc
    _ ≤ (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (R ^ 2 / 3)) *
        ((2 * R) ^ n / c ^ n) / (n.factorial : ℝ) := by
      rw [show (2 * (R / c)) ^ n = (2 * R) ^ n / c ^ n by
        rw [show 2 * (R / c) = (2 * R) / c by ring, div_pow]]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
          (by positivity)) (by positivity)
    _ ≤ (2 * Real.exp (b ^ 2 / 3 + |b| / 2) * budget g * Real.exp (R ^ 2 / 3)) *
        ((2 * R) ^ n / c) / (n.factorial : ℝ) := by
      gcongr
    _ = _ := by unfold neumannMajorant; ring

set_option maxHeartbeats 800000 in
def neumannArithmeticTerm {a b : ℝ} (g : WinTest a b) {N : ℕ} (n m : ℕ)
    (k : ℕ) (q : Modulus N) : ℂ :=
  kloostermanSum q.val n m / (q.val : ℂ) *
    neumannTerm g (2 * k + 1)
      (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ))

set_option maxHeartbeats 800000 in
lemma norm_neumannArithmeticTerm_le {a b : ℝ} (g : WinTest a b) {N : ℕ} (n m : ℕ)
    (hm : 0 < m) (k : ℕ) (q : Modulus N) :
    ‖neumannArithmeticTerm g n m k q‖ ≤
      neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * (q.val.divisors.card : ℝ) *
          (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  have hq1 : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
  have hR : 0 ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by positivity
  have hz : ‖(((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ)‖ ≤
      4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, le_refl]
  have hJ := norm_neumannTerm_div_le g hR hq1 (by omega : 1 ≤ 2 * k + 1) hz
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hJ
  have hK := norm_kloostermanSum_le_seed q.val n m hm
  rw [neumannArithmeticTerm, norm_mul, norm_div, Complex.norm_natCast]
  apply (mul_le_mul (div_le_div_of_nonneg_right hK hq.le) hJ (norm_nonneg _) (by positivity)).trans_eq
  have he : Real.sqrt q.val / (q.val : ℝ) ^ 2 =
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * (q.val.divisors.card : ℝ) * (Real.sqrt q.val / (q.val : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

set_option maxHeartbeats 800000 in
theorem summable_norm_neumannArithmeticTerm {a b : ℝ} (g : WinTest a b) {N : ℕ}
    (n m : ℕ) (hm : 0 < m) :
    Summable (fun p : ℕ × Modulus N => ‖neumannArithmeticTerm g n m p.1 p.2‖) := by
  have hs : Summable (fun q : Modulus N => (Real.sqrt m) *
      ((q.val.divisors.card : ℝ) * (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)))) :=
    ((Erdos287.SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : Modulus N => (Real.sqrt m) * (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    ring
  have hmajor := (summable_neumannMajorant_odd g
    (4 * Real.pi * Real.sqrt ((n : ℝ) * m))).mul_of_nonneg hs'
      (fun k => neumannMajorant_nonneg g (by positivity) _) (fun q => by positivity)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_neumannArithmeticTerm_le g n m hm p.1 p.2) hmajor

set_option maxHeartbeats 800000 in
theorem neumannArithmeticTerm_tsum_comm {a b : ℝ} (g : WinTest a b) {N : ℕ}
    (n m : ℕ) (hm : 0 < m) :
    (∑' k : ℕ, ∑' q : Modulus N, neumannArithmeticTerm g n m k q) =
      ∑' q : Modulus N, kloostermanSum q.val n m / (q.val : ℂ) *
        neumannProjection g (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
  rw [← ((summable_norm_neumannArithmeticTerm g n m hm).of_norm).tsum_comm]
  apply tsum_congr
  intro q
  rw [neumannProjection, ← tsum_mul_left]
  rfl

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignTestHolomorphy.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (differentiable_nAtiveJ_order_pos)
open BlueMod.SearsW.BesselTransform (besselIntegral besselIntegral_integrable)


set_option maxHeartbeats 800000 in
lemma differentiableAt_besselIntegral_order_strip {a b : ℝ} (g : WinTest a b) {ν₀ : ℂ}
    (hν₀ : -(1 / 4 : ℝ) < ν₀.re) : DifferentiableAt ℂ (besselIntegral g) ν₀ := by
  let A := ‖ν₀‖ + 1
  let B := ‖(Complex.Gamma (ν₀ + 1))⁻¹‖ + 1
  let U : Set ℂ := {ν | -(1 / 4 : ℝ) < ν.re ∧ ‖ν‖ < A ∧
    ‖(Complex.Gamma (ν + 1))⁻¹‖ < B}
  have hΓ : Continuous (fun ν : ℂ => ‖(Complex.Gamma (ν + 1))⁻¹‖) := by
    simpa only [one_div, Function.comp_apply, id_eq] using
      ((Complex.differentiable_one_div_Gamma.continuous.comp (continuous_id.add_const 1)).norm)
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_and]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hΓ continuous_const))
  have hmem : ν₀ ∈ U := ⟨hν₀, lt_add_one _, lt_add_one _⟩
  let bound : ℝ → ℝ := fun u =>
    (Real.exp (b ^ 2 / 2) * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖
  have hbi : Integrable bound := by
    have hg := g.smooth.continuous
    have hc : Continuous bound := by dsimp [bound]; fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  have hb : ∀ᵐ u : ℝ, ∀ ν ∈ U,
      ‖Complex.besselJ ν (Real.exp u) * g.profile u‖ ≤ bound u := by
    apply Eventually.of_forall
    intro u ν hν
    by_cases hu : g.profile u = 0
    · simp only [bound, hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_nAtiveJ_log_uniform g hν.1.le hν.2.1.le hν.2.2.le hu) (norm_nonneg _)
  have hd : ∀ᵐ u : ℝ, DifferentiableOn ℂ
      (fun ν : ℂ => Complex.besselJ ν (Real.exp u) * g.profile u) U := by
    apply Eventually.of_forall
    intro u
    exact ((differentiable_nAtiveJ_order_pos (Real.exp_pos u)).mul_const _).differentiableOn
  exact (Erdos287.TauCetiPort.ComplexIntegral.hasDerivAt_integral_of_dominated_of_differentiableOn
    hU hmem (fun ν hν => (besselIntegral_integrable g ν).aestronglyMeasurable) hb hbi hd).differentiableAt

set_option maxHeartbeats 800000 in
lemma differentiableAt_besselIntegral_order_lower (N : ℕ) :
    ∀ {a b : ℝ} (g : WinTest a b) (ν : ℂ), -(N : ℝ) - 1 / 4 < ν.re →
      DifferentiableAt ℂ (besselIntegral g) ν := by
  induction N with
  | zero =>
    intro a b g ν hν
    exact differentiableAt_besselIntegral_order_strip g
      (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)
  | succ N ih =>
    intro a b g ν hν
    have hν1 : -(N : ℝ) - 1 / 4 < (ν + 1).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 1
      push_cast at hν
      linarith
    have hν2 : -(N : ℝ) - 1 / 4 < (ν + 2).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 2
      push_cast at hν
      linarith
    have hp := (ih (inversePhysicalLogTest g) (ν + 1) hν1).comp ν
      (differentiableAt_id.add_const (1 : ℂ))
    have hm := (ih g (ν + 2) hν2).comp ν (differentiableAt_id.add_const (2 : ℂ))
    have hc : DifferentiableAt ℂ (fun z : ℂ => 2 * (z + 1)) ν := by fun_prop
    have he : besselIntegral g = fun z : ℂ => 2 * (z + 1) *
        besselIntegral (inversePhysicalLogTest g) (z + 1) - besselIntegral g (z + 2) :=
      funext (besselIntegral_order_recurrence g)
    rw [he]
    exact (hc.mul hp).sub hm

set_option maxHeartbeats 800000 in
theorem differentiable_besselIntegral_order {a b : ℝ} (g : WinTest a b) :
    Differentiable ℂ (besselIntegral g) := by
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact differentiableAt_besselIntegral_order_lower N g ν (by linarith)

set_option maxHeartbeats 800000 in
theorem analyticAt_besselIntegral_order {a b : ℝ} (g : WinTest a b) (ν : ℂ) :
    AnalyticAt ℂ (besselIntegral g) ν := (differentiable_besselIntegral_order g).analyticAt ν

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrderQuotient.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open BlueMod.CRK (WinTest)
open Erdos287.BesselTransform (sameSignTransform sameSignKernel)
open BlueMod.SearsW.BesselTransform (besselIntegral besselIntegral_integrable sameSignTransform_eq_logIntegral)


set_option maxHeartbeats 800000 in
lemma sameSignTransform_eq_orderQuotient {a b : ℝ} (g : WinTest a b) {ν : ℂ} (hν : ν ≠ 0) :
    sameSignTransform g.physical (ν / (2 * Complex.I)) =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
        (besselIntegral g ν - besselIntegral g (-ν)) := by
  let t : ℂ := ν / (2 * Complex.I)
  have htwo : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have ht : t ≠ 0 := div_ne_zero hν htwo
  have hp : 2 * Complex.I * t = ν := by dsimp [t]; field_simp
  have hm : -2 * Complex.I * t = -ν := by linear_combination -hp
  have hs : (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * t) =
      2 * Complex.sin ((Real.pi : ℂ) * ν / 2) := by
    have ha : (Real.pi : ℂ) * ν / 2 = ((Real.pi : ℂ) * t) * Complex.I := by
      rw [← hp]
      ring
    rw [ha, Complex.sin_mul_I]
    ring
  change sameSignTransform g.physical t = _
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ = ∫ u : ℝ, ((Real.pi : ℂ) / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * t))) *
        (Complex.besselJ ν (Real.exp u) * g.profile u -
          Complex.besselJ (-ν) (Real.exp u) * g.profile u) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      dsimp only
      rw [sameSignKernel, ite_eq_right ht, hp, hm]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
        (besselIntegral g ν - besselIntegral g (-ν)) := by
      rw [integral_const_mul, integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), hs]
      rfl

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignKBoundary.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselSeries
open Erdos287.BesselTransform hiding integrable_sameSignKernel_nonzero sameSignTransform_eq_logIntegral
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def nAtiveKRotatedTestTransform {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) : ℂ :=
  ∫ u : ℝ, (nAtiveKContinuation ν (Complex.I * (Real.exp u : ℂ)) +
    nAtiveKContinuation ν (-Complex.I * (Real.exp u : ℂ))) * g.profile u

set_option maxHeartbeats 800000 in
lemma integrable_nAtiveKRotatedTestTransform {Y Y' : ℝ} (g : WinTest Y Y') {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Integrable (fun u : ℝ => (nAtiveKContinuation (2 * Complex.I * t) (Complex.I * (Real.exp u : ℂ)) +
      nAtiveKContinuation (2 * Complex.I * t) (-Complex.I * (Real.exp u : ℂ))) * g.profile u) := by
  apply (integrable_sameSignKernel_nonzero g ht).neg.congr
  exact Eventually.of_forall (fun u => by
    dsimp only [Pi.neg_apply]
    rw [nAtiveKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos u)]
    ring)

set_option maxHeartbeats 800000 in
theorem nAtiveKRotatedTestTransform_eq_sameSignTransform {Y Y' : ℝ} (g : WinTest Y Y') {t : ℂ}
    (ht : t ≠ 0) (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    nAtiveKRotatedTestTransform g (2 * Complex.I * t) = -sameSignTransform g.physical t := by
  rw [nAtiveKRotatedTestTransform, sameSignTransform_eq_logIntegral, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only
    rw [nAtiveKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos u)]
    ring)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignKBoundaryAverage.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def nAtiveKAbelAverage {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, nAtiveKBoundaryKernel ν (ε, u) * g.profile u

set_option maxHeartbeats 800000 in
lemma integrable_nAtiveKAbelAverage {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) (ε : ℝ) :
    Integrable (fun u : ℝ => nAtiveKBoundaryKernel ν (ε, u) * g.profile u) := by
  have hc : Continuous (fun u : ℝ => nAtiveKBoundaryKernel ν (ε, u) * g.profile u) := by
    have hg := g.smooth.continuous
    exact ((continuous_nAtiveKBoundaryKernel ν).comp (continuous_const.prodMk continuous_id)).mul hg
  exact hc.integrable_of_hasCompactSupport g.compact.mul_left

set_option maxHeartbeats 800000 in
theorem continuousAt_nAtiveKAbelAverage_zero {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) :
    ContinuousAt (nAtiveKAbelAverage g ν) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod g.compact).exists_bound_of_continuousOn
    (continuous_nAtiveKBoundaryKernel ν).continuousOn
  unfold nAtiveKAbelAverage
  apply continuousAt_of_dominated (bound := fun u : ℝ => C * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ε => (integrable_nAtiveKAbelAverage g ν ε).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝 0, ε ∈ Icc (-1 : ℝ) 1 from Icc_mem_nhds (by norm_num) (by norm_num)] with ε hε
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (ε, u) ⟨hε, subset_tsupport _ (by exact hu)⟩) (norm_nonneg _)
  · exact g.integrable.norm.const_mul C
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun ε : ℝ => nAtiveKBoundaryKernel ν (ε, u) * g.profile u) :=
        ((continuous_nAtiveKBoundaryKernel ν).comp (continuous_id.prodMk continuous_const)).mul continuous_const
      exact hc.continuousAt)

set_option maxHeartbeats 800000 in
lemma nAtiveKAbelAverage_zero {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) :
    nAtiveKAbelAverage g ν 0 = nAtiveKRotatedTestTransform g ν := by
  unfold nAtiveKAbelAverage nAtiveKRotatedTestTransform
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    simp only [nAtiveKBoundaryKernel, Complex.ofReal_zero, zero_add, zero_sub])

set_option maxHeartbeats 800000 in
def complexKAbelAverage {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) +
    complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ))) * g.profile u

set_option maxHeartbeats 800000 in
theorem complexKAbelAverage_eq_nAtive {Y Y' : ℝ} (g : WinTest Y Y') {ν : ℂ}
    (hν : ν ∈ Erdos287.BesselConnection.orderStrip) (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : complexKAbelAverage g ν ε = nAtiveKAbelAverage g ν ε := by
  unfold complexKAbelAverage nAtiveKAbelAverage
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [nAtiveKBoundaryKernel]
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)).re := by
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero]
    exact mul_pos hε (Real.exp_pos u)
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)).re := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
      Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero]
    exact mul_pos hε (Real.exp_pos u)
  rw [complexKIntegral_eq_nAtiveKContinuation hν hs hp, complexKIntegral_eq_nAtiveKContinuation hν hs hm]

set_option maxHeartbeats 800000 in
theorem complexKAbelAverage_tendsto_sameSignTransform {Y Y' : ℝ} (g : WinTest Y Y') {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ Erdos287.BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Tendsto (complexKAbelAverage g (2 * Complex.I * t)) (𝓝[>] (0 : ℝ))
      (𝓝 (-sameSignTransform g.physical t)) := by
  have hh := (continuousAt_nAtiveKAbelAverage_zero g (2 * Complex.I * t)).tendsto
  rw [nAtiveKAbelAverage_zero, nAtiveKRotatedTestTransform_eq_sameSignTransform g ht hs] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (complexKAbelAverage_eq_nAtive g hν hs hε).symm

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignKSourceFubini.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def complexKSourceJoint {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  (complexKIntegrand ν (((ε : ℂ) + Complex.I) * (Real.exp p.2 : ℂ)) p.1 +
    complexKIntegrand ν (((ε : ℂ) - Complex.I) * (Real.exp p.2 : ℂ)) p.1) * g.profile p.2

set_option maxHeartbeats 800000 in
lemma norm_complexKSourceJoint_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖complexKSourceJoint g ν ε p‖ ≤
      (2 * Erdos287.SpectralKernel.integrand ν.re (ε * Y) p.1) * ‖g.profile p.2‖ := by
  by_cases hu : g.profile p.2 = 0
  · simp only [complexKSourceJoint, hu, mul_zero, norm_zero, le_refl]
  have hl : Y ≤ Real.exp p.2 := by
    exact (g.window p.2 hu).1
  have hheight : Erdos287.SpectralKernel.integrand ν.re (ε * Real.exp p.2) p.1 ≤
      Erdos287.SpectralKernel.integrand ν.re (ε * Y) p.1 := by
    unfold Erdos287.SpectralKernel.integrand
    apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hl hε.le)) (Real.cosh_pos _).le
  have hp := norm_shiftedComplexKIntegrand_le ν ε 1 (Real.exp p.2) p.1
  have hm := norm_shiftedComplexKIntegrand_le ν ε (-1) (Real.exp p.2) p.1
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [complexKSourceJoint, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add (hp.trans hheight) (hm.trans hheight)).trans_eq (by ring))

set_option maxHeartbeats 800000 in
lemma integrable_complexKSourceJoint {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (complexKSourceJoint g ν ε) ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  have hl : 0 < ε * Y := by positivity
  have hc : Continuous (complexKSourceJoint g ν ε) := by
    unfold complexKSourceJoint complexKIntegrand
    have hg := g.smooth.continuous
    fun_prop
  exact (((Erdos287.SpectralKernel.integrable_integrand ν.re hl).const_mul 2).mul_prod g.integrable.norm).mono'
    hc.aestronglyMeasurable (Eventually.of_forall (norm_complexKSourceJoint_le g hY ν hε))

set_option maxHeartbeats 800000 in
lemma complexKSourceJoint_integral_v {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (∫ v : ℝ in Ici 0, complexKSourceJoint g ν ε (v, u)) =
      (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) +
        complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ))) * g.profile u := by
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)).re := by
    simpa only [← shiftedKArgument_re ε 1 (Real.exp u), Complex.ofReal_one, one_mul] using
      mul_pos hε (Real.exp_pos u)
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)).re := by
    simpa only [← shiftedKArgument_re ε (-1) (Real.exp u), Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, ← sub_eq_add_neg] using mul_pos hε (Real.exp_pos u)
  simp only [complexKSourceJoint, Prod.fst, Prod.snd]
  rw [integral_mul_const, integral_add (integrable_complexKIntegrand ν hp) (integrable_complexKIntegrand ν hm)]
  rfl

set_option maxHeartbeats 800000 in
lemma complexKSourceJoint_integral_u {Y Y' : ℝ} (g : WinTest Y Y') (ν : ℂ) (ε v : ℝ) :
    (∫ u : ℝ, complexKSourceJoint g ν ε (v, u)) =
      2 * Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v) := by
  rw [physicalDampedCosine_logIntegral, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [complexKSourceJoint, complexKIntegrand]
  have hh := dampedCosine_exp_pair ε (Real.cosh v * Real.exp u)
  simp only [Complex.ofReal_mul] at hh
  have hp : -(((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) + Complex.I) * ((Real.cosh v : ℂ) * (Real.exp u : ℂ)) := by ring
  have hm : -(((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) - Complex.I) * ((Real.cosh v : ℂ) * (Real.exp u : ℂ)) := by ring
  rw [hp, hm]
  simp only [Complex.ofReal_mul,
    show -ε * (Real.cosh v * Real.exp u) = -ε * Real.cosh v * Real.exp u by ring] at hh ⊢
  linear_combination (2 * Complex.cosh (ν * (v : ℂ)) * g.profile u) * hh

set_option maxHeartbeats 800000 in
theorem complexKAbelAverage_eq_orderCosine {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    complexKAbelAverage g ν ε = 2 * ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v) := by
  unfold complexKAbelAverage
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ in Ici 0, complexKSourceJoint g ν ε (v, u) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => (complexKSourceJoint_integral_v g ν hε u).symm)
    _ = ∫ v : ℝ in Ici 0, ∫ u : ℝ, complexKSourceJoint g ν ε (v, u) := by
      rw [integral_integral_swap (f := fun v u : ℝ => complexKSourceJoint g ν ε (v, u))
        (integrable_complexKSourceJoint g hY ν hε)]
    _ = _ := by
      simp_rw [complexKSourceJoint_integral_u]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun v => by ring)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrderCosine.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def physicalCosineSource {Y Y' : ℝ} (g : WinTest Y Y') (q : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.cos ((q * Real.exp u : ℝ) : ℂ) * g.profile u

set_option maxHeartbeats 800000 in
lemma physicalDampedCosine_zero {Y Y' : ℝ} (g : WinTest Y Y') (q : ℝ) :
    physicalDampedCosine g 0 q = physicalCosineSource g q := by
  rw [physicalDampedCosine_logIntegral]
  simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, physicalCosineSource]

set_option maxHeartbeats 800000 in
theorem sameSignTransform_eq_orderCosine {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ Erdos287.BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform g.physical t = -2 * ∫ v : ℝ in Ici 0,
      Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalCosineSource g (Real.cosh v) := by
  have hν' : |(2 * Complex.I * t).re| ≤ 1 := by
    have hh := hν
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hlim := (orderCosine_integral_tendsto_zero g hY hν').const_mul (2 : ℂ)
  have hlim' : Tendsto (complexKAbelAverage g (2 * Complex.I * t)) (𝓝[>] 0)
      (𝓝 (2 * ∫ v : ℝ in Ici 0,
        Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalDampedCosine g 0 (Real.cosh v))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (complexKAbelAverage_eq_orderCosine g hY (2 * Complex.I * t) hε).symm
  have hh := tendsto_nhds_unique (complexKAbelAverage_tendsto_sameSignTransform g ht hν hs) hlim'
  simp only [physicalDampedCosine_zero] at hh
  linear_combination -hh

set_option maxHeartbeats 800000 in
def realOrderCosineAverage {Y Y' : ℝ} (g : WinTest Y Y') (t : ℝ) : ℂ :=
  ∫ v : ℝ in Ici 0, Complex.cos ((2 * t * v : ℝ) : ℂ) * physicalCosineSource g (Real.cosh v)

set_option maxHeartbeats 800000 in
theorem sameSignTransform_eq_realOrderCosine_nonzero {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {t : ℝ} (ht : t ≠ 0) :
    sameSignTransform g.physical (t : ℂ) = -2 * realOrderCosineAverage g t := by
  have hν : 2 * Complex.I * (t : ℂ) ∈ Erdos287.BesselConnection.orderStrip := by
    norm_num [Erdos287.BesselConnection.orderStrip, Complex.mul_re]
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * (t : ℂ))) ≠ 0 := by
    rw [show 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Erdos287.BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)
  rw [sameSignTransform_eq_orderCosine g hY (Complex.ofReal_ne_zero.mpr ht) hν hs, realOrderCosineAverage]
  refine congrArg (HMul.hMul _) ?_
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    dsimp only
    rw [show (2 * Complex.I * (t : ℂ)) * (v : ℂ) = (((2 * t * v : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.cosh_mul_I])

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignCosineFourier.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform hiding continuous_sameSignTransform_real
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
def cosineHeatProfile {Y Y' : ℝ} (g : WinTest Y Y') (v : ℝ) : ℂ :=
  physicalCosineSource g (Real.cosh v)

set_option maxHeartbeats 800000 in
lemma continuous_cosineHeatProfile {Y Y' : ℝ} (g : WinTest Y Y') : Continuous (cosineHeatProfile g) := by
  unfold cosineHeatProfile
  simpa only [physicalDampedCosine_zero] using
    continuous_physicalDampedCosine_cosh g (ε := 0) (by norm_num)

set_option maxHeartbeats 800000 in
lemma cosineHeatProfile_neg {Y Y' : ℝ} (g : WinTest Y Y') (v : ℝ) :
    cosineHeatProfile g (-v) = cosineHeatProfile g v := by simp only [cosineHeatProfile, Real.cosh_neg]

set_option maxHeartbeats 800000 in
lemma norm_cosineHeatProfile_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (v : ℝ) :
    ‖cosineHeatProfile g v‖ ≤ (4 * physicalDensitySecondBudget g) * Real.exp (-|v|) := by
  have hh := norm_orderCosine_integrand_le g hY (ν := 0) (by simp) (ε := 0)
    (v := |v|) (by norm_num) (abs_nonneg v)
  simpa only [zero_mul, Complex.cosh_zero, one_mul, Real.cosh_abs,
    physicalDampedCosine_zero, cosineHeatProfile] using hh

set_option maxHeartbeats 800000 in
theorem integrable_cosineHeatProfile {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Integrable (cosineHeatProfile g) := by
  have hm : IntegrableOn (cosineHeatProfile g) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul
      (4 * physicalDensitySecondBudget g)).mono' (continuous_cosineHeatProfile g).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
    have hv' : v ≤ 0 := hv
    simpa only [one_mul, abs_of_nonpos hv', neg_neg] using norm_cosineHeatProfile_le g hY v
  have hp : IntegrableOn (cosineHeatProfile g) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
      (4 * physicalDensitySecondBudget g)).mono' (continuous_cosineHeatProfile g).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    simpa only [neg_one_mul, abs_of_pos hv'] using norm_cosineHeatProfile_le g hY v
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

set_option maxHeartbeats 800000 in
lemma integrable_cosineHeat_fourierIntegrand {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (w : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v) := by
  have hc : Continuous (fun v : ℝ => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v) :=
    (show Continuous (fun v : ℝ => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I)) by fun_prop).mul
      (continuous_cosineHeatProfile g)
  apply (integrable_cosineHeatProfile g hY).norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun v => by
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Real.exp_zero, one_mul, le_refl])

set_option maxHeartbeats 800000 in
theorem cosineHeatProfile_fourier_cosine {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (w : ℝ) :
    𝓕 (cosineHeatProfile g) w = 2 * realOrderCosineAverage g (Real.pi * w) := by
  let F : ℝ → ℂ := fun v => Complex.exp (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) * cosineHeatProfile g v
  have hF : Integrable F := integrable_cosineHeat_fourierIntegrand g hY w
  have hfourier : 𝓕 (cosineHeatProfile g) w = ∫ v : ℝ, F v := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall (fun v => by
      simp only [F, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 1
      congr 1
      push_cast
      ring)
  have hneg : (∫ v : ℝ in Ioi 0, F (-v)) = ∫ v : ℝ in Iic 0, F v := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 F
  have hpair (v : ℝ) : F v + F (-v) =
      2 * (Complex.cos (((2 * (Real.pi * w) * v : ℝ) : ℂ)) * physicalCosineSource g (Real.cosh v)) := by
    dsimp only [F]
    rw [cosineHeatProfile_neg]
    have hp : (((-2 * Real.pi * w * v : ℝ) : ℂ) * Complex.I) =
        -((((2 * (Real.pi * w) * v : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    have hm : (((-2 * Real.pi * w * (-v) : ℝ) : ℂ) * Complex.I) =
        ((((2 * (Real.pi * w) * v : ℝ) : ℂ)) * Complex.I) := by push_cast; ring
    rw [hp, hm]
    have hh := exp_pair_eq_two_cos (((2 * (Real.pi * w) * v : ℝ) : ℂ))
    change _ = 2 * (Complex.cos _ * cosineHeatProfile g v)
    linear_combination cosineHeatProfile g v * hh
  rw [hfourier]
  calc
    _ = (∫ v : ℝ in Iic 0, F v) + ∫ v : ℝ in Ioi 0, F v :=
      (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
    _ = ∫ v : ℝ in Ioi 0, F v + F (-v) := by
      rw [integral_add hF.integrableOn hF.comp_neg.integrableOn, hneg, add_comm]
    _ = _ := by
      simp_rw [hpair]
      rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi]
      rfl

set_option maxHeartbeats 800000 in
theorem cosineHeatProfile_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (w : ℝ) :
    𝓕 (cosineHeatProfile g) w = -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
  have hYp : 0 < Y := hY
  have hF : Continuous (𝓕 (cosineHeatProfile g)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_cosineHeatProfile g hYp)
  have hG : Continuous (fun w : ℝ => -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ)) := by
    exact ((continuous_sameSignTransform_real g hY).comp (continuous_const.mul continuous_id)).neg
  have he : 𝓕 (cosineHeatProfile g) = fun w : ℝ => -sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hF hG
    intro w hw
    dsimp only
    have hw' : w ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hw
    rw [cosineHeatProfile_fourier_cosine g hYp,
      sameSignTransform_eq_realOrderCosine_nonzero g hYp (mul_ne_zero Real.pi_ne_zero hw')]
    ring
  exact congrFun he w

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/DoubleHeight/MixedNeumannArithmetic.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.DoubleHeight

noncomputable section

open MeasureTheory Set Filter Erdos287.MaassPoincare Erdos287.HolomorphicPoincare
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.DoubleHeight (norm_mixedKloostermanSum_le_seed)
open BlueMod.SearsW.KuznetsovRadial (neumannTerm neumannMajorant neumannMajorant_nonneg
  norm_neumannTerm_div_le summable_neumannMajorant_odd)


set_option maxHeartbeats 800000 in
def mixedNeumannArithmeticTerm {u v : ℕ} {a b : ℝ} (g : WinTest a b) (n m : ℕ)
    (k : ℕ) (q : MixedModulus u v) : ℂ :=
  mixedKloostermanSum q m n / (mixedRealModulus q : ℂ) * neumannTerm g (2 * k + 1)
    ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ))

set_option maxHeartbeats 800000 in
lemma norm_mixedNeumannArithmeticTerm_le {u v : ℕ} (hu : 0 < u) {a b : ℝ} (g : WinTest a b)
    (n m : ℕ) (hm : 0 < m) (k : ℕ) (q : MixedModulus u v) :
    ‖mixedNeumannArithmeticTerm g n m k q‖ ≤
      neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * ((v * q.val).divisors.card : ℝ) * (v * q.val : ℕ) ^ (-1 - (1 / 2 : ℝ))) := by
  have hq : (0 : ℝ) < (v * q.val : ℕ) := by exact_mod_cast q.property.1
  have hc := mixedRealModulus_one_le hu q
  have hc0 : 0 < mixedRealModulus q := lt_of_lt_of_le zero_lt_one hc
  have hRq := mixedRealModulus_ge_arithmetic hu q
  have hR : 0 ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by positivity
  have hz : ‖(((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ)‖ ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, le_refl]
  have hJ := (norm_neumannTerm_div_le g hR hc (by omega : 1 ≤ 2 * k + 1) hz).trans
    (div_le_div_of_nonneg_left (neumannMajorant_nonneg g hR _) hq hRq)
  have hK := (div_le_div_of_nonneg_right (norm_mixedKloostermanSum_le_seed q n m hm) hc0.le).trans
    (div_le_div_of_nonneg_left (by positivity) hq hRq)
  rw [mixedNeumannArithmeticTerm, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  apply (mul_le_mul hK hJ (norm_nonneg _) (by positivity)).trans_eq
  have he : Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2 =
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * ((v * q.val).divisors.card : ℝ) * (Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

set_option maxHeartbeats 800000 in
theorem summable_norm_mixedNeumannArithmeticTerm {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {a b : ℝ} (g : WinTest a b) (n m : ℕ) (hm : 0 < m) :
    Summable (fun p : ℕ × MixedModulus u v => ‖mixedNeumannArithmeticTerm g n m p.1 p.2‖) := by
  have hinj : Function.Injective (fun q : MixedModulus u v => v * q.val) := by
    intro q r h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hv h)
  have hs := ((Erdos287.SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective
    hinj).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : MixedModulus u v => (Real.sqrt m) * ((v * q.val).divisors.card : ℝ) *
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    dsimp only [Function.comp_apply]
    ring
  have hmajor := (summable_neumannMajorant_odd g (4 * Real.pi * Real.sqrt ((n : ℝ) * m))).mul_of_nonneg hs'
    (fun k => neumannMajorant_nonneg g (by positivity) _) (fun q => by positivity)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_mixedNeumannArithmeticTerm_le hu g n m hm p.1 p.2) hmajor

end

end BlueMod.SearsW.DoubleHeight
end

