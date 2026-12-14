import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBilin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIFamily00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Fourier
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
def typeISecondLogPhiProfile (r : ℕ) (u : ℝ) : ℂ := DICutoff.schwartzPhi r (Real.exp u)

set_option maxHeartbeats 2600000 in
theorem typeISecondLogPhiProfile_contDiff (r : ℕ) : ContDiff ℝ ∞ (typeISecondLogPhiProfile r) :=
  ((DICutoff.schwartzPhi r).smooth ⊤).comp Real.contDiff_exp

set_option maxHeartbeats 2600000 in
theorem typeISecondLogPhiProfile_support (r : ℕ) :
    Function.support (typeISecondLogPhiProfile r) ⊆ Icc (-1 : ℝ) 4 := by
  intro u hu
  have hφ : DICutoff.phi r (Real.exp u) ≠ 0 := by
    intro hz
    exact hu (by simp only [typeISecondLogPhiProfile, DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
  have hs := DICutoff.support_phi_subset r hφ
  have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hs.1
  have hhi := Real.log_le_log (Real.exp_pos u) hs.2
  rw [Real.log_exp] at hlo hhi
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog5 : Real.log (5 : ℝ) ≤ 4 := by
    simpa only [show (5 : ℝ) - 1 = 4 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one] at hlo
  exact ⟨by linarith, hhi.trans hlog5⟩

set_option maxHeartbeats 2600000 in
def typeISecondLogPhiSchwartz (r : ℕ) : 𝓢(ℝ, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (typeISecondLogPhiProfile_support r)).toSchwartzMap (typeISecondLogPhiProfile_contDiff r)

set_option maxHeartbeats 2600000 in
@[simp] theorem typeISecondLogPhiSchwartz_apply (r : ℕ) (u : ℝ) :
    typeISecondLogPhiSchwartz r u = DICutoff.schwartzPhi r (Real.exp u) := rfl

set_option maxHeartbeats 2600000 in
def typeISecondLogPhiDensity (r : ℕ) (t : ℝ) : ℂ := (𝓕 (typeISecondLogPhiSchwartz r)) t

set_option maxHeartbeats 2600000 in
theorem typeISecondLogPhi_mellin_inverse (r : ℕ) {x : ℝ} (hx : 0 < x) :
    DICutoff.schwartzPhi r x = ∫ t : ℝ,
      geometricMellinPhase t x * typeISecondLogPhiDensity r t := by
  have hi := DFunLike.congr_fun (FourierTransform.fourierInv_fourier_eq
    (F := 𝓢(ℝ, ℂ)) (typeISecondLogPhiSchwartz r)) (Real.log x)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  simpa only [typeISecondLogPhiSchwartz_apply, Real.exp_log hx, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, geometricMellinPhase, typeISecondLogPhiDensity,
    mul_assoc, mul_comm, mul_left_comm] using hi.symm

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Budget
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
theorem typeISecondLogPhi_derivative_zero (r j : ℕ) {u : ℝ} (hu : u ∉ Icc (-1 : ℝ) 4) :
    iteratedDeriv j (typeISecondLogPhiSchwartz r : ℝ → ℂ) u = 0 := by
  have ht : tsupport (typeISecondLogPhiSchwartz r : ℝ → ℂ) ⊆ Icc (-1 : ℝ) 4 :=
    closure_minimal (typeISecondLogPhiProfile_support r) isClosed_Icc
  have hn : u ∉ tsupport (typeISecondLogPhiSchwartz r : ℝ → ℂ) := fun h ↦ hu (ht h)
  have hz : iteratedFDeriv ℝ j (typeISecondLogPhiSchwartz r : ℝ → ℂ) u = 0 :=
    Function.notMem_support.mp (fun h ↦ hn (support_iteratedFDeriv_subset j h))
  rw [iteratedDeriv_eq_iteratedFDeriv, hz]
  rfl

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Test
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
def typeISecondWideProfile (r : ℕ) (Y u : ℝ) : ℂ :=
  DICutoff.schwartzPhi r ((u + Real.log Y) / 2 + 2)

set_option maxHeartbeats 2600000 in
theorem typeISecondWideProfile_support (r : ℕ) (Y : ℝ) :
    Function.support (typeISecondWideProfile r Y) ⊆ Icc (-3 - Real.log Y) (6 - Real.log Y) := by
  intro u hu
  have hn : DICutoff.phi r ((u + Real.log Y) / 2 + 2) ≠ 0 := by
    intro hz
    exact hu (by simp only [typeISecondWideProfile, DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
  have hh := DICutoff.support_phi_subset r hn
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

set_option maxHeartbeats 2600000 in
def typeISecondWideBump (r : ℕ) (Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) : BesselTransform.LogTest Y where
  profile := typeISecondWideProfile r Y
  smooth := ((DICutoff.schwartzPhi r).smooth ⊤).comp
    (((contDiff_id.add contDiff_const).div_const 2).add contDiff_const)
  compact := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (typeISecondWideProfile_support r Y)
  window u hu := by
    have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
    have hh := typeISecondWideProfile_support r Y hu
    have heq : Y * Real.exp u = Real.exp (u + Real.log Y) := by
      rw [Real.exp_add, Real.exp_log hY0]
      ring
    have he : Y * Real.exp u ≤ Real.exp 6 := by
      rw [heq]
      exact Real.exp_le_exp.mpr (by linarith [hh.2])
    refine ⟨?_, he.trans (Real.exp_le_exp.mpr (by norm_num)), ?_⟩
    · rw [heq]
      exact Real.exp_le_exp.mpr (by linarith [hh.1])
    · have h := (mul_le_mul_of_nonneg_right hY (Real.exp_nonneg u)).trans he
      nlinarith only [h, Real.exp_pos (6 : ℝ)]

set_option maxHeartbeats 2600000 in
theorem typeISecondWideBump_physical_one (r : ℕ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y)
    {x : ℝ} (hx : 0 < x) (hX : -2 ≤ Real.log (Y * x) ∧ Real.log (Y * x) ≤ 4) :
    (typeISecondWideBump r Y hY).physical x = 1 := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  have he : Real.log x + Real.log Y = Real.log (Y * x) := by
    rw [Real.log_mul hY0.ne' hx.ne']
    ring
  have hφ : DICutoff.phi r ((Real.log x + Real.log Y) / 2 + 2) = 1 := by
    rw [he]
    exact DICutoff.phi_eq_one ⟨by linarith [hX.1], by linarith [hX.2]⟩
  simp only [BesselTransform.LogTest.physical, ite_eq_left hx, typeISecondWideBump,
    typeISecondWideProfile, DICutoff.schwartzPhi_apply, hφ, Complex.ofReal_one]

set_option maxHeartbeats 2600000 in
theorem typeISecondWideBump_budget {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) :
    BesselTransform.derivativeBudget (typeISecondWideBump DICutoff.order Y hY) ≤ fixedSourceConstant ^ 2 := by
  let f : ℝ → ℂ := fun u ↦ DICutoff.schwartzPhi DICutoff.order (u / 2 + 2)
  have hf : ContDiff ℝ ∞ f := ((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp
    ((contDiff_id.div_const 2).add contDiff_const)
  have hs : tsupport f ⊆ Icc (-3 : ℝ) 6 := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    have hn : DICutoff.phi DICutoff.order (u / 2 + 2) ≠ 0 := by
      intro hz
      exact hu (by simp only [f, DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
    have hh := DICutoff.support_phi_subset DICutoff.order hn
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have hi (j : ℕ) (hj : j ∈ range 7) :
      (∫ u : ℝ, ‖iteratedDeriv j (typeISecondWideBump DICutoff.order Y hY).profile u‖) ≤
        9 * fixedSourceConstant := by
    have hj6 : j ≤ 6 := by have hh := mem_range.mp hj; omega
    have he : (typeISecondWideBump DICutoff.order Y hY).profile = fun u ↦ f (u + Real.log Y) := rfl
    rw [he, iteratedDeriv_comp_add_const, integral_add_right_eq_self (fun u ↦ ‖iteratedDeriv j f u‖)]
    have hz (u : ℝ) (hu : u ∉ Icc (-3 : ℝ) 6) : ‖iteratedDeriv j f u‖ = 0 := by
      have hn : u ∉ tsupport f := fun h ↦ hu (hs h)
      have hh : iteratedFDeriv ℝ j f u = 0 := Function.notMem_support.mp
        (fun h ↦ hn (support_iteratedFDeriv_subset j h))
      rw [iteratedDeriv_eq_iteratedFDeriv, hh]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ ≤ ∫ _u in Icc (-3 : ℝ) 6, fixedSourceConstant :=
        setIntegral_mono_on ((hf.continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport
          (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
            ((iteratedDeriv_tsupport_subset f j).trans hs))).norm.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc (fun u _ ↦ typeIFirstMellinWindow_derivative_fixed (hj6.trans (by norm_num)) u)
      _ = _ := by norm_num
  apply (sum_le_sum hi).trans
  simp only [BesselTransform.derivativeBudget, sum_const, card_range, nsmul_eq_mul]
  have hC : (63 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
  convert mul_le_mul_of_nonneg_right hC (zero_le_one.trans fixedSourceConstant_one_le) using 1 <;> norm_num <;> ring

set_option maxHeartbeats 2600000 in
def typeISecondCSourceTest (a Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (s t : ℝ) : BesselTransform.LogTest Y :=
  scaledSourceLogTest (typeIFirstMellinDensity DICutoff.order 0 a s *
      typeISecondLogPhiDensity DICutoff.order t * geometricMellinPhase s 2)
    ((typeISecondWideBump DICutoff.order Y hY).mellinTwist (-2 * Real.pi * (s - t)))

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Mellin
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem typeIFirstFourier_log_mellin_inverse (r : ℕ) (τ a : ℝ) {z : ℝ} (hz : 0 < z)
    (hlog : -2 ≤ Real.log z ∧ Real.log z ≤ 4) :
    (𝓕 (twistedSchwartzPhi r τ)) (a * z) =
      ∫ s : ℝ, geometricMellinPhase s z * typeIFirstMellinDensity r τ a s := by
  have hφ : DICutoff.phi r (Real.log z / 2 + 2) = 1 :=
    DICutoff.phi_eq_one ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  have hi := typeIFirstFourierSchwartz_inversion r τ a (Real.log z)
  rw [typeIFirstFourierProfile, DICutoff.schwartzPhi_apply, hφ, Complex.ofReal_one,
    one_mul, Real.exp_log hz] at hi
  simpa only [geometricMellinPhase, mul_assoc] using hi

set_option maxHeartbeats 2600000 in
theorem typeISecondCSourceTest_physical (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y)
    (s t : ℝ) {x : ℝ} (hx : 0 < x) :
    (typeISecondCSourceTest a Y hY s t).physical x =
      typeIFirstMellinDensity DICutoff.order 0 a s * typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase s 2 * geometricMellinPhase (s - t) (Y * x) *
          (typeISecondWideBump DICutoff.order Y hY).physical x := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  rw [typeISecondCSourceTest, scaledSourceLogTest_physical,
    BesselTransform.LogTest.mellinTwist_physical _ _ hY0 hx]
  have he : Complex.exp (-Complex.I * ((-2 * Real.pi * (s - t) : ℝ) : ℂ) *
      (Real.log (Y * x) : ℂ)) = geometricMellinPhase (s - t) (Y * x) := by
    unfold geometricMellinPhase
    congr 1
    push_cast
    ring
  rw [he]
  ring

set_option maxHeartbeats 2600000 in
theorem typeISecond_c_phase_factor {H W V S K X : ℝ}
    (hH : 0 < H) (hW : 0 < W) (hV : 0 < V) (hS : 0 < S)
    (hlog : Real.log S = Real.log K + (Real.log H + Real.log W) / 2 - Real.log X)
    (s t : ℝ) :
    geometricMellinPhase (-s) V * geometricMellinPhase (t - s) K *
      geometricMellinPhase ((s + t) / 2) H * geometricMellinPhase ((t - s) / 2) W *
        geometricMellinPhase s 2 * geometricMellinPhase (s - t) X =
      geometricMellinPhase s (2 * H / (V * S)) * geometricMellinPhase t S := by
  have hz : Real.log (2 * H / (V * S)) = Real.log 2 + Real.log H - Real.log V - Real.log S := by
    rw [Real.log_div (mul_pos (by norm_num) hH).ne' (mul_pos hV hS).ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hH.ne', Real.log_mul hV.ne' hS.ne']
    ring
  simp only [geometricMellinPhase, ← Complex.exp_add]
  congr 1
  rw [hz, hlog]
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem typeISecond_c_profile_mellin (a : ℝ) {Y H W V S K x : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (hH : 0 < H) (hW : 0 < W) (hV : 0 < V)
    (hS : 0 < S) (hx : 0 < x)
    (hlog : Real.log S = Real.log K + (Real.log H + Real.log W) / 2 - Real.log (Y * x))
    (hz : DICutoff.schwartzPhi DICutoff.order S ≠ 0 →
      -2 ≤ Real.log (2 * H / (V * S)) ∧ Real.log (2 * H / (V * S)) ≤ 4)
    (hwindow : DICutoff.schwartzPhi DICutoff.order S ≠ 0 →
      -2 ≤ Real.log (Y * x) ∧ Real.log (Y * x) ≤ 4) :
    DICutoff.schwartzPhi DICutoff.order S *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (a * (2 * H / (V * S))) =
      ∫ s : ℝ, ∫ t : ℝ,
        (geometricMellinPhase (-s) V * geometricMellinPhase (t - s) K) *
          geometricMellinPhase ((s + t) / 2) H * geometricMellinPhase ((t - s) / 2) W *
            (typeISecondCSourceTest a Y hY s t).physical x := by
  have hp (s t : ℝ) :
      (geometricMellinPhase (-s) V * geometricMellinPhase (t - s) K) *
        geometricMellinPhase ((s + t) / 2) H * geometricMellinPhase ((t - s) / 2) W *
          (typeISecondCSourceTest a Y hY s t).physical x =
      (typeISecondWideBump DICutoff.order Y hY).physical x *
        (geometricMellinPhase s (2 * H / (V * S)) * typeIFirstMellinDensity DICutoff.order 0 a s) *
        (geometricMellinPhase t S * typeISecondLogPhiDensity DICutoff.order t) := by
    rw [typeISecondCSourceTest_physical a hY s t hx]
    have hh := typeISecond_c_phase_factor hH hW hV hS hlog s t
    calc
      _ = (geometricMellinPhase (-s) V * geometricMellinPhase (t - s) K *
          geometricMellinPhase ((s + t) / 2) H * geometricMellinPhase ((t - s) / 2) W *
          geometricMellinPhase s 2 * geometricMellinPhase (s - t) (Y * x)) *
          (typeIFirstMellinDensity DICutoff.order 0 a s * typeISecondLogPhiDensity DICutoff.order t *
            (typeISecondWideBump DICutoff.order Y hY).physical x) := by ring
      _ = _ := by rw [hh]; ring
  simp_rw [hp]
  simp_rw [integral_const_mul]
  rw [← typeISecondLogPhi_mellin_inverse DICutoff.order hS, integral_mul_const, integral_const_mul]
  by_cases hφ : DICutoff.schwartzPhi DICutoff.order S = 0
  · rw [hφ, zero_mul, mul_zero]
  · rw [typeISecondWideBump_physical_one DICutoff.order hY hx (hwindow hφ), one_mul]
    rw [← typeIFirstFourier_log_mellin_inverse DICutoff.order 0 a
      (div_pos (mul_pos (by norm_num) hH) (mul_pos hV hS)) (hz hφ), twistedSchwartzPhi_zero]
    ring

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Scales
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def typeISecondPhysicalArgument (u v c h w : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt (h * w) / (Real.sqrt u * v * c)

set_option maxHeartbeats 2600000 in
def typeISecondCPhaseScale (Y P Q C u v : ℝ) : ℝ :=
  4 * Real.pi * Y * Real.sqrt (P * Q) / (Real.sqrt u * v * C)

set_option maxHeartbeats 2600000 in
theorem typeISecond_log_window {x : ℝ} (hx : 0 < x) (hlo : 7 / 50 ≤ x) (hhi : x ≤ 8) :
    -2 ≤ Real.log x ∧ Real.log x ≤ 4 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := (by norm_num : (27 / 10 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have he2 : (729 / 100 : ℝ) ≤ Real.exp 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he 2
    norm_num only [Real.exp_one_pow, Nat.cast_ofNat] at hh
    exact hh
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 4
    norm_num only [Real.exp_one_pow, Nat.cast_ofNat] at hh
    exact hh
  constructor
  · apply (Real.le_log_iff_exp_le hx).mpr
    rw [Real.exp_neg]
    have hpos := Real.exp_pos (2 : ℝ)
    have hi : (Real.exp 2)⁻¹ ≤ (7 / 50 : ℝ) := by
      rw [← one_div]
      apply (div_le_iff₀ hpos).mpr
      norm_num at he2 ⊢
      nlinarith
    exact hi.trans hlo
  · exact (Real.log_le_iff_le_exp hx).mpr (hhi.trans (by norm_num at he4 ⊢; linarith))

set_option maxHeartbeats 2600000 in
theorem typeISecondCPhase_product {Y P Q C u v c h w : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    (c / C) * (Y * typeISecondPhysicalArgument u v c h w) =
      typeISecondCPhaseScale Y P Q C u v * Real.sqrt ((h / P) * (w / Q)) := by
  have hs : Real.sqrt (P * Q) * Real.sqrt ((h / P) * (w / Q)) = Real.sqrt (h * w) := by
    rw [← Real.sqrt_mul (mul_pos hP hQ).le]
    congr 1
    field_simp
  unfold typeISecondCPhaseScale typeISecondPhysicalArgument
  calc
    _ = (4 * Real.pi * Y / (Real.sqrt u * v * C)) * Real.sqrt (h * w) := by field_simp
    _ = (4 * Real.pi * Y / (Real.sqrt u * v * C)) *
        (Real.sqrt (P * Q) * Real.sqrt ((h / P) * (w / Q))) := by rw [hs]
    _ = _ := by ring

set_option maxHeartbeats 2600000 in
theorem typeISecondCPhase_log {Y P Q C u v c h w : ℝ}
    (hY : 0 < Y) (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    Real.log (c / C) = Real.log (typeISecondCPhaseScale Y P Q C u v) +
      (Real.log (h / P) + Real.log (w / Q)) / 2 -
        Real.log (Y * typeISecondPhysicalArgument u v c h w) := by
  have hp := congrArg Real.log (typeISecondCPhase_product hP hQ hC hu hv hc hh hw (Y := Y))
  have hX : 0 < typeISecondPhysicalArgument u v c h w := by unfold typeISecondPhysicalArgument; positivity
  have hK : 0 < typeISecondCPhaseScale Y P Q C u v := by unfold typeISecondCPhaseScale; positivity
  rw [Real.log_mul (div_pos hc hC).ne' (mul_pos hY hX).ne',
    Real.log_mul hK.ne' (Real.sqrt_pos.mpr (mul_pos (div_pos hh hP) (div_pos hw hQ))).ne',
    Real.log_sqrt (mul_pos (div_pos hh hP) (div_pos hw hQ)).le,
    Real.log_mul (div_pos hh hP).ne' (div_pos hw hQ).ne'] at hp
  linarith

set_option maxHeartbeats 2600000 in
theorem typeISecondCPhaseScale_bounds {Y U V P Q C u v : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C)
    (hu : U ≤ u ∧ u ≤ 2 * U) (hv : V ≤ v ∧ v ≤ 2 * V)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))) :
    7 / 10 ≤ typeISecondCPhaseScale Y P Q C u v ∧ typeISecondCPhaseScale Y P Q C u v ≤ 2 := by
  have hu0 := hU.trans_le hu.1
  have hv0 := hV.trans_le hv.1
  have hsU := Real.sqrt_pos.mpr hU
  have hsu := Real.sqrt_pos.mpr hu0
  have hslo := Real.sqrt_le_sqrt hu.1
  have hshi : Real.sqrt u ≤ (10 / 7 : ℝ) * Real.sqrt U := by
    have hh := Real.sq_sqrt hu0.le
    have hH := Real.sq_sqrt hU.le
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg U]
  have he : typeISecondCPhaseScale Y P Q C u v = 2 * V * Real.sqrt U / (Real.sqrt u * v) := by
    unfold typeISecondCPhaseScale
    rw [hscale]
    field_simp
    ring
  rw [he]
  constructor
  · apply (le_div_iff₀ (mul_pos hsu hv0)).mpr
    have hm := mul_le_mul hshi hv.2 hv0.le (by positivity : 0 ≤ (10 / 7 : ℝ) * Real.sqrt U)
    nlinarith
  · apply (div_le_iff₀ (mul_pos hsu hv0)).mpr
    have hm := mul_le_mul hslo hv.1 hV.le hsu.le
    nlinarith

set_option maxHeartbeats 2600000 in
theorem typeISecond_c_profile_dyadic_mellin {Y U V P Q C D ε u v c h w : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (hU : 0 < U) (hV : 0 < V)
    (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C)
    (hu : U ≤ u ∧ u ≤ 2 * U) (hv : V ≤ v ∧ v ≤ 2 * V)
    (hc : 0 < c) (hh : P ≤ h ∧ h ≤ 2 * P) (hw : Q ≤ w ∧ w ≤ 2 * Q)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))) :
    DICutoff.schwartzPhi DICutoff.order (c / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (ε * D * h / (v * c)) =
      ∫ s : ℝ, ∫ t : ℝ,
        (geometricMellinPhase (-s) (v / V) *
          geometricMellinPhase (t - s) (typeISecondCPhaseScale Y P Q C u v)) *
          geometricMellinPhase ((s + t) / 2) (h / P) *
          geometricMellinPhase ((t - s) / 2) (w / Q) *
            (typeISecondCSourceTest (ε * D * P / (2 * V * C)) Y hY s t).physical
              (typeISecondPhysicalArgument u v c h w) := by
  have hu0 := hU.trans_le hu.1
  have hv0 := hV.trans_le hv.1
  have hh0 := hP.trans_le hh.1
  have hw0 := hQ.trans_le hw.1
  have hH : 1 ≤ h / P ∧ h / P ≤ 2 := ⟨(le_div_iff₀ hP).mpr (by simpa using hh.1), (div_le_iff₀ hP).mpr hh.2⟩
  have hW : 1 ≤ w / Q ∧ w / Q ≤ 2 := ⟨(le_div_iff₀ hQ).mpr (by simpa using hw.1), (div_le_iff₀ hQ).mpr hw.2⟩
  have hVr : 1 ≤ v / V ∧ v / V ≤ 2 := ⟨(le_div_iff₀ hV).mpr (by simpa using hv.1), (div_le_iff₀ hV).mpr hv.2⟩
  have hX : 0 < typeISecondPhysicalArgument u v c h w := by unfold typeISecondPhysicalArgument; positivity
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  have hK := typeISecondCPhaseScale_bounds hU hV hP hQ hC hu hv hscale
  have hS (hφ : DICutoff.schwartzPhi DICutoff.order (c / C) ≠ 0) : 1 / 2 ≤ c / C ∧ c / C ≤ 5 := by
    apply DICutoff.support_phi_subset DICutoff.order
    intro hz
    exact hφ (by rw [DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
  have hz (hφ : DICutoff.schwartzPhi DICutoff.order (c / C) ≠ 0) :
      -2 ≤ Real.log (2 * (h / P) / ((v / V) * (c / C))) ∧
        Real.log (2 * (h / P) / ((v / V) * (c / C))) ≤ 4 := by
    have hs := hS hφ
    apply typeISecond_log_window (by positivity)
    · apply (le_div_iff₀ (by positivity : 0 < (v / V) * (c / C))).mpr
      have hm := mul_le_mul hVr.2 hs.2 (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    · apply (div_le_iff₀ (by positivity : 0 < (v / V) * (c / C))).mpr
      have hm := mul_le_mul hVr.1 hs.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)
      nlinarith
  have hwindow (hφ : DICutoff.schwartzPhi DICutoff.order (c / C) ≠ 0) :
      -2 ≤ Real.log (Y * typeISecondPhysicalArgument u v c h w) ∧
        Real.log (Y * typeISecondPhysicalArgument u v c h w) ≤ 4 := by
    have hs := hS hφ
    have hprod := typeISecondCPhase_product hP hQ hC hu0 hv0 hc hh0 hw0 (Y := Y)
    have hroot : 1 ≤ Real.sqrt ((h / P) * (w / Q)) ∧ Real.sqrt ((h / P) * (w / Q)) ≤ 2 := by
      constructor
      · simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ (h / P) * (w / Q) by nlinarith)
      · have hm := mul_le_mul hH.2 hW.2 (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
        simpa using Real.sqrt_le_sqrt hm
    have hb := mul_le_mul hK.1 hroot.1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith [hK.1])
    have ht := mul_le_mul hK.2 hroot.2 (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    apply typeISecond_log_window (mul_pos hY0 hX)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (mul_pos hY0 hX).le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (mul_pos hY0 hX).le]
  have he : ε * D * h / (v * c) = (ε * D * P / (2 * V * C)) *
      (2 * (h / P) / ((v / V) * (c / C))) := by field_simp
  rw [he]
  exact typeISecond_c_profile_mellin _ hY (div_pos hh0 hP) (div_pos hw0 hQ)
    (div_pos hv0 hV) (div_pos hc hC) hX
    (typeISecondCPhase_log hY0 hP hQ hC hu0 hv0 hc hh0 hw0) hz hwindow

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.ComplexInverse
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem typeISecond_integral_complex_eq_iterated (f : ℝ × ℝ → ℂ)
    (hf : Integrable f (volume.prod volume)) :
    (∫ ξ : ℂ, f (ξ.re, ξ.im)) = ∫ s : ℝ, ∫ t : ℝ, f (s, t) := by
  have he := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding f
  apply Eq.trans he
  rw [Measure.volume_eq_prod]
  exact integral_prod f hf

set_option maxHeartbeats 2600000 in
theorem typeISecond_c_profile_integrable (a Y H W V K x : ℝ)
    (hY : 100 * Real.exp 6 ≤ Y) (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ ↦
      (geometricMellinPhase (-p.1) V * geometricMellinPhase (p.2 - p.1) K) *
        geometricMellinPhase ((p.1 + p.2) / 2) H * geometricMellinPhase ((p.2 - p.1) / 2) W *
          (typeISecondCSourceTest a Y hY p.1 p.2).physical x) (volume.prod volume) := by
  have hμ : Integrable (fun s : ℝ ↦ ‖typeIFirstMellinDensity DICutoff.order 0 a s‖) :=
    (typeIFirstMellinDensity_integrable DICutoff.order 0 a).norm
  have hν : Integrable (fun t : ℝ ↦ ‖typeISecondLogPhiDensity DICutoff.order t‖) :=
    (𝓕 (typeISecondLogPhiSchwartz DICutoff.order)).integrable.norm
  apply ((hμ.mul_prod hν).const_mul ‖(typeISecondWideBump DICutoff.order Y hY).physical x‖).mono'
  · apply Continuous.aestronglyMeasurable
    simp_rw [typeISecondCSourceTest_physical a hY _ _ hx]
    unfold geometricMellinPhase typeIFirstMellinDensity typeISecondLogPhiDensity
    fun_prop
  · apply Filter.Eventually.of_forall
    intro p
    rw [typeISecondCSourceTest_physical a hY p.1 p.2 hx]
    simp only [norm_mul, geometricMellinPhase_norm, one_mul, mul_one]
    exact le_of_eq (by ring)

set_option maxHeartbeats 2600000 in
theorem typeISecond_c_profile_dyadic_complex {Y U V P Q C D ε u v c h w : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (hU : 0 < U) (hV : 0 < V)
    (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C)
    (hu : U ≤ u ∧ u ≤ 2 * U) (hv : V ≤ v ∧ v ≤ 2 * V)
    (hc : 0 < c) (hh : P ≤ h ∧ h ≤ 2 * P) (hw : Q ≤ w ∧ w ≤ 2 * Q)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))) :
    DICutoff.schwartzPhi DICutoff.order (c / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (ε * D * h / (v * c)) =
      ∫ ξ : ℂ,
        (geometricMellinPhase (-ξ.re) (v / V) *
          geometricMellinPhase (ξ.im - ξ.re) (typeISecondCPhaseScale Y P Q C u v)) *
          geometricMellinPhase ((ξ.re + ξ.im) / 2) (h / P) *
          geometricMellinPhase ((ξ.im - ξ.re) / 2) (w / Q) *
            (typeISecondCSourceTest (ε * D * P / (2 * V * C)) Y hY ξ.re ξ.im).physical
              (typeISecondPhysicalArgument u v c h w) := by
  have hu0 := hU.trans_le hu.1
  have hv0 := hV.trans_le hv.1
  have hh0 := hP.trans_le hh.1
  have hw0 := hQ.trans_le hw.1
  have hx : 0 < typeISecondPhysicalArgument u v c h w := by unfold typeISecondPhysicalArgument; positivity
  rw [typeISecond_c_profile_dyadic_mellin hY hU hV hP hQ hC hu hv hc hh hw hscale]
  exact (typeISecond_integral_complex_eq_iterated _
    (typeISecond_c_profile_integrable (ε * D * P / (2 * V * C)) Y (h / P) (w / Q) (v / V)
      (typeISecondCPhaseScale Y P Q C u v) (typeISecondPhysicalArgument u v c h w) hY hx)).symm

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Geometry
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin

open scoped ComplexConjugate

set_option maxHeartbeats 2600000 in
def typeISecondCHColumn (P : ℝ) (ξ : ℂ) (m : ℕ) : ℂ :=
  geometricMellinPhase ((ξ.re + ξ.im) / 2) ((m : ℝ) / P)

set_option maxHeartbeats 2600000 in
def typeISecondCHColumnInt (P : ℝ) (ξ : ℂ) (m : ℤ) : ℂ :=
  geometricMellinPhase ((ξ.re + ξ.im) / 2) ((m.natAbs : ℝ) / P)

set_option maxHeartbeats 2600000 in
def typeISecondCBColumn {U V : ℝ} (C P Q Y : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (ξ : ℂ) (q : coprimeDyadicPairs U V) (n : ℕ) : ℂ :=
  B q n * geometricMellinPhase (-ξ.re) ((q.val.val.2 : ℝ) / V) *
    geometricMellinPhase (ξ.im - ξ.re) (typeISecondCPhaseScale Y P Q C q.val.val.1 q.val.val.2) *
      geometricMellinPhase ((ξ.im - ξ.re) / 2) ((n : ℝ) / Q)

set_option maxHeartbeats 2600000 in
theorem typeISecondCHColumn_norm (P : ℝ) (ξ : ℂ) (m : ℕ) : ‖typeISecondCHColumn P ξ m‖ = 1 :=
  geometricMellinPhase_norm _ _

set_option maxHeartbeats 2600000 in
theorem typeISecondCBColumn_norm {U V : ℝ} (C P Q Y : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (ξ : ℂ) (q : coprimeDyadicPairs U V) (n : ℕ) :
    ‖typeISecondCBColumn C P Q Y B ξ q n‖ = ‖B q n‖ := by
  simp only [typeISecondCBColumn, norm_mul, geometricMellinPhase_norm, mul_one]

set_option maxHeartbeats 2600000 in
theorem typeISecondCSource_window_one {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) : 1 ≤ Y := by
  have hh : 1 ≤ Real.exp 6 := Real.one_le_exp_iff.mpr (by norm_num)
  linarith

set_option maxHeartbeats 2600000 in
def typeISecondCSameSignIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) : ℂ :=
  sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D
    (frequencyWindow P) (frequencyWindow Q) (typeISecondCHColumn P ξ) (typeISecondCBColumn C P Q Y B ξ)
    (fun _ hn ↦ frequencyWindow_pos hn) (fun _ hn ↦ frequencyWindow_pos hn)
    (fun _ ↦ typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    (zero_lt_one.trans_le (typeISecondCSource_window_one hY))

set_option maxHeartbeats 2600000 in
def typeISecondCOppositeIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V)
      (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q)) (typeISecondCHColumnInt P ξ)
      (fun q ↦ natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
      (fun _ hn ↦ negativeFrequencyWindow_neg hn)
      (natCarrier_positive _ (fun _ hn ↦ frequencyWindow_pos hn))
      (fun _ ↦ typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
      (zero_lt_one.trans_le (typeISecondCSource_window_one hY)) q

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Integral
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin

set_option maxHeartbeats 2600000 in
theorem typeISecondCSourceTest_continuous_physical (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) (x : ℝ) :
    Continuous (fun ξ : ℂ ↦ (typeISecondCSourceTest a Y hY ξ.re ξ.im).physical x) := by
  by_cases hx : 0 < x
  · simp_rw [typeISecondCSourceTest_physical a hY _ _ hx]
    unfold geometricMellinPhase typeIFirstMellinDensity typeISecondLogPhiDensity
    fun_prop
  · simp only [LogTest.physical, ite_eq_right hx]
    fun_prop

set_option maxHeartbeats 2600000 in
theorem typeISecondCSourceGeometry_continuous {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) :
    Continuous (fun ξ : ℂ ↦ DoubleHeight.mixedPhysicalGeometricSum hu hv hn hm
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY)))
        (typeISecondCSourceTest a Y hY ξ.re ξ.im).physical) := by
  unfold DoubleHeight.mixedPhysicalGeometricSum
  apply continuous_finsetSum
  intro q hq
  apply continuous_const.mul
  exact (continuous_const : Continuous (fun _ : ℂ ↦ (1 / mixedRealModulus q : ℝ))).smul
    (typeISecondCSourceTest_continuous_physical a hY (DoubleHeight.mixedPhysicalArgument n m q))

set_option maxHeartbeats 2600000 in
theorem typeISecondCSameSignIntegrand_continuous {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Continuous (typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B) := by
  unfold typeISecondCSameSignIntegrand sameSignSubfamilyGeometry sameSignSubfamilyPhysicalTerm sameSignMixedGeometry
  apply continuous_finsetSum
  intro q hq
  apply continuous_const.mul
  apply continuous_finsetSum
  intro m hm
  apply continuous_finsetSum
  intro n hn
  apply Continuous.mul
  · unfold typeISecondCHColumn typeISecondCBColumn geometricMellinPhase
    fun_prop
  · exact typeISecondCSourceGeometry_continuous _ _ _ _ _ hY

set_option maxHeartbeats 2600000 in
theorem typeISecondCOppositeIntegrand_continuous {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Continuous (typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B) := by
  unfold typeISecondCOppositeIntegrand subfamilyOppositeRawGeometry mixedOppositeRawGeometry
  apply continuous_finsetSum
  intro q hq
  apply continuous_const.mul
  apply continuous_finsetSum
  intro m hm
  apply continuous_finsetSum
  intro n hn
  apply Continuous.mul
  · unfold typeISecondCHColumnInt typeISecondCBColumn natCoefficient geometricMellinPhase
    fun_prop
  · exact typeISecondCSourceGeometry_continuous _ _ _ _ _ hY

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Raw
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin DoubleHeight

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem typeISecond_sum_subtype_eq {ι : Type*} (T : Finset ι) (F : T → ℂ) (G : ι → ℂ)
    (h : ∀ x, F x = G x.val) : (∑ x : T, F x) = ∑ x ∈ T, G x := by
  classical
  refine sum_bij (fun x _ ↦ x.val) (fun x _ ↦ x.property) ?_ ?_ ?_
  · intro x hx y hy he
    exact Subtype.ext he
  · intro x hx
    exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  · intro x hx
    exact h x

set_option maxHeartbeats 2600000 in
theorem typeISecond_kloosterman_comm {q : ℕ} [NeZero q] (a b : ZMod q) :
    Kloosterman.sum q a b = Kloosterman.sum q b a := by
  letI : DecidableEq (ZMod q) := ZMod.decidableEq q
  unfold Kloosterman.sum
  apply Fintype.sum_equiv (Equiv.inv ((ZMod q)ˣ))
  intro t
  change ZMod.stdAddChar (a * (t : ZMod q) + b * (↑t⁻¹ : ZMod q)) =
    ZMod.stdAddChar (b * (↑t⁻¹ : ZMod q) + a * (↑((t⁻¹)⁻¹) : ZMod q))
  rw [inv_inv]
  congr 1
  ring

set_option maxHeartbeats 2600000 in
theorem typeISecond_mixedKloosterman_comm {u v : ℕ} (q : MixedModulus u v) (m n : ℤ) :
    mixedKloostermanSum q m n = mixedKloostermanSum q n m := by
  let z := ZMod.unitOfIsCoprime (u : ℤ) q.property.2
  unfold mixedKloostermanSum
  simp only [kloostermanSum_eq_project, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  change Kloosterman.sum (v * q.val) (n : ZMod (v * q.val))
      ((m : ZMod (v * q.val)) * (↑z⁻¹ : ZMod (v * q.val))) =
    Kloosterman.sum (v * q.val) (m : ZMod (v * q.val))
      ((n : ZMod (v * q.val)) * (↑z⁻¹ : ZMod (v * q.val)))
  rw [typeISecond_kloosterman_comm, Kloosterman.sum_mul_unit]

set_option maxHeartbeats 2600000 in
abbrev TypeISecondCIndex (U V P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) :=
  (q : coprimeDyadicPairs U V) × (m : frequencyWindow P) × (n : frequencyWindow Q) ×
    ↥(mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) (coprimePair_left_pos q) (coprimePair_right_pos q)
      (by exact_mod_cast (frequencyWindow_pos n.property).ne')
      (by exact_mod_cast (frequencyWindow_pos m.property).ne')
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY))))

set_option maxHeartbeats 2600000 in
def typeISecondCIndexArgument {U V P Q Y : ℝ} {hY : 100 * Real.exp 6 ≤ Y}
    (p : TypeISecondCIndex U V P Q Y hY) : ℝ :=
  typeISecondPhysicalArgument p.1.val.val.1 p.1.val.val.2 p.2.2.2.val.val p.2.1 p.2.2.1

set_option maxHeartbeats 2600000 in
def typeISecondCIndexPoint {U V P Q Y : ℝ} (C D : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (p : TypeISecondCIndex U V P Q Y hY) (ξ : ℂ) : ℂ :=
  (geometricMellinPhase (-ξ.re) ((p.1.val.val.2 : ℝ) / V) *
    geometricMellinPhase (ξ.im - ξ.re)
      (typeISecondCPhaseScale Y P Q C p.1.val.val.1 p.1.val.val.2)) *
      geometricMellinPhase ((ξ.re + ξ.im) / 2) ((p.2.1 : ℝ) / P) *
      geometricMellinPhase ((ξ.im - ξ.re) / 2) ((p.2.2.1 : ℝ) / Q) *
        (typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im).physical
          (typeISecondCIndexArgument p)

set_option maxHeartbeats 2600000 in
def typeISecondCIndexCoefficient {U V P Q Y : ℝ} (D : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (p : TypeISecondCIndex U V P Q Y hY) : ℂ :=
  B p.1 p.2.2.1 * ((D / ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val) : ℝ) : ℂ) *
    mixedKloostermanSum p.2.2.2.val (p.2.2.1 : ℤ) (p.2.1 : ℤ)

set_option maxHeartbeats 2600000 in
def typeISecondCSameSignRawSource {U V : ℝ} (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ p : TypeISecondCIndex U V P Q Y hY, typeISecondCIndexCoefficient D hY B p *
    (DICutoff.schwartzPhi DICutoff.order ((p.2.2.2.val.val : ℝ) / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        (((unitRegularSign negative : ℤ) : ℝ) * D * p.2.1 /
          ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val)))

set_option maxHeartbeats 2600000 in
theorem typeISecondPhysicalArgument_nat {u v : ℕ} (q : MixedModulus u v) (m n : ℕ) :
    typeISecondPhysicalArgument u v q.val m n = mixedPhysicalArgument (n : ℤ) (m : ℤ) q := by
  simp only [typeISecondPhysicalArgument, mixedPhysicalArgument, mixedRealModulus,
    Int.natAbs_natCast, Nat.cast_mul]
  rw [mul_comm (m : ℝ) (n : ℝ)]
  congr 1 <;> ring

set_option maxHeartbeats 2600000 in
theorem typeISecondCIndexArgument_pos {U V P Q Y : ℝ} {hY : 100 * Real.exp 6 ≤ Y}
    (p : TypeISecondCIndex U V P Q Y hY) : 0 < typeISecondCIndexArgument p := by
  rw [typeISecondCIndexArgument, typeISecondPhysicalArgument_nat]
  exact mixedPhysicalArgument_pos (coprimePair_left_pos p.1)
    (by exact_mod_cast (frequencyWindow_pos p.2.2.1.property).ne')
    (by exact_mod_cast (frequencyWindow_pos p.2.1.property).ne') p.2.2.2.val

set_option maxHeartbeats 2600000 in
theorem typeISecondCSourceFrequency {P V C D : ℝ} (hP : 0 < P) (hV : 0 < V) (hC : 0 < C)
    (hD : 0 < D) (negative : Bool) :
    signedSourceFrequency negative P (2 * V * C / D) =
      (((unitRegularSign negative : ℤ) : ℝ) * D * P / (2 * V * C)) := by
  cases negative <;> simp only [signedSourceFrequency, unitRegularSign, Bool.false_eq_true,
    ite_false, ite_true, Int.cast_one, Int.cast_neg]
  all_goals field_simp <;> ring

set_option maxHeartbeats 2600000 in
theorem typeISecondCIndexPoint_integrable {U V P Q Y : ℝ} (C D : ℝ)
    (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (p : TypeISecondCIndex U V P Q Y hY) :
    Integrable (typeISecondCIndexPoint C D hY negative p) := by
  have hi := typeISecond_c_profile_integrable (signedSourceFrequency negative P (2 * V * C / D)) Y
    ((p.2.1 : ℝ) / P) ((p.2.2.1 : ℝ) / Q) ((p.1.val.val.2 : ℝ) / V)
    (typeISecondCPhaseScale Y P Q C p.1.val.val.1 p.1.val.val.2)
    (typeISecondCIndexArgument p) hY (typeISecondCIndexArgument_pos p)
  rw [← Measure.volume_eq_prod] at hi
  exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hi

set_option maxHeartbeats 600000 in
theorem typeISecondCIndexPoint_inverse {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (p : TypeISecondCIndex U V P Q Y hY) :
    DICutoff.schwartzPhi DICutoff.order ((p.2.2.2.val.val : ℝ) / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        (((unitRegularSign negative : ℤ) : ℝ) * D * p.2.1 /
          ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val)) =
      ∫ ξ : ℂ, typeISecondCIndexPoint C D hY negative p ξ := by
  have hq := dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV.le p.1.val
  have hc : 0 < (p.2.2.2.val.val : ℝ) := by
    have hh := p.2.2.2.val.property.1
    have hc : 0 < p.2.2.2.val.val := by nlinarith
    exact_mod_cast hc
  have hi := typeISecond_c_profile_dyadic_complex hY (zero_lt_one.trans hU) hV hP hQ hC hq.1 hq.2 hc
    (frequencyWindow_bounds hP.le p.2.1.property) (frequencyWindow_bounds hQ.le p.2.2.1.property)
    hscale (D := D) (ε := ((unitRegularSign negative : ℤ) : ℝ))
  rw [← typeISecondCSourceFrequency hP hV hC hD negative] at hi
  exact hi

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSignIntegrand_eq_sum {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :
    typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ =
      ∑ p : TypeISecondCIndex U V P Q Y hY,
        typeISecondCIndexCoefficient D hY B p * typeISecondCIndexPoint C D hY negative p ξ := by
  classical
  simp only [Fintype.sum_sigma, typeISecondCSameSignIntegrand, sameSignSubfamilyGeometry,
    sameSignSubfamilyPhysicalTerm, sameSignMixedGeometry, typeISecondCHColumn, typeISecondCBColumn,
    starRingEnd_apply, star_star, mixedPhysicalGeometricSum, mul_sum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  symm
  apply typeISecond_sum_subtype_eq
  intro x
  simp only [typeISecondCIndexCoefficient, typeISecondCIndexPoint, typeISecondCIndexArgument,
    typeISecondPhysicalArgument_nat, star_mixedKloostermanSum, Complex.real_smul, mixedRealModulus, Nat.cast_mul]
  rw [typeISecond_mixedKloosterman_comm x.val (m : ℤ) (n : ℤ)]
  have hu : (Real.sqrt (q.val.val.1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast coprimePair_left_pos q)).ne'
  have huc : ((Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu
  push_cast
  field_simp [hu, huc] <;> ring

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSignRawSource_eq_integral {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCSameSignRawSource D C P Q Y hY negative B =
      ∫ ξ : ℂ, typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ := by
  classical
  unfold typeISecondCSameSignRawSource
  simp_rw [typeISecondCIndexPoint_inverse hU hV hD hC hP hQ hY hscale negative, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun p _ ↦ (typeISecondCIndexPoint_integrable C D hY negative p).const_mul _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ (typeISecondCSameSignIntegrand_eq_sum hU hV D C P Q Y hY negative B ξ).symm

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Complete
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin DoubleHeight

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def typeISecondCCompactModuli (u v : ℕ) (C : ℝ) : Finset (MixedModulus u v) := by
  classical
  exact (Finset.Icc (1 : ℕ) ⌈5 * C⌉₊).subtype (fun c ↦ 0 < v * c ∧ IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ))

set_option maxHeartbeats 2600000 in
theorem mem_typeISecondCCompactModuli {u v : ℕ} {C : ℝ} (q : MixedModulus u v) :
    q ∈ typeISecondCCompactModuli u v C ↔ 1 ≤ q.val ∧ q.val ≤ ⌈5 * C⌉₊ := by
  classical
  exact (Finset.mem_subtype (p := fun c : ℕ ↦ 0 < v * c ∧ IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ))
    (s := Finset.Icc (1 : ℕ) ⌈5 * C⌉₊) (a := q)).trans Finset.mem_Icc

set_option maxHeartbeats 2600000 in
def typeISecondCPrimitiveKernel {u v : ℕ} (D C ε h : ℝ) (q : MixedModulus u v) : ℂ :=
  DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C) *
    (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (ε * D * h / ((v : ℝ) * q.val))

set_option maxHeartbeats 2600000 in
theorem typeISecondCPrimitiveKernel_zero_outside_compact {u v : ℕ} {C : ℝ}
    (hC : 0 < C) (D ε h : ℝ) (q : MixedModulus u v) (hq : q ∉ typeISecondCCompactModuli u v C) :
    typeISecondCPrimitiveKernel D C ε h q = 0 := by
  have hc : 0 < q.val := by have hh := q.property.1; nlinarith
  have hn : ⌈5 * C⌉₊ < q.val := by
    by_contra hh
    exact hq ((mem_typeISecondCCompactModuli q).mpr ⟨hc, by omega⟩)
  have hceil : 5 * C ≤ (⌈5 * C⌉₊ : ℝ) := Nat.le_ceil _
  have hqR : (⌈5 * C⌉₊ : ℝ) < q.val := by exact_mod_cast hn
  have hr : 5 ≤ (q.val : ℝ) / C := (le_div_iff₀ hC).mpr (by linarith)
  simp only [typeISecondCPrimitiveKernel, DICutoff.schwartzPhi_apply,
    DICutoff.phi_eq_zero_right hr, Complex.ofReal_zero, zero_mul]

set_option maxHeartbeats 2600000 in
theorem typeISecondCSourceTest_zero_small (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y)
    (s t : ℝ) {x : ℝ} (hx : 0 < x) (hsmall : x < Real.exp (-10) / Y) :
    (typeISecondCSourceTest a Y hY s t).physical x = 0 := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  rw [LogTest.physical, ite_eq_left hx]
  by_contra hn
  have hh := (typeISecondCSourceTest a Y hY s t).window (Real.log x) hn
  rw [Real.exp_log hx] at hh
  have hlo : Real.exp (-10) / Y ≤ x := (div_le_iff₀ hY0).mpr (by nlinarith [hh.1])
  exact (not_lt_of_ge hlo) hsmall

set_option maxHeartbeats 600000 in
theorem typeISecondCPrimitiveKernel_zero_outside_physical {u v m n : ℕ} {U V D C P Q Y ε : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n)
    (hU : 0 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (huU : U ≤ u ∧ (u : ℝ) ≤ 2 * U) (hvV : V ≤ v ∧ (v : ℝ) ≤ 2 * V)
    (hmP : P ≤ m ∧ (m : ℝ) ≤ 2 * P) (hnQ : Q ≤ n ∧ (n : ℝ) ≤ 2 * Q)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (q : MixedModulus u v)
    (hq : q ∉ mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY)))) :
    typeISecondCPrimitiveKernel D C ε m q = 0 := by
  have hc : 0 < (q.val : ℝ) := by
    have hc : 0 < q.val := by have hh := q.property.1; nlinarith
    exact_mod_cast hc
  have hx : 0 < typeISecondPhysicalArgument u v q.val m n := by
    rw [typeISecondPhysicalArgument_nat]
    exact mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q
  have hsmall : typeISecondPhysicalArgument u v q.val m n < Real.exp (-10) / Y := by
    rw [typeISecondPhysicalArgument_nat]
    exact lt_of_not_ge (fun h ↦ hq ((mem_mixedPhysicalModuli_iff hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') _ q).mpr h))
  unfold typeISecondCPrimitiveKernel
  rw [typeISecond_c_profile_dyadic_complex hY hU hV hP hQ hC huU hvV hc hmP hnQ hscale]
  simp only [typeISecondCSourceTest_zero_small _ hY _ _ hx hsmall, mul_zero, integral_zero]

set_option maxHeartbeats 600000 in
theorem typeISecondCPrimitive_complete {u v m n : ℕ} {U V D C P Q Y ε : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n)
    (hU : 0 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (huU : U ≤ u ∧ (u : ℝ) ≤ 2 * U) (hvV : V ≤ v ∧ (v : ℝ) ≤ 2 * V)
    (hmP : P ≤ m ∧ (m : ℝ) ≤ 2 * P) (hnQ : Q ≤ n ∧ (n : ℝ) ≤ 2 * Q)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (J : MixedModulus u v → ℂ) :
    (∑ q ∈ typeISecondCCompactModuli u v C, J q * typeISecondCPrimitiveKernel D C ε m q) =
      ∑ q ∈ mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) hu hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY))),
        J q * typeISecondCPrimitiveKernel D C ε m q := by
  classical
  let T := mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) hu hv
    (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
    (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY)))
  calc
    _ = ∑ q ∈ typeISecondCCompactModuli u v C ∩ T, J q * typeISecondCPrimitiveKernel D C ε m q := by
      apply (sum_subset inter_subset_left ?_).symm
      intro q hq hqn
      have hnT : q ∉ T := fun ht ↦ hqn (mem_inter.mpr ⟨hq, ht⟩)
      rw [typeISecondCPrimitiveKernel_zero_outside_physical hu hv hm hn hU hV hC hP hQ hY
        huU hvV hmP hnQ hscale q hnT, mul_zero]
    _ = _ := by
      apply sum_subset inter_subset_right
      intro q hq hqn
      have hnC : q ∉ typeISecondCCompactModuli u v C := fun hc ↦ hqn (mem_inter.mpr ⟨hc, hq⟩)
      rw [typeISecondCPrimitiveKernel_zero_outside_compact hC D ε m q hnC, mul_zero]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.FullSource
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin DoubleHeight

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def typeISecondCSameSignFullSource {U V : ℝ} (D C P Q : ℝ) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli q.val.val.1 q.val.val.2 C,
      (B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
        mixedKloostermanSum c (n : ℤ) (m : ℤ)) *
          typeISecondCPrimitiveKernel D C ((unitRegularSign negative : ℤ) : ℝ) m c

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSignFullSource_eq_raw {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCSameSignFullSource D C P Q negative B =
      typeISecondCSameSignRawSource D C P Q Y hY negative B := by
  classical
  unfold typeISecondCSameSignFullSource typeISecondCSameSignRawSource
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  have hqUV := dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV.le q.val
  have hh := typeISecondCPrimitive_complete (D := D) (ε := ((unitRegularSign negative : ℤ) : ℝ))
    (coprimePair_left_pos q) (coprimePair_right_pos q)
    (frequencyWindow_pos m.property) (frequencyWindow_pos n.property) (zero_lt_one.trans hU) hV hC hP hQ
    hY hqUV.1 hqUV.2 (frequencyWindow_bounds hP.le m.property) (frequencyWindow_bounds hQ.le n.property)
    hscale (fun c ↦ B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
      mixedKloostermanSum c (n : ℤ) (m : ℤ))
  apply hh.trans
  symm
  apply typeISecond_sum_subtype_eq
  intro c
  rfl

set_option maxHeartbeats 2600000 in
theorem typeISecondCSameSignFullSource_eq_integral {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCSameSignFullSource D C P Q negative B =
      ∫ ξ : ℂ, typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ := by
  rw [typeISecondCSameSignFullSource_eq_raw hU hV hC hP hQ hY hscale,
    typeISecondCSameSignRawSource_eq_integral hU hV hD hC hP hQ hY hscale]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.OppositeRaw
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin DoubleHeight

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def typeISecondNegativeWindowEquiv (P : ℝ) : ↥(frequencyWindow P) ≃ ↥(negativeFrequencyWindow P) :=
  Equiv.ofBijective (fun m ↦ ⟨-(m : ℤ), mem_image.mpr ⟨m.val, m.property, rfl⟩⟩) (by
    constructor
    · intro m n h
      exact Subtype.ext (Int.natCast_inj.mp (neg_injective (congrArg Subtype.val h)))
    · rintro ⟨m, hm⟩
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      exact ⟨⟨n, hn⟩, rfl⟩)

set_option maxHeartbeats 2600000 in
@[simp] theorem typeISecondNegativeWindowEquiv_val (P : ℝ) (m : frequencyWindow P) :
    ((typeISecondNegativeWindowEquiv P m).val : ℤ) = -(m : ℤ) := rfl

set_option maxHeartbeats 2600000 in
def typeISecondNatWindowEquiv (Q : ℝ) : ↥(frequencyWindow Q) ≃ ↥(natCarrier (frequencyWindow Q)) :=
  Equiv.ofBijective (fun n ↦ ⟨(n : ℤ), mem_image.mpr ⟨n.val, n.property, rfl⟩⟩) (by
    constructor
    · intro m n h
      exact Subtype.ext (Int.natCast_inj.mp (congrArg Subtype.val h))
    · rintro ⟨m, hm⟩
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      exact ⟨⟨n, hn⟩, rfl⟩)

set_option maxHeartbeats 2600000 in
@[simp] theorem typeISecondNatWindowEquiv_val (Q : ℝ) (n : frequencyWindow Q) :
    ((typeISecondNatWindowEquiv Q n).val : ℤ) = (n : ℤ) := rfl

set_option maxHeartbeats 2600000 in
theorem typeISecond_mixedPhysicalModuli_neg_m {u v m n : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n) {l : ℝ} (hl : 0 < l) :
    mixedPhysicalModuli (n := (n : ℤ)) (m := -(m : ℤ)) hu hv
        (by exact_mod_cast hn.ne') (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) hl =
      mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) hu hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hl := by
  ext q
  rw [mem_mixedPhysicalModuli_iff, mem_mixedPhysicalModuli_iff]
  simp only [mixedPhysicalArgument, Int.natAbs_neg]

set_option maxHeartbeats 2600000 in
def typeISecondCOppositeIndexCoefficient {U V P Q Y : ℝ} (D : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (p : TypeISecondCIndex U V P Q Y hY) : ℂ :=
  B p.1 p.2.2.1 * ((D / ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val) : ℝ) : ℂ) *
    mixedKloostermanSum p.2.2.2.val (p.2.2.1 : ℤ) (-(p.2.1 : ℤ))

set_option maxHeartbeats 2600000 in
def typeISecondCOppositeRawSource {U V : ℝ} (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ p : TypeISecondCIndex U V P Q Y hY, typeISecondCOppositeIndexCoefficient D hY B p *
    (DICutoff.schwartzPhi DICutoff.order ((p.2.2.2.val.val : ℝ) / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        (((unitRegularSign negative : ℤ) : ℝ) * D * p.2.1 /
          ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val)))

set_option maxHeartbeats 800000 in
theorem typeISecondCOppositeIntegrand_eq_sum {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :
    typeISecondCOppositeIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ =
      ∑ p : TypeISecondCIndex U V P Q Y hY,
        typeISecondCOppositeIndexCoefficient D hY B p * typeISecondCIndexPoint C D hY negative p ξ := by
  classical
  simp only [typeISecondCOppositeIntegrand, Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  unfold subfamilyOppositeRawGeometry mixedOppositeRawGeometry
  simp only [mul_sum]
  rw [← Equiv.sum_comp (typeISecondNegativeWindowEquiv P)]
  apply sum_congr rfl
  intro m hm
  rw [← Equiv.sum_comp (typeISecondNatWindowEquiv Q)]
  apply sum_congr rfl
  intro n hn
  simp only [typeISecondNegativeWindowEquiv_val, typeISecondNatWindowEquiv_val,
    typeISecondCHColumnInt, Int.natAbs_neg, Int.natAbs_natCast, natCoefficient, Int.toNat_natCast,
    typeISecondCBColumn, starRingEnd_apply, star_star]
  unfold mixedPhysicalGeometricSum
  rw [typeISecond_mixedPhysicalModuli_neg_m _ _ (frequencyWindow_pos m.property) (frequencyWindow_pos n.property)]
  simp only [mul_sum]
  symm
  apply typeISecond_sum_subtype_eq
  intro x
  simp only [typeISecondCOppositeIndexCoefficient, typeISecondCIndexPoint, typeISecondCIndexArgument,
    typeISecondPhysicalArgument_nat, star_mixedKloostermanSum, Complex.real_smul,
    mixedPhysicalArgument, Int.natAbs_neg, Int.natAbs_natCast, mixedRealModulus, Nat.cast_mul]
  rw [typeISecond_mixedKloosterman_comm x.val (-(m : ℤ)) (n : ℤ)]
  have hu : Real.sqrt (q.val.val.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast coprimePair_left_pos q)).ne'
  have huc : ((Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu
  push_cast
  field_simp [hu, huc] <;> ring

set_option maxHeartbeats 600000 in
theorem typeISecondCOppositeRawSource_eq_integral {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCOppositeRawSource D C P Q Y hY negative B =
      ∫ ξ : ℂ, typeISecondCOppositeIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ := by
  classical
  unfold typeISecondCOppositeRawSource
  simp_rw [typeISecondCIndexPoint_inverse hU hV hD hC hP hQ hY hscale negative, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun p _ ↦ (typeISecondCIndexPoint_integrable C D hY negative p).const_mul _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ (typeISecondCOppositeIntegrand_eq_sum hU hV D C P Q Y hY negative B ξ).symm

set_option maxHeartbeats 2600000 in
def typeISecondCOppositeFullSource {U V : ℝ} (D C P Q : ℝ) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli q.val.val.1 q.val.val.2 C,
      (B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
        mixedKloostermanSum c (n : ℤ) (-(m : ℤ))) *
          typeISecondCPrimitiveKernel D C ((unitRegularSign negative : ℤ) : ℝ) m c

set_option maxHeartbeats 600000 in
theorem typeISecondCOppositeFullSource_eq_raw {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCOppositeFullSource D C P Q negative B =
      typeISecondCOppositeRawSource D C P Q Y hY negative B := by
  classical
  unfold typeISecondCOppositeFullSource typeISecondCOppositeRawSource
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  have hqUV := dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV.le q.val
  have hh := typeISecondCPrimitive_complete (D := D) (ε := ((unitRegularSign negative : ℤ) : ℝ))
    (coprimePair_left_pos q) (coprimePair_right_pos q)
    (frequencyWindow_pos m.property) (frequencyWindow_pos n.property) (zero_lt_one.trans hU) hV hC hP hQ
    hY hqUV.1 hqUV.2 (frequencyWindow_bounds hP.le m.property) (frequencyWindow_bounds hQ.le n.property)
    hscale (fun c ↦ B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
      mixedKloostermanSum c (n : ℤ) (-(m : ℤ)))
  apply hh.trans
  symm
  apply typeISecond_sum_subtype_eq
  intro c
  rfl

end

end Erdos287.PairPrimeMoment
end
