import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBasic00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
theorem secondHWindow_frequencyWindow (j : ℕ) :
    secondHWindow j = DIMellin.frequencyWindow (secondHWindowScale j) := rfl

set_option maxHeartbeats 2600000 in
theorem secondHRounded_signed_sum {A : Type*} [AddCommMonoid A] (J : ℕ) (F : ℤ → A) :
    (∑ h ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd J)).erase 0, F h) =
      ∑ negative : Bool, ∑ j ∈ range (J + 1),
        ∑ m ∈ DIMellin.frequencyWindow (secondHWindowScale j), F (typeIFirstSignedFrequency negative m) := by
  rw [← finiteFrequencies_signed_sum]
  apply sum_congr rfl
  intro negative hnegative
  simpa only [secondHWindow_frequencyWindow] using
    secondHWindow_sum J (fun m => F (typeIFirstSignedFrequency negative m))

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedBudget
section
namespace Erdos287.PairPrimeMoment

noncomputable section

set_option maxHeartbeats 2600000 in
theorem secondHRoundIndex_budget_M26 {N Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 1 ≤ Y) (hYN : Y ≤ N ^ (10 : ℕ)) :
    ((secondHRoundIndex Y + 1 : ℕ) : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hl := Real.log_le_log (by linarith : 0 < Y) hYN
  rw [Real.log_pow] at hl
  norm_num at hl
  have hc : 1 + 2 * Real.log Y ≤ 100 * Real.log N := by
    linarith [one_le_log_of_M26_quarter_le hN]
  apply (secondHRoundIndex_log_bound hY).trans (hc.trans _)
  simpa only [pow_one] using regular_polylog_budget_M26 hN (J := 1) (by norm_num)

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.UnitRegularCarrier
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def unitRegularSign (negative : Bool) : ℤ := if negative then -1 else 1

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem schwartz_iteratedDeriv_integrable (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    Integrable (iteratedDeriv j (ψ : ℝ → ℂ)) := by
  induction j generalizing ψ with
  | zero => exact ψ.integrable
  | succ j ih =>
    rw [iteratedDeriv_succ']
    change Integrable (iteratedDeriv j (SchwartzMap.derivCLM ℝ ℂ ψ : ℝ → ℂ))
    exact ih _

set_option maxHeartbeats 2600000 in
theorem schwartz_fourier_weighted_bound (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) (t : ℝ) :
    |t| ^ j * ‖𝓕 ψ t‖ ≤ ∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖ := by
  have hphase : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hder : (2 * Real.pi * |t|) ^ j * ‖𝓕 ψ t‖ = ‖𝓕 (iteratedDeriv j (ψ : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv (ψ.smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n hn ↦ schwartz_iteratedDeriv_integrable ψ n) (by simp), norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc, SchwartzMap.fourier_coe]
  calc
    _ ≤ (2 * Real.pi * |t|) ^ j * ‖𝓕 ψ t‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      nlinarith only [hphase, abs_nonneg t]
    _ = _ := hder
    _ ≤ _ := Real.norm_fourier_le_integral_norm _ _

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Profile
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
def typeIFirstFourierProfile (r : ℕ) (τ a u : ℝ) : ℂ :=
  DICutoff.schwartzPhi r (u / 2 + 2) * 𝓕 (twistedSchwartzPhi r τ) (a * Real.exp u)

set_option maxHeartbeats 2600000 in
theorem typeIFirstFourierProfile_contDiff (r : ℕ) (τ a : ℝ) :
    ContDiff ℝ ∞ (typeIFirstFourierProfile r τ a) :=
  (((DICutoff.schwartzPhi r).smooth ⊤).comp ((contDiff_id.div_const 2).add contDiff_const)).mul
    (((𝓕 (twistedSchwartzPhi r τ)).smooth ⊤).comp (contDiff_const.mul Real.contDiff_exp))

set_option maxHeartbeats 2600000 in
theorem typeIFirstFourierProfile_support (r : ℕ) (τ a : ℝ) :
    Function.support (typeIFirstFourierProfile r τ a) ⊆ Icc (-3 : ℝ) 6 := by
  intro u hu
  have hp : DICutoff.phi r (u / 2 + 2) ≠ 0 := by
    intro hz
    exact hu (by simp only [typeIFirstFourierProfile, DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero, zero_mul])
  have hh := DICutoff.support_phi_subset r hp
  exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

set_option maxHeartbeats 2600000 in
theorem typeIFirstFourierProfile_hasCompactSupport (r : ℕ) (τ a : ℝ) :
    HasCompactSupport (typeIFirstFourierProfile r τ a) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (typeIFirstFourierProfile_support r τ a)

set_option maxHeartbeats 2600000 in
def typeIFirstFourierSchwartz (r : ℕ) (τ a : ℝ) : 𝓢(ℝ, ℂ) :=
  (typeIFirstFourierProfile_hasCompactSupport r τ a).toSchwartzMap (typeIFirstFourierProfile_contDiff r τ a)

set_option maxHeartbeats 2600000 in
@[simp] theorem typeIFirstFourierSchwartz_apply (r : ℕ) (τ a u : ℝ) :
    typeIFirstFourierSchwartz r τ a u = typeIFirstFourierProfile r τ a u := rfl

set_option maxHeartbeats 2600000 in
def typeIFirstMellinDensity (r : ℕ) (τ a t : ℝ) : ℂ := 𝓕 (typeIFirstFourierSchwartz r τ a) t

set_option maxHeartbeats 2600000 in
theorem typeIFirstMellinDensity_integrable (r : ℕ) (τ a : ℝ) :
    Integrable (typeIFirstMellinDensity r τ a) := (𝓕 (typeIFirstFourierSchwartz r τ a)).integrable

set_option maxHeartbeats 2600000 in
theorem typeIFirstFourierSchwartz_inversion (r : ℕ) (τ a u : ℝ) :
    typeIFirstFourierProfile r τ a u =
      ∫ t : ℝ, Complex.exp (((2 * Real.pi * (t * u) : ℝ) : ℂ) * Complex.I) * typeIFirstMellinDensity r τ a t := by
  have h := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) (typeIFirstFourierSchwartz r τ a)) u
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa only [RCLike.inner_apply, conj_trivial, smul_eq_mul, typeIFirstMellinDensity,
    typeIFirstFourierSchwartz_apply, mul_assoc, mul_comm, mul_left_comm] using h.symm

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Derivatives
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory Finset

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
theorem real_iteratedDeriv_product_bound {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (u : ℝ)
    (hfn : ∀ i ≤ 10, ‖iteratedDeriv i f u‖ ≤ C) (hgn : ∀ i ≤ 10, ‖iteratedDeriv i g u‖ ≤ D)
    {j : ℕ} (hj : j ≤ 10) : ‖iteratedDeriv j (fun x ↦ f x * g x) u‖ ≤ 1024 * C * D := by
  change ‖iteratedDeriv j (f * g) u‖ ≤ _
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * C * D := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfn i (hij.trans hj)) (Nat.cast_nonneg _))
        (hgn (j - i) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = (2 : ℝ) ^ j * C * D := by
      rw [← sum_mul, ← sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hj) hC) hD

set_option maxHeartbeats 2600000 in
theorem typeIFirstMellinWindow_derivative_fixed {j : ℕ} (hj : j ≤ 10) (u : ℝ) :
    ‖iteratedDeriv j (fun x : ℝ ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2)) u‖ ≤ fixedSourceConstant := by
  let P : ℝ → ℂ := fun x ↦ DICutoff.schwartzPhi DICutoff.order (x + 2)
  have hP : ContDiff ℝ j P := (((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp
    (contDiff_id.add contDiff_const)).of_le (by simp)
  have he : (fun x : ℝ ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2)) =
      fun x ↦ P ((1 / 2 : ℝ) * x) := by
    funext x
    dsimp [P]
    congr 1
    ring
  rw [he, iteratedDeriv_comp_const_smul hP (1 / 2 : ℝ)]
  simp only [P, iteratedDeriv_comp_add_const, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hd := DICutoff.schwartzPhi_derivative_bound DICutoff.order j
    (hj.trans (by norm_num [DICutoff.order])) ((1 / 2 : ℝ) * u + 2)
  calc
    _ ≤ (1 / 2 : ℝ) ^ j * (16 * (DICutoff.order + 1 : ℝ)) ^ j :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (16 * (DICutoff.order + 1 : ℝ)) ^ j :=
      mul_le_of_le_one_left (by positivity) (show (1 / 2 : ℝ) ^ j ≤ 1 from
        pow_le_one₀ (by norm_num) (by norm_num))
    _ ≤ (16 * (DICutoff.order + 1 : ℝ)) ^ (10 : ℕ) :=
      pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj
    _ ≤ fixedSourceConstant := by norm_num [DICutoff.order, fixedSourceConstant]

set_option maxHeartbeats 2600000 in
theorem typeIFirstFourierProfile_derivative_zero (r j : ℕ) (τ a : ℝ) {u : ℝ} (hu : u ∉ Icc (-3 : ℝ) 6) :
    iteratedDeriv j (typeIFirstFourierProfile r τ a) u = 0 := by
  have ht : tsupport (typeIFirstFourierProfile r τ a) ⊆ Icc (-3 : ℝ) 6 :=
    closure_minimal (typeIFirstFourierProfile_support r τ a) isClosed_Icc
  have hn : u ∉ tsupport (typeIFirstFourierProfile r τ a) := fun hh ↦ hu (ht hh)
  have hz : iteratedFDeriv ℝ j (typeIFirstFourierProfile r τ a) u = 0 :=
    Function.notMem_support.mp (fun h ↦ hn (support_iteratedFDeriv_subset j h))
  rw [iteratedDeriv_eq_iteratedFDeriv, hz]
  rfl

set_option maxHeartbeats 2600000 in
theorem typeIFirstFourierProfile_derivative_fixed (τ a u : ℝ) {j : ℕ} (hj : j ≤ 10) :
    ‖iteratedDeriv j (typeIFirstFourierProfile DICutoff.order τ a) u‖ ≤
      fixedSourceConstant ^ 5 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
  have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  by_cases hu : u ∈ Icc (-3 : ℝ) 6
  · have hw : ContDiff ℝ ∞ (fun x : ℝ ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2)) :=
      ((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp ((contDiff_id.div_const 2).add contDiff_const)
    have hf : ContDiff ℝ ∞ (fun x : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp x)) :=
      ((𝓕 (twistedSchwartzPhi DICutoff.order τ)).smooth ⊤).comp (contDiff_const.mul Real.contDiff_exp)
    apply (real_iteratedDeriv_product_bound hw hf hC0 (by positivity) u
      (fun i hi ↦ typeIFirstMellinWindow_derivative_fixed hi u)
      (fun i hi ↦ twistedPhiFourier_log_scale_fixed τ hi (by linarith only [hu.1])) hj).trans
    have h1024 : (1024 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
    calc
      _ = 1024 * (fixedSourceConstant *
          (fixedSourceConstant ^ 3 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2)) := by ring
      _ ≤ fixedSourceConstant * (fixedSourceConstant *
          (fixedSourceConstant ^ 3 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2)) :=
        mul_le_mul_of_nonneg_right h1024 (by positivity)
      _ = _ := by ring
  · rw [typeIFirstFourierProfile_derivative_zero DICutoff.order j τ a hu, norm_zero]
    positivity

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Budget
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem typeIFirstFourierSchwartz_derivative_l1_fixed (τ a : ℝ) {j : ℕ} (hj : j ≤ 10) :
    (∫ u : ℝ, ‖iteratedDeriv j (typeIFirstFourierSchwartz DICutoff.order τ a : ℝ → ℂ) u‖) ≤
      fixedSourceConstant ^ 6 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
  have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  have hz : ∀ u : ℝ, u ∉ Icc (-3 : ℝ) 6 →
      ‖iteratedDeriv j (typeIFirstFourierSchwartz DICutoff.order τ a : ℝ → ℂ) u‖ = 0 := by
    intro u hu
    change ‖iteratedDeriv j (typeIFirstFourierProfile DICutoff.order τ a) u‖ = 0
    rw [typeIFirstFourierProfile_derivative_zero DICutoff.order j τ a hu, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Icc (-3 : ℝ) 6, fixedSourceConstant ^ 5 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
      apply setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro u hu
      exact typeIFirstFourierProfile_derivative_fixed τ a u hj
    _ = 9 * (fixedSourceConstant ^ 5 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) := by norm_num
    _ ≤ fixedSourceConstant * (fixedSourceConstant ^ 5 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num [fixedSourceConstant] : (9 : ℝ) ≤ fixedSourceConstant) (by positivity)
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Unit
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem reciprocalPhase_mul_unit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (w : ℤ) (n : ZMod q) :
    Kloosterman.reciprocalPhase q w ((u : ZMod q) * n) =
      Kloosterman.reciprocalPhase q
        (((w : ZMod q) * (u : ZMod q)⁻¹).val : ℤ) n := by
  classical
  by_cases hn : IsUnit n
  · rcases hn with ⟨t, rfl⟩
    have hut : IsUnit ((u : ZMod q) * (t : ZMod q)) := u.isUnit.mul t.isUnit
    have hi : ((u : ZMod q) * (t : ZMod q))⁻¹ =
        (↑t⁻¹ : ZMod q) * (↑u⁻¹ : ZMod q) := by
      rw [← Units.val_mul, ZMod.inv_coe_unit, mul_inv_rev, Units.val_mul]
    simp only [Kloosterman.reciprocalPhase, ite_eq_left hut, ite_eq_left t.isUnit,
      Int.cast_natCast, ZMod.natCast_zmod_val, hi, ZMod.inv_coe_unit]
    congr 1
    ring
  · have hun : ¬ IsUnit ((u : ZMod q) * n) := by
      intro h
      exact hn (isUnit_of_mul_isUnit_right h)
    simp only [Kloosterman.reciprocalPhase, ite_eq_right hn, ite_eq_right hun]

set_option maxHeartbeats 2600000 in
def typeISecondNativeKernel (c v : ℕ+) (u : ℕ) (w n : ℤ) : ℂ :=
  Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) w
    ((u : ZMod (DIPoisson.cellModulus v c)) * (n : ZMod (DIPoisson.cellModulus v c)))

set_option maxHeartbeats 2600000 in
theorem typeISecondNativeKernel_unit (c v : ℕ+) (u : ℕ)
    (hu : u.Coprime (DIPoisson.cellModulus v c)) (w n : ℤ) :
    typeISecondNativeKernel c v u w n =
      Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c)
        (((w : ZMod (DIPoisson.cellModulus v c)) *
          (u : ZMod (DIPoisson.cellModulus v c))⁻¹).val : ℤ)
        (n : ZMod (DIPoisson.cellModulus v c)) := by
  simpa only [typeISecondNativeKernel, ZMod.coe_unitOfCoprime] using
    reciprocalPhase_mul_unit (ZMod.unitOfCoprime u hu) w
      (n : ZMod (DIPoisson.cellModulus v c))

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Source
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def typeISecondCellCount (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (w : ℤ) : ℂ :=
  if (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
    g ((c : ℝ) / C) * ∑' n : ℤ, typeISecondNativeKernel c v u w n * ψ ((n : ℝ) / D)
  else 0

set_option maxHeartbeats 2600000 in
theorem typeISecondCellCount_eq (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (w : ℤ) :
    typeISecondCellCount ψ g D C u v c w = DIPoisson.cellCount ψ g D C u v c w := by
  classical
  by_cases hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c)
  · simp only [typeISecondCellCount, DIPoisson.cellCount, ite_eq_left hu]
    congr 1
    apply tsum_congr
    intro n
    rw [typeISecondNativeKernel_unit c v u hu]
    simp only [Kloosterman.reciprocalPhase, Int.cast_natCast, ZMod.natCast_zmod_val,
      ite_mul, zero_mul]

  · simp only [typeISecondCellCount, DIPoisson.cellCount, ite_eq_right hu]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Mixed
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def typeISecondMixedModulus (u v c : ℕ+)
    (hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c)) :
    MaassPoincare.MixedModulus u v :=
  ⟨c, Nat.mul_pos v.pos c.pos, Int.isCoprime_iff_nat_coprime.mpr (by
    simpa only [Int.natAbs_natCast, DIPoisson.cellModulus, PNat.mul_coe] using hu)⟩

set_option maxHeartbeats 2600000 in
theorem typeISecondMixedKloosterman_eq (u v c : ℕ+)
    (hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c)) (w h : ℤ) :
    MaassPoincare.mixedKloostermanSum (typeISecondMixedModulus u v c hu) w h =
      Kloosterman.sum (DIPoisson.cellModulus v c)
        (h : ZMod (DIPoisson.cellModulus v c))
        ((w : ZMod (DIPoisson.cellModulus v c)) *
          (u : ZMod (DIPoisson.cellModulus v c))⁻¹) := by
  unfold MaassPoincare.mixedKloostermanSum
  rw [MaassPoincare.kloostermanSum_eq_project]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ← ZMod.inv_coe_unit, ZMod.coe_unitOfIsCoprime]
  rfl

set_option maxHeartbeats 2600000 in
def typeISecondMixedFrequency (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (w h : ℤ) : ℂ :=
  if hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
    g ((c : ℝ) / C) * ((D / (DIPoisson.cellModulus v c : ℝ)) •
      ((𝓕 ψ) ((D / (DIPoisson.cellModulus v c : ℝ)) * h) *
        MaassPoincare.mixedKloostermanSum (typeISecondMixedModulus u v c hu) w h))
  else 0

set_option maxHeartbeats 2600000 in
theorem typeISecondMixedFrequency_eq (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (u v c : ℕ+) (w h : ℤ) :
    typeISecondMixedFrequency ψ g D C u v c w h = DIPoisson.cellFrequency ψ g D C u v c w h := by
  classical
  unfold typeISecondMixedFrequency DIPoisson.cellFrequency
  split_ifs with hu
  · rw [typeISecondMixedKloosterman_eq]
  · rfl

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Native
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem typeISecondNativeKernel_eq_zero (c v : ℕ+) (u : ℕ)
    (hu : ¬u.Coprime (DIPoisson.cellModulus v c)) (w n : ℤ) :
    typeISecondNativeKernel c v u w n = 0 := by
  have hn : ¬IsUnit ((u : ZMod (DIPoisson.cellModulus v c)) *
      (n : ZMod (DIPoisson.cellModulus v c))) := by
    intro h
    exact hu ((ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left h))
  exact ite_eq_right hn

set_option maxHeartbeats 2600000 in
theorem typeISecondCellCount_eq_unmasked (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (w : ℤ) :
    typeISecondCellCount ψ g D C u v c w =
      g ((c : ℝ) / C) * ∑' n : ℤ, typeISecondNativeKernel c v u w n * ψ ((n : ℝ) / D) := by
  classical
  unfold typeISecondCellCount
  split_ifs with hu
  · rfl
  · simp only [typeISecondNativeKernel_eq_zero c v u hu, zero_mul, tsum_zero, mul_zero]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativePhysicalBlock
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped Classical SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def sharedShortPhysicalBlock (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+)
    (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℂ :=
  ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, B u v w *
    ∑ c ∈ Cs, g ((c : ℝ) / C) *
      ∑' r : ℤ, typeISecondNativeKernel c v u w r * ψ ((r : ℝ) / D)

set_option maxHeartbeats 2600000 in
theorem sharedShortPhysicalBlock_eq_blockCount (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+)
    (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    sharedShortPhysicalBlock ψ g D C U V W Cs B = DIPoisson.blockCount ψ g D C U V W Cs B := by
  unfold sharedShortPhysicalBlock DIPoisson.blockCount DIPoisson.blockCells
  simp only [sum_product]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  rw [mul_sum]
  apply sum_congr rfl
  intro c hc
  rw [← typeISecondCellCount_eq_unmasked, typeISecondCellCount_eq]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Bound.Averaged
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe DIBilinear DIAverage DIMellin

set_option maxHeartbeats 2600000 in
theorem typeISecondDI_divisor_le_M26 {N U V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hlevel : 4 * (U * V) ≤ N ^ (3 : ℕ))
    (l : ℕ+) (hl : (l : ℝ) ≤ 4 * (U * V)) :
    ((l : ℕ).divisors.card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  simpa only [pow_one] using divisor_pow_le_tiny_rpow_M26 hN l.pos (hl.trans hlevel)
    (show 1 ≤ sieveDimension from sieveDimension_pos)

end

end Erdos287.PairPrimeMoment
end
