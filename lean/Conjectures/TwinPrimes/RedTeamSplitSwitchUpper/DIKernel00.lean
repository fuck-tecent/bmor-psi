import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBasic00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBilin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Arithmetic
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
def secondHWindowEnd (j : ℕ) : ℕ := 3 * 2 ^ j - 1

set_option maxHeartbeats 2600000 in
def secondHWindowScale (j : ℕ) : ℝ := (secondHWindowEnd j : ℝ) / 2

set_option maxHeartbeats 2600000 in
def secondHWindow (j : ℕ) : Finset ℕ := DIBilinear.naturalDyadicWindow (secondHWindowScale j)

set_option maxHeartbeats 2600000 in
theorem secondHWindowEnd_ge_two (j : ℕ) : 2 ≤ secondHWindowEnd j := by
  have hp : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  unfold secondHWindowEnd
  omega

set_option maxHeartbeats 2600000 in
theorem secondHWindowEnd_succ (j : ℕ) :
    secondHWindowEnd (j + 1) = 2 * secondHWindowEnd j + 1 := by
  have hp : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  simp only [secondHWindowEnd, pow_succ]
  omega

set_option maxHeartbeats 2600000 in
theorem secondHWindowScale_one_le (j : ℕ) : 1 ≤ secondHWindowScale j := by
  have h : (2 : ℝ) ≤ secondHWindowEnd j := by exact_mod_cast secondHWindowEnd_ge_two j
  unfold secondHWindowScale
  linarith

set_option maxHeartbeats 2600000 in
theorem secondHWindow_mem (j n : ℕ) :
    n ∈ secondHWindow j ↔ 1 ≤ n ∧ n ≤ secondHWindowEnd j ∧ secondHWindowEnd j ≤ 2 * n := by
  unfold secondHWindow DIBilinear.naturalDyadicWindow secondHWindowScale
  rw [show 2 * ((secondHWindowEnd j : ℝ) / 2) = (secondHWindowEnd j : ℝ) by ring,
    Nat.floor_natCast]
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hn, htop⟩, hlow⟩
    refine ⟨hn, htop, ?_⟩
    have hh : (secondHWindowEnd j : ℝ) ≤ 2 * (n : ℝ) := by linarith
    exact_mod_cast hh
  · rintro ⟨hn, htop, hlow⟩
    refine ⟨⟨hn, htop⟩, ?_⟩
    have hh : (secondHWindowEnd j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hlow
    linarith

set_option maxHeartbeats 2600000 in
theorem secondHWindow_zero : secondHWindow 0 = Icc 1 2 := by
  ext n
  rw [secondHWindow_mem]
  norm_num [secondHWindowEnd]
  omega

set_option maxHeartbeats 2600000 in
theorem secondHWindow_succ (j : ℕ) :
    secondHWindow (j + 1) = Icc (secondHWindowEnd j + 1) (secondHWindowEnd (j + 1)) := by
  ext n
  rw [secondHWindow_mem]
  simp only [mem_Icc, secondHWindowEnd_succ]
  have h := secondHWindowEnd_ge_two j
  omega

set_option maxHeartbeats 2600000 in
theorem secondHWindow_sum {A : Type*} [AddCommMonoid A] (J : ℕ) (f : ℕ → A) :
    (∑ n ∈ Icc 1 (secondHWindowEnd J), f n) =
      ∑ j ∈ range (J + 1), ∑ n ∈ secondHWindow j, f n := by
  classical
  induction J with
  | zero => simp [secondHWindow_zero, secondHWindowEnd]
  | succ J ih =>
    have he : Icc 1 (secondHWindowEnd (J + 1)) =
        Icc 1 (secondHWindowEnd J) ∪
          Icc (secondHWindowEnd J + 1) (secondHWindowEnd (J + 1)) := by
      ext n
      simp only [mem_union, mem_Icc, secondHWindowEnd_succ]
      have h := secondHWindowEnd_ge_two J
      omega
    have hd : Disjoint (Icc 1 (secondHWindowEnd J))
        (Icc (secondHWindowEnd J + 1) (secondHWindowEnd (J + 1))) := by
      apply disjoint_left.mpr
      intro n hn hm
      have h₁ := (mem_Icc.mp hn).2
      have h₂ := (mem_Icc.mp hm).1
      omega
    rw [he, sum_union hd, ih]
    conv_rhs => rw [sum_range_succ]
    rw [secondHWindow_succ]

set_option maxHeartbeats 2600000 in
def secondHRoundIndex (Y : ℝ) : ℕ := Nat.log 2 ⌊Y⌋₊

set_option maxHeartbeats 2600000 in
def secondHRoundHeight (Y : ℝ) : ℕ := secondHWindowEnd (secondHRoundIndex Y)

set_option maxHeartbeats 2600000 in
theorem secondHRoundHeight_bounds {Y : ℝ} (hY : 1 ≤ Y) :
    Y ≤ (secondHRoundHeight Y : ℝ) ∧ (secondHRoundHeight Y : ℝ) ≤ 3 * Y := by
  let n := ⌊Y⌋₊
  have hn : 0 < n := by
    have hh : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using hY)
    omega
  have hb := (Nat.log_eq_iff (Or.inr ⟨(by decide : 1 < (2 : ℕ)), hn.ne'⟩)).mp
    (rfl : Nat.log 2 n = Nat.log 2 n)
  have hp : 0 < (2 : ℕ) ^ Nat.log 2 n := pow_pos (by decide) _
  have hlo : n + 1 ≤ secondHWindowEnd (Nat.log 2 n) := by
    rw [pow_succ] at hb
    unfold secondHWindowEnd
    omega
  have hhi : secondHWindowEnd (Nat.log 2 n) ≤ 3 * n := by
    unfold secondHWindowEnd
    omega
  have hf : (n : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hf' : Y < (n : ℝ) + 1 := Nat.lt_floor_add_one Y
  constructor
  · apply hf'.le.trans
    change (n : ℝ) + 1 ≤ (secondHWindowEnd (Nat.log 2 n) : ℝ)
    exact_mod_cast hlo
  · change (secondHWindowEnd (Nat.log 2 n) : ℝ) ≤ 3 * Y
    have hh : (secondHWindowEnd (Nat.log 2 n) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hhi
    linarith

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Counting
section
namespace Erdos287.PairPrimeMoment

noncomputable section

set_option maxHeartbeats 2600000 in
theorem secondHRoundIndex_log_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ((secondHRoundIndex Y + 1 : ℕ) : ℝ) ≤ 1 + 2 * Real.log Y := by
  have hn : ⌊Y⌋₊ ≠ 0 := by
    have hh : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hY)
    omega
  have hp : (2 : ℝ) ^ secondHRoundIndex Y ≤ Y := by
    apply le_trans _ (Nat.floor_le (by linarith : 0 ≤ Y))
    exact_mod_cast Nat.pow_log_le_self 2 hn
  have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hp
  rw [Real.log_pow] at hl
  have hl₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh
    linarith
  have hm := mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (secondHRoundIndex Y) :
    (0 : ℝ) ≤ secondHRoundIndex Y)
  rw [Nat.cast_add, Nat.cast_one]
  linarith

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.FactorFibres
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 2600000 in
theorem norm_sum_sq_le_card_energy {ι : Type*} (S : Finset ι) (F : ι → ℂ) :
    ‖∑ i ∈ S, F i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖F i‖ ^ 2 := by
  have hn := norm_sum_le S F
  have hc := sum_mul_sq_le_sq_mul_sq (s := S) (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖F i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Phase
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set

open scoped ContDiff

set_option maxHeartbeats 2600000 in
def physicalLogPhase (τ x : ℝ) : ℂ := Complex.exp (Complex.I * τ * (Real.log x : ℂ))

set_option maxHeartbeats 2600000 in
theorem physicalLogPhase_norm (τ x : ℝ) : ‖physicalLogPhase τ x‖ = 1 := by
  rw [physicalLogPhase, Complex.norm_exp]
  simp [Complex.mul_re]

set_option maxHeartbeats 2600000 in
theorem physicalLogPhase_contDiffAt (τ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (physicalLogPhase τ) x := by
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (Real.log y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.mpr hx)
  exact Complex.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul hl)

set_option maxHeartbeats 2600000 in
theorem physicalLogPhase_hasDerivAt (τ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (physicalLogPhase τ) (Complex.I * τ * (x : ℂ)⁻¹ * physicalLogPhase τ x) x := by
  have hd := (((Real.hasDerivAt_log hx).ofReal_comp).const_mul (Complex.I * (τ : ℂ))).cexp
  unfold physicalLogPhase
  simpa only [Complex.ofReal_inv, mul_assoc, mul_left_comm, mul_comm] using hd

set_option maxHeartbeats 2600000 in
def logPhaseDerivativeCoefficient (τ : ℝ) (n : ℕ) : ℂ :=
  ∏ j ∈ range n, (Complex.I * τ - (j : ℂ))

set_option maxHeartbeats 2600000 in
theorem physicalLogPhase_iteratedDeriv (τ : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (physicalLogPhase τ) x =
      logPhaseDerivativeCoefficient τ n * (x : ℂ) ^ (-(n : ℤ)) * physicalLogPhase τ x := by
  induction n generalizing x with
  | zero => simp [logPhaseDerivativeCoefficient]
  | succ n ih =>
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have he : iteratedDeriv n (physicalLogPhase τ) =ᶠ[nhds x]
        (fun y : ℝ ↦ logPhaseDerivativeCoefficient τ n * (y : ℂ) ^ (-(n : ℤ)) * physicalLogPhase τ y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    have hp := ((hasDerivAt_zpow (-(n : ℤ)) (x : ℂ) (Or.inl hxC)).comp_ofReal).const_mul
      (logPhaseDerivativeCoefficient τ n)
    have hd := hp.mul (physicalLogPhase_hasDerivAt τ hx.ne')
    change HasDerivAt (fun y : ℝ ↦ logPhaseDerivativeCoefficient τ n *
      (y : ℂ) ^ (-(n : ℤ)) * physicalLogPhase τ y) _ x at hd
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv]
    have hz : (x : ℂ) ^ (-(n : ℤ)) * (x : ℂ)⁻¹ = (x : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hxC]
      congr 1
      omega
    have hz' : (x : ℂ) ^ (-(n : ℤ) - 1) = (x : ℂ) ^ (-(n : ℤ)) * (x : ℂ)⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ hxC]
      congr 1
    rw [hz']
    simp only [logPhaseDerivativeCoefficient, prod_range_succ, Int.cast_neg, Int.cast_natCast]
    rw [← hz]
    ring

set_option maxHeartbeats 2600000 in
theorem physicalLogPhase_derivative_bound (τ : ℝ) {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x)
    (n : ℕ) (hn : n ≤ 12) :
    ‖iteratedDeriv n (physicalLogPhase τ) x‖ ≤ (24 * (1 + |τ|)) ^ n := by
  have hx0 : 0 < x := by linarith
  have hxC : ‖(x : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact (inv_le_comm₀ hx0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have hcoef : ‖logPhaseDerivativeCoefficient τ n‖ ≤ (12 * (1 + |τ|)) ^ n := by
    rw [logPhaseDerivativeCoefficient, norm_prod]
    calc
      _ ≤ ∏ _j ∈ range n, (12 * (1 + |τ|)) := by
        apply prod_le_prod₀ (fun j hj ↦ norm_nonneg _)
        intro j hj
        have hjn := mem_range.mp hj
        have hτ : ‖Complex.I * (τ : ℂ)‖ = |τ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hh := norm_sub_le (Complex.I * (τ : ℂ)) (j : ℂ)
        rw [hτ, Complex.norm_natCast] at hh
        have hjR : (j : ℝ) ≤ 12 := by exact_mod_cast (show j ≤ 12 by omega)
        nlinarith [abs_nonneg τ]
      _ = _ := by simp
  rw [physicalLogPhase_iteratedDeriv τ n hx0, norm_mul, norm_mul, physicalLogPhase_norm,
    mul_one, zpow_neg, zpow_natCast, norm_inv, norm_pow]
  calc
    _ ≤ (12 * (1 + |τ|)) ^ n * (2 : ℝ) ^ n := by
      apply mul_le_mul hcoef
      · simpa only [norm_inv, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hxC n
      · positivity
      · positivity
    _ = _ := by rw [← mul_pow]; congr 1; ring

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.SchwartzEuler
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory

open scoped SchwartzMap FourierTransform ContDiff LineDeriv

set_option maxHeartbeats 2600000 in
def schwartzCoordMul (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) f

set_option maxHeartbeats 2600000 in
theorem schwartzCoordMul_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzCoordMul f x = (x : ℂ) * f x := by
  have ht : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [schwartzCoordMul, SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]

set_option maxHeartbeats 2600000 in
def schwartzEuler (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  -(SchwartzMap.derivCLM ℂ ℂ (schwartzCoordMul f))

set_option maxHeartbeats 2600000 in
theorem schwartz_lineDeriv_one (f : 𝓢(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} f = SchwartzMap.derivCLM ℂ ℂ f := by
  ext x
  rfl

set_option maxHeartbeats 2600000 in
theorem schwartz_real_coord (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ inner ℝ x (1 : ℝ)) f = schwartzCoordMul f := by
  have ht : (fun x : ℝ ↦ inner ℝ x (1 : ℝ)).HasTemperateGrowth := by fun_prop
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  simp only [schwartzCoordMul_apply, Real.inner_apply, mul_one, Complex.real_smul]

set_option maxHeartbeats 2600000 in
theorem schwartz_fourier_deriv (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    deriv (⇑(𝓕 f : 𝓢(ℝ, ℂ))) t = -(2 * Real.pi * Complex.I) * 𝓕 (schwartzCoordMul f) t := by
  have hh := SchwartzMap.lineDerivOp_fourier_eq f (1 : ℝ)
  rw [schwartz_lineDeriv_one, schwartz_real_coord] at hh
  have hp := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g t) hh
  simpa only [SchwartzMap.derivCLM_apply, FourierTransform.fourier_smul, smul_apply, smul_eq_mul] using hp

set_option maxHeartbeats 2600000 in
theorem schwartz_fourier_derivative (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    𝓕 (SchwartzMap.derivCLM ℂ ℂ f) t =
      (2 * Real.pi * Complex.I) * (t : ℂ) * 𝓕 f t := by
  have hh := SchwartzMap.fourier_lineDerivOp_eq f (1 : ℝ)
  rw [schwartz_lineDeriv_one, schwartz_real_coord] at hh
  have hp := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g t) hh
  simpa only [SchwartzMap.smul_apply, schwartzCoordMul_apply, smul_eq_mul, mul_assoc] using hp

set_option maxHeartbeats 2600000 in
theorem schwartzEuler_fourier (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    𝓕 (schwartzEuler f) t = (t : ℂ) * deriv (⇑(𝓕 f : 𝓢(ℝ, ℂ))) t := by
  rw [schwartzEuler, FourierTransform.fourier_neg, neg_apply, schwartz_fourier_derivative,
    schwartz_fourier_deriv]
  ring

set_option maxHeartbeats 2600000 in
theorem schwartzEuler_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzEuler f x = -(f x + (x : ℂ) * deriv f x) := by
  have he : (schwartzCoordMul f : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * f y :=
    funext (schwartzCoordMul_apply f)
  have hd := ((hasDerivAt_id x).ofReal_comp).mul (f.hasDerivAt x)
  change HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x at hd
  rw [schwartzEuler, neg_apply, SchwartzMap.derivCLM_apply, he, hd.deriv, one_mul]

set_option maxHeartbeats 2600000 in
theorem schwartzEuler_log_fourier (f : 𝓢(ℝ, ℂ)) (a : ℝ) (j : ℕ) (u : ℝ) :
    iteratedDeriv j (fun v : ℝ ↦ 𝓕 f (a * Real.exp v)) u =
      𝓕 ((schwartzEuler^[j]) f) (a * Real.exp u) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd := ((𝓕 ((schwartzEuler^[j]) f) : 𝓢(ℝ, ℂ)).hasDerivAt (a * Real.exp u)).scomp u
      ((Real.hasDerivAt_exp u).const_mul a)
    simp only [Function.comp_def] at hd
    rw [hd.deriv, Function.iterate_succ_apply', schwartzEuler_fourier]
    simp only [smul_eq_mul, Complex.real_smul, mul_comm]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.EulerPhysicalBounds
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
theorem schwartzEuler_iteratedDeriv (f : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (schwartzEuler f : ℝ → ℂ) x =
      -(((n + 1 : ℕ) : ℂ) * iteratedDeriv n (f : ℝ → ℂ) x +
        (x : ℂ) * iteratedDeriv (n + 1) (f : ℝ → ℂ) x) := by
  induction n generalizing x with
  | zero => simpa only [iteratedDeriv_zero, Nat.cast_one, one_mul, zero_add,
      iteratedDeriv_one] using schwartzEuler_apply f x
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hD (j : ℕ) : HasDerivAt (iteratedDeriv j (f : ℝ → ℂ))
        (iteratedDeriv (j + 1) (f : ℝ → ℂ) x) x := by
      simpa only [iteratedDeriv_succ] using
        (((f.smooth ⊤).differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)) x).hasDerivAt
    have hd := (((hD n).const_mul ((n + 1 : ℕ) : ℂ)).add
      (((hasDerivAt_id x).ofReal_comp).mul (hD (n + 1)))).neg
    change HasDerivAt (fun y : ℝ ↦ -(((n + 1 : ℕ) : ℂ) * iteratedDeriv n (f : ℝ → ℂ) y +
      (y : ℂ) * iteratedDeriv (n + 1) (f : ℝ → ℂ) y)) _ x at hd
    rw [hd.deriv]
    simp only [id_eq]
    push_cast
    ring

set_option maxHeartbeats 2600000 in
theorem schwartzEuler_tsupport_subset (f : 𝓢(ℝ, ℂ)) :
    tsupport (schwartzEuler f : ℝ → ℂ) ⊆ tsupport (f : ℝ → ℂ) := by
  have hD : tsupport (schwartzEuler f : ℝ → ℂ) ⊆ tsupport (schwartzCoordMul f : ℝ → ℂ) := by
    change tsupport (-deriv (schwartzCoordMul f : ℝ → ℂ)) ⊆ _
    rw [tsupport_neg]
    exact tsupport_deriv_subset
  apply hD.trans
  rw [show (schwartzCoordMul f : ℝ → ℂ) = fun x : ℝ ↦ (x : ℂ) * f x from
    funext (schwartzCoordMul_apply f)]
  exact tsupport_mul_subset_right

set_option maxHeartbeats 2600000 in
theorem schwartzEuler_iterate_tsupport (f : 𝓢(ℝ, ℂ)) (j : ℕ) :
    tsupport ((schwartzEuler^[j]) f : ℝ → ℂ) ⊆ tsupport (f : ℝ → ℂ) := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (schwartzEuler_tsupport_subset _).trans ih

set_option maxHeartbeats 2600000 in
theorem schwartzEuler_iterate_derivative_bound (f : 𝓢(ℝ, ℂ)) {K : ℝ} (hK : 1 ≤ K)
    (R : ℕ) (x : ℝ) (hx : |x| ≤ 5)
    (hf : ∀ n ≤ R, ‖iteratedDeriv n (f : ℝ → ℂ) x‖ ≤ K ^ n)
    (j n : ℕ) (hjn : n + j ≤ R) :
    ‖iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤
      ((n + j + 6 : ℕ) : ℝ) ^ j * K ^ (n + j) := by
  induction j generalizing n with
  | zero => simpa only [Function.iterate_zero_apply, Nat.add_zero, pow_zero, one_mul] using hf n hjn
  | succ j ih =>
    have hB : (0 : ℝ) ≤ ((n + j + 7 : ℕ) : ℝ) := Nat.cast_nonneg _
    let T : ℝ := ((n + j + 7 : ℕ) : ℝ) ^ j * K ^ (n + j + 1)
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have h₁ : ‖iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤ T := by
      apply (ih n (by omega)).trans
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show n + j + 6 ≤ n + j + 7 by omega)) j)
        (pow_le_pow_right₀ hK (by omega)) (by positivity) (pow_nonneg hB _)
    have h₂ : ‖iteratedDeriv (n + 1) ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤ T := by
      have he₁ : (n + 1) + j + 6 = n + j + 7 := by omega
      have he₂ : (n + 1) + j = n + j + 1 := by omega
      simpa only [he₁, he₂, T] using ih (n + 1) (by omega)
    rw [Function.iterate_succ_apply', schwartzEuler_iteratedDeriv, norm_neg]
    apply (norm_add_le _ _).trans
    have hmul₁ : ‖((n + 1 : ℕ) : ℂ) * iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤
        ((n + 1 : ℕ) : ℝ) * T := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
    have hmul₂ : ‖(x : ℂ) * iteratedDeriv (n + 1) ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤ 5 * T := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hx h₂ (norm_nonneg _) (by norm_num)
    apply (add_le_add hmul₁ hmul₂).trans
    calc
      _ = (((n + 6 : ℕ) : ℝ)) * T := by push_cast; ring
      _ ≤ (((n + j + 7 : ℕ) : ℝ)) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show n + 6 ≤ n + j + 7 by omega)) hT
      _ = _ := by
        have he₁ : n + (j + 1) + 6 = n + j + 7 := by omega
        have he₂ : n + (j + 1) = n + j + 1 := by omega
        rw [he₁, he₂, pow_succ]
        dsimp [T]
        ring

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.CutoffEulerBounds
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
theorem iteratedDeriv_tsupport_subset (f : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Basic
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory

open scoped ContDiff SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def twistedPhi (r : ℕ) (τ x : ℝ) : ℂ := DICutoff.schwartzPhi r x * physicalLogPhase τ x

set_option maxHeartbeats 2600000 in
theorem twistedPhi_contDiff (r : ℕ) (τ : ℝ) : ContDiff ℝ ∞ (twistedPhi r τ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · have he : twistedPhi r τ =ᶠ[nhds x] (fun _ ↦ (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds (show x < (1 / 2 : ℝ) by rw [hx]; norm_num)] with y hy
      simp only [twistedPhi, DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_left hy.le,
        Complex.ofReal_zero, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((DICutoff.schwartzPhi r).smooth ⊤).contDiffAt.mul (physicalLogPhase_contDiffAt τ hx)

set_option maxHeartbeats 2600000 in
theorem twistedPhi_hasCompactSupport (r : ℕ) (τ : ℝ) : HasCompactSupport (twistedPhi r τ) :=
  ((DICutoff.phi_hasCompactSupport r).comp_left Complex.ofReal_zero).mul_right

set_option maxHeartbeats 2600000 in
def twistedSchwartzPhi (r : ℕ) (τ : ℝ) : 𝓢(ℝ, ℂ) :=
  (twistedPhi_hasCompactSupport r τ).toSchwartzMap (twistedPhi_contDiff r τ)

set_option maxHeartbeats 2600000 in
@[simp] theorem twistedSchwartzPhi_apply (r : ℕ) (τ x : ℝ) :
    twistedSchwartzPhi r τ x = DICutoff.schwartzPhi r x * physicalLogPhase τ x := rfl

set_option maxHeartbeats 2600000 in
theorem twistedSchwartzPhi_tsupport (r : ℕ) (τ : ℝ) :
    tsupport (twistedSchwartzPhi r τ : ℝ → ℂ) ⊆ Icc (1 / 2 : ℝ) 5 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply DICutoff.support_phi_subset r
  intro hh
  exact hx (by simp only [twistedSchwartzPhi_apply, DICutoff.schwartzPhi_apply, hh,
    Complex.ofReal_zero, zero_mul])

set_option maxHeartbeats 2600000 in
theorem twistedSchwartzPhi_derivative_bound (r : ℕ) (hr : 12 ≤ r + 1) (τ : ℝ)
    (n : ℕ) (hn : n ≤ 12) {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 5) :
    ‖iteratedDeriv n (twistedSchwartzPhi r τ : ℝ → ℂ) x‖ ≤
      (40 * (r + 1 : ℝ) * (1 + |τ|)) ^ n := by
  have hx0 : 0 < x := by linarith [hx.1]
  change ‖iteratedDeriv n ((DICutoff.schwartzPhi r : ℝ → ℂ) * physicalLogPhase τ) x‖ ≤ _
  rw [iteratedDeriv_mul (((DICutoff.schwartzPhi r).smooth ⊤).contDiffAt.of_le (by simp))
    ((physicalLogPhase_contDiffAt τ hx0.ne').of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ range (n + 1), ‖(n.choose i : ℂ) *
        iteratedDeriv i (DICutoff.schwartzPhi r : ℝ → ℂ) x *
        iteratedDeriv (n - i) (physicalLogPhase τ) x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        (16 * (r + 1 : ℝ)) ^ i * (24 * (1 + |τ|)) ^ (n - i) := by
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (DICutoff.schwartzPhi_derivative_bound r i (by omega) x) (Nat.cast_nonneg _))
        (physicalLogPhase_derivative_bound τ hx.1 (n - i) (by omega)) (norm_nonneg _) (by positivity)
    _ = (16 * (r + 1 : ℝ) + 24 * (1 + |τ|)) ^ n := by
      rw [add_pow]
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [abs_nonneg τ, mul_nonneg hr0 (abs_nonneg τ)]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Euler
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory

open scoped ContDiff SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def twistedCutoffEulerBudget (r : ℕ) (τ : ℝ) : ℝ :=
  5 * (800 * (r + 1 : ℝ) * (1 + |τ|)) ^ (12 : ℕ)

set_option maxHeartbeats 2600000 in
theorem twistedEuler_derivative_support (r : ℕ) (τ : ℝ) (j n : ℕ) :
    tsupport (iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ)) ⊆
      Icc (1 / 2 : ℝ) 5 :=
  (iteratedDeriv_tsupport_subset _ n).trans
    ((schwartzEuler_iterate_tsupport _ j).trans (twistedSchwartzPhi_tsupport r τ))

set_option maxHeartbeats 2600000 in
theorem twistedEuler_derivative_integrable (r : ℕ) (τ : ℝ) (j n : ℕ) :
    Integrable (iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ)) := by
  have hs : HasCompactSupport (iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (twistedEuler_derivative_support r τ j n)
  exact ((((schwartzEuler^[j]) (twistedSchwartzPhi r τ)).smooth ⊤).continuous_iteratedDeriv n
    (by simp)).integrable_of_hasCompactSupport hs

set_option maxHeartbeats 2600000 in
theorem twistedEuler_derivative_l1_bound (r : ℕ) (hr : 12 ≤ r + 1) (τ : ℝ)
    (j n : ℕ) (hj : j ≤ 10) (hn : n ≤ 2) :
    (∫ x : ℝ, ‖iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖) ≤
      twistedCutoffEulerBudget r τ := by
  let K : ℝ := 40 * (r + 1 : ℝ) * (1 + |τ|)
  have hK : 1 ≤ K := by
    have hr0 := Nat.cast_nonneg (α := ℝ) r
    have hτ0 := abs_nonneg τ
    dsimp only [K]
    nlinarith [mul_nonneg hr0 hτ0]
  have hpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖ ≤
        (800 * (r + 1 : ℝ) * (1 + |τ|)) ^ (12 : ℕ) := by
    have hf (i : ℕ) (hi : i ≤ 12) : ‖iteratedDeriv i (twistedSchwartzPhi r τ : ℝ → ℂ) x‖ ≤ K ^ i := by
      by_cases hl : (1 / 2 : ℝ) ≤ x
      · exact twistedSchwartzPhi_derivative_bound r hr τ i hi ⟨hl, hx.2⟩
      · have hz : iteratedDeriv i (twistedSchwartzPhi r τ : ℝ → ℂ) x = 0 := by
          by_contra hz
          exact hl ((twistedEuler_derivative_support r τ 0 i (subset_tsupport _ hz)).1)
        rw [hz, norm_zero]
        positivity
    have hh := schwartzEuler_iterate_derivative_bound (twistedSchwartzPhi r τ) hK 12 x
      (by rw [abs_of_nonneg hx.1]; exact hx.2) hf j n (by omega)
    apply hh.trans
    calc
      _ ≤ (20 : ℝ) ^ (12 : ℕ) * K ^ (12 : ℕ) := by
        apply mul_le_mul
        · apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((n + j + 6 : ℕ) : ℝ) ≤ 20 by exact_mod_cast (show n + j + 6 ≤ 20 by omega)) j).trans
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 20) (by omega)
        · exact pow_le_pow_right₀ hK (by omega)
        · positivity
        · positivity
      _ = _ := by rw [← mul_pow]; congr 1; dsimp only [K]; ring
  have hzero (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖ = 0 := by
    have hz : iteratedDeriv n ((schwartzEuler^[j]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x = 0 := by
      by_contra hz
      have hh := twistedEuler_derivative_support r τ j n (subset_tsupport _ hz)
      exact hx ⟨by linarith [hh.1], hh.2⟩
    rw [hz, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) 5, (800 * (r + 1 : ℝ) * (1 + |τ|)) ^ (12 : ℕ) :=
      setIntegral_mono_on (twistedEuler_derivative_integrable r τ j n).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpoint
    _ = _ := by simp [twistedCutoffEulerBudget]

set_option maxHeartbeats 2600000 in
theorem twistedEuler_fourier_weighted (r : ℕ) (hr : 12 ≤ r + 1) (τ : ℝ)
    (j : ℕ) (hj : j ≤ 10) (t : ℝ) :
    |t| ^ 2 * ‖𝓕 ((schwartzEuler^[j]) (twistedSchwartzPhi r τ)) t‖ ≤ twistedCutoffEulerBudget r τ := by
  let f := (schwartzEuler^[j]) (twistedSchwartzPhi r τ)
  have hphase : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he : (2 * Real.pi * |t|) ^ 2 * ‖𝓕 f t‖ =
      ‖𝓕 (iteratedDeriv 2 (f : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv (f.smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n hn ↦ twistedEuler_derivative_integrable r τ j n) (by simp), norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc, SchwartzMap.fourier_coe]
  calc
    _ ≤ (2 * Real.pi * |t|) ^ 2 * ‖𝓕 f t‖ := by
      gcongr
      nlinarith [abs_nonneg t]
    _ = _ := he
    _ ≤ ∫ x : ℝ, ‖iteratedDeriv 2 (f : ℝ → ℂ) x‖ := Real.norm_fourier_le_integral_norm _ _
    _ ≤ _ := twistedEuler_derivative_l1_bound r hr τ j 2 hj (by omega)

set_option maxHeartbeats 2600000 in
theorem twistedPhiFourier_log_derivative_global (r : ℕ) (hr : 12 ≤ r + 1) (τ : ℝ)
    (j : ℕ) (hj : j ≤ 10) (a u : ℝ) :
    (1 + |a * Real.exp u|) ^ 2 *
      ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi r τ) (a * Real.exp v)) u‖ ≤
        4 * twistedCutoffEulerBudget r τ := by
  rw [schwartzEuler_log_fourier]
  have hn : ‖𝓕 ((schwartzEuler^[j]) (twistedSchwartzPhi r τ)) (a * Real.exp u)‖ ≤ twistedCutoffEulerBudget r τ :=
    (Real.norm_fourier_le_integral_norm _ _).trans (twistedEuler_derivative_l1_bound r hr τ j 0 hj (by omega))
  have hw := twistedEuler_fourier_weighted r hr τ j hj (a * Real.exp u)
  have hm := mul_le_mul_of_nonneg_right (show (1 + |a * Real.exp u|) ^ 2 ≤
      2 * (1 + |a * Real.exp u| ^ 2) by nlinarith [sq_nonneg (|a * Real.exp u| - 1)])
    (norm_nonneg (𝓕 ((schwartzEuler^[j]) (twistedSchwartzPhi r τ)) (a * Real.exp u)))
  nlinarith only [hm, hn, hw]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedScale
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def fixedSourceConstant : ℝ := (10 : ℝ) ^ (256 : ℕ)

set_option maxHeartbeats 2600000 in
theorem fixedSourceConstant_one_le : 1 ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]

set_option maxHeartbeats 2600000 in
theorem twistedCutoffEulerBudget_fixed (τ : ℝ) :
    4 * twistedCutoffEulerBudget DICutoff.order τ ≤
      fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ) := by
  have hC : 4 * 5 * (800 * (DICutoff.order + 1 : ℝ)) ^ (12 : ℕ) ≤ fixedSourceConstant ^ 2 := by
    norm_num [DICutoff.order, fixedSourceConstant]
  unfold twistedCutoffEulerBudget
  rw [mul_pow]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC
    (pow_nonneg (by positivity : 0 ≤ 1 + |τ|) 12)

set_option maxHeartbeats 2600000 in
theorem twistedPhiFourier_log_global_fixed (τ : ℝ) {j : ℕ} (hj : j ≤ 10) (a u : ℝ) :
    (1 + |a * Real.exp u|) ^ 2 *
      ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp v)) u‖ ≤
        fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ) :=
  (twistedPhiFourier_log_derivative_global DICutoff.order (by norm_num [DICutoff.order]) τ j hj a u).trans
    (twistedCutoffEulerBudget_fixed τ)

set_option maxHeartbeats 2600000 in
theorem twistedPhiFourier_log_scale_fixed (τ : ℝ) {j : ℕ} (hj : j ≤ 10) {a u : ℝ} (hu : -10 ≤ u) :
    ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp v)) u‖ ≤
      fixedSourceConstant ^ 3 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
  have hE : 1 ≤ Real.exp 10 := Real.one_le_exp_iff.mpr (by norm_num)
  have hEu : 1 ≤ Real.exp 10 * Real.exp u := by
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hscale : 1 + |a| ≤ Real.exp 10 * (1 + |a * Real.exp u|) := by
    have hh := mul_le_mul_of_nonneg_left hEu (abs_nonneg a)
    rw [abs_mul, abs_of_pos (Real.exp_pos u)]
    nlinarith only [hE, hh]
  have hEE : (Real.exp 10) ^ 2 ≤ fixedSourceConstant := by
    have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 20
    rw [← Real.exp_nat_mul] at hh
    have he : (Real.exp 10) ^ 2 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have hhh : Real.exp 20 ≤ (3 : ℝ) ^ (20 : ℕ) := by simpa only [Nat.cast_ofNat, mul_one] using hh
    exact hhh.trans (by norm_num [fixedSourceConstant])
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 1 + |a|))).mpr
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale 2)
    (norm_nonneg (iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp v)) u))
  rw [mul_pow] at hm
  have hw := mul_le_mul_of_nonneg_left (twistedPhiFourier_log_global_fixed τ hj a u) (sq_nonneg (Real.exp 10))
  calc
    _ ≤ (Real.exp 10) ^ 2 * (fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ)) := by nlinarith only [hm, hw]
    _ ≤ fixedSourceConstant * (fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ)) :=
      mul_le_mul_of_nonneg_right hEE (by positivity [fixedSourceConstant_one_le])
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.SignedMean
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 2600000 in
theorem sum_natAbs_le_twice (S : Finset ℤ) (L : ℕ)
    (hzero : ∀ w ∈ S, w ≠ 0) (hL : ∀ w ∈ S, w.natAbs ≤ L)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ w ∈ S, f w.natAbs) ≤ 2 * ∑ n ∈ Ioc 0 L, f n := by
  let P := S.filter (fun w => 0 < w)
  let Q := S.filter (fun w => w < 0)
  have hcover : P ∪ Q = S := by
    ext w
    simp only [P, Q, mem_union, mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      have hw0 := hzero w hw
      by_cases h : 0 < w
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, by omega⟩
  have hdisj : Disjoint P Q := disjoint_left.mpr fun w hp hq => by
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    omega
  have hpos : Set.InjOn Int.natAbs (P : Set ℤ) := by
    intro a ha b hb hab
    have ha0 := (mem_filter.mp ha).2
    have hb0 := (mem_filter.mp hb).2
    have h := congrArg (fun n : ℕ => (n : ℤ)) hab
    simpa only [Int.natCast_natAbs, abs_of_pos ha0, abs_of_pos hb0] using h
  have hneg : Set.InjOn Int.natAbs (Q : Set ℤ) := by
    intro a ha b hb hab
    have ha0 := (mem_filter.mp ha).2
    have hb0 := (mem_filter.mp hb).2
    have h := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only [Int.natCast_natAbs, abs_of_neg ha0, abs_of_neg hb0] at h
    exact neg_injective h
  have hsub (T : Finset ℤ) (hT : T ⊆ S) (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ w ∈ T, f w.natAbs) ≤ ∑ n ∈ Ioc 0 L, f n := by
    calc
      _ = ∑ n ∈ T.image Int.natAbs, f n := (sum_image hi).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
          exact mem_Ioc.mpr ⟨Int.natAbs_pos.mpr (hzero w (hT hw)), hL w (hT hw)⟩
        · intro n hn _
          exact hf n
  calc
    _ = ∑ w ∈ P ∪ Q, f w.natAbs := by rw [hcover]
    _ = (∑ w ∈ P, f w.natAbs) + ∑ w ∈ Q, f w.natAbs := sum_union hdisj
    _ ≤ (∑ n ∈ Ioc 0 L, f n) + ∑ n ∈ Ioc 0 L, f n := add_le_add (hsub P (filter_subset _ _) hpos) (hsub Q (filter_subset _ _) hneg)
    _ = _ := by ring

set_option maxHeartbeats 2600000 in
theorem secondZero_signed_gcd_mean (V : Finset ℕ+) (W : Finset ℤ) {V₀ W₀ : ℝ}
    (hV₀ : 1 ≤ V₀) (hW₀ : 1 ≤ W₀)
    (hV : ∀ v ∈ V, V₀ ≤ (v : ℝ) ∧ (v : ℝ) ≤ 4 * V₀)
    (hzero : ∀ w ∈ W, w ≠ 0) (hW : ∀ w ∈ W, (w.natAbs : ℝ) ≤ W₀) :
    (∑ v ∈ V, ∑ w ∈ W,
      ((w.natAbs.gcd (v : ℕ) : ℝ) * (w.natAbs.divisors.card : ℝ) / (v : ℝ)) ^ 2) ≤
      32 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3 := by
  have hVpos : 0 < V₀ := by linarith
  have hmap : V.image (fun v : ℕ+ => (v : ℕ)) ⊆ Ioc 0 ⌊4 * V₀⌋₊ := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨v.pos, Nat.le_floor (hV v hv).2⟩
  have hnat (v : ℕ+) :
      (∑ w ∈ W, ((w.natAbs.gcd (v : ℕ) : ℝ) * (w.natAbs.divisors.card : ℝ) / (v : ℝ)) ^ 2) ≤
        2 * ∑ n ∈ Ioc 0 ⌊W₀⌋₊, ((n.gcd (v : ℕ) : ℝ) * (n.divisors.card : ℝ) / (v : ℝ)) ^ 2 :=
    sum_natAbs_le_twice W _ hzero (fun w hw => Nat.le_floor (hW w hw))
      (fun n => ((n.gcd (v : ℕ) : ℝ) * (n.divisors.card : ℝ) / (v : ℝ)) ^ 2)
      (fun _ => sq_nonneg _)
  calc
    _ ≤ ∑ v ∈ V, 2 * ∑ n ∈ Ioc 0 ⌊W₀⌋₊,
        ((n.gcd (v : ℕ) : ℝ) * (n.divisors.card : ℝ) / (v : ℝ)) ^ 2 :=
      sum_le_sum fun v _ => hnat v
    _ ≤ ∑ v ∈ V, 2 * ∑ n ∈ Ioc 0 ⌊W₀⌋₊,
        (n.gcd (v : ℕ) : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 / V₀ ^ 2 := by
      apply sum_le_sum
      intro v hv
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro n hn
      rw [div_pow, mul_pow]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hVpos)
        (pow_le_pow_left₀ (by linarith) (hV v hv).1 2)
    _ = (2 / V₀ ^ 2) * (∑ v ∈ V.image (fun v : ℕ+ => (v : ℕ)), ∑ n ∈ Ioc 0 ⌊W₀⌋₊,
        (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) := by
      rw [sum_image (g := fun v : ℕ+ => (v : ℕ))
        (fun _ _ _ _ he => Subtype.ext he)]
      simp only [div_eq_mul_inv, mul_sum, sum_mul]
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ (2 / V₀ ^ 2) * (∑ v ∈ Ioc 0 ⌊4 * V₀⌋₊, ∑ n ∈ Ioc 0 ⌊W₀⌋₊,
        (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
    _ ≤ (2 / V₀ ^ 2) *
        (W₀ * (4 * V₀) ^ 2 * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (DIZeroFrequency.sum_gcd_sq_divisor_sq_le (by linarith) hW₀) (by positivity)
    _ = _ := by field_simp; ring

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedFrequencies
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
def typeIFirstSignedFrequency (negative : Bool) (h : ℕ) : ℤ :=
  if negative then -(h : ℤ) else h

set_option maxHeartbeats 2600000 in
theorem finiteFrequencies_signed_sum {K : Type*} [AddCommMonoid K] (H : ℕ) (F : ℤ → K) :
    (∑ negative : Bool, ∑ h ∈ Icc 1 H, F (typeIFirstSignedFrequency negative h)) =
      ∑ h ∈ (DIPoisson.finiteFrequencies H).erase 0, F h := by
  classical
  rw [← sum_product' (univ : Finset Bool) (Icc 1 H)]
  apply sum_bij (fun p _ ↦ typeIFirstSignedFrequency p.1 p.2)
  · intro p hp
    have hh := mem_Icc.mp (mem_product.mp hp).2
    rcases p with ⟨b, h⟩
    cases b <;> simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ↓reduceIte,
      DIPoisson.finiteFrequencies, mem_erase, mem_Icc] <;> omega
  · intro p hp q hq he
    have hp' := mem_Icc.mp (mem_product.mp hp).2
    have hq' := mem_Icc.mp (mem_product.mp hq).2
    rcases p with ⟨b, h⟩
    rcases q with ⟨b', h'⟩
    cases b <;> cases b' <;>
      simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ↓reduceIte] at he <;>
      congr 1 <;> omega
  · intro h hh
    have hh' : h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ H := by
      simpa only [DIPoisson.finiteFrequencies, mem_erase, mem_Icc] using hh
    by_cases hpos : 0 < h
    · refine ⟨(false, h.toNat), mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ?_⟩, ?_⟩
      · omega
      · simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ↓reduceIte]
        omega
    · refine ⟨(true, (-h).toNat), mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ?_⟩, ?_⟩
      · omega
      · simp only [typeIFirstSignedFrequency, ↓reduceIte]
        omega
  · intro p hp
    rfl

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.Scalar
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

open scoped Classical SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem secondZero_cell_eq (r : ℕ) (D C : ℝ) (u v c : ℕ+) (w : ℤ) :
    DIPoisson.cellFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C u v c w 0 = DIZeroFrequency.zeroTerm r D C u v c w := by
  simp only [DIPoisson.cellFrequency, DIPoisson.cellModulus,
    DICutoff.schwartzPhi_apply, Int.cast_zero, mul_zero, DIZeroFrequency.zeroTerm,
    Complex.real_smul]
  split_ifs
  · have hz : (((0 : ℤ) : ZMod ((v * c : ℕ+) : ℕ))) = 0 :=
      (Int.cast_zero (R := ZMod ((v * c : ℕ+) : ℕ)))
    simp only [mul_assoc]
    refine congrArg (_ * ·) ?_
    refine congrArg (_ * ·) ?_
    refine congrArg (_ * ·) ?_
    refine congrArg (fun z => Kloosterman.sum ((v * c : ℕ+) : ℕ) z _) ?_
    exact hz
  · rfl

set_option maxHeartbeats 2600000 in
theorem secondZero_term_norm_le (r : ℕ) {D : ℝ} (hD : 0 ≤ D) (C : ℝ)
    (u v c : ℕ+) (w : ℤ) :
    ‖DIZeroFrequency.zeroTerm r D C u v c w‖ ≤
      5 * D * (w.natAbs.gcd (v : ℕ) : ℝ) / (v : ℕ) *
        ((w.natAbs.gcd (c : ℕ) : ℝ) / (c : ℕ)) := by
  have hvc : (0 : ℝ) < ((v * c : ℕ+) : ℕ) := by exact_mod_cast (v * c).pos
  have hphi := DICutoff.phi_bounds r ((c : ℕ) / C)
  have hK (hu : (u : ℕ).Coprime ((v * c : ℕ+) : ℕ)) :
      ‖Kloosterman.sum ((v * c : ℕ+) : ℕ) 0
        ((w : ZMod ((v * c : ℕ+) : ℕ)) * (u : ZMod ((v * c : ℕ+) : ℕ))⁻¹)‖ ≤
          (w.natAbs.gcd (v : ℕ) : ℝ) * (w.natAbs.gcd (c : ℕ) : ℝ) := by
    have hh := DIZeroFrequency.ramanujan_raw_inverse_bound ((v * c : ℕ+) : ℕ) w u hu
    have hg := DIZeroFrequency.gcd_mul_le w.natAbs (v : ℕ) (c : ℕ) v.pos c.pos
    rw [Nat.gcd_comm] at hh
    exact hh.trans (by exact_mod_cast hg)
  unfold DIZeroFrequency.zeroTerm
  split_ifs with hu
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hphi.1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hD hvc.le)]
    calc
      _ ≤ 1 * (D / ((v * c : ℕ+) : ℕ)) *
          (5 * ((w.natAbs.gcd (v : ℕ) : ℝ) * (w.natAbs.gcd (c : ℕ) : ℝ))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hphi.2 (div_nonneg hD hvc.le))
          (mul_le_mul (DICutoff.schwartzPhi_fourier_bound r 0) (hK hu)
            (norm_nonneg _) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by
        simp only [PNat.mul_coe, Nat.cast_mul]
        field_simp
  · simp only [norm_zero]
    positivity

set_option maxHeartbeats 2600000 in
theorem secondZero_inner_restricted (r : ℕ) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (Cs : Finset ℕ+)
    (hCs : ∀ c ∈ Cs, C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C)
    (u v : ℕ+) (w : ℤ) (hw : w ≠ 0) :
    ‖∑ c ∈ Cs, DIZeroFrequency.zeroTerm r D C u v c w‖ ≤
      50 * D * (w.natAbs.gcd (v : ℕ) : ℝ) * w.natAbs.divisors.card / (v : ℕ) := by
  have hnat : ∀ c ∈ Cs.image (fun c : ℕ+ => (c : ℕ)),
      0 < c ∧ C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    exact ⟨c'.pos, hCs c' hc'⟩
  have hsum : (∑ c ∈ Cs, (w.natAbs.gcd (c : ℕ) : ℝ) / (c : ℕ)) ≤
      10 * w.natAbs.divisors.card := by
    convert DIZeroFrequency.sum_gcd_div_le (Cs.image (fun c : ℕ+ => (c : ℕ)))
      hC hnat w.natAbs (Int.natAbs_pos.mpr hw) using 1
    rw [sum_image]
    exact fun _ _ _ _ hh => Subtype.ext hh
  calc
    _ ≤ ∑ c ∈ Cs, ‖DIZeroFrequency.zeroTerm r D C u v c w‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ Cs, 5 * D * (w.natAbs.gcd (v : ℕ) : ℝ) / (v : ℕ) *
        ((w.natAbs.gcd (c : ℕ) : ℝ) / (c : ℕ)) :=
      sum_le_sum fun c _ => secondZero_term_norm_le r hD C u v c w
    _ = (5 * D * (w.natAbs.gcd (v : ℕ) : ℝ) / (v : ℕ)) *
        (∑ c ∈ Cs, (w.natAbs.gcd (c : ℕ) : ℝ) / (c : ℕ)) := (mul_sum _ _ _).symm
    _ ≤ (5 * D * (w.natAbs.gcd (v : ℕ) : ℝ) / (v : ℕ)) *
        (10 * w.natAbs.divisors.card) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2600000 in
theorem secondZero_inner_norm_le (r : ℕ) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (Cs : Finset ℕ+) (u v : ℕ+) (w : ℤ) (hw : w ≠ 0) :
    ‖∑ c ∈ Cs, DIZeroFrequency.zeroTerm r D C u v c w‖ ≤
      50 * D * (w.natAbs.gcd (v : ℕ) : ℝ) * w.natAbs.divisors.card / (v : ℕ) := by
  let T : Finset ℕ+ := Cs.filter (fun c : ℕ+ => C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C)
  have he : (∑ c ∈ Cs, DIZeroFrequency.zeroTerm r D C u v c w) =
      ∑ c ∈ T, DIZeroFrequency.zeroTerm r D C u v c w := by
    symm
    apply sum_subset (filter_subset _ _)
    intro c hc hct
    have hn : ¬(C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C) := by
      simpa only [T, mem_filter, hc, true_and] using hct
    have hp : DICutoff.phi r ((c : ℕ) / C) = 0 := by
      by_cases hl : C / 2 ≤ (c : ℝ)
      · exact DICutoff.phi_eq_zero_right ((le_div_iff₀ hC).mpr (by
          have hh : ¬(c : ℝ) ≤ 5 * C := fun hh => hn ⟨hl, hh⟩
          linarith))
      · exact DICutoff.phi_eq_zero_left ((div_le_iff₀ hC).mpr (by linarith))
    simp [DIZeroFrequency.zeroTerm, hp]
  rw [he]
  exact secondZero_inner_restricted r hD hC T (fun c hc => (mem_filter.mp hc).2) u v w hw

set_option maxHeartbeats 2600000 in
theorem secondZero_block_norm_sq_le (r : ℕ) {D C V₀ W₀ : ℝ}
    (hD : 0 ≤ D) (hC : 0 < C) (hV₀ : 1 ≤ V₀) (hW₀ : 1 ≤ W₀)
    (u : ℕ+) (V : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+)
    (hV : ∀ v ∈ V, V₀ ≤ (v : ℝ) ∧ (v : ℝ) ≤ 4 * V₀)
    (hzero : ∀ w ∈ W, w ≠ 0) (hW : ∀ w ∈ W, (w.natAbs : ℝ) ≤ W₀)
    (B : ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C {u} V W Cs (fun _ v w => B v w) 0‖ ^ 2 ≤
      80000 * D ^ 2 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3 *
        (∑ v ∈ V, ∑ w ∈ W, ‖B v w‖ ^ 2) := by
  let J := V ×ˢ W
  let A : ℕ+ × ℤ → ℝ := fun p => ‖B p.1 p.2‖
  let T : ℕ+ × ℤ → ℝ := fun p =>
    (p.2.natAbs.gcd (p.1 : ℕ) : ℝ) * p.2.natAbs.divisors.card / (p.1 : ℕ)
  have hmass : (∑ p ∈ J, A p ^ 2) = ∑ v ∈ V, ∑ w ∈ W, ‖B v w‖ ^ 2 := by
    simp only [J, A, sum_product]
  have hmean : (∑ p ∈ J, T p ^ 2) ≤
      32 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3 := by
    simpa only [J, T, sum_product] using secondZero_signed_gcd_mean V W hV₀ hW₀ hV hzero hW
  have he : DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C {u} V W Cs (fun _ v w => B v w) 0 =
        ∑ v ∈ V, ∑ w ∈ W, B v w * ∑ c ∈ Cs, DIZeroFrequency.zeroTerm r D C u v c w := by
    simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product, sum_singleton,
      secondZero_cell_eq, mul_sum]
  have hnorm : ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C {u} V W Cs (fun _ v w => B v w) 0‖ ≤ 50 * D * ∑ p ∈ J, A p * T p := by
    rw [he]
    simp only [J, A, T, sum_product, mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro v hv
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro w hw
    rw [← mul_sum, norm_mul]
    calc
      _ ≤ ‖B v w‖ *
          (50 * D * (w.natAbs.gcd (v : ℕ) : ℝ) * w.natAbs.divisors.card / (v : ℕ)) :=
        mul_le_mul_of_nonneg_left (secondZero_inner_norm_le r hD hC Cs u v w (hzero w hw))
          (norm_nonneg _)
      _ = _ := by ring
  have hnormsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hnormsq
  have hsq := hnormsq.trans (mul_le_mul_of_nonneg_left
    (sum_mul_sq_le_sq_mul_sq J A T) (sq_nonneg (50 * D)))
  rw [hmass] at hsq
  calc
    _ ≤ (50 * D) ^ 2 * ((∑ v ∈ V, ∑ w ∈ W, ‖B v w‖ ^ 2) *
        (32 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3)) :=
      hsq.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmean
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.PoissonRatioMellin
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
def poissonRatioProfile (r : ℕ) (a x v : ℝ) : ℂ :=
  DICutoff.schwartzPhi r (v + 2) * 𝓕 (DICutoff.schwartzPhi r) (a * Real.exp (v / 2) * x)

set_option maxHeartbeats 2600000 in
theorem poissonRatioProfile_contDiff (r : ℕ) (a x : ℝ) :
    ContDiff ℝ ∞ (poissonRatioProfile r a x) := by
  have hb : ContDiff ℝ ∞ (fun v : ℝ ↦ DICutoff.schwartzPhi r (v + 2)) :=
    ((DICutoff.schwartzPhi r).smooth ⊤).comp (contDiff_id.add contDiff_const)
  have he : ContDiff ℝ ∞ (fun v : ℝ ↦ a * Real.exp (v / 2) * x) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2))).mul contDiff_const
  exact hb.mul (((𝓕 (DICutoff.schwartzPhi r)).smooth ⊤).comp he)

set_option maxHeartbeats 2600000 in
theorem poissonRatioProfile_hasCompactSupport (r : ℕ) (a x : ℝ) :
    HasCompactSupport (poissonRatioProfile r a x) := by
  have hs : HasCompactSupport (fun v : ℝ ↦ DICutoff.schwartzPhi r (v + 2)) :=
    ((DICutoff.phi_hasCompactSupport r).comp_left Complex.ofReal_zero).comp_homeomorph
      (Homeomorph.addRight (2 : ℝ))
  exact hs.mul_right

set_option maxHeartbeats 2600000 in
def poissonRatioSchwartz (r : ℕ) (a x : ℝ) : 𝓢(ℝ, ℂ) :=
  (poissonRatioProfile_hasCompactSupport r a x).toSchwartzMap (poissonRatioProfile_contDiff r a x)

set_option maxHeartbeats 2600000 in
@[simp] theorem poissonRatioSchwartz_apply (r : ℕ) (a x v : ℝ) :
    poissonRatioSchwartz r a x v = poissonRatioProfile r a x v := rfl

set_option maxHeartbeats 2600000 in
def geometricMellinPhase (ξ U : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ξ * Real.log U : ℝ) : ℂ) * Complex.I)

set_option maxHeartbeats 2600000 in
theorem geometricMellinPhase_norm (ξ U : ℝ) : ‖geometricMellinPhase ξ U‖ = 1 := by
  simp only [geometricMellinPhase, Complex.norm_exp]
  simp

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.PlaneFourierWeight
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory FourierTransform

open scoped SchwartzMap FourierTransform LineDeriv

set_option maxHeartbeats 2600000 in
def planeCauchyKernel (ξ : ℂ) : ℝ := ((1 + ξ.re ^ (2 : ℕ)) * (1 + ξ.im ^ (2 : ℕ)))⁻¹

set_option maxHeartbeats 2600000 in
theorem planeCauchyKernel_integrable : Integrable planeCauchyKernel := by
  have hp := integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  rw [← Measure.volume_eq_prod] at hp
  have hh := Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hp
  change Integrable (fun ξ : ℂ ↦ (1 + ξ.re ^ (2 : ℕ))⁻¹ * (1 + ξ.im ^ (2 : ℕ))⁻¹) at hh
  convert hh using 1
  funext ξ
  simp only [planeCauchyKernel, mul_inv_rev, mul_comm]

set_option maxHeartbeats 2600000 in
theorem planeCauchyKernel_integral : (∫ ξ : ℂ, planeCauchyKernel ξ) = Real.pi ^ (2 : ℕ) := by
  have hh := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (1 + p.1 ^ (2 : ℕ))⁻¹ * (1 + p.2 ^ (2 : ℕ))⁻¹)
  have hp : (∫ p : ℝ × ℝ, (1 + p.1 ^ (2 : ℕ))⁻¹ * (1 + p.2 ^ (2 : ℕ))⁻¹) = Real.pi ^ (2 : ℕ) := by
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun t : ℝ ↦ (1 + t ^ (2 : ℕ))⁻¹) (fun t : ℝ ↦ (1 + t ^ (2 : ℕ))⁻¹),
      integral_univ_inv_one_add_sq]
    ring
  apply Eq.trans _ hp
  simpa only [Function.comp_apply, Complex.measurableEquivRealProd_apply, planeCauchyKernel,
    mul_inv_rev, mul_comm] using hh

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.CutoffEulerThreshold
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem natural_frequency_gain_le {P₀ P : ℝ} (hP₀ : 0 < P₀) (hP : 0 < P) :
    ((1 + |P / P₀|) ^ 2)⁻¹ ≤ min 1 ((P₀ / P) ^ 2) := by
  have ha : 0 < P / P₀ := div_pos hP hP₀
  rw [abs_of_pos ha]
  apply le_min
  · apply inv_le_one₀ (sq_pos_of_pos (by positivity)) |>.mpr
    nlinarith [ha]
  · have hh : (P / P₀) ^ 2 ≤ (1 + P / P₀) ^ 2 := by nlinarith [ha]
    calc
      _ ≤ ((P / P₀) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos ha) hh
      _ = _ := by field_simp

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.PoissonMellinSource
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
def scaledSourceLogTest {Y : ℝ} (c : ℂ) (g : BesselTransform.LogTest Y) : BesselTransform.LogTest Y where
  profile u := c * g.profile u
  smooth := contDiff_const.mul g.smooth
  compact := g.compact.comp_left (mul_zero c)
  window u hu := g.window u (by
    intro hz
    exact hu (by change c * g.profile u = 0; rw [hz, mul_zero]))

set_option maxHeartbeats 2600000 in
theorem scaledSourceLogTest_physical {Y : ℝ} (c : ℂ) (g : BesselTransform.LogTest Y) (x : ℝ) :
    (scaledSourceLogTest c g).physical x = c * g.physical x := by
  unfold BesselTransform.LogTest.physical scaledSourceLogTest
  split_ifs <;> simp only [mul_zero]

set_option maxHeartbeats 2600000 in
theorem scaledSourceLogTest_derivativeBudget {Y : ℝ} (c : ℂ) (g : BesselTransform.LogTest Y) :
    BesselTransform.derivativeBudget (scaledSourceLogTest c g) =
      ‖c‖ * BesselTransform.derivativeBudget g := by
  have hD (j : ℕ) (u : ℝ) : iteratedDeriv j (fun v ↦ c * g.profile v) u =
      c * iteratedDeriv j g.profile u :=
    iteratedDeriv_const_mul c (g.smooth.contDiffAt.of_le (by simp))
  simp only [BesselTransform.derivativeBudget, scaledSourceLogTest, hD, norm_mul, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [integral_const_mul]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedSource
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem fixedSourceConstant_pow_fifteen : fixedSourceConstant ^ (15 : ℕ) ≤ Real.exp 1000000 := by
  have hlog : Real.log (10 : ℝ) ≤ 9 := by
    simpa only [show (10 : ℝ) - 1 = 9 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  rw [fixedSourceConstant, ← pow_mul, ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 10) _), Real.log_pow]
  apply Real.exp_le_exp.mpr
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [hlog]

set_option maxHeartbeats 2600000 in
theorem twistedSchwartzPhi_zero (r : ℕ) : twistedSchwartzPhi r 0 = DICutoff.schwartzPhi r := by
  ext x
  simp only [twistedSchwartzPhi_apply, physicalLogPhase, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, mul_one]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.TypeIIDeletionBudget
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

set_option maxHeartbeats 2600000 in
theorem deletion_polylog_budget {v : ℝ} (hv : (2 : ℝ) ^ (4096 : ℕ) ≤ v) {J : ℕ} (hJ : J ≤ 10 ^ 20) :
    (100 * v) ^ J * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 16) := by
  have hv1 : 1 ≤ v := (show (1 : ℝ) ≤ 2 ^ (4096 : ℕ) from one_le_pow₀ (by norm_num)).trans hv
  have hv0 : 0 < v := zero_lt_one.trans_le hv1
  let w := v ^ (1 / 32 : ℝ)
  have hw : (10 : ℝ) ^ 30 ≤ w := by
    have heq : ((2 : ℝ) ^ (4096 : ℕ)) ^ (1 / 32 : ℝ) = (2 : ℝ) ^ (128 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc
      (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ (128 : ℕ) := by norm_num
      _ = ((2 : ℝ) ^ (4096 : ℕ)) ^ (1 / 32 : ℝ) := heq.symm
      _ ≤ w := Real.rpow_le_rpow (by positivity) hv (by norm_num)
  have hw0 : 0 ≤ w := Real.rpow_nonneg hv0.le _
  have hwsq : w ^ 2 = v ^ (1 / 16 : ℝ) := by
    dsimp [w]
    rw [← Real.rpow_mul_natCast hv0.le]
    norm_num
  have hlogv : Real.log v ≤ 32 * w := by
    have hh := Real.log_le_rpow_div hv0.le (by norm_num : (0 : ℝ) < 1 / 32)
    dsimp [w]
    norm_num at hh ⊢
    linarith only [hh]
  have hlog100 : Real.log (100 : ℝ) ≤ 99 := by
    simpa only [show (100 : ℝ) - 1 = 99 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
  have hJr : (J : ℝ) ≤ (10 : ℝ) ^ 20 := by exact_mod_cast hJ
  have hlogbase0 : 0 ≤ Real.log (100 * v) := Real.log_nonneg (by nlinarith only [hv1])
  have hlogbase : Real.log (100 * v) ≤ 99 + 32 * w := by
    rw [Real.log_mul (by norm_num : (100 : ℝ) ≠ 0) hv0.ne']
    linarith only [hlog100, hlogv]
  have hmul := mul_le_mul hJr hlogbase hlogbase0 (by positivity : (0 : ℝ) ≤ 10 ^ 20)
  have hquadratic := mul_nonneg (sub_nonneg.mpr hw) hw0
  have hbudget : (J : ℝ) * Real.log (100 * v) ≤ v ^ (1 / 16 : ℝ) / 16 := by
    rw [← hwsq]
    norm_num at hmul hquadratic hw ⊢
    nlinarith only [hmul, hquadratic, hw]
  rw [← Real.exp_log (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 100) hv0) J), ← Real.exp_add, Real.log_pow]
  apply Real.exp_le_exp.mpr
  linarith only [hbudget]

set_option maxHeartbeats 2600000 in
theorem deletion_log_scale_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (2 : ℝ) ^ (4096 : ℕ) ≤ Real.log N := by
  have hk2 : 2 ≤ sieveDimension := by have := sieveDimension_ge_26; omega
  have hpow : (2 : ℕ) ^ 8 ≤ sieveDimension ^ 8 := Nat.pow_le_pow_left hk2 8
  apply two_pow_le_log_of_M26_quarter_le _ hN
  norm_num at hpow ⊢
  omega

set_option maxHeartbeats 2600000 in
theorem deletion_polylog_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {J : ℕ} (hJ : J ≤ 10 ^ 20) :
    (100 * Real.log N) ^ J * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) ≤
      Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 16) :=
  deletion_polylog_budget (deletion_log_scale_M26 hN) hJ

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.RegularBudgets
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

set_option maxHeartbeats 2600000 in
theorem cancel_deletion_decay {A x : ℝ}
    (h : A * Real.exp (-x / 8) ≤ Real.exp (-x / 16)) : A ≤ Real.exp (x / 16) := by
  have heq : Real.exp (-x / 8) * Real.exp (x / 8) = 1 := by
    rw [← Real.exp_add]
    rw [show -x / 8 + x / 8 = 0 by ring, Real.exp_zero]
  calc
    A = (A * Real.exp (-x / 8)) * Real.exp (x / 8) := by rw [mul_assoc, heq, mul_one]
    _ ≤ Real.exp (-x / 16) * Real.exp (x / 8) := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = Real.exp (x / 16) := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 2600000 in
theorem exponential_loss_le_tiny_budget {v : ℝ} (hv : (10 : ℝ) ^ 60 ≤ v) :
    Real.exp ((v ^ (1 / 16 : ℝ)) / 16) ≤ Real.exp (v / (10 : ℝ) ^ 18) := by
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 10 ^ 60).trans hv
  have hv1 : 1 ≤ v := (by norm_num : (1 : ℝ) ≤ 10 ^ 60).trans hv
  have hw : (10 : ℝ) ^ 30 ≤ Real.sqrt v := by
    apply (Real.le_sqrt (by positivity) hv0).mpr
    norm_num at hv ⊢
    exact hv
  have hsmall : v ^ (1 / 16 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hmul := mul_nonneg (sub_nonneg.mpr ((by norm_num : (10 : ℝ) ^ 18 ≤ 10 ^ 30).trans hw)) (Real.sqrt_nonneg v)
  have hlinear : Real.sqrt v * (10 : ℝ) ^ 18 ≤ v := by nlinarith only [hmul, Real.sq_sqrt hv0]
  apply Real.exp_le_exp.mpr
  exact (div_le_self (Real.rpow_nonneg hv0 _) (by norm_num : (1 : ℝ) ≤ 16)).trans
    (hsmall.trans ((le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 18)).mpr hlinear))

set_option maxHeartbeats 2600000 in
theorem exponential_loss_le_tiny_rpow_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    Real.exp (((Real.log N) ^ (1 / 16 : ℝ)) / 16) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  simpa only [Real.rpow_def_of_pos (pos_of_M26_quarter_le hN), div_eq_mul_inv, one_div, one_mul] using
    exponential_loss_le_tiny_budget (log_scale_lower_M26 hN)

set_option maxHeartbeats 2600000 in
theorem regular_polylog_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {J : ℕ} (hJ : J ≤ 10 ^ 20) :
    (100 * Real.log N) ^ J ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
  (cancel_deletion_decay (deletion_polylog_budget_M26 hN hJ)).trans (exponential_loss_le_tiny_rpow_M26 hN)

end

end Erdos287.PairPrimeMoment
end
