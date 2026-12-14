import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound02

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors and yiffyi, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchMellin
-- Revision 2c186563df257c6465cdc194c067fee8eccb94c5. Module relocated to this proof.
-- Fixed-residue adaptation of Mellin.
/-
Adapted from Erdos287, revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

/-
The square budget follows the corresponding Erdos287 argument,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

section PartMellin

 

namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open Set Finset MeasureTheory PairPrimeMoment BesselTransform
open scoped ContDiff SchwartzMap FourierTransform

private theorem zeroTwist_cutoff (r : ℕ) : twistedSchwartzPhi r 0 = DICutoff.schwartzPhi r := by
  ext x
  simp [physicalLogPhase]

private theorem cutoffEuler_l1 (j n : ℕ) (hj : j ≤ 13) (hn : n ≤ 2) :
    (∫ x : ℝ, ‖iteratedDeriv n
      ((schwartzEuler^[j]) (twistedSchwartzPhi DICutoff.order 0) : ℝ → ℂ) x‖) ≤
      fixedSourceConstant ^ 2 / 4 := by
  let r := DICutoff.order
  let K : ℝ := 16 * (r + 1 : ℝ)
  let f := twistedSchwartzPhi r 0
  have hK : 1 ≤ K := by norm_num [K, r, DICutoff.order]
  have hpt (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤ (21 * K) ^ (15 : ℕ) := by
    apply (schwartzEuler_iterate_derivative_bound f hK 15 x
      (by rw [abs_of_nonneg hx.1]; exact hx.2) (fun i hi => ?_) j n (by omega)).trans
    · have hb : ((n+j+6 : ℕ) : ℝ) ≤ 21 := by exact_mod_cast (show n+j+6 ≤ 21 by omega)
      calc
        _ ≤ (21 : ℝ)^15 * K^15 := by
          apply mul_le_mul
          · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hb j).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          · exact pow_le_pow_right₀ hK (by omega)
          · positivity
          · positivity
        _ = _ := (mul_pow (21 : ℝ) K 15).symm
    · dsimp [f, K, r]
      rw [zeroTwist_cutoff]
      exact DICutoff.schwartzPhi_derivative_bound DICutoff.order i
        (hi.trans (by norm_num [DICutoff.order])) x
  have hzero (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ = 0 := by
    have hz : iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x = 0 := by
      by_contra hz
      have hh := twistedEuler_derivative_support r 0 j n (subset_tsupport _ hz)
      exact hx ⟨by linarith only [hh.1], hh.2⟩
    rw [hz, norm_zero]
  change (∫ x : ℝ, ‖iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) 5, (21*K)^(15 : ℕ) :=
      setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ n).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpt
    _ = 5 * (21*K)^(15 : ℕ) := by simp
    _ ≤ _ := by norm_num [K, r, DICutoff.order, fixedSourceConstant]

private theorem cutoffFourier_log_global {j : ℕ} (hj : j ≤ 13) (a u : ℝ) :
    (1 + |a * Real.exp u|)^2 *
      ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order 0)
        (a * Real.exp v)) u‖ ≤ fixedSourceConstant^2 := by
  let f := (schwartzEuler^[j]) (twistedSchwartzPhi DICutoff.order 0)
  rw [schwartzEuler_log_fourier]
  change (1 + |a * Real.exp u|)^2 * ‖𝓕 f (a * Real.exp u)‖ ≤ _
  have h0 : ‖𝓕 f (a * Real.exp u)‖ ≤ fixedSourceConstant^2/4 :=
    (Real.norm_fourier_le_integral_norm _ _).trans (by
      simpa only [iteratedDeriv_zero, f] using cutoffEuler_l1 j 0 hj (by norm_num))
  have h2 : |a * Real.exp u|^2 * ‖𝓕 f (a * Real.exp u)‖ ≤ fixedSourceConstant^2/4 :=
    (schwartz_fourier_weighted_bound f 2 _).trans (cutoffEuler_l1 j 2 hj (by norm_num))
  have hs : (1 + |a * Real.exp u|)^2 ≤ 2*(1+|a * Real.exp u|^2) := by
    nlinarith only [sq_nonneg (|a * Real.exp u|-1)]
  have hb := mul_le_mul_of_nonneg_right hs (norm_nonneg (𝓕 f (a * Real.exp u)))
  nlinarith only [hb, h0, h2]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem cutoffFourier_log_scale {j : ℕ} (hj : j ≤ 13) {a u : ℝ} (hu : -10 ≤ u) :
    ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order 0) (a * Real.exp v)) u‖ ≤
      fixedSourceConstant ^ 3 / (1 + |a|) ^ 2 := by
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
    (norm_nonneg (iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order 0) (a * Real.exp v)) u))
  rw [mul_pow] at hm
  have hw := mul_le_mul_of_nonneg_left (cutoffFourier_log_global hj a u) (sq_nonneg (Real.exp 10))
  calc
    _ ≤ (Real.exp 10) ^ 2 * (fixedSourceConstant ^ 2) := by nlinarith only [hm, hw]
    _ ≤ fixedSourceConstant * (fixedSourceConstant ^ 2) :=
      mul_le_mul_of_nonneg_right hEE (by positivity [fixedSourceConstant_one_le])
    _ = _ := by ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem derivative_product_bound {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (u : ℝ)
    (hfn : ∀ i ≤ 13, ‖iteratedDeriv i f u‖ ≤ C) (hgn : ∀ i ≤ 13, ‖iteratedDeriv i g u‖ ≤ D)
    {j : ℕ} (hj : j ≤ 13) : ‖iteratedDeriv j (fun x ↦ f x * g x) u‖ ≤ 8192 * C * D := by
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
set_option maxRecDepth 8192 in
private theorem mellinWindow_derivative {j : ℕ} (hj : j ≤ 13) (u : ℝ) :
    ‖iteratedDeriv j (fun x : ℝ ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2)) u‖ ≤ fixedSourceConstant ^ 2 := by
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
    _ ≤ (16 * (DICutoff.order + 1 : ℝ)) ^ (13 : ℕ) :=
      pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj
    _ ≤ fixedSourceConstant ^ 2 := by norm_num [DICutoff.order, fixedSourceConstant]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem firstProfile_derivative (a u : ℝ) {j : ℕ} (hj : j ≤ 13) :
    ‖iteratedDeriv j (typeIFirstFourierProfile DICutoff.order 0 a) u‖ ≤
      fixedSourceConstant ^ 6 / (1 + |a|) ^ 2 := by
  by_cases hu : u ∈ Icc (-3 : ℝ) 6
  · have hw : ContDiff ℝ ∞ (fun x : ℝ ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2)) :=
      ((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp ((contDiff_id.div_const 2).add contDiff_const)
    have hf : ContDiff ℝ ∞ (fun x : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order 0) (a * Real.exp x)) :=
      ((𝓕 (twistedSchwartzPhi DICutoff.order 0)).smooth ⊤).comp (contDiff_const.mul Real.contDiff_exp)
    change ‖iteratedDeriv j (fun x ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2) *
      𝓕 (twistedSchwartzPhi DICutoff.order 0) (a * Real.exp x)) u‖ ≤ _
    have hD : 0 ≤ fixedSourceConstant^3 / (1+|a|)^2 :=
      div_nonneg (pow_nonneg (zero_le_one.trans fixedSourceConstant_one_le) _) (by positivity)
    apply (derivative_product_bound hw hf (sq_nonneg fixedSourceConstant) hD u
      (fun i hi ↦ mellinWindow_derivative hi u)
      (fun i hi ↦ cutoffFourier_log_scale hi (by linarith only [hu.1])) hj).trans
    have h8192 : (8192 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
    calc
      _ = 8192 * (fixedSourceConstant ^ 2 *
          (fixedSourceConstant ^ 3 / (1 + |a|) ^ 2)) := by ring
      _ ≤ fixedSourceConstant * (fixedSourceConstant ^ 2 *
          (fixedSourceConstant ^ 3 / (1 + |a|) ^ 2)) :=
        mul_le_mul_of_nonneg_right h8192 (by positivity)
      _ = _ := by ring
  · rw [typeIFirstFourierProfile_derivative_zero DICutoff.order j 0 a hu, norm_zero]
    positivity

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem firstDensity_derivative_l1 (a : ℝ) {j : ℕ} (hj : j ≤ 13) :
    (∫ u : ℝ, ‖iteratedDeriv j (typeIFirstFourierSchwartz DICutoff.order 0 a : ℝ → ℂ) u‖) ≤
      fixedSourceConstant ^ 7 / (1 + |a|) ^ 2 := by
  have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  have hz : ∀ u : ℝ, u ∉ Icc (-3 : ℝ) 6 →
      ‖iteratedDeriv j (typeIFirstFourierSchwartz DICutoff.order 0 a : ℝ → ℂ) u‖ = 0 := by
    intro u hu
    change ‖iteratedDeriv j (typeIFirstFourierProfile DICutoff.order 0 a) u‖ = 0
    rw [typeIFirstFourierProfile_derivative_zero DICutoff.order j 0 a hu, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Icc (-3 : ℝ) 6, fixedSourceConstant ^ 6 / (1 + |a|) ^ 2 := by
      apply setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro u hu
      exact firstProfile_derivative a u hj
    _ = 9 * (fixedSourceConstant ^ 6 / (1 + |a|) ^ 2) := by norm_num
    _ ≤ fixedSourceConstant * (fixedSourceConstant ^ 6 / (1 + |a|) ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num [fixedSourceConstant] : (9 : ℝ) ≤ fixedSourceConstant) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem logPhi_derivative {j : ℕ} (hj : j ≤ 13) (u : ℝ) :
    ‖iteratedDeriv j (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖ ≤
      fixedSourceConstant ^ 2 := by
  by_cases hu : u ∈ Icc (-1 : ℝ) 4
  · let F := Real.exp
    let G := (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ)
    have hF : ContDiff ℝ ∞ F := Real.contDiff_exp
    have hG : ContDiff ℝ ∞ G := (DICutoff.schwartzPhi DICutoff.order).smooth ⊤
    have he : Real.exp u ≤ 81 := by
      apply (Real.exp_le_exp.mpr hu.2).trans
      have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 4
      norm_num [Real.exp_one_pow] at hh ⊢
      exact hh
    have hc (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i G (F u)‖ ≤
          (16 * (DICutoff.order + 1 : ℝ)) ^ j := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (DICutoff.schwartzPhi_derivative_bound DICutoff.order i
        (hi.trans (hj.trans (by norm_num [DICutoff.order]))) _).trans
          (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hi)
    have hd (i : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) :
        ‖iteratedFDeriv ℝ i F u‖ ≤ (82 : ℝ) ^ i := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖iteratedDeriv i Real.exp u‖ ≤ _
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos u)]
      exact he.trans ((by norm_num : (81 : ℝ) ≤ 82).trans
        (le_self_pow₀ (by norm_num) (by omega)))
    have hh := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hG hF
      (by simp : (j : ℕ∞ω) ≤ ∞) u hc hd
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
    apply hh.trans
    calc
      _ ≤ ((13).factorial : ℝ) *
          (16 * (DICutoff.order + 1 : ℝ)) ^ (13 : ℕ) * 82 ^ (13 : ℕ) := by
        apply mul_le_mul
        · exact mul_le_mul (by exact_mod_cast Nat.factorial_le hj)
            (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj)
            (by positivity) (by positivity)
        · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 82) hj
        · positivity
        · positivity
      _ ≤ fixedSourceConstant ^ 2 := by norm_num [DICutoff.order, fixedSourceConstant]
  · rw [typeISecondLogPhi_derivative_zero DICutoff.order j hu, norm_zero]
    exact pow_nonneg (zero_le_one.trans fixedSourceConstant_one_le) _

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem logPhi_derivative_l1 {j : ℕ} (hj : j ≤ 13) :
    (∫ u : ℝ, ‖iteratedDeriv j
      (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖) ≤
        fixedSourceConstant ^ 3 := by
  have hz (u : ℝ) (hu : u ∉ Icc (-1 : ℝ) 4) :
      ‖iteratedDeriv j
        (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖ = 0 := by
    rw [typeISecondLogPhi_derivative_zero DICutoff.order j hu, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Icc (-1 : ℝ) 4, fixedSourceConstant ^ 2 :=
      setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        (fun u _ ↦ logPhi_derivative hj u)
    _ = 5 * fixedSourceConstant ^ 2 := by norm_num
    _ ≤ fixedSourceConstant ^ 3 := by
      have hC : (5 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
      calc
        _ ≤ fixedSourceConstant * fixedSourceConstant^2 :=
          mul_le_mul_of_nonneg_right hC (sq_nonneg fixedSourceConstant)
        _ = _ := by ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem fourier_weighted11_envelope (f : 𝓢(ℝ, ℂ)) {A : ℝ}
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ 13 * ‖(𝓕 f) t‖ ≤ A) (t : ℝ) :
    (1 + |t|) ^ 11 * ‖(𝓕 f) t‖ ≤ (2 : ℝ) ^ 12 * A / (1 + t ^ 2) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hb 0)
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t, sq_abs t]
    calc
      _ ≤ (2 : ℝ) ^ 11 * A * 2 := by gcongr <;> linarith only [ht, ht2, hb t, hA]
      _ = _ := by ring
  · have ht1 : 1 ≤ |t| := (lt_of_not_ge ht).le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    calc
      _ ≤ (2 * |t|) ^ 11 * ‖(𝓕 f) t‖ * (2 * t ^ 2) := by
        gcongr <;> linarith only [ht1, ht2]
      _ = (2 : ℝ) ^ 12 * (|t| ^ 13 * ‖(𝓕 f) t‖) := by
        rw [mul_pow, show (13 : ℕ) = 11 + 2 by norm_num, pow_add, sq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw t) (by positivity)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem firstDensity_weighted11_envelope (a t : ℝ) :
    (1 + |t|) ^ 11 * ‖typeIFirstMellinDensity DICutoff.order 0 a t‖ ≤
      (2 : ℝ) ^ 12 * (fixedSourceConstant ^ 7 / (1 + |a|) ^ 2) /
        (1 + t ^ 2) := by
  apply fourier_weighted11_envelope
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using
      firstDensity_derivative_l1 a (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 13 s).trans
      (firstDensity_derivative_l1 a (j := 13) (by norm_num))

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem logPhiDensity_weighted11_envelope (t : ℝ) :
    (1 + |t|) ^ 11 * ‖typeISecondLogPhiDensity DICutoff.order t‖ ≤
      (2 : ℝ) ^ 12 * fixedSourceConstant ^ 3 / (1 + t ^ 2) := by
  apply fourier_weighted11_envelope
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using
      logPhi_derivative_l1 (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 13 s).trans
      (logPhi_derivative_l1 (j := 13) (by norm_num))

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem distributionSourceTest_weighted5_derivativeBudget (a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (s t : ℝ) :
    (1 + |s|) ^ 5 * (1 + |t|) ^ 5 *
      derivativeBudget (typeISecondCSourceTest a Y hY s t) ≤
        fixedSourceConstant ^ 13 /
          ((1 + |a|) ^ 2 * ((1 + s ^ 2) * (1 + t ^ 2))) := by
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  have hp : 1 + |-2 * Real.pi * (s - t)| ≤ 8 * (1 + |s|) * (1 + |t|) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg Real.pi_nonneg]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    have hsub := abs_sub s t
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (s - t))
    nlinarith [abs_nonneg s, abs_nonneg t, mul_nonneg (abs_nonneg s) (abs_nonneg t)]
  have htw := derivativeBudget_mellinTwist
    (typeISecondWideBump DICutoff.order Y hY) (-2 * Real.pi * (s - t))
  have htw' : derivativeBudget
      ((typeISecondWideBump DICutoff.order Y hY).mellinTwist
        (-2 * Real.pi * (s - t))) ≤
      448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2 *
        (1 + |s|) ^ 6 * (1 + |t|) ^ 6 := by
    apply htw.trans
    calc
      _ ≤ 448 * (8 * (1 + |s|) * (1 + |t|)) ^ (6 : ℕ) *
          fixedSourceConstant ^ 2 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 6)
            (by norm_num)
        · exact typeISecondWideBump_budget hY
        · exact derivativeBudget_nonneg _
        · positivity
      _ = _ := by ring
  have hμ := firstDensity_weighted11_envelope a s
  have hν := logPhiDensity_weighted11_envelope t
  rw [typeISecondCSourceTest, scaledSourceLogTest_derivativeBudget]
  simp only [norm_mul, geometricMellinPhase_norm, mul_one]
  calc
    _ ≤ (1 + |s|) ^ 5 * (1 + |t|) ^ 5 *
        ((‖typeIFirstMellinDensity DICutoff.order 0 a s‖ *
          ‖typeISecondLogPhiDensity DICutoff.order t‖) *
        (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2 *
          (1 + |s|) ^ 6 * (1 + |t|) ^ 6)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htw' (by positivity))
        (by positivity)
    _ = (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2) *
        (((1 + |s|) ^ 11 * ‖typeIFirstMellinDensity DICutoff.order 0 a s‖) *
          ((1 + |t|) ^ 11 * ‖typeISecondLogPhiDensity DICutoff.order t‖)) := by ring
    _ ≤ (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2) *
        (((2 : ℝ) ^ 12 * (fixedSourceConstant ^ 7 / (1 + |a|) ^ 2) /
          (1 + s ^ 2)) *
        ((2 : ℝ) ^ 12 * fixedSourceConstant ^ 3 / (1 + t ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hμ hν (by positivity) (by positivity)) (by positivity)
    _ = (448 * 8 ^ (6 : ℕ) * (2 : ℝ) ^ 24) * fixedSourceConstant ^ 12 /
        ((1 + |a|) ^ 2 * ((1 + s ^ 2) * (1 + t ^ 2))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hc : 448 * 8 ^ (6 : ℕ) * (2 : ℝ) ^ 24 ≤ fixedSourceConstant := by
        norm_num [fixedSourceConstant]
      convert mul_le_mul_of_nonneg_right hc (pow_nonneg hC0.le 12) using 1
      ring

def distributionTwistCost (ξ : ℂ) : ℝ := (1 + |ξ.re|)^3 * (1 + |ξ.im|)^3

set_option maxRecDepth 8192 in
theorem distributionSourceTest_abel_twist_derivativeBudget (a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (ξ : ℂ) :
    abelCost ξ * distributionTwistCost ξ * derivativeBudget (typeISecondCSourceTest a Y hY ξ.re ξ.im) ≤
      fixedSourceConstant ^ 14 /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have hC : (16 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
  calc
    _ ≤ (16 * ((1 + |ξ.re|)^2 * (1 + |ξ.im|)^2)) * distributionTwistCost ξ *
        derivativeBudget (typeISecondCSourceTest a Y hY ξ.re ξ.im) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abelCost_le ξ)
        (by unfold distributionTwistCost; positivity)) (derivativeBudget_nonneg _)
    _ = 16 * ((1 + |ξ.re|)^5 * (1 + |ξ.im|)^5 *
        derivativeBudget (typeISecondCSourceTest a Y hY ξ.re ξ.im)) := by unfold distributionTwistCost; ring
    _ ≤ 16 * (fixedSourceConstant^13 /
        ((1 + |a|)^2 * ((1 + ξ.re^2) * (1 + ξ.im^2)))) :=
      mul_le_mul_of_nonneg_left (distributionSourceTest_weighted5_derivativeBudget a hY ξ.re ξ.im)
        (by norm_num)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      convert mul_le_mul_of_nonneg_right hC
        (pow_nonneg (zero_le_one.trans fixedSourceConstant_one_le) 13) using 1
      ring

set_option maxRecDepth 8192 in
theorem distributionSourceTest_abel_twist_fixed_budget {P P₀ Y : ℝ}
    (hP : 0 < P) (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (ξ : ℂ) :
    abelCost ξ * distributionTwistCost ξ * derivativeBudget
      (typeISecondCSourceTest (DIMellin.signedSourceFrequency negative P P₀)
        Y hY ξ.re ξ.im) ≤
      DIMellin.fixedSourceCost 0 P₀ P * planeCauchyKernel ξ := by
  have hC : fixedSourceConstant ^ (14 : ℕ) ≤ Real.exp 1000000 :=
    (pow_le_pow_right₀ fixedSourceConstant_one_le
      (by norm_num : (14 : ℕ) ≤ 15)).trans fixedSourceConstant_pow_fifteen
  have hkernel : 0 ≤ planeCauchyKernel ξ := by unfold planeCauchyKernel; positivity
  apply (distributionSourceTest_abel_twist_derivativeBudget _ hY ξ).trans
  rw [DIMellin.signedSourceFrequency_abs hP hP₀ negative]
  have hg := natural_frequency_gain_le hP₀ hP
  rw [abs_of_pos (div_pos hP hP₀)] at hg
  calc
    _ = fixedSourceConstant ^ 14 * ((1 + P / P₀) ^ 2)⁻¹ *
        planeCauchyKernel ξ := by
      simp only [planeCauchyKernel, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ Real.exp 1000000 * min 1 ((P₀ / P) ^ 2) * planeCauchyKernel ξ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC hg (by positivity)
        (Real.exp_pos _).le) hkernel
    _ = _ := by
      simp only [DIMellin.fixedSourceCost, DIMellin.naturalSourceGain,
        abs_zero, add_zero, one_pow, one_mul]

end

end Erdos287.ClassicalDI.MellinBudget

end PartMellin

section PartMono

 

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.DIMellin

namespace DistributionSwitch

noncomputable section

def skewNonzero (U V C D Z : ℝ) : ℝ :=
  C * D * U^2 * V^2 + C * Z * D * U * V * Real.sqrt V

def skewKSq (U V W C D Z : ℝ) : ℝ :=
  skewNonzero U V C D Z + D^2 * W * U

theorem skewNonzero_nonneg {U V C D Z : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hD : 0 ≤ D) (hZ : 0 ≤ Z) :
    0 ≤ skewNonzero U V C D Z := by
  unfold skewNonzero
  positivity

theorem skewKSq_nonneg {U V W C D Z : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) (hZ : 0 ≤ Z) :
    0 ≤ skewKSq U V W C D Z := by
  exact add_nonneg (skewNonzero_nonneg hU hV hC hD hZ) (by positivity)

private theorem skew_prefactor_sq_le {U V P C D Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hC : 0 < C) (hD : 0 < D) (hZ : 0 < Z) :
    (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
      classicalGain (U * V) V (Z / (2 * Real.pi))) ^ 2 ≤
      2 * skewNonzero U V C D Z := by
  have hmass := natural_mass (P₀ := 2 * V * C / D) (by positivity) hP
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hZle : Z / (2 * Real.pi) ≤ Z :=
    div_le_self hZ.le hpi
  have hgain : classicalGain (U * V) V (Z / (2 * Real.pi)) ^ 2 ≤
      1 + Z * Real.sqrt V / (U * V) := by
    apply (classicalGain_sq_le (mul_pos hU hV) hV.le (by positivity)).trans
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hZle (Real.sqrt_nonneg V)) (mul_pos hU hV).le)
  calc
    _ = (D^2 * U^2 * V) * (P * naturalGain (2 * V * C / D) P ^ 2) *
        classicalGain (U * V) V (Z / (2 * Real.pi)) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (mul_pos hV hP).le]
      ring
    _ ≤ (D^2 * U^2 * V) * (2 * V * C / D) * (1 + Z * Real.sqrt V / (U * V)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmass (by positivity)) hgain
        (sq_nonneg _) (by positivity)
    _ = _ := by
      unfold skewNonzero
      field_simp

private theorem skew_square_from_mass {U V D C P Q Y F R E Z : ℝ}
    (hZ : 0 < Z)
    (hU : 0 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hR : 1 ≤ R)
    (hmass : firstMassBudget U V P ((U * V) ^ 2 / P) F (by positivity) ≤
      R * (U * V) * P) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
      fullSourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 * skewNonzero U V C D Z * E := by
  let G := sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity)
  let K := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P
  let A := sourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 *
    classicalGain (U * V) V (Z / (2 * Real.pi)) ^ 2 * D ^ 2 * U ^ 2 * (V * P) * E
  let S := 4 * Real.pi ^ 4 * (Real.exp 1000000) ^ 2 * sourceSquareConstant *
    R * (1 + Real.log (2 * Y)) ^ 2 * E
  have hG : G ^ 2 ≤ A := source_square_from_mass hU hV hP hQ
    hD.le hY hF hE hPL hQL hR (by positivity) hmass
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hS : 0 ≤ S := by
    dsimp only [S]
    positivity [sourceSquareConstant_pos]
  calc
    _ = K ^ 2 * G ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * A := mul_le_mul_of_nonneg_left hG (sq_nonneg K)
    _ = S * (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
        classicalGain (U * V) V (Z / (2 * Real.pi))) ^ 2 := by
      dsimp only [K, A, S]
      rw [fixedSourceCost_zero]
      simp only [mul_pow, Real.sq_sqrt (mul_pos hV hP).le]
      ring
    _ ≤ S * (2 * skewNonzero U V C D Z) :=
      mul_le_mul_of_nonneg_left (skew_prefactor_sq_le hU hV hP hC hD hZ) hS
    _ = _ := by dsimp only [S, fullSourceSquareConstant]; ring

 
theorem skew_square {U V D C P Q Y F E Z : ℝ}
    (hZ : 0 < Z)
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hF : 1 ≤ F) (hE : 0 ≤ E) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
      Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
        (1 + Real.log (2 * Y)) ^ 2 * skewNonzero U V C D Z * E := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hL : 1 ≤ U * V := one_le_mul_of_one_le_of_one_le hU.le hV
  have hCM : 1 ≤ averagedMassConstant := by
    have he : 1 ≤ Real.exp (301000 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
    have hc := IntervalMean.averageConstant_pos
    unfold averagedMassConstant
    linarith
  have hpower : 1 ≤ (U * V) ^ (5 * IntervalMean.d) :=
    Real.one_le_rpow hL (by have hd := IntervalMean.d_pos; positivity)
  have hR := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCM hF) hpower
  have hm := averaged_firstMassBudget_factored hU0 hV0 hL hP hPL hF (by positivity)
  apply (skew_square_from_mass hZ hU0 hV0 hD hC hP0 hQ hY
    (zero_le_one.trans hF) hE hPL hQL hR hm).trans
  have hK := skewNonzero_nonneg hU0.le hV0.le hC.le hD.le hZ.le
  calc
    _ = (fullSourceSquareConstant * averagedMassConstant) *
        (F * (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Y)) ^ 2 *
          skewNonzero U V C D Z * E) := by ring
    _ ≤ Threshold.spectralConstant *
        (F * (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Y)) ^ 2 *
          skewNonzero U V C D Z * E) :=
      mul_le_mul_of_nonneg_right fixed_source_constants_payment (by positivity)
    _ = _ := by ring

end

end DistributionSwitch

end PartMono
