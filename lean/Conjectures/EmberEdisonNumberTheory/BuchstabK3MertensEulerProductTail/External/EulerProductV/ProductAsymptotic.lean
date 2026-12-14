import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.External.CharacterSums.DirichletGRH
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/External/EulerProductV/ProductAsymptotic.lean
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitching.External

noncomputable def VN (N z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range z).filter (fun p => p.Prime ∧ ¬ p ∣ N),
    (1 - 1 / ((p : ℝ) - 1))

noncomputable def deltaV_bjs (N : ℕ) (x : ℝ) : ℝ :=
  let f1 := (1.45 : ℝ) * (Real.log N / (x - 1)) * (1 + 10 * Real.log (Real.log N) / Real.log N)
  let f2 := (1.002 : ℝ) / (x - 3)
  let f3 := (1 : ℝ) / (2 * (Real.log x) ^ 2)
  let d_lo := 1 - (1 - f1) * (1 - f2) * (1 - f3)
  let d_hi := (1 + f1) * (1 + f2) * (1 + f3) - 1
  max d_lo d_hi

noncomputable def deltaV_bs (N : ℕ) (x : ℝ) : ℝ :=
  let f1 := (3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x)
  let f2 := (2 : ℝ) / x
  let f3 := (8 * Real.log N) / x
  let f4 := (1 : ℝ) / (x - 1)
  let d_lo := 1 - (1 - f1) * (1 - f2) * (1 - f3) * (1 - f4)
  let d_hi := (1 + f1) * (1 + f2) * (1 + f3) * (1 + f4) - 1
  max d_lo d_hi

noncomputable def UN_ratio (U_c : ℝ) (N : ℕ) : ℝ :=
  U_c * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def EulerProductVPremise (U_c eNegGamma : ℝ) : Prop :=
  ∀ (N : ℕ), Even N → 3 ≤ N → ∀ (x : ℝ), 285 ≤ x →
    (1 - deltaV_bjs N x) * (eNegGamma * UN_ratio U_c N) / Real.log x ≤ VN N (Nat.ceil x) ∧
      VN N (Nat.ceil x) ≤ (1 + deltaV_bjs N x) * (eNegGamma * UN_ratio U_c N) / Real.log x

def EulerProductVGRHPremise (U_c eNegGamma : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ (N : ℕ), Even N → 3 ≤ N → ∀ (x : ℝ), 8 ≤ x →
      (1 - deltaV_bs N x) * (eNegGamma * UN_ratio U_c N) / Real.log x ≤ VN N (Nat.ceil x) ∧
        VN N (Nat.ceil x) ≤ (1 + deltaV_bs N x) * (eNegGamma * UN_ratio U_c N) / Real.log x

theorem UN_ratio_ge_Uc {U_c : ℝ} {N : ℕ} (hUc : 0 < U_c) :
    U_c ≤ UN_ratio U_c N := by
  unfold UN_ratio
  have hprod : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.one_le_prod₀ ?_
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have hden_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    rw [one_le_div hden_pos]
    linarith
  exact le_mul_of_one_le_right hUc.le hprod

private lemma factor_mem_Icc {p : ℕ} (hp : p.Prime) :
    0 ≤ 1 - 1 / ((p : ℝ) - 1) ∧ 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hnonneg : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one hden_pos.le
  have hle : 1 / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  exact ⟨by linarith, by linarith⟩

theorem VN_nonneg (N z : ℕ) : 0 ≤ VN N z :=
  Finset.prod_nonneg fun _ hp => (factor_mem_Icc ((Finset.mem_filter.mp hp).2).1).1

theorem VN_pos_of_even {N : ℕ} (z : ℕ) (hN : Even N) : 0 < VN N z := by
  unfold VN
  refine Finset.prod_pos fun p hp => ?_
  have hmem := (Finset.mem_filter.mp hp).2
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    exact hmem.2 (even_iff_two_dvd.mp hN)
  have hp3 : (3 : ℝ) ≤ p := by
    exact_mod_cast lt_of_le_of_ne hmem.1.two_le hp_ne_two.symm
  have hden_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlt : 1 / ((p : ℝ) - 1) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  linarith

theorem VN_le_one (N z : ℕ) : VN N z ≤ 1 :=
  Finset.prod_le_one₀
    (fun _ hp => (factor_mem_Icc ((Finset.mem_filter.mp hp).2).1).1)
    (fun _ hp => (factor_mem_Icc ((Finset.mem_filter.mp hp).2).1).2)

end BuchstabSwitching.External
