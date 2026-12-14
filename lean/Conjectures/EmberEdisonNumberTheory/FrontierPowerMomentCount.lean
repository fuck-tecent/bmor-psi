import Mathlib
import Conjectures.Goldbach.Hua1938LemmaWeylExponentialSumMoments

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

namespace FrontierPowerMoment
open Finset MeasureTheory AnalyticNumberTheory.ExponentialSums

def tuples (A : Finset ℕ) (s : ℕ) : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => A)

def count (A : Finset ℕ) (f : ℕ → ℤ) (s : ℕ) : ℕ :=
  ((tuples A s ×ˢ tuples A s).filter (fun w => (∑ i, f (w.1 i)) = ∑ i, f (w.2 i))).card

private theorem phase_sum {ι : Type*} (A : Finset ι) (f : ι → ℝ) :
    hlWaring_vmvE (∑ i ∈ A, f i) = ∏ i ∈ A, hlWaring_vmvE (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [hlWaring_vmvE_zero]
  | insert i A hi ih => simp [hi, ih, hlWaring_vmvE_add]

theorem count_eq_integral (A : Finset ℕ) (f : ℕ → ℤ) (s : ℕ) :
    (count A f s : ℝ) = ∫ t in (0 : ℝ)..1,
      ‖∑ n ∈ A, hlWaring_vmvE ((f n : ℝ) * t)‖ ^ (2 * s) := by
  classical
  let T := tuples A s
  let F (t : ℝ) := ∑ n ∈ A, hlWaring_vmvE ((f n : ℝ) * t)
  let H (w : (Fin s → ℕ) × (Fin s → ℕ)) : ℤ := (∑ i, f (w.1 i)) - ∑ i, f (w.2 i)
  let G (t : ℝ) := ∑ w ∈ T ×ˢ T, hlWaring_vmvE ((H w : ℝ) * t)
  have hφ (t : ℝ) (v : Fin s → ℕ) :
      ∏ i, hlWaring_vmvE ((f (v i) : ℝ) * t) =
        hlWaring_vmvE (((∑ i, f (v i) : ℤ) : ℝ) * t) := by
    rw [← phase_sum]
    push_cast
    rw [sum_mul]
  have hF (t : ℝ) : F t ^ s =
      ∑ v ∈ T, hlWaring_vmvE (((∑ i, f (v i) : ℤ) : ℝ) * t) := by
    dsimp only [F]
    rw [Finset.sum_pow']
    exact sum_congr rfl fun v _ => hφ t v
  have hexp (t : ℝ) : ((‖F t‖ ^ (2 * s) : ℝ) : ℂ) = G t := by
    rw [pow_mul, Complex.ofReal_pow, hlWaring_vmv_norm_sq_eq_mul_star, mul_pow,
      ← star_pow, hF, star_sum, Finset.sum_mul_sum]
    unfold G
    rw [Finset.sum_product]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [hlWaring_star_vmvE, ← hlWaring_vmvE_add]
    congr 1
    dsimp only [H]
    push_cast
    ring
  have hcont (w : (Fin s → ℕ) × (Fin s → ℕ)) :
      Continuous (fun t : ℝ => hlWaring_vmvE ((H w : ℝ) * t)) :=
    hlWaring_continuous_vmvE.comp (continuous_const.mul continuous_id)
  have hG : IntervalIntegrable G volume 0 1 :=
    (continuous_finsetSum _ (fun w _ => hcont w)).intervalIntegrable 0 1
  change (count A f s : ℝ) = ∫ t in (0 : ℝ)..1, ‖F t‖ ^ (2 * s)
  calc
    _ = (∑ w ∈ T ×ˢ T, if H w = 0 then (1 : ℂ) else 0).re := by
      simp [count, T, H, sub_eq_zero]
    _ = (∫ t in (0 : ℝ)..1, G t).re := by
      dsimp only [G]
      rw [intervalIntegral.integral_finsetSum (fun w _ => (hcont w).intervalIntegrable 0 1)]
      simp_rw [hlWaring_intervalIntegral_vmvE_int]
    _ = _ := by
      rw [← hlWaring_vmv_intervalIntegral_re hG]
      apply intervalIntegral.integral_congr
      intro t _
      exact (congrArg Complex.re (hexp t)).symm

end FrontierPowerMoment

theorem Conjectures.EmberEdisonNumberTheory.FrontierPowerMomentCount :
    (by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → j ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      let s := 2 ^ (j - 1)
      let T := Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 M)
      let W := (T ×ˢ T).filter (fun z => (∑ i, z.1 i ^ k) = ∑ i, z.2 i ^ k)
      (W.card : ℝ) ≤ C * (M : ℝ) ^ (((2 ^ j : ℕ) : ℝ) - (j : ℝ) + ε)) := by
  classical
  intro k j hj hjk ε hε
  obtain ⟨C, hC, hHua⟩ := Conjectures.Goldbach.Hua1938LemmaWeylExponentialSumMoments k j hj hjk ε hε
  refine ⟨C, hC, fun M hM => ?_⟩
  let s : ℕ := 2 ^ (j - 1)
  have hexp : 2 * s = 2 ^ j := by
    have h : j - 1 + 1 = j := by omega
    calc
      2 * s = 2 ^ (j - 1 + 1) := (pow_succ' 2 (j - 1)).symm
      _ = 2 ^ j := congrArg (fun n : ℕ => 2 ^ n) h
  have hsets :
      FrontierPowerMoment.count (Finset.Icc 1 M) (fun n => (n : ℤ) ^ k) s =
        ((FrontierPowerMoment.tuples (Finset.Icc 1 M) s ×ˢ
          FrontierPowerMoment.tuples (Finset.Icc 1 M) s).filter
            (fun a => (∑ i, a.1 i ^ k) = ∑ i, a.2 i ^ k)).card := by
    unfold FrontierPowerMoment.count
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro a _
    change (∑ i, (a.1 i : ℤ) ^ k) = (∑ i, (a.2 i : ℤ) ^ k) ↔ _
    simp only [← Nat.cast_pow, ← Nat.cast_sum, Nat.cast_inj]
  change ((((FrontierPowerMoment.tuples (Finset.Icc 1 M) s ×ˢ
          FrontierPowerMoment.tuples (Finset.Icc 1 M) s).filter
          (fun a => (∑ i, a.1 i ^ k) = ∑ i, a.2 i ^ k)).card : ℝ)) ≤ _
  rw [← hsets, FrontierPowerMoment.count_eq_integral, hexp,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hphase (t : ℝ) (n : ℕ) :
      AnalyticNumberTheory.ExponentialSums.hlWaring_vmvE ((((n : ℤ) ^ k : ℤ) : ℝ) * t) =
        Complex.exp (2 * Real.pi * Complex.I * (t * ((n : ℝ) ^ k))) := by
    unfold AnalyticNumberTheory.ExponentialSums.hlWaring_vmvE
    push_cast
    congr 1
    ring
  simpa only [hphase] using hHua M hM
