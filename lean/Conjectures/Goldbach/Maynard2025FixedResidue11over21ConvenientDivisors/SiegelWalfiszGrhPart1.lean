import Mathlib
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GrhPrimeAp
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas2
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.GrhBridge

















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section





def SiegelWalfiszSubintervalAt (B₀ : ℝ) (C_SW : ℝ → ℝ) (N : ℝ) (α : ℕ → ℂ) : Prop :=
  ∀ (A : ℝ), 1 < A →
    ∀ (L' U' : ℕ), ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
      ∀ (d q : ℕ), 1 ≤ d → 1 ≤ q →
        ∀ (b : ℤ), Nat.Coprime q b.natAbs →
          ‖∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
              α n * apWeightC b q n‖ ≤
            C_SW A * N * ((Nat.divisors d).card : ℝ) ^ (max B₀ 1) / (Real.log N) ^ A


lemma siegelWalfiszAt_of_subinterval {B₀ : ℝ} {C_SW : ℝ → ℝ} {N : ℝ} {α : ℕ → ℂ}
    (h : SiegelWalfiszSubintervalAt B₀ C_SW N α) :
    SiegelWalfiszAt B₀ C_SW N α := by
  intro A hA d q hd hq b hcop
  have hEq : dyadicIoc N = Finset.Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊ := by
    ext n; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hEq]
  exact h A hA (⌊N⌋₊ + 1) ⌊2 * N⌋₊ (Nat.lt_succ_self _) le_rfl d q hd hq b hcop


lemma siegelWalfiszSubinterval_restrict_Icc {B₀ : ℝ} {C_SW : ℝ → ℝ} {N : ℝ} {α : ℕ → ℂ}
    (h : SiegelWalfiszSubintervalAt B₀ C_SW N α) (L₁ U₁ : ℕ) :
    SiegelWalfiszSubintervalAt B₀ C_SW N (fun n => if n ∈ Finset.Icc L₁ U₁ then α n else 0) := by
  intro A hA L' U' hL' hU' d q hd hq b hcop
  let L₂ : ℕ := max L' L₁
  let U₂ : ℕ := min U' U₁
  have hEq :
      (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
        (if n ∈ Finset.Icc L₁ U₁ then α n else 0) * apWeightC b q n) =
      ∑ n ∈ (Finset.Icc L₂ U₂).filter (fun n => Nat.Coprime n d), α n * apWeightC b q n := by
    have h1 : (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
          (if n ∈ Finset.Icc L₁ U₁ then α n else 0) * apWeightC b q n) =
        ∑ n ∈ ((Finset.Icc L' U').filter (fun n => Nat.Coprime n d)).filter (fun n => n ∈ Finset.Icc L₁ U₁),
          α n * apWeightC b q n := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [h1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, L₂, U₂, max_le_iff, le_min_iff]; tauto
  rw [hEq]
  exact h A hA L₂ U₂ (lt_of_lt_of_le hL' (le_max_left _ _)) ((min_le_left _ _).trans hU') d q hd hq b hcop


lemma siegelWalfiszSubinterval_mono_B0 {B₀ B₁ : ℝ} {C_SW : ℝ → ℝ} {N : ℝ} {α : ℕ → ℂ}
    (hB : B₀ ≤ B₁) (hC : ∀ A, 1 < A → 0 ≤ C_SW A) (hN : 1 ≤ N)
    (h : SiegelWalfiszSubintervalAt B₀ C_SW N α) :
    SiegelWalfiszSubintervalAt B₁ C_SW N α := by
  intro A hA L' U' hL' hU' d q hd hq b hcop
  have h1 := h A hA L' U' hL' hU' d q hd hq b hcop
  have hdiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩)
  have hpow : (d.divisors.card : ℝ) ^ (max B₀ 1) ≤ (d.divisors.card : ℝ) ^ (max B₁ 1) :=
    Real.rpow_le_rpow_of_exponent_le hdiv1 (max_le_max_right 1 hB)
  have hCnn : 0 ≤ C_SW A * N := mul_nonneg (hC A hA) (by linarith)
  exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCnn)
    (Real.rpow_nonneg (Real.log_nonneg hN) A))


lemma z0Param_eventually_ge_log_rpow (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, (Real.log (2 * x)) ^ B ≤ z0Param x := by
  have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 / (2 * max B 1) by positivity)
  have hComp : ∀ᶠ x : ℝ in atTop,
      ‖(Real.log (Real.log x)) ^ (4 : ℝ)‖ ≤ (1 / (2 * max B 1)) * ‖(Real.log x) ^ (1 : ℝ)‖ :=
    Real.tendsto_log_atTop.eventually ho
  have hLogBig : ∀ᶠ x : ℝ in atTop, Real.exp 2 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 2)
  filter_upwards [hComp, hLogBig, eventually_ge_atTop (16 : ℝ)] with x hx hLog2 hx16
  have hxPos : 0 < x := by linarith
  have hlogGt1 : 1 < Real.log x := by
    have h1 : (1 : ℝ) < Real.exp 2 := by
      have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
    linarith
  have hlogPos : 0 < Real.log x := by linarith
  have hllGt1 : 1 < Real.log (Real.log x) := by
    have h1 := Real.log_le_log (Real.exp_pos 2) hLog2
    rw [Real.log_exp] at h1
    linarith
  have hllPos : 0 < Real.log (Real.log x) := by linarith
  have hLog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    have hle : 2 * x ≤ x ^ 2 := by nlinarith
    calc Real.log (2 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log x := by rw [Real.log_pow]; ring
  have hB1 : max B 1 ≥ 1 := le_max_right B 1
  have h4 : (Real.log (Real.log x)) ^ 4 ≤ (1 / (2 * max B 1)) * Real.log x := by
    have hEq4 : (Real.log (Real.log x)) ^ (4 : ℝ) = (Real.log (Real.log x)) ^ (4 : ℕ) :=
      Real.rpow_natCast _ 4
    rw [hEq4, Real.rpow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlogPos.le] at hx
    exact hx
  have hLogTarget : B * Real.log (Real.log (2 * x)) ≤ Real.log x / (Real.log (Real.log x)) ^ 3 := by
    have hLog2xGt1 : 1 < Real.log (2 * x) := hlogGt1.trans_le (Real.log_le_log hxPos (by linarith))
    have hll2x : Real.log (Real.log (2 * x)) ≤ 2 * Real.log (Real.log x) := by
      have h1 : Real.log (2 * x) ≤ (Real.log x) ^ 2 := by
        have h2le : (2 : ℝ) ≤ Real.log x := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
          have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
          linarith [Real.log_two_gt_d9]
        nlinarith [hLog2x]
      calc Real.log (Real.log (2 * x)) ≤ Real.log ((Real.log x) ^ 2) := Real.log_le_log (by linarith) h1
        _ = 2 * Real.log (Real.log x) := by rw [Real.log_pow]; ring
    have hBmul : B * Real.log (Real.log (2 * x)) ≤ 2 * max B 1 * Real.log (Real.log x) := by
      have hll2xNn : 0 ≤ Real.log (Real.log (2 * x)) := Real.log_nonneg hLog2xGt1.le
      calc B * Real.log (Real.log (2 * x))
          ≤ max B 1 * Real.log (Real.log (2 * x)) := mul_le_mul_of_nonneg_right (le_max_left B 1) hll2xNn
        _ ≤ max B 1 * (2 * Real.log (Real.log x)) := mul_le_mul_of_nonneg_left hll2x (by linarith)
        _ = 2 * max B 1 * Real.log (Real.log x) := by ring
    have hStep : 2 * max B 1 * Real.log (Real.log x) ≤ Real.log x / (Real.log (Real.log x)) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hllPos 3)]
      have hMul := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * max B 1 by positivity)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hMul
      have hEq : 2 * max B 1 * Real.log (Real.log x) * (Real.log (Real.log x)) ^ 3 =
          2 * max B 1 * (Real.log (Real.log x)) ^ 4 := by ring
      linarith
    exact hBmul.trans hStep
  have hExp := Real.exp_le_exp.mpr hLogTarget
  have hLog2xPos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hLhs : Real.exp (B * Real.log (Real.log (2 * x))) = (Real.log (2 * x)) ^ B := by
    rw [Real.rpow_def_of_pos hLog2xPos, mul_comm]
  have hRhs : Real.exp (Real.log x / (Real.log (Real.log x)) ^ 3) = z0Param x := by
    dsimp [z0Param]
    rw [Real.rpow_def_of_pos hxPos, mul_one_div]
  rwa [hLhs, hRhs] at hExp




end
end Conjectures.Goldbach.Maynard11over21
