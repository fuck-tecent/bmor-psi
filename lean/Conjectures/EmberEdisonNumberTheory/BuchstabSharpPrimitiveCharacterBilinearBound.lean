import Conjectures.Goldbach.SharpMultiplicativeLargeSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/External/SmoothedBilinearDispersion.lean
Directory layout and source formatting adapted for Goldbach Proofs.
The multiplicative large sieve input is the proved site lemma Conjectures.Goldbach.SharpMultiplicativeLargeSieve.
Task L-ember-edison-number-theory-buchstab-sharp-primitive-character-bilinear-bound.
-/

open scoped BigOperators

open Classical in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabSharpPrimitiveCharacterBilinearBound :
    (letI := Classical.propDecidable;
     ∀ (M₁ L₁ M₂ L₂ R : ℕ) (a b : ℕ → ℂ) (W : ℕ → ℝ) (C_W : ℝ),
       0 ≤ C_W →
       (∀ r ∈ Finset.Icc 1 R, ((Nat.totient r : ℝ) / (r : ℝ)) * |W r| ≤ C_W) →
       ∑ r ∈ Finset.Icc 1 R, |W r| *
         ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
           ‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ *
             ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖
         ≤ C_W *
             Real.sqrt ((L₁ : ℝ) + (R : ℝ) ^ 2) *
             Real.sqrt (∑ m ∈ Finset.Ico M₁ (M₁ + L₁), ‖a m‖ ^ 2) *
             Real.sqrt ((L₂ : ℝ) + (R : ℝ) ^ 2) *
             Real.sqrt (∑ k ∈ Finset.Ico M₂ (M₂ + L₂), ‖b k‖ ^ 2)) := by
  classical
  intro M₁ L₁ M₂ L₂ R a b W C_W hCW_nn hCW
  have hstepW :
      ∑ r ∈ Finset.Icc 1 R, |W r| *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ *
            ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖
      ≤ C_W * ∑ r ∈ Finset.Icc 1 R, ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ *
              ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by lia : r ≠ 0))
    have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (by lia : r ≠ 0))
    have hS_nn : 0 ≤
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ *
            ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hW_eq : |W r| =
        (((Nat.totient r : ℝ) / (r : ℝ)) * |W r|) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
      field_simp [hr_pos.ne', hphi_pos.ne']
    rw [hW_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCW r hr)
      (mul_nonneg (div_nonneg hr_pos.le hphi_pos.le) hS_nn)
  set Idx : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
    (Finset.Icc 1 R).sigma fun r =>
      (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)
  let f : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun p =>
    Real.sqrt ((p.1 : ℝ) / (Nat.totient p.1 : ℝ)) *
      ‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * p.2 m‖
  let g : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun p =>
    Real.sqrt ((p.1 : ℝ) / (Nat.totient p.1 : ℝ)) *
      ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * p.2 k‖
  have hprod_eq :
      ∑ r ∈ Finset.Icc 1 R, ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ *
            ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖
      = ∑ p ∈ Idx, f p * g p := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    have hdiv_nn : 0 ≤ (r : ℝ) / (Nat.totient r : ℝ) := by positivity
    dsimp only [f, g]
    calc
      ((r : ℝ) / (Nat.totient r : ℝ)) *
          (‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ *
            ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖)
          = (Real.sqrt ((r : ℝ) / (Nat.totient r : ℝ)) *
              Real.sqrt ((r : ℝ) / (Nat.totient r : ℝ))) *
              (‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ *
                ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖) := by
            rw [Real.mul_self_sqrt hdiv_nn]
      _ = _ := by ring
  have hsq_f :
      ∑ p ∈ Idx, (f p) ^ 2 =
        ∑ r ∈ Finset.Icc 1 R, ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsq_g :
      ∑ p ∈ Idx, (g p) ^ 2 =
        ∑ r ∈ Finset.Icc 1 R, ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖ ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hcs_sq : (∑ p ∈ Idx, f p * g p) ^ 2 ≤ (∑ p ∈ Idx, (f p) ^ 2) * (∑ p ∈ Idx, (g p) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Idx f g
  have hfg_nn : 0 ≤ ∑ p ∈ Idx, f p * g p :=
    Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hf_sum_nn : 0 ≤ ∑ p ∈ Idx, (f p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg_sum_nn : 0 ≤ ∑ p ∈ Idx, (g p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs :
      ∑ p ∈ Idx, f p * g p ≤ Real.sqrt (∑ p ∈ Idx, (f p) ^ 2) * Real.sqrt (∑ p ∈ Idx, (g p) ^ 2) := by
    rw [← Real.sqrt_sq hfg_nn, ← Real.sqrt_mul hf_sum_nn]
    exact Real.sqrt_le_sqrt hcs_sq
  have hls₁ :
      Real.sqrt (∑ p ∈ Idx, (f p) ^ 2) ≤
        Real.sqrt ((L₁ : ℝ) + (R : ℝ) ^ 2) *
          Real.sqrt (∑ m ∈ Finset.Ico M₁ (M₁ + L₁), ‖a m‖ ^ 2) := by
    rw [hsq_f, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (Conjectures.Goldbach.SharpMultiplicativeLargeSieve M₁ L₁ R a)
  have hls₂ :
      Real.sqrt (∑ p ∈ Idx, (g p) ^ 2) ≤
        Real.sqrt ((L₂ : ℝ) + (R : ℝ) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.Ico M₂ (M₂ + L₂), ‖b k‖ ^ 2) := by
    rw [hsq_g, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (Conjectures.Goldbach.SharpMultiplicativeLargeSieve M₂ L₂ R b)
  have hmul :
      ∑ p ∈ Idx, f p * g p ≤
        (Real.sqrt ((L₁ : ℝ) + (R : ℝ) ^ 2) *
          Real.sqrt (∑ m ∈ Finset.Ico M₁ (M₁ + L₁), ‖a m‖ ^ 2)) *
        (Real.sqrt ((L₂ : ℝ) + (R : ℝ) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.Ico M₂ (M₂ + L₂), ‖b k‖ ^ 2)) :=
    hcs.trans (mul_le_mul hls₁ hls₂ (Real.sqrt_nonneg _) (by positivity))
  calc
    ∑ r ∈ Finset.Icc 1 R, |W r| *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖∑ m ∈ Finset.Ico M₁ (M₁ + L₁), a m * ψ m‖ *
            ‖∑ k ∈ Finset.Ico M₂ (M₂ + L₂), b k * ψ k‖
        ≤ C_W * ∑ p ∈ Idx, f p * g p := by rw [← hprod_eq]; exact hstepW
    _ ≤ C_W *
          ((Real.sqrt ((L₁ : ℝ) + (R : ℝ) ^ 2) *
            Real.sqrt (∑ m ∈ Finset.Ico M₁ (M₁ + L₁), ‖a m‖ ^ 2)) *
          (Real.sqrt ((L₂ : ℝ) + (R : ℝ) ^ 2) *
            Real.sqrt (∑ k ∈ Finset.Ico M₂ (M₂ + L₂), ‖b k‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hmul hCW_nn
    _ = C_W *
          Real.sqrt ((L₁ : ℝ) + (R : ℝ) ^ 2) *
          Real.sqrt (∑ m ∈ Finset.Ico M₁ (M₁ + L₁), ‖a m‖ ^ 2) *
          Real.sqrt ((L₂ : ℝ) + (R : ℝ) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.Ico M₂ (M₂ + L₂), ‖b k‖ ^ 2) := by ring
