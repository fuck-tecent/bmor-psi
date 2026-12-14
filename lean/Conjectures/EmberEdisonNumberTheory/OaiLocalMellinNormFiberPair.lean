import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI math release and its contributors.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/DirichletL/Mellin/LocalNonvanishing.lean
-/

open scoped BigOperators

open scoped Topology
open Filter

namespace OAI.MellinNormFibers

/- Analytic continuation lemmas adapted from DirichletL/Arithmetic/EisensteinCoordinates.lean. -/

theorem zero_free_of_analytic_identity
    (σ : ℝ) (hσ : σ < 1) (L M W : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s | σ < s.re})
    (hM : AnalyticOnNhd ℂ M {s | σ < s.re})
    (hW : AnalyticOnNhd ℂ W {s | σ < s.re})
    (heq : ∀ s : ℂ, 1 < s.re → L s * M s = W s)
    (ρ : ℂ) (hρ : σ < ρ.re) (hWρ : W ρ ≠ 0) : L ρ ≠ 0 := by
  have hzeroIn : (2 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (2 : ℂ).re
    simpa using lt_trans hσ (show (1 : ℝ) < 2 by norm_num)
  have heventual : (fun s : ℂ => L s * M s) =ᶠ[nhds (2 : ℂ)] W := by
    filter_upwards [((Complex.isOpen_re_gt 1).mem_nhds (by norm_num : (2 : ℂ) ∈
        {s : ℂ | 1 < s.re}))] with s hs
    exact heq s hs
  have hident : Set.EqOn (fun s : ℂ => L s * M s) W {s | σ < s.re} :=
    (hL.mul hM).eqOn_of_preconnected_of_eventuallyEq hW
      ((convex_halfSpace_re_gt σ).isPreconnected) hzeroIn heventual
  intro hLρ
  have hρeq := hident hρ
  change L ρ * M ρ = W ρ at hρeq
  rw [hLρ, zero_mul] at hρeq
  exact hWρ hρeq.symm

theorem zero_free_of_regularized_analytic_identity
    (σ : ℝ) (hσ : σ < 1) (L Lregular M W : ℂ → ℂ)
    (hLregular : AnalyticOnNhd ℂ Lregular {s | σ < s.re})
    (hM : AnalyticOnNhd ℂ M {s | σ < s.re})
    (hW : AnalyticOnNhd ℂ W {s | σ < s.re})
    (hregular : ∀ s : ℂ, σ < s.re → s ≠ 1 →
      Lregular s = (s - 1) * L s)
    (heq : ∀ s : ℂ, 1 < s.re →
      Lregular s * M s = (s - 1) * W s)
    (ρ : ℂ) (hρ : σ < ρ.re) (hρone : ρ ≠ 1)
    (hWρ : W ρ ≠ 0) : L ρ ≠ 0 := by
  have hWregular :
      AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) * W s) {s | σ < s.re} :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mul hW
  have hWregularρ : (ρ - 1) * W ρ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hρone) hWρ
  have hLregularρ := zero_free_of_analytic_identity σ hσ Lregular M
    (fun s : ℂ => (s - 1) * W s) hLregular hM hWregular heq
    ρ hρ hWregularρ
  rw [hregular ρ hρ hρone] at hLregularρ
  exact (mul_ne_zero_iff.mp hLregularρ).2

variable {K : Type} [Field K] [NumberField K]

noncomputable def normFiberCoeff (weight : Ideal (NumberField.RingOfIntegers K) → ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_eq (S := NumberField.RingOfIntegers K) n).toFinset, weight I

noncomputable def pairInverseCoeff
    {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ℕ → ℂ :=
  LSeries.convolution (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ))
    (fun n : ℕ => ψ n * (ArithmeticFunction.moebius n : ℂ))

theorem normFiber_LSeries_eq_pair_inverse
    {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (weight : Ideal (NumberField.RingOfIntegers K) → ℂ)
    (hcoeff : ∀ n : ℕ, n ≠ 0 → normFiberCoeff weight n = pairInverseCoeff χ ψ n)
    (s : ℂ) :
    LSeries (normFiberCoeff weight) s = LSeries (pairInverseCoeff χ ψ) s := by
  exact LSeries_congr (fun {n} hn => hcoeff n hn) s

theorem pair_inverse_euler_identity
    {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (s : ℂ) (hs : 1 < s.re) :
    χ.LFunction s * ψ.LFunction s * LSeries (pairInverseCoeff χ ψ) s = 1 := by
  have hχsum : LSeriesSummable (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s := by
    exact DirichletCharacter.LSeriesSummable_mul χ
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hψsum : LSeriesSummable (fun n : ℕ => ψ n * (ArithmeticFunction.moebius n : ℂ)) s := by
    exact DirichletCharacter.LSeriesSummable_mul ψ
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  rw [pairInverseCoeff, LSeries_convolution' hχsum hψsum,
    χ.LFunction_eq_LSeries hs, ψ.LFunction_eq_LSeries hs]
  have hχ := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hψ := DirichletCharacter.LSeries.mul_mu_eq_one ψ hs
  change LSeries (χ ·) s * LSeries (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s = 1 at hχ
  change LSeries (ψ ·) s * LSeries (fun n : ℕ => ψ n * (ArithmeticFunction.moebius n : ℂ)) s = 1 at hψ
  calc
    LSeries (χ ·) s * LSeries (ψ ·) s *
      (LSeries (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s *
        LSeries (fun n : ℕ => ψ n * (ArithmeticFunction.moebius n : ℂ)) s) =
      (LSeries (χ ·) s * LSeries (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s) *
      (LSeries (ψ ·) s * LSeries (fun n : ℕ => ψ n * (ArithmeticFunction.moebius n : ℂ)) s) := by ring
    _ = 1 := by rw [hχ, hψ]; ring

theorem pair_zero_free_of_normFiber_continuation
    {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (weight : Ideal (NumberField.RingOfIntegers K) → ℂ)
    (hcoeff : ∀ n : ℕ, n ≠ 0 → normFiberCoeff weight n = pairInverseCoeff χ ψ n)
    (σ : ℝ) (hσ : σ < 1) (M : ℂ → ℂ)
    (hM : AnalyticOnNhd ℂ M {s : ℂ | σ < s.re})
    (hMseries : ∀ s : ℂ, 1 < s.re → M s = LSeries (normFiberCoeff weight) s)
    (ρ : ℂ) (hρ : σ < ρ.re) :
    χ.LFunction ρ ≠ 0 ∧ ψ.LFunction ρ ≠ 0 := by
  let U : Set ℂ := {s : ℂ | σ < s.re}
  have hopen : IsOpen U := Complex.isOpen_re_gt σ
  have hLχ : AnalyticOnNhd ℂ χ.LFunction U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (χ.differentiable_LFunction hχ).differentiableOn
  have hLψ : AnalyticOnNhd ℂ ψ.LFunction U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (ψ.differentiable_LFunction hψ).differentiableOn
  have hL : AnalyticOnNhd ℂ (fun s => χ.LFunction s * ψ.LFunction s) U :=
    hLχ.mul hLψ
  have hW : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
  have heq : ∀ s : ℂ, 1 < s.re →
      (χ.LFunction s * ψ.LFunction s) * M s = 1 := by
    intro s hs
    rw [hMseries s hs, normFiber_LSeries_eq_pair_inverse χ ψ weight hcoeff s]
    exact pair_inverse_euler_identity χ ψ s hs
  have hprod : χ.LFunction ρ * ψ.LFunction ρ ≠ 0 :=
    zero_free_of_analytic_identity σ hσ
      (fun s => χ.LFunction s * ψ.LFunction s) M (fun _ => (1 : ℂ))
      hL hM hW heq ρ hρ one_ne_zero
  exact mul_ne_zero_iff.mp hprod

theorem pair_zero_free_of_normFiber_continuation_principal_left
    {q r : ℕ} [NeZero q] [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ ≠ 1)
    (weight : Ideal (NumberField.RingOfIntegers K) → ℂ)
    (hcoeff : ∀ n : ℕ, n ≠ 0 →
      normFiberCoeff weight n =
        pairInverseCoeff (1 : DirichletCharacter ℂ q) ψ n)
    (σ : ℝ) (hσ : σ < 1) (M : ℂ → ℂ)
    (hM : AnalyticOnNhd ℂ M {s : ℂ | σ < s.re})
    (hMseries : ∀ s : ℂ, 1 < s.re → M s = LSeries (normFiberCoeff weight) s)
    (ρ : ℂ) (hρ : σ < ρ.re) (hρone : ρ ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ ≠ 0 ∧
      ψ.LFunction ρ ≠ 0 := by
  let U : Set ℂ := {s : ℂ | σ < s.re}
  have hopen : IsOpen U := Complex.isOpen_re_gt σ
  have hLregular₁ : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunctionTrivChar₁ q) U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableOn
  have hLψ : AnalyticOnNhd ℂ ψ.LFunction U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (ψ.differentiable_LFunction hψ).differentiableOn
  have hLregular : AnalyticOnNhd ℂ
      (fun s => DirichletCharacter.LFunctionTrivChar₁ q s * ψ.LFunction s) U :=
    hLregular₁.mul hLψ
  have hW : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
  have hregular : ∀ s : ℂ, σ < s.re → s ≠ 1 →
      DirichletCharacter.LFunctionTrivChar₁ q s * ψ.LFunction s =
        (s - 1) *
          (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s *
            ψ.LFunction s) := by
    intro s _ hs
    simp [DirichletCharacter.LFunctionTrivChar₁,
      DirichletCharacter.LFunctionTrivChar, Function.update_of_ne hs]
    ring
  have heq : ∀ s : ℂ, 1 < s.re →
      (DirichletCharacter.LFunctionTrivChar₁ q s * ψ.LFunction s) * M s =
        (s - 1) * 1 := by
    intro s hs
    rw [hregular s (lt_trans hσ hs) (by
      intro h; subst s; norm_num at hs)]
    rw [hMseries s hs, normFiber_LSeries_eq_pair_inverse 1 ψ weight hcoeff s]
    calc
      (s - 1) * (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s *
          ψ.LFunction s) * LSeries (pairInverseCoeff 1 ψ) s =
        (s - 1) * (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s *
          ψ.LFunction s * LSeries (pairInverseCoeff 1 ψ) s) := by ring
      _ = (s - 1) * 1 := by rw [pair_inverse_euler_identity 1 ψ s hs]
  have hprod :
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ *
        ψ.LFunction ρ ≠ 0 :=
    zero_free_of_regularized_analytic_identity σ hσ
      (fun s => DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s *
        ψ.LFunction s)
      (fun s => DirichletCharacter.LFunctionTrivChar₁ q s * ψ.LFunction s)
      M (fun _ => (1 : ℂ)) hLregular hM hW hregular heq ρ hρ hρone
      one_ne_zero
  exact mul_ne_zero_iff.mp hprod

theorem pairInverseCoeff_comm
    {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    pairInverseCoeff χ ψ = pairInverseCoeff ψ χ := by
  simp only [pairInverseCoeff, LSeries.convolution, mul_comm]

theorem pair_zero_free_of_normFiber_continuation_principal_right
    {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (weight : Ideal (NumberField.RingOfIntegers K) → ℂ)
    (hcoeff : ∀ n : ℕ, n ≠ 0 →
      normFiberCoeff weight n =
        pairInverseCoeff χ (1 : DirichletCharacter ℂ r) n)
    (σ : ℝ) (hσ : σ < 1) (M : ℂ → ℂ)
    (hM : AnalyticOnNhd ℂ M {s : ℂ | σ < s.re})
    (hMseries : ∀ s : ℂ, 1 < s.re → M s = LSeries (normFiberCoeff weight) s)
    (ρ : ℂ) (hρ : σ < ρ.re) (hρone : ρ ≠ 1) :
    χ.LFunction ρ ≠ 0 ∧
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ r) ρ ≠ 0 := by
  have hcoeff' : ∀ n : ℕ, n ≠ 0 →
      normFiberCoeff weight n =
        pairInverseCoeff (1 : DirichletCharacter ℂ r) χ n := by
    intro n hn
    rw [hcoeff n hn, pairInverseCoeff_comm]
  have h := pair_zero_free_of_normFiber_continuation_principal_left
    (q := r) (r := q) χ hχ weight hcoeff' σ hσ M hM hMseries ρ hρ hρone
  exact ⟨h.2, h.1⟩

end OAI.MellinNormFibers

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalMellinNormFiberPair :
    (by
      classical
      exact ∀ (K : Type) [Field K] [NumberField K],
        let fiber : (Ideal (NumberField.RingOfIntegers K) → ℂ) → ℕ → ℂ :=
          fun weight n => ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_eq
            (S := NumberField.RingOfIntegers K) n).toFinset, weight I
        let inverse : ∀ (q r : ℕ), DirichletCharacter ℂ q → DirichletCharacter ℂ r → ℕ → ℂ :=
          fun _ _ χ ψ => LSeries.convolution
            (fun n => χ n * (ArithmeticFunction.moebius n : ℂ))
            (fun n => ψ n * (ArithmeticFunction.moebius n : ℂ))
        (∀ (q r : ℕ) [NeZero q] [NeZero r]
          (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
          χ ≠ 1 → ψ ≠ 1 → ∀ (weight : Ideal (NumberField.RingOfIntegers K) → ℂ),
          (∀ n : ℕ, n ≠ 0 → fiber weight n = inverse q r χ ψ n) →
          ∀ (σ : ℝ), σ < 1 → ∀ (M : ℂ → ℂ),
          AnalyticOnNhd ℂ M {s : ℂ | σ < s.re} →
          (∀ s : ℂ, 1 < s.re → M s = LSeries (fiber weight) s) →
          ∀ (ρ : ℂ), σ < ρ.re → χ.LFunction ρ ≠ 0 ∧ ψ.LFunction ρ ≠ 0) ∧
        (∀ (q r : ℕ) [NeZero q] [NeZero r] (ψ : DirichletCharacter ℂ r),
          ψ ≠ 1 → ∀ (weight : Ideal (NumberField.RingOfIntegers K) → ℂ),
          (∀ n : ℕ, n ≠ 0 → fiber weight n = inverse q r 1 ψ n) →
          ∀ (σ : ℝ), σ < 1 → ∀ (M : ℂ → ℂ),
          AnalyticOnNhd ℂ M {s : ℂ | σ < s.re} →
          (∀ s : ℂ, 1 < s.re → M s = LSeries (fiber weight) s) →
          ∀ (ρ : ℂ), σ < ρ.re → ρ ≠ 1 →
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ ≠ 0 ∧ ψ.LFunction ρ ≠ 0)) := by
  intro K _ _
  refine ⟨?_, ?_⟩
  · intro q r _ _ χ ψ hχ hψ weight hcoeff σ hσ M hM hMseries ρ hρ
    exact OAI.MellinNormFibers.pair_zero_free_of_normFiber_continuation
      χ ψ hχ hψ weight hcoeff σ hσ M hM hMseries ρ hρ
  · intro q r _ _ ψ hψ weight hcoeff σ hσ M hM hMseries ρ hρ hρone
    exact OAI.MellinNormFibers.pair_zero_free_of_normFiber_continuation_principal_left
      ψ hψ weight hcoeff σ hσ M hM hMseries ρ hρ hρone
