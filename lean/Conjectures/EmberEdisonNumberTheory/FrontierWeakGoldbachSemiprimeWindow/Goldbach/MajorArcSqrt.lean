import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.MajorArcGRHAux

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.MajorArcSqrt (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

def MajorArcSqrtBound : Prop :=
  ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N → |β| ≤ 1 / 2 →
    ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
      K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * (Real.log (2 * q * N)) ^ A

private theorem twisted_coprime_part_bound {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (N : ℕ) (β E : ℝ)
    (hE : ∀ χ : DirichletCharacter ℂ q,
      ‖expSum (fun n => vM n * χ (n : ZMod q)) N β -
        (if χ = 1 then expSum (fun _ => 1) N β else 0)‖ ≤ E) :
    ‖(∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vM n * e (n * ((a : ℝ) / q + β))) -
      muOverPhi q * expSum (fun _ => 1) N β‖ ≤ Real.sqrt q.totient * E := by
  let w (x : ZMod q) := ZMod.stdAddChar ((a : ZMod q) * x)
  let U := ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vM n * e (n * ((a : ℝ) / q + β))
  let V := expSum (fun _ => 1) N β
  let D (χ : DirichletCharacter ℂ q) :=
    expSum (fun n => vM n * χ (n : ZMod q)) N β - (if χ = 1 then V else 0)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hCoeff : gcoef w 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
    simp only [gcoef, MulChar.one_apply_coe, one_mul, w]
    rw [← hu]
    exact sum_units_stdAddChar_mul q u
  have hMain : (∑ χ : DirichletCharacter ℂ q, gcoef w χ * (if χ = 1 then V else 0)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * V := by
    simp [mul_ite, hCoeff]
  have hExpand : (∑ χ : DirichletCharacter ℂ q,
      gcoef w χ * expSum (fun n => vM n * χ (n : ZMod q)) N β) = (q.totient : ℂ) * U := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Icc 1 N,
          (vM n * e (n * β)) * (χ (n : ZMod q) * gcoef w χ) := by
        simp only [expSum, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = ∑ n ∈ Icc 1 N, (vM n * e (n * β)) *
          ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * gcoef w χ := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = _ := by
        simp_rw [sum_char_natCast_mul_gcoef]
        dsimp only [U]
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun n _ => ?_
        by_cases hn : n.Coprime q
        · simp only [if_pos hn, w, stdAddChar_mul_natCast, mul_add, e_add]
          ring
        · simp [hn]
  have hCentered : (∑ χ : DirichletCharacter ℂ q, gcoef w χ * D χ) =
      (q.totient : ℂ) * (U - muOverPhi q * V) := by
    simp only [D, mul_sub, sum_sub_distrib, hExpand, hMain]
    unfold muOverPhi
    field_simp
  have h := norm_sum_gcoef_mul_le w (fun z => (norm_stdAddChar q _).le) D E hE
  rw [hCentered, norm_mul, Complex.norm_natCast, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ hφ).mp h

theorem majorArcSqrtBound (H : DirichletLZerosOnLine) : MajorArcSqrtBound := by
  obtain ⟨K, hK, h⟩ := majorArcSqrtBound_log_sq H
  exact ⟨K, 2, hK, h⟩

end Goldbach
