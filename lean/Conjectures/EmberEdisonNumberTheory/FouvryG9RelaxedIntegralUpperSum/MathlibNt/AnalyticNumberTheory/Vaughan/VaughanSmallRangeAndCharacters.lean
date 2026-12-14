import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.Vaughan.VaughanPrefixReduction

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.Vaughan.VaughanSmallRangeAndCharacters (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset
open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanSmallSupport (N v : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) N).filter (fun n => n.toNat ≤ v)

@[simp]
theorem mem_vaughanSmallSupport {N v : ℕ} {n : ℤ} :
    n ∈ vaughanSmallSupport N v ↔ 1 ≤ n ∧ n ≤ N ∧ n.toNat ≤ v := by
  simp [vaughanSmallSupport, and_assoc]

theorem vaughanSmallCoeff_eq_zero_of_v_lt_toNat
    (b : ℤ → ℂ) (v : ℕ) {n : ℤ} (hn : v < n.toNat) :
    vaughanSmallCoeff b v n = 0 := by
  simp [vaughanSmallCoeff, vaughanSmall, not_le.mpr hn]

theorem vaughanSmallCoeff_eq_of_toNat_le
    (b : ℤ → ℂ) (v : ℕ) {n : ℤ} (hn : n.toNat ≤ v) :
    vaughanSmallCoeff b v n =
      b n * (ArithmeticFunction.vonMangoldt n.toNat : ℂ) := by
  simp [vaughanSmallCoeff, vaughanSmall, hn]

theorem card_vaughanSmallSupport_le (N v : ℕ) :
    (vaughanSmallSupport N v).card ≤ v := by
  have hsub : vaughanSmallSupport N v ⊆ Finset.Icc (1 : ℤ) (v : ℤ) := by
    intro n hn
    rw [mem_vaughanSmallSupport] at hn
    rw [Finset.mem_Icc]
    refine ⟨hn.1, ?_⟩
    have hn0 : 0 ≤ n := by omega
    rw [← Int.toNat_of_nonneg hn0]
    exact_mod_cast hn.2.2
  calc
    (vaughanSmallSupport N v).card ≤ (Finset.Icc (1 : ℤ) (v : ℤ)).card :=
      Finset.card_le_card hsub
    _ = v := by simp

theorem vaughanSmallCoeff_energy_eq_support (b : ℤ → ℂ) (N v : ℕ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) =
      ∑ n ∈ vaughanSmallSupport N v,
        ‖b n‖ ^ 2 * ArithmeticFunction.vonMangoldt n.toNat ^ 2 := by
  calc
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) =
        ∑ n ∈ Finset.Icc (1 : ℤ) N,
          if n.toNat ≤ v then
            ‖b n‖ ^ 2 * ArithmeticFunction.vonMangoldt n.toNat ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hnv : n.toNat ≤ v
      · rw [if_pos hnv, vaughanSmallCoeff_eq_of_toNat_le b v hnv,
          norm_mul, mul_pow]
        simp only [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      · rw [if_neg hnv, vaughanSmallCoeff_eq_zero_of_v_lt_toNat b v
          (Nat.lt_of_not_ge hnv)]
        simp
    _ = _ := by
      rw [← Finset.sum_filter]
      rfl

theorem vonMangoldt_le_log_v_succ {n : ℤ} {v : ℕ}
    (hn : 1 ≤ n) (hnv : n.toNat ≤ v) :
    ArithmeticFunction.vonMangoldt n.toNat ≤ Real.log ((v + 1 : ℕ) : ℝ) := by
  have hn0 : 0 ≤ n := by omega
  have hnpos : (0 : ℝ) < n.toNat := by
    have : 0 < n.toNat := by omega
    exact_mod_cast this
  have hnv' : (n.toNat : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by
    exact_mod_cast (hnv.trans (Nat.le_succ v))
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.strictMonoOn_log.monotoneOn (by simpa using hnpos)
      (by simp only [Set.mem_Ioi]; positivity) hnv')

theorem vaughanSmallCoeff_energy_le_log_support (b : ℤ → ℂ) (N v : ℕ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) ≤
      Real.log ((v + 1 : ℕ) : ℝ) ^ 2 *
        ∑ n ∈ vaughanSmallSupport N v, ‖b n‖ ^ 2 := by
  rw [vaughanSmallCoeff_energy_eq_support, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [mem_vaughanSmallSupport] at hn
  have hΛ := vonMangoldt_le_log_v_succ hn.1 hn.2.2
  have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := n.toNat)
  have hlog0 : 0 ≤ Real.log ((v + 1 : ℕ) : ℝ) := by
    exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le v))
  have hsq : ArithmeticFunction.vonMangoldt n.toNat ^ 2 ≤
      Real.log ((v + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖b n‖]

theorem vaughanSmallCoeff_energy_le_v_mul_log_sq
    (b : ℤ → ℂ) (N v : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n ∈ vaughanSmallSupport N v, ‖b n‖ ≤ B) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) ≤
      (v : ℝ) * B ^ 2 * Real.log ((v + 1 : ℕ) : ℝ) ^ 2 := by
  have hsupport : (∑ n ∈ vaughanSmallSupport N v, ‖b n‖ ^ 2) ≤
      (v : ℝ) * B ^ 2 := by
    calc
      (∑ n ∈ vaughanSmallSupport N v, ‖b n‖ ^ 2) ≤
          ∑ _n ∈ vaughanSmallSupport N v, B ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        exact (sq_le_sq₀ (norm_nonneg _) hB).2 (hb n hn)
      _ = ((vaughanSmallSupport N v).card : ℝ) * B ^ 2 := by simp
      _ ≤ (v : ℝ) * B ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_vaughanSmallSupport_le N v) (sq_nonneg B)
  calc
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) ≤
        Real.log ((v + 1 : ℕ) : ℝ) ^ 2 *
          ∑ n ∈ vaughanSmallSupport N v, ‖b n‖ ^ 2 :=
      vaughanSmallCoeff_energy_le_log_support b N v
    _ ≤ Real.log ((v + 1 : ℕ) : ℝ) ^ 2 * ((v : ℝ) * B ^ 2) :=
      mul_le_mul_of_nonneg_left hsupport (sq_nonneg _)
    _ = (v : ℝ) * B ^ 2 * Real.log ((v + 1 : ℕ) : ℝ) ^ 2 :=
      mul_comm _ _

noncomputable def nonprincipalCharacters (q : ℕ) :
    Finset (DirichletCharacter ℂ q) :=
  Finset.univ.erase 1

@[simp]
theorem mem_nonprincipalCharacters {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalCharacters q ↔ χ ≠ 1 := by
  simp [nonprincipalCharacters]

theorem sum_allCharacters_eq_principal_add_nonprincipal
    {q : ℕ} {A : Type*} [AddCommMonoid A]
    (F : DirichletCharacter ℂ q → A) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      F 1 + ∑ χ ∈ nonprincipalCharacters q, F χ := by
  exact (Finset.add_sum_erase Finset.univ F
    (Finset.mem_univ (1 : DirichletCharacter ℂ q))).symm

theorem mem_nonprincipalCharacters_iff_conductor_ne_one
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalCharacters q ↔ χ.conductor ≠ 1 := by
  rw [mem_nonprincipalCharacters]
  exact not_congr DirichletCharacter.eq_one_iff_conductor_eq_one

def conductorChangeLevelError {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℤ → ℂ) (n : ℤ) : ℂ :=
  b n * χ (n : ZMod q) -
    b n * χ.primitiveCharacter (n : ZMod χ.conductor)

theorem conductorChangeLevelError_eq_zero_of_isCoprime
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℤ → ℂ) {n : ℤ}
    (hn : IsCoprime n q) :
    conductorChangeLevelError χ b n = 0 := by
  unfold conductorChangeLevelError
  rw [χ.primitiveCharacter_apply_of_isCoprime hn]
  ring

theorem characterTerm_eq_conductorPrimitive_add_error
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℤ → ℂ) (n : ℤ) :
    b n * χ (n : ZMod q) =
      b n * χ.primitiveCharacter (n : ZMod χ.conductor) +
        conductorChangeLevelError χ b n := by
  unfold conductorChangeLevelError
  ring

theorem characterInterval_eq_conductorPrimitive_add_error
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N), b n * χ (n : ZMod q)) =
      (∑ n ∈ Finset.Icc (M + 1) (M + N),
        b n * χ.primitiveCharacter (n : ZMod χ.conductor)) +
      ∑ n ∈ Finset.Icc (M + 1) (M + N),
        conductorChangeLevelError χ b n := by
  calc
    _ = ∑ n ∈ Finset.Icc (M + 1) (M + N),
          (b n * χ.primitiveCharacter (n : ZMod χ.conductor) +
            conductorChangeLevelError χ b n) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact characterTerm_eq_conductorPrimitive_add_error χ b n
    _ = _ := by rw [Finset.sum_add_distrib]

end

end AnalyticNumberTheory.LargeSieve
