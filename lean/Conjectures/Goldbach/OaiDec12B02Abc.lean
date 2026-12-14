import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

-- SPDX-License-Identifier: Apache-2.0
-- OpenAI/math and The Formal Conjectures Authors. Adapted to version 4.36.0.
-- Deduce the target from the verified input using the lemmas below.
-- https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L46
-- https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L63

namespace Team16

theorem b01_to_b02
    (hb01 : (
      by
        classical
        exact
          let radical := fun n : ℕ => n.primeFactors.prod id
          ∀ (ε : ℝ) (hε : 0 < ε), ∃ K,
              ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
              c < K * (radical <| a * b * c : ℝ)^(1 + ε) : Prop)) : (
    by
      classical
      exact
        let radical := fun n : ℕ => n.primeFactors.prod id
        ∀ (ε : ℝ) (hε : 0 < ε), {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
            a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite : Prop) := by
  intro radical ε hε
  have he : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK⟩ := hb01 (ε / 2) he
  obtain ⟨N, hN⟩ := exists_nat_gt (K * (K ^ (ε / 2)⁻¹) ^ (1 + ε / 2))
  have hf := Set.finite_Iic N
  refine (hf.prod (hf.prod hf)).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hpair, hadd, hbad⟩
  let R : ℝ := radical (a * b * c)
  have hR : 0 < R := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  change R ^ (1 + ε) < (c : ℝ) at hbad
  have hupper : (c : ℝ) < K * R ^ (1 + ε / 2) := hK a b c ha hb hc hpair hadd
  have hsmall : R ^ (ε / 2) < K := by
    apply (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos hR (1 + ε / 2))).mp
    rw [← Real.rpow_add hR, show ε / 2 + (1 + ε / 2) = 1 + ε by ring]
    exact hbad.trans hupper
  have hKpos : 0 < K := (Real.rpow_pos_of_pos hR _).trans hsmall
  have hbound : R < K ^ (ε / 2)⁻¹ :=
    (Real.lt_rpow_inv_iff_of_pos hR.le hKpos.le he).mpr hsmall
  have hcN : (c : ℝ) < N := by
    apply lt_trans hupper
    exact lt_trans (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hR.le hbound (add_pos zero_lt_one he)) hKpos) hN
  have hcn : c < N := by exact_mod_cast hcN
  change a ≤ N ∧ b ≤ N ∧ c ≤ N
  omega

end Team16

theorem Conjectures.Goldbach.OaiDec12B02Abc : (by
  classical
  exact
    let radical := fun n : ℕ => n.primeFactors.prod id
    ∀ (ε : ℝ) (hε : 0 < ε), {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite) := by
  exact Team16.b01_to_b02 Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
