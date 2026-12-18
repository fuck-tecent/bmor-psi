import Main
import Conjectures.Goldbach.LinnikFourUnconditional.A5
import Conjectures.Goldbach.LinnikFourUnconditional.A2
import Conjectures.Goldbach.LinnikFourUnconditional.A7
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4.lean
Modified by cjz97: module remapping and the exact four-exponent target adapter
-/


section
namespace Goldbach
theorem lk4_certificate_of : lk4_certificate :=
  ⟨Linnik4.facets, Linnik4.facets_pos, Linnik4.facets_swap, Linnik4.CW.lk4_cw_of, Linnik4.lk4_majorant_of⟩
theorem linnik_four_powers_grh_weighted : lk4_quantitative :=
  lk4_quantitative_of lk_cutoff_of lk_twin_of lk_order_sum_of lk_arithmetic_of lk4_certificate_of
    (lk4_signed_series_of lk_cutoff_of lk_arithmetic_of lk_order_sum_of)
theorem linnik_four_powers_grh (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
        p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄ = N :=
  lk4_target_of lk_cutoff_of lk_twin_of lk_order_sum_of lk_arithmetic_of lk4_certificate_of
    (lk4_signed_series_of lk_cutoff_of lk_arithmetic_of lk_order_sum_of) H
end Goldbach
end

theorem Conjectures.Goldbach.LinnikFourUnconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 4 → ℕ, N = p + q + ∑ i : Fin 4, 2 ^ (a i + 1) := by
  obtain ⟨N₀, represent⟩ := Goldbach.linnik_four_powers_grh LFunction_eq_zero_re
  refine ⟨N₀, ?_⟩
  intro N hN heven
  obtain ⟨p, q, v₁, v₂, v₃, v₄, hp, hq, h₁, h₂, h₃, h₄, heq⟩ := represent N hN heven
  refine ⟨p, q, hp, hq, ![v₁ - 1, v₂ - 1, v₃ - 1, v₄ - 1], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂,
    Nat.sub_add_cancel h₃, Nat.sub_add_cancel h₄, Nat.add_assoc] using heq.symm
