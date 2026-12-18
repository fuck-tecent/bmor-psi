import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FourthMomentFamily

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TwistCauchy.lean
Apache License 2.0.
-/

namespace OAI



namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

private theorem sum_nonprincipal_twist {p : ℕ} [Fact p.Prime]
    (ν : MulChar (ZMod p) ℂ) (f : MulChar (ZMod p) ℂ → ℝ) :
    (∑ ψ : MulChar (ZMod p) ℂ, if ν * ψ⁻¹ ≠ 1 then f (ν * ψ⁻¹) else 0) =
      ∑ α ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1, f α := by
  classical
  let e := (Equiv.inv (MulChar (ZMod p) ℂ)).trans (Equiv.mulLeft ν)
  calc
    _ = ∑ α : MulChar (ZMod p) ℂ, if α ≠ 1 then f α else 0 :=
      e.bijective.sum_comp (fun α => if α ≠ 1 then f α else 0)
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]


theorem two_bad_twist_cauchy {p : ℕ} [Fact p.Prime]
    (F G : MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (ν : MulChar (ZMod p) ℂ) :
    (∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      if ν * ψ⁻¹ ≠ 1 ∧ ν⁻¹ * χ⁻¹ ≠ 1 then
        ‖F χ (ν * ψ⁻¹) a‖ ^ 2 * ‖G ψ (ν⁻¹ * χ⁻¹) (-a)‖ ^ 2 else 0) ^ 2 ≤
      (∑ χ : MulChar (ZMod p) ℂ,
        ∑ α ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
          ∑ a : ZMod p, ‖F χ α a‖ ^ 4) *
      (∑ ψ : MulChar (ZMod p) ℂ,
        ∑ β ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
          ∑ a : ZMod p, ‖G ψ β a‖ ^ 4) := by
  classical
  let u : MulChar (ZMod p) ℂ × (MulChar (ZMod p) ℂ × ZMod p) → ℝ :=
    fun t => if ν * t.2.1⁻¹ ≠ 1 then ‖F t.1 (ν * t.2.1⁻¹) t.2.2‖ ^ 2 else 0
  let v : MulChar (ZMod p) ℂ × (MulChar (ZMod p) ℂ × ZMod p) → ℝ :=
    fun t => if ν⁻¹ * t.1⁻¹ ≠ 1 then ‖G t.2.1 (ν⁻¹ * t.1⁻¹) (-t.2.2)‖ ^ 2 else 0
  have hprod : (∑ t, u t * v t) =
      ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
        if ν * ψ⁻¹ ≠ 1 ∧ ν⁻¹ * χ⁻¹ ≠ 1 then
          ‖F χ (ν * ψ⁻¹) a‖ ^ 2 * ‖G ψ (ν⁻¹ * χ⁻¹) (-a)‖ ^ 2 else 0 := by
    simp only [Fintype.sum_prod_type, u, v]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro ψ _
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp_all
  have hu : (∑ t, u t ^ 2) =
      ∑ χ : MulChar (ZMod p) ℂ,
        ∑ α ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
          ∑ a : ZMod p, ‖F χ α a‖ ^ 4 := by
    simp only [Fintype.sum_prod_type, u, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ← pow_mul, (show (2 : ℕ) * 2 = 4 by decide)]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    exact sum_nonprincipal_twist ν (fun α => ∑ a : ZMod p, ‖F χ α a‖ ^ 4)
  have hv : (∑ t, v t ^ 2) =
      ∑ ψ : MulChar (ZMod p) ℂ,
        ∑ β ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
          ∑ a : ZMod p, ‖G ψ β a‖ ^ 4 := by
    simp only [Fintype.sum_prod_type, v, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ← pow_mul, (show (2 : ℕ) * 2 = 4 by decide)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ψ _
    have hneg (β : MulChar (ZMod p) ℂ) : (∑ a : ZMod p, ‖G ψ β (-a)‖ ^ 4) =
        ∑ a : ZMod p, ‖G ψ β a‖ ^ 4 :=
      (Equiv.neg (ZMod p)).bijective.sum_comp (fun a => ‖G ψ β a‖ ^ 4)
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, hneg]
    exact sum_nonprincipal_twist ν⁻¹ (fun β => ∑ a : ZMod p, ‖G ψ β a‖ ^ 4)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rwa [hprod, hu, hv] at h

end Ostmann

end OAI
