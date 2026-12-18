import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingDiagonalErrorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialLineFlags.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable section

open scoped Classical


def lineTestPolynomials {σ J : Type*} (L : J → PolynomialGiantLine σ) (i : J) :
    Bool ⊕ J → MvPolynomial σ ℤ
  | .inl false => (L i).a
  | .inl true => (L i).b
  | .inr j => (L i).minor (L j)

def lineFeasibleFlags {J : Type*} (external : Bool) (f : Bool ⊕ J → Bool) : Prop :=
  f (.inl false) = false ∧ (external = true ∨ f (.inl true) = false) ∧
    ∀ j, f (.inr j) = true

theorem external_polynomialLine_flags_iff {σ J K : Type*} [Field K]
    (L : J → PolynomialGiantLine σ) (i : J) (φ : MvPolynomial σ ℤ →+* K)
    (hd : ∀ j, φ (L j).denominator ≠ 0) :
    lineFeasibleFlags true (fun s => arithmeticTestFlag (φ (lineTestPolynomials L i s) = 0)) ↔
      externalLineFeasible (fun j => ((L j).normalized φ).1)
        (fun j => ((L j).normalized φ).2) i := by
  simp only [lineFeasibleFlags, lineTestPolynomials, arithmeticTestFlag_eq_false_iff,
    arithmeticTestFlag_eq_true_iff, true_or, true_and, externalLineFeasible, lineRankOne]
  apply and_congr
  · exact (not_congr ((L i).normalized_zero_iff φ (hd i)).1).symm
  · exact forall_congr' fun j =>
      ((L i).normalized_minor_zero_iff (L j) φ (hd i) (hd j)).symm

theorem unit_polynomialLine_flags_iff {σ J K : Type*} [Field K]
    (L : J → PolynomialGiantLine σ) (i : J) (φ : MvPolynomial σ ℤ →+* K)
    (hd : ∀ j, φ (L j).denominator ≠ 0) :
    lineFeasibleFlags false (fun s => arithmeticTestFlag (φ (lineTestPolynomials L i s) = 0)) ↔
      unitLineFeasible (fun j => ((L j).normalized φ).1)
        (fun j => ((L j).normalized φ).2) i := by
  simp only [lineFeasibleFlags, lineTestPolynomials, arithmeticTestFlag_eq_false_iff,
    arithmeticTestFlag_eq_true_iff, Bool.false_eq_true, false_or,
    unitLineFeasible, lineRankOne]
  apply and_congr
  · exact (not_congr ((L i).normalized_zero_iff φ (hd i)).1).symm
  · apply and_congr
    · exact (not_congr ((L i).normalized_zero_iff φ (hd i)).2).symm
    · exact forall_congr' fun j =>
        ((L i).normalized_minor_zero_iff (L j) φ (hd i) (hd j)).symm


theorem line_divisibility_flags_eq {J A : Type*} {n : ℕ} (value : A → ℤ)
    (L : J → PolynomialGiantLine (Fin n)) (i : J) (x : Fin n → A) (p : ℕ) :
    (fun s => arithmeticTestFlag (p ∣ (integerTestValue value (lineTestPolynomials L i s) x).natAbs)) =
      (fun s => arithmeticTestFlag
        (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p))
          (fun j => (value (x j) : ZMod p)) (lineTestPolynomials L i s) = 0)) := by
  funext s
  apply congrArg arithmeticTestFlag
  apply propext
  exact (Int.natCast_dvd).symm.trans
    (integerPolynomial_mod_zero_iff (fun j => value (x j)) _ p).symm

end

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterDepthChoice.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem cellRoleEpsilon_margin : 0 < Real.log 2 - 60 * cellRoleEpsilon := by
  have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num [cellRoleEpsilon] at hh ⊢
  linarith

theorem log_cellRoleScale (k : ℕ) :
    Real.log (cellRoleScale k) = 3 * cellRoleEpsilon * k := by
  rw [cellRoleScale, Real.log_exp]


theorem character_depth_cutoff (C R b : ℝ) (hb : 0 < b) (Kmin : ℕ) :
    ∃ K : ℕ, Kmin ≤ K ∧ ∀ k : ℕ, K ≤ k →
      1 ≤ k ∧ 1 ≤ cellRoleScale k ∧
        C + 20 * Real.log (cellRoleScale k) ≤ (k : ℝ) * Real.log 2 - 1 ∧
        cellRoleCountBound R k ≤ b * cellRoleScale k := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) / (Real.log 2 - 60 * cellRoleEpsilon))
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (eventually_cellRoleCountBound_le R b hb)
  let K := max Kmin (max 1 (max N J))
  refine ⟨K, by omega, fun k hk => ?_⟩
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
  have hC : C + 1 < (N : ℝ) * (Real.log 2 - 60 * cellRoleEpsilon) :=
    (div_lt_iff₀ cellRoleEpsilon_margin).mp hN
  have hscale : 1 ≤ cellRoleScale k := by
    unfold cellRoleScale
    apply Real.one_le_exp_iff.mpr
    unfold cellRoleEpsilon
    positivity
  refine ⟨by omega, hscale, ?_, hJ k (by omega)⟩
  rw [log_cellRoleScale]
  have hm := mul_le_mul_of_nonneg_right hNk cellRoleEpsilon_margin.le
  nlinarith

end Ostmann

end OAI

end
