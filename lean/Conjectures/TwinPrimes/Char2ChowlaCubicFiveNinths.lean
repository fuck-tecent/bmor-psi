import Mathlib
import Conjectures.TwinPrimes.Char2ChowlaCubicFiveNinths.EvenDeg

/-
Ported from CappuChira/fq-char2-full-chowla-collapse and
CappuChira/fq-char2-chowla-monodromy (MIT License, Copyright (c) 2026 CappuChira).
-/

namespace Char2ChowlaCubicFiveNinthsGlue

open Finset

private lemma trace_sq (E : Type) [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]
    (x : E) :
    Algebra.trace (ZMod 2) E (x ^ 2) = Algebra.trace (ZMod 2) E x := by
  have hinj : Function.Injective (algebraMap (ZMod 2) E) :=
    FaithfulSMul.algebraMap_injective (ZMod 2) E
  apply hinj
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) E (x ^ 2),
      FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) E x]
  simp only [Nat.card_eq_fintype_card, ZMod.card]
  set d := Module.finrank (ZMod 2) E
  set g : ℕ → E := fun i => x ^ (2 ^ i)
  have hcard : Fintype.card E = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hgd : g d = g 0 := by
    simp only [g, pow_zero, pow_one]
    rw [← hcard]
    exact FiniteField.pow_card x
  have hlhs : (∑ i ∈ Finset.range d, (x ^ 2) ^ (2 ^ i)) = ∑ i ∈ Finset.range d, g (i + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]
    rw [← pow_mul, Nat.pow_succ']
  have hsum : ∑ i ∈ Finset.range d, g (i + 1) = ∑ i ∈ Finset.range d, g i := by
    have h1 : ∑ i ∈ Finset.range d, g (i + 1) + g 0 = ∑ i ∈ Finset.range (d + 1), g i :=
      (Finset.sum_range_succ' g d).symm
    have h2 : ∑ i ∈ Finset.range (d + 1), g i = ∑ i ∈ Finset.range d, g i + g d :=
      Finset.sum_range_succ g d
    rw [hgd] at h2
    calc ∑ i ∈ Finset.range d, g (i + 1)
        = (∑ i ∈ Finset.range d, g (i + 1) + g 0) - g 0 := (add_sub_cancel_right _ _).symm
      _ = (∑ i ∈ Finset.range (d + 1), g i) - g 0 := by rw [h1]
      _ = (∑ i ∈ Finset.range d, g i + g 0) - g 0 := by rw [h2]
      _ = ∑ i ∈ Finset.range d, g i := add_sub_cancel_right _ _
  rw [hlhs, hsum]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

end Char2ChowlaCubicFiveNinthsGlue

theorem Conjectures.TwinPrimes.Char2ChowlaCubicFiveNinths : (∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [CharP E 2] (ξ : E), ξ ≠ 0 →
  let N : E → E → ℤ := fun b c =>
    ((Finset.univ.filter (fun x : E => x ^ 3 + b * x ^ 2 = c)).card : ℤ)
  let φ : ℤ → ℤ → ℤ := fun n₁ n₂ =>
    (if n₁ = 0 ∧ n₂ = 0 then (2 : ℤ) else 0) + (if n₁ + n₂ = 1 then 1 else 0)
  9 * ∑ b : E, ∑ c : E, φ (N b c) (N b (c + ξ)) ≤ 5 * (Fintype.card E : ℤ) ^ 2) := by
  intro E _ _ _ _ ξ hξ
  dsimp only
  have hN : ∀ b c : E,
      ((Finset.univ.filter (fun x : E => x ^ 3 + b * x ^ 2 = c)).card : ℤ) =
        Char2Chowla.Part18b1.Nbc b c := by
    intro b c
    unfold Char2Chowla.Part18b1.Nbc Char2Chowla.Part18b1.Nset
    congr 1
    apply congrArg Finset.card
    ext x
    simp
  have hphi : ∀ n₁ n₂ : ℤ,
      ((if n₁ = 0 ∧ n₂ = 0 then (2 : ℤ) else 0) + (if n₁ + n₂ = 1 then 1 else 0)) =
        Char2Chowla.Part18b1.phi n₁ n₂ := fun _ _ => rfl
  simp_rw [hN, hphi]
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  let tr : E →+ ZMod 2 := (Algebra.trace (ZMod 2) E).toAddMonoidHom
  have htr_sq : ∀ x : E, tr (x ^ 2) = tr x := fun x =>
    Char2ChowlaCubicFiveNinthsGlue.trace_sq E x
  have htr_ne : ∃ z : E, tr z ≠ 0 := by
    obtain ⟨u, hu⟩ := Algebra.trace_surjective (ZMod 2) E 1
    exact ⟨u, by show Algebra.trace (ZMod 2) E u ≠ 0; rw [hu]; decide⟩
  rcases Char2ChowlaCubicFiveNinthsGlue.zmod2_eq_zero_or_one (tr 1) with h0 | h1
  · have hbound :=
      Char2Chowla.Part18b3.sum_phi_le_five_ninths_sub_q_of_tr_zero tr htr_sq htr_ne h0 hξ
    have hq : (0 : ℤ) ≤ (Fintype.card E : ℤ) := Nat.cast_nonneg _
    linarith
  · have hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0 :=
      Char2Chowla.Part18b2.no_quad_root_of_tr_one tr htr_sq h1
    exact Char2Chowla.Part18b2.sum_phi_le_five_ninths_of_no_quad_root hno hξ
