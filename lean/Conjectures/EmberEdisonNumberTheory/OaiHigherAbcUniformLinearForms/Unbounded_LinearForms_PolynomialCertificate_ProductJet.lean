import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcUniformLinearForms.Unbounded_LinearForms_PolynomialCertificate_Residual
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcUniformLinearForms.Split_DisplacementEncoding
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part013Pull

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {σ α τ : Type}


 

private theorem aeval_basePow (g : MvPolynomial σ (W p s (ZMod p))) :
    aeval (basePow p s) (map W.base g) =
      W.base (expandW g) ^ (p ^ (s - 1)) := by
  rw [base_expandW]
  generalize map W.base g = h
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_eq, rename_C, ← map_pow, ZMod.pow_card_pow]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_pow_char_pow]
  | mul_X a i ha => rw [map_mul, map_mul, ha, rename_X, mul_pow, aeval_X]; rfl

variable [Fintype σ] [Fintype τ]

 


theorem mix {m : τ → α → ℕ} {f : WP α s (ZMod p)} {g : τ → MvPolynomial σ (W p s (ZMod p))}
    {A : α → MvPolynomial σ (W p s (ZMod p))} {quota t : τ → ℕ} {pen ρ : ℝ} {T k : ℕ}
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1) (hp : 0 ≤ pen)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k)
    (hA : ∀ j, Deg 1 k (A j)) (hg : ∀ e, Deg 1 (t e) (g e)) :
    let D := T * (p : ℝ) ^ (s - 1)
    let J := ⌊ρ * T⌋₊
    let quota' e := quota e - 2 * J
    Deg (wt p) D f →
    (∀ e, 0 < quota e →
      Detects p f (m e) pen (quota e * (p : ℝ) ^ (s - 1) + pen * (ρ * D))) →
    ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((s + 2) * D) B ∧
      B.totalDegree ≤ k * T - ∑ e, quota' e * t e ∧
      ∀ z : σ → (W p s (ZMod p)), (∀ j, eval z (A j) = ∏ e, eval z (g e) ^ m e j) →
        Rect z (ρ * D) J (ordShift (W.base ∘ z)
          (ordinary (∏ e, map W.base (g e) ^ quota' e) * B))
          (C (waeval (fun j => expandW (A j)) f)) := by
  intro D J quota' hf h
  have pp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) pp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)

  let b e := p ^ (s - 1) * quota e
  have hb : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * (ρ * D)) := by
    intro e he
    rw [show b e = quota e * p ^ (s - 1) from mul_comm .., Nat.cast_mul, Nat.cast_pow]
    exact h e (Nat.pos_of_mul_pos_left he)
  obtain ⟨ψ, hw, he, hjet⟩ := residual hf hp hb (Nat.cast_nonneg k)
    (fun j => by exact_mod_cast hcost j) hA hg
  have hw' : Deg (wt p) (((k : ℝ) * T - ∑ e, (quota e : ℝ) * t e) * P p s) ψ := by
    rw [sub_mul, mul_assoc, mul_comm (∑ e, _) (P p s), Finset.mul_sum]
    simpa only [b, D, P, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hw
  have hwd : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * ((2 * J : ℕ) : ℝ) ≤
      (s + 2) * D := by
    push_cast
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D P; ring
  obtain ⟨B, hB, ht, heq⟩ := displacementEncoded_prod
    (fun e => (deg_one_nat_iff _).mp ((hg e).map W.base)) hw' he hwd
  refine ⟨B, hB, ht.trans ?_, fun z hz => ?_⟩
  · rw [Nat.ceil_le, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
  · have hz0 : W.base ∘ z = center z := by
      funext j; exact (ZMod.pow_card_pow _).symm
    rw [hz0]
    refine (heq.rect hd z).trans ?_
    simp only [ordShift_C, aeval_basePow, ← pow_mul]
    exact Rect.C (hjet z hz).symm

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
