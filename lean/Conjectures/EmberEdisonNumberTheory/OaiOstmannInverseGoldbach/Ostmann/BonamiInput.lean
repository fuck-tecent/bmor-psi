import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BonamiMean
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/BonamiCube.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Finset
open scoped Classical BigOperators

noncomputable def booleanPolynomial {α : Type*} [Fintype α]
    (a : (α → Bool) → ℝ) (ε : α → Bool) : ℝ :=
  ∑ b : α → Bool, a b * ∏ i : α, if b i then (if ε i then 1 else -1) else 1

noncomputable def booleanEnergy {α : Type*} [Fintype α]
    (r : ℝ) (a : (α → Bool) → ℝ) : ℝ :=
  ∑ b : α → Bool, (∏ i : α, if b i then r else 1) * (a b) ^ 2

theorem booleanEnergy_nonneg {α : Type*} [Fintype α]
    (r : ℝ) (hr : 0 ≤ r) (a : (α → Bool) → ℝ) : 0 ≤ booleanEnergy r a := by
  apply sum_nonneg
  intro b hb
  apply mul_nonneg _ (sq_nonneg _)
  exact prod_nonneg (fun i hi => by split <;> positivity)

theorem booleanPolynomial_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (a : (β → Bool) → ℝ) (ε : β → Bool) :
    booleanPolynomial a ε =
      booleanPolynomial (fun b : α → Bool => a (fun i => b (e.symm i)))
        (fun i => ε (e i)) := by
  unfold booleanPolynomial
  rw [← (Equiv.arrowCongr e (Equiv.refl Bool)).sum_comp]
  apply sum_congr rfl
  intro b hb
  congr 1
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr]

theorem booleanEnergy_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (r : ℝ) (a : (β → Bool) → ℝ) :
    booleanEnergy r a =
      booleanEnergy r (fun b : α → Bool => a (fun i => b (e.symm i))) := by
  unfold booleanEnergy
  rw [← (Equiv.arrowCongr e (Equiv.refl Bool)).sum_comp]
  apply sum_congr rfl
  intro b hb
  congr 1
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr]

theorem sum_option_cube {α : Type*} [Fintype α] (f : (Option α → Bool) → ℝ) :
    (∑ b : Option α → Bool, f b) =
      (∑ b : α → Bool, f (fun i => i.elim true b)) +
        ∑ b : α → Bool, f (fun i => i.elim false b) := by
  calc
    _ = ∑ z : Bool × (α → Bool),
        f ((Equiv.piOptionEquivProd (β := fun _ : Option α => Bool)).symm z) :=
      ((Equiv.piOptionEquivProd (β := fun _ : Option α => Bool)).symm.sum_comp f).symm
    _ = ∑ x : Bool, ∑ b : α → Bool, f (fun i => i.elim x b) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro b hb
      congr 1
      funext i
      cases i <;> rfl
    _ = _ := Fintype.sum_bool _

theorem booleanPolynomial_option {α : Type*} [Fintype α]
    (a : (Option α → Bool) → ℝ) (ε : Option α → Bool) :
    booleanPolynomial a ε =
      booleanPolynomial (fun b => a (fun i => i.elim false b)) (fun i => ε (some i)) +
        (if ε none then 1 else -1) *
          booleanPolynomial (fun b => a (fun i => i.elim true b)) (fun i => ε (some i)) := by
  unfold booleanPolynomial
  have hs := sum_option_cube (fun b : Option α → Bool =>
    a b * ∏ i : Option α, if b i then (if ε i then 1 else -1) else 1)
  have hp : ∀ f : Option α → ℝ, (∏ i, f i) = f none * ∏ i : α, f (some i) :=
    fun f => Fintype.prod_option f
  simp only [finite_univ_canonical] at hs ⊢
  simp only [finite_univ_canonical] at hp
  rw [hs]
  simp only [hp, Option.elim, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  ac_rfl

theorem booleanEnergy_option {α : Type*} [Fintype α]
    (r : ℝ) (a : (Option α → Bool) → ℝ) :
    booleanEnergy r a =
      booleanEnergy r (fun b => a (fun i => i.elim false b)) +
        r * booleanEnergy r (fun b => a (fun i => i.elim true b)) := by
  unfold booleanEnergy
  have hs := sum_option_cube (fun b : Option α → Bool =>
    (∏ i : Option α, if b i then r else 1) * (a b) ^ 2)
  have hp : ∀ f : Option α → ℝ, (∏ i, f i) = f none * ∏ i : α, f (some i) :=
    fun f => Fintype.prod_option f
  simp only [finite_univ_canonical] at hs ⊢
  simp only [finite_univ_canonical] at hp
  rw [hs]
  simp only [hp, Option.elim, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  simp only [mul_assoc]
  rw [add_comm]
  congr 3

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/BonamiTensor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Finset
open scoped Classical BigOperators

universe u

noncomputable def booleanMoment {α : Type*} [Fintype α]
    (l : ℕ) (a : (α → Bool) → ℝ) : ℝ :=
  ∑ ε : α → Bool, |booleanPolynomial a ε| ^ (2 * l)

theorem booleanMoment_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (l : ℕ) (a : (β → Bool) → ℝ) :
    booleanMoment l a =
      booleanMoment l (fun b : α → Bool => a (fun i => b (e.symm i))) := by
  unfold booleanMoment
  rw [← (Equiv.arrowCongr e (Equiv.refl Bool)).sum_comp]
  apply sum_congr rfl
  intro ε hε
  rw [booleanPolynomial_reindex e]
  simp [Equiv.arrowCongr]

theorem booleanMoment_option {α : Type*} [Fintype α]
    (l : ℕ) (a : (Option α → Bool) → ℝ) :
    booleanMoment l a =
      ∑ ε : α → Bool,
        (|booleanPolynomial (fun b => a (fun i => i.elim false b)) ε +
          booleanPolynomial (fun b => a (fun i => i.elim true b)) ε| ^ (2 * l) +
        |booleanPolynomial (fun b => a (fun i => i.elim false b)) ε -
          booleanPolynomial (fun b => a (fun i => i.elim true b)) ε| ^ (2 * l)) := by
  unfold booleanMoment
  have hs := sum_option_cube (fun ε : Option α → Bool =>
    |booleanPolynomial a ε| ^ (2 * l))
  simp only [finite_univ_canonical] at hs ⊢
  rw [hs, ← sum_add_distrib]
  apply sum_congr rfl
  intro ε hε
  simp only [booleanPolynomial_option, Option.elim, Bool.false_eq_true,
    ↓reduceIte, one_mul, neg_one_mul, sub_eq_add_neg]

theorem booleanPolynomial_moment (l : ℕ) (hl : 0 < l)
    (α : Type u) [Fintype α] (a : (α → Bool) → ℝ) :
    booleanMoment l a ≤ (Fintype.card (α → Bool) : ℝ) *
      booleanEnergy ((2 * l - 1 : ℕ) : ℝ) a ^ l := by
  let r : ℝ := ((2 * l - 1 : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  revert a
  refine Fintype.induction_empty_option
    (P := fun β _ => ∀ a : (β → Bool) → ℝ,
      booleanMoment l a ≤ (Fintype.card (β → Bool) : ℝ) * booleanEnergy r a ^ l)
    ?_ ?_ ?_ α
  · intro β γ instγ e ih a
    let : Fintype β := Fintype.ofEquiv γ e.symm
    rw [booleanMoment_reindex e, booleanEnergy_reindex e]
    rw [← Fintype.card_congr (Equiv.arrowCongr e (Equiv.refl Bool))]
    exact ih _
  · intro a
    simp [booleanMoment, booleanPolynomial, booleanEnergy, pow_mul, sq_abs]
  · intro β instβ ih a
    let a0 : (β → Bool) → ℝ := fun b => a (fun i => i.elim false b)
    let a1 : (β → Bool) → ℝ := fun b => a (fun i => i.elim true b)
    let E0 := booleanEnergy r a0
    let E1 := booleanEnergy r a1
    have hE0 : 0 ≤ E0 := booleanEnergy_nonneg r hr a0
    have hE1 : 0 ≤ E1 := booleanEnergy_nonneg r hr a1
    have h0 : (∑ ε : β → Bool, (booleanPolynomial a0 ε ^ 2) ^ l) ≤
        (Fintype.card (β → Bool) : ℝ) * E0 ^ l := by
      simpa only [booleanMoment, pow_mul, sq_abs] using ih a0
    have h1 : (∑ ε : β → Bool, (r * booleanPolynomial a1 ε ^ 2) ^ l) ≤
        (Fintype.card (β → Bool) : ℝ) * (r * E1) ^ l := by
      have hi1 : (∑ ε : β → Bool, (booleanPolynomial a1 ε ^ 2) ^ l) ≤
          (Fintype.card (β → Bool) : ℝ) * E1 ^ l := by
        simpa only [booleanMoment, pow_mul, sq_abs] using ih a1
      have hh := mul_le_mul_of_nonneg_left hi1 (pow_nonneg hr l)
      simpa only [mul_pow, ← mul_sum, mul_assoc, mul_left_comm] using hh
    have hmean := sum_add_pow_bound (univ : Finset (β → Bool))
      (fun ε => booleanPolynomial a0 ε ^ 2)
      (fun ε => r * booleanPolynomial a1 ε ^ 2) E0 (r * E1)
      hE0 (mul_nonneg hr hE1) (fun _ _ => sq_nonneg _)
      (fun _ _ => mul_nonneg hr (sq_nonneg _)) l hl h0 h1
    have hpoint (ε : β → Bool) :
        |booleanPolynomial a0 ε + booleanPolynomial a1 ε| ^ (2 * l) +
          |booleanPolynomial a0 ε - booleanPolynomial a1 ε| ^ (2 * l) ≤
        2 * (booleanPolynomial a0 ε ^ 2 + r * booleanPolynomial a1 ε ^ 2) ^ l := by
      have hh := bonami_two_point (booleanPolynomial a0 ε) (booleanPolynomial a1 ε) l hl
      dsimp only [r]
      linarith
    calc
      booleanMoment l a = ∑ ε : β → Bool,
          (|booleanPolynomial a0 ε + booleanPolynomial a1 ε| ^ (2 * l) +
          |booleanPolynomial a0 ε - booleanPolynomial a1 ε| ^ (2 * l)) :=
        booleanMoment_option l a
      _ ≤ ∑ ε : β → Bool,
          2 * (booleanPolynomial a0 ε ^ 2 + r * booleanPolynomial a1 ε ^ 2) ^ l :=
        sum_le_sum (fun ε _ => hpoint ε)
      _ = 2 * ∑ ε : β → Bool,
          (booleanPolynomial a0 ε ^ 2 + r * booleanPolynomial a1 ε ^ 2) ^ l :=
        (mul_sum ..).symm
      _ ≤ 2 * ((Fintype.card (β → Bool) : ℝ) * (E0 + r * E1) ^ l) := by
        exact mul_le_mul_of_nonneg_left hmean (by norm_num)
      _ = (Fintype.card (Option β → Bool) : ℝ) * booleanEnergy r a ^ l := by
        rw [booleanEnergy_option]
        have hcard := Fintype.card_congr
          (Equiv.piOptionEquivProd (β := fun _ : Option β => Bool))
        rw [Fintype.card_prod, Fintype.card_bool] at hcard
        rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
        change 2 * ((Fintype.card (β → Bool) : ℝ) * (E0 + r * E1) ^ l) =
          2 * (Fintype.card (β → Bool) : ℝ) * (E0 + r * E1) ^ l
        ring
    simp only [Fintype.card, finite_univ_canonical, le_refl]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/BonamiInput.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Finset
open scoped Classical BigOperators

noncomputable def boolFinsetEquiv (α : Type*) [Fintype α] :
    (α → Bool) ≃ Finset α where
  toFun b := univ.filter fun i => b i = true
  invFun Q i := decide (i ∈ Q)
  left_inv b := by
    funext i
    cases h : b i <;> simp [h]
  right_inv Q := by ext i; simp

theorem booleanPolynomial_eq_rademacher {P : Finset ℕ}
    (a : Finset P → ℝ) (ε : P → Bool) :
    booleanPolynomial (fun b => a (boolFinsetEquiv P b)) ε =
      ∑ Q : Finset P, a Q * rademacherMonomial Q ε := by
  unfold booleanPolynomial
  calc
    _ = ∑ b : P → Bool, a (boolFinsetEquiv P b) *
        rademacherMonomial (boolFinsetEquiv P b) ε := by
      simp only [finite_univ_canonical]
      apply sum_congr rfl
      intro b hb
      congr 1
      simp only [boolFinsetEquiv, Equiv.coe_fn_mk, rademacherMonomial, prod_filter]
      simp only [finite_univ_canonical]
    _ = _ := by
      simpa only [finite_univ_canonical] using
        (boolFinsetEquiv P).sum_comp (fun Q => a Q * rademacherMonomial Q ε)

theorem booleanEnergy_eq_finset {α : Type*} [Fintype α]
    (r : ℝ) (a : Finset α → ℝ) :
    booleanEnergy r (fun b => a (boolFinsetEquiv α b)) =
      ∑ Q : Finset α, r ^ Q.card * (a Q) ^ 2 := by
  unfold booleanEnergy
  calc
    _ = ∑ b : α → Bool, r ^ (boolFinsetEquiv α b).card *
        (a (boolFinsetEquiv α b)) ^ 2 := by
      apply sum_congr rfl
      intro b hb
      congr 1
      rw [← prod_const]
      simp only [boolFinsetEquiv, Equiv.coe_fn_mk, prod_filter]
    _ = _ := by
      simpa only [finite_univ_canonical] using
        (boolFinsetEquiv α).sum_comp (fun Q => r ^ Q.card * (a Q) ^ 2)

theorem publishedBonamiBound : PublishedBonamiBound := by
  intro P l hl a
  have h := booleanPolynomial_moment l hl P (fun b => a (boolFinsetEquiv P b))
  simp only [booleanMoment, booleanPolynomial_eq_rademacher, booleanEnergy_eq_finset] at h
  have hc : 0 < (Fintype.card (P → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.card, finite_univ_canonical] at h hc ⊢
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
  simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh

end Ostmann

end OAI

end
