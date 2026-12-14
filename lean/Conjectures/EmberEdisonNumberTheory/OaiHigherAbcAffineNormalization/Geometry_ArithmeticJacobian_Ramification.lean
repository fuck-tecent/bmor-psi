import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Geometry_ArithmeticJacobian_HeightCriterion
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part047RelativeLemmas

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter Function Module

variable {K : Type} [Field K] [NumberField K]

section
lemma step_fin (v : FinPlace K) :
    step v.place = Real.log (v.resPrime.val : ℝ) / v.e := rfl

lemma step_eq_log (v : FinPlace K) :
    step v.place = Real.log v.step := by
  rw [step_fin, ← v.step_pow_e, Real.log_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast v.e_pos.ne')

lemma weight_mul_step (v : FinPlace K) :
    v.place.weight * step v.place =
      Real.log (v.asIdeal.absNorm : ℝ) / finrank ℚ K := by
  rw [Place.weight, step_eq_log, ← v.step_pow_deg, Real.log_pow]
  exact div_mul_eq_mul_div _ _ _

lemma step_fin_pos (v : FinPlace K) : 0 < step v.place := by
  rw [step_eq_log]
  exact Real.log_pos v.one_lt_step

lemma step_nonneg : ∀ v : Place K, 0 ≤ step v
  | .fin v => (step_fin_pos v).le
  | .inf _ => le_rfl

section Penalty

variable {I A : Type}

lemma penalty_nonneg (v : Place K) (f : I → K) : 0 ≤ penalty v f := by
  unfold penalty
  split
  · exact le_rfl
  · exact step_nonneg v

lemma penalty_le (v : Place K) (f : I → K) : penalty v f ≤ step v := by
  unfold penalty
  split
  · exact step_nonneg v
  · exact le_rfl

lemma penalty_of_unit {v : Place K} {f : I → K} (h : ∀ i, v.abv (f i) = 1) :
    penalty v f = 0 := ite_eq_left h

lemma penalty_of_nonunit {v : Place K} {f : I → K} (h : ¬ ∀ i, v.abv (f i) = 1) :
    penalty v f = step v := ite_eq_right h

lemma finiteSupport_penalty [Finite I] [Finite A] {f : A → I → K}
    (hf : ∀ a i, f a i ≠ 0) (sel : Place K → A) :
    HasFiniteSupport (fun v => penalty v (f (sel v))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a i, v.abv (f a i) = 1 :=
    eventually_all.2 fun a => eventually_all.2 fun i => Place.eventually_one (hf a i)
  exact eventually_cofinite.mp (h.mono fun v hv => penalty_of_unit (hv (sel v)))

lemma finiteSupport_log [Finite A] (f : A → K) (sel : Place K → A) :
    HasFiniteSupport (fun v : Place K => Real.log (v.abv (f (sel v)))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a, Real.log (v.abv (f a)) = 0 :=
    eventually_all.2 fun a => Place.eventually_log (f a)
  exact eventually_cofinite.mp (h.mono fun v hv => hv (sel v))

end Penalty

 

def ram : Place K → ℝ
  | .inf _ => 0
  | .fin v => (v.e - 1 : ℕ) * step v.place

lemma ram_nonneg : ∀ v : Place K, 0 ≤ ram v
  | .inf _ => le_rfl
  | .fin v => mul_nonneg (Nat.cast_nonneg _) (step_nonneg v.place)

lemma ram_add_step (v : FinPlace K) :
    ram v.place + step v.place = Real.log (v.resPrime.val : ℝ) := by
  change (v.e - 1 : ℕ) * step v.place + _ = _
  rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel v.e_pos, step_eq_log,
    ← Real.log_pow, v.step_pow_e]

end 

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
