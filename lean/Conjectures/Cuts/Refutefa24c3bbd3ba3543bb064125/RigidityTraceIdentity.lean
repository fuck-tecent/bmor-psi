import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceRows0
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceRows1
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceRows2
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceAggregate

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.RigidityCertificate.TraceIdentity

open RigidityWords RigidityTrace TraceInput

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def polynomial : Polynomial :=
  (List.finRange 61).flatMap row0 ++
  (List.finRange 29).flatMap row1 ++
  (List.finRange 29).flatMap row2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_value {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    {n : ℕ} (row hint : Fin n → Polynomial) (h : ∀ i, reduce (row i) = hint i)
    (xs : List (Fin n)) :
    value X τ (xs.flatMap hint) = 3 * value X τ (xs.flatMap row) := by
  induction xs with
  | nil => simp [value_nil]
  | cons i xs ih =>
    simp only [List.flatMap_cons, value_append]
    rw [← h i, reduce_sound X hX τ hτ hzero hone hletter, ih, mul_add]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_identity {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3) :
    value X τ polynomial = 0 := by
  have hz := value_of_allZero X τ _ TraceAggregate.hints_zero
  rw [gather_sound] at hz
  have hh : value X τ TraceAggregate.hints = 3 * value X τ polynomial := by
    unfold TraceAggregate.hints polynomial
    simp only [value_append]
    rw [rows_value X hX τ hτ hzero hone hletter row0 TraceData0.hint TraceRows0.rows_eq,
      rows_value X hX τ hτ hzero hone hletter row1 TraceData1.hint TraceRows1.rows_eq,
      rows_value X hX τ hτ hzero hone hletter row2 TraceData2.hint TraceRows2.rows_eq]
    ring
  rw [hh] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end AimeOrbitProof.RigidityCertificate.TraceIdentity
