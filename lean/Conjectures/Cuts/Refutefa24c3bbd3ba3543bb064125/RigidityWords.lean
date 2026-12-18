import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityCertificate

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.RigidityWords

abbrev Letter := Fin 4
abbrev Word := List Letter

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def sameFamily (x y : Letter) : Prop := x.val / 2 = y.val / 2

instance (x y : Letter) : Decidable (sameFamily x y) := inferInstanceAs (Decidable (_ = _))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def eval {A : Type*} [Monoid A] (X : Letter → A) : Word → A
  | [] => 1
  | x :: w => X x * eval X w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def evalOpt {A : Type*} [MonoidWithZero A] (X : Letter → A) : Option Word → A
  | none => 0
  | some w => eval X w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eval_append {A : Type*} [Monoid A] (X : Letter → A) (u v : Word) :
    eval X (u ++ v) = eval X u * eval X v := by
  induction u with
  | nil => simp [eval]
  | cons x u ih => simp only [List.cons_append, eval, ih, mul_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def push (x : Letter) : Option Word → Option Word
  | none => none
  | some [] => some [x]
  | some (y :: w) =>
      if sameFamily x y then (if x = y then some (y :: w) else none)
      else some (x :: y :: w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def normalize : Word → Option Word
  | [] => some []
  | x :: w => push x (normalize w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem push_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (x : Letter) (w : Option Word) :
    evalOpt X (push x w) = X x * evalOpt X w := by
  cases w with
  | none => simp [push, evalOpt]
  | some w =>
    cases w with
    | nil => simp [push, evalOpt, eval]
    | cons y w =>
      by_cases hf : sameFamily x y
      · by_cases he : x = y
        · subst y
          simp only [push, hf, ↓reduceIte, evalOpt, eval]
          rw [← mul_assoc, hX x x hf, ite_eq_left rfl]
        · simp only [push, hf, he, ↓reduceIte, evalOpt, eval]
          rw [← mul_assoc, hX x y hf, ite_eq_right he, zero_mul]
      · simp [push, hf, evalOpt, eval]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalize_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0) (w : Word) :
    evalOpt X (normalize w) = eval X w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [normalize, push_sound X hX, ih, eval]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rotate (w : Word) (k : ℕ) : Word := w.drop k ++ w.take k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_rotate {A B : Type*} [Monoid A] (X : Letter → A) (τ : A → B)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (w : Word) (k : ℕ) :
    τ (eval X (rotate w k)) = τ (eval X w) := by
  unfold rotate
  rw [eval_append, hτ, ← eval_append, List.take_append_drop]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (w : Word) : ℕ := w.foldl (fun a x => 4 * a + x.val) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def better : Option Word → Option Word → Option Word
  | none, _ => none
  | _, none => none
  | some u, some v => if code u ≤ code v then some u else some v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem better_sound {A B : Type*} [MonoidWithZero A] (X : Letter → A) (τ : A → B)
    (u v : Option Word) (c : B)
    (hu : τ (evalOpt X u) = c) (hv : τ (evalOpt X v) = c) :
    τ (evalOpt X (better u v)) = c := by
  cases u with
  | none => exact hu
  | some u =>
    cases v with
    | none => exact hv
    | some v => simp only [better]; split_ifs <;> assumption

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def canonical (w : Word) : Option Word :=
  (List.range (w.length + 1)).foldl
    (fun best k => better best (normalize (rotate w k))) (some w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem select_sound {A B : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → B) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (w : Word)
    (cuts : List ℕ) (acc : Option Word) (ha : τ (evalOpt X acc) = τ (eval X w)) :
    τ (evalOpt X (cuts.foldl
      (fun best k => better best (normalize (rotate w k))) acc)) = τ (eval X w) := by
  induction cuts generalizing acc with
  | nil => exact ha
  | cons k cuts ih =>
    apply ih
    apply better_sound X τ _ _ _ ha
    rw [normalize_sound X hX, trace_rotate X τ hτ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem canonical_sound {A B : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → B) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (w : Word) :
    τ (evalOpt X (canonical w)) = τ (eval X w) :=
  select_sound X hX τ hτ w _ (some w) rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def traceTerm (w : Word) : Option (Word × ℕ) :=
  match canonical w with
  | none => none
  | some [_] => some ([], 1)
  | some v => some (v, 3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def evalTraceTerm {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ) :
    Option (Word × ℕ) → ℂ
  | none => 0
  | some (v, n) => (n : ℂ) * τ (eval X v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem traceTerm_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (w : Word) : evalTraceTerm X τ (traceTerm w) = 3 * τ (eval X w) := by
  have hc := canonical_sound X hX τ hτ w
  cases hw : canonical w with
  | none =>
    rw [hw] at hc
    simp only [traceTerm, hw, evalTraceTerm]
    rw [← hc]
    simp [evalOpt, hzero]
  | some v =>
    rw [hw] at hc
    cases v with
    | nil =>
      simp only [traceTerm, hw, evalTraceTerm, Nat.cast_ofNat]
      exact congrArg (3 * ·) hc
    | cons a v =>
      cases v with
      | nil =>
        simp only [evalOpt, eval, mul_one, hletter] at hc
        simp [traceTerm, hw, evalTraceTerm, eval, hone, ← hc]
      | cons b v =>
        simp only [traceTerm, hw, evalTraceTerm, Nat.cast_ofNat]
        exact congrArg (3 * ·) hc

end AimeOrbitProof.RigidityWords
