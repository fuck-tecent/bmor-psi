import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityCertificate
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityWords
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityGramData2

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.RigidityTrace

open RigidityCertificate RigidityWords

abbrev Term := Coeff × Word
abbrev Polynomial := List Term

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def value {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) : ℂ := (p.map fun t => embed t.1 * τ (eval X t.2)).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem value_nil {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ) :
    value X τ [] = 0 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem value_cons {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (t : Term) (p : Polynomial) :
    value X τ (t :: p) = embed t.1 * τ (eval X t.2) + value X τ p := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem value_append {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p q : Polynomial) : value X τ (p ++ q) = value X τ p + value X τ q := by
  simp [value]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem value_perm {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    {p q : Polynomial} (h : p.Perm q) : value X τ p = value X τ q :=
  (h.map _).sum_eq

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem value_flatMap {A I : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (rows : I → Polynomial) (indices : List I) :
    value X τ (indices.flatMap rows) = (indices.map fun i => value X τ (rows i)).sum := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.flatMap_cons, value_append, List.map_cons, List.sum_cons, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reduceOne (t : Term) : Polynomial :=
  match traceTerm t.2 with
  | none => []
  | some (v, n) => [((n : Coeff) * t.1, v)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def normalizeTerms (p : Polynomial) : Polynomial := p.flatMap reduceOne

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reduceOne_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (t : Term) : value X τ (reduceOne t) = 3 * (embed t.1 * τ (eval X t.2)) := by
  have h := traceTerm_sound X hX τ hτ hzero hone hletter t.2
  cases ht : traceTerm t.2 with
  | none =>
    simp only [ht, evalTraceTerm] at h
    simp only [reduceOne, ht, value_nil]
    calc
      0 = embed t.1 * (3 * τ (eval X t.2)) := by rw [← h, mul_zero]
      _ = 3 * (embed t.1 * τ (eval X t.2)) := by ring
  | some v =>
    rcases v with ⟨v, n⟩
    simp only [ht, evalTraceTerm] at h
    simp only [reduceOne, ht, value_cons, value_nil, add_zero, map_mul, map_natCast]
    calc
      (n : ℂ) * embed t.1 * τ (eval X v) = embed t.1 * ((n : ℂ) * τ (eval X v)) := by ring
      _ = embed t.1 * (3 * τ (eval X t.2)) := by rw [h]
      _ = 3 * (embed t.1 * τ (eval X t.2)) := by ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalizeTerms_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (p : Polynomial) : value X τ (normalizeTerms p) = 3 * value X τ p := by
  induction p with
  | nil => simp [normalizeTerms, value_nil]
  | cons t p ih =>
    simp only [normalizeTerms, List.flatMap_cons, value_append] at ih ⊢
    rw [reduceOne_sound X hX τ hτ hzero hone hletter, ih, value_cons, mul_add]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def mergeFront (t : Term) : Polynomial → Polynomial
  | [] => [t]
  | u :: p => if t.2 = u.2 then (t.1 + u.1, t.2) :: p else t :: u :: p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def collect (p : Polynomial) : Polynomial := p.foldr mergeFront []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mergeFront_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (t : Term) (p : Polynomial) :
    value X τ (mergeFront t p) = embed t.1 * τ (eval X t.2) + value X τ p := by
  cases p with
  | nil => rfl
  | cons u p =>
    by_cases h : t.2 = u.2
    · simp only [mergeFront, h, ↓reduceIte, value_cons, map_add]
      ring
    · simp [mergeFront, h, value_cons]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem collect_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) : value X τ (collect p) = value X τ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [collect, List.foldr_cons]
    rw [mergeFront_sound, ← collect, ih, value_cons]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def splitTerms : Polynomial → Polynomial × Polynomial
  | [] => ([], [])
  | t :: p => let (a, b) := splitTerms p; (t :: b, a)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem splitTerms_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) :
    value X τ (splitTerms p).1 + value X τ (splitTerms p).2 = value X τ p := by
  induction p with
  | nil => simp [splitTerms, value_nil]
  | cons t p ih => simp only [splitTerms, value_cons]; rw [← ih]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def mergeTerms : ℕ → Polynomial → Polynomial → Polynomial
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, t :: p, u :: q =>
      if code t.2 ≤ code u.2 then t :: mergeTerms n p (u :: q)
      else u :: mergeTerms n (t :: p) q

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mergeTerms_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (n : ℕ) (p q : Polynomial) :
    value X τ (mergeTerms n p q) = value X τ p + value X τ q := by
  induction n generalizing p q with
  | zero => exact value_append X τ p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeTerms, value_nil]
    | cons t p =>
      cases q with
      | nil => simp [mergeTerms, value_nil]
      | cons u q =>
        simp only [mergeTerms]
        split_ifs
        · simp only [value_cons, ih]; ring
        · simp only [value_cons, ih]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def sortTerms : ℕ → Polynomial → Polynomial
  | 0, p => p
  | _ + 1, [] => []
  | _ + 1, [t] => [t]
  | n + 1, t :: u :: p =>
      let (a, b) := splitTerms (t :: u :: p)
      let a' := sortTerms n a
      let b' := sortTerms n b
      mergeTerms (a'.length + b'.length) a' b'

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sortTerms_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (n : ℕ) (p : Polynomial) : value X τ (sortTerms n p) = value X τ p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons t p =>
      cases p with
      | nil => rfl
      | cons u p =>
        simp only [sortTerms]
        rw [mergeTerms_sound, ih, ih]
        exact splitTerms_sound X τ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def gather (p : Polynomial) : Polynomial := collect (sortTerms p.length p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gather_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) : value X τ (gather p) = value X τ p := by
  unfold gather
  rw [collect_sound, sortTerms_sound]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reduce (p : Polynomial) : Polynomial := gather (normalizeTerms p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reduce_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (p : Polynomial) : value X τ (reduce p) = 3 * value X τ p := by
  rw [reduce, gather_sound]
  exact normalizeTerms_sound X hX τ hτ hzero hone hletter p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def allZero (p : Polynomial) : Bool := p.all fun t => decide (t.1 = 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem value_of_allZero {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) (h : allZero p = true) : value X τ p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [allZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [value_cons, h.1, map_zero, zero_mul, zero_add]
    exact ih h.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem identity_of_reduced_zero {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (p : Polynomial) (h : allZero (reduce p) = true) : value X τ p = 0 := by
  have hh := reduce_sound X hX τ hτ hzero hone hletter p
  rw [value_of_allZero X τ _ h] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by norm_num)

end AimeOrbitProof.RigidityTrace
