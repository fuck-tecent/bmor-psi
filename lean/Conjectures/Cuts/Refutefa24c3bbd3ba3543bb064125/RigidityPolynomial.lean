import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTrace
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Defs
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityProjections

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.RigidityPolynomial

open Matrix RigidityCertificate RigidityWords RigidityTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def evaluate (X : Letter → Matrix ι ι ℂ) (p : Polynomial) : Matrix ι ι ℂ :=
  (p.map fun t => embed t.1 • eval X t.2).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_nil (X : Letter → Matrix ι ι ℂ) : evaluate X [] = 0 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_cons (X : Letter → Matrix ι ι ℂ) (t : Term) (p : Polynomial) :
    evaluate X (t :: p) = embed t.1 • eval X t.2 + evaluate X p := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_append (X : Letter → Matrix ι ι ℂ) (p q : Polynomial) :
    evaluate X (p ++ q) = evaluate X p + evaluate X q := by simp [evaluate]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_trace (X : Letter → Matrix ι ι ℂ)
    (τ : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (p : Polynomial) : τ (evaluate X p) = value X τ p := by
  induction p with
  | nil => simp [evaluate_nil, value_nil]
  | cons t p ih => simp [evaluate_cons, value_cons, map_add, map_smul, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def multiply (p q : Polynomial) : Polynomial :=
  p.flatMap fun t => q.map fun u => (t.1 * u.1, t.2 ++ u.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_multiply (X : Letter → Matrix ι ι ℂ) (p q : Polynomial) :
    evaluate X (multiply p q) = evaluate X p * evaluate X q := by
  have hrow : ∀ t : Term, evaluate X (q.map fun u => (t.1 * u.1, t.2 ++ u.2)) =
      (embed t.1 • eval X t.2) * evaluate X q := by
    intro t
    induction q with
    | nil => simp [evaluate_nil]
    | cons u q ih =>
      simp [evaluate_cons, eval_append, map_mul, Matrix.mul_add,
        smul_smul, ih]
  induction p with
  | nil => simp [multiply, evaluate_nil]
  | cons t p ih =>
    simp only [multiply, List.flatMap_cons, evaluate_append] at ih ⊢
    rw [hrow, ih, evaluate_cons, Matrix.add_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def negate (p : Polynomial) : Polynomial := p.map fun t => (-t.1, t.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_negate (X : Letter → Matrix ι ι ℂ) (p : Polynomial) :
    evaluate X (negate p) = -evaluate X p := by
  induction p with
  | nil => simp [negate, evaluate_nil]
  | cons t p ih =>
    simp only [negate] at ih
    simp [negate, evaluate_cons, map_neg, ih, add_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def adjoint (p : Polynomial) : Polynomial := p.map fun t => (star t.1, t.2.reverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eval_reverse (X : Letter → Matrix ι ι ℂ)
    (hX : ∀ x, (X x)ᴴ = X x) (w : Word) : eval X w.reverse = (eval X w)ᴴ := by
  induction w with
  | nil => simp [eval]
  | cons x w ih =>
    rw [List.reverse_cons, eval_append, ih]
    simp [eval, hX]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_adjoint (X : Letter → Matrix ι ι ℂ)
    (hX : ∀ x, (X x)ᴴ = X x) (p : Polynomial) :
    evaluate X (adjoint p) = (evaluate X p)ᴴ := by
  induction p with
  | nil => simp [adjoint, evaluate_nil]
  | cons t p ih =>
    simp only [adjoint] at ih
    simp [adjoint, evaluate_cons, eval_reverse X hX, embed_star, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem value_expansion (X : Letter → Matrix ι ι ℂ) (hX : ∀ x, (X x)ᴴ = X x)
    (τ : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (c : Coeff) (u v : Word) (p : Polynomial) :
    value X τ (p.map fun t => (c * t.1, u.reverse ++ t.2 ++ v)) =
      embed c * τ ((eval X u)ᴴ * evaluate X p * eval X v) := by
  induction p with
  | nil => simp [value_nil, evaluate_nil]
  | cons t p ih =>
    simp only [List.append_assoc] at ih
    simp [value_cons, evaluate_cons, eval_append, eval_reverse X hX, map_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ih]
    ring

end AimeOrbitProof.RigidityPolynomial
