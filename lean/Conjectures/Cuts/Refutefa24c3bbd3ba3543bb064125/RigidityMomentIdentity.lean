import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityPolynomial
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityProjections
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceIdentity
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityPositivity

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.RigidityCertificate.MomentIdentity

open Matrix RigidityWords RigidityTrace RigidityPolynomial RigidityProjections
open RigidityPositivity TraceInput
open scoped ComplexOrder

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def traceFunctional (m : ℕ) :
    Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun := normalizedTrace m
  map_add' := normalizedTrace_add m
  map_smul' c A := by simpa using normalizedTrace_smul m c A

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem traceFunctional_apply (m : ℕ)
    (A : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    traceFunctional m A = normalizedTrace m A := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_dTerms (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    evaluate (letters m U) dTerms = referenceNumerator m U := by
  simp [dTerms, evaluate, eval, referenceNumerator]
  module

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem localizer1_polynomial : localizer1 =
    [(351, [])] ++ negate (multiply (adjoint dTerms) dTerms) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem localizer2_polynomial : localizer2 =
    [(351, [])] ++ negate (multiply dTerms (adjoint dTerms)) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_localizer1 (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    evaluate (letters m U) localizer1 = (351 : ℂ) • 1 -
      (referenceNumerator m U)ᴴ * referenceNumerator m U := by
  rw [localizer1_polynomial, evaluate_append, evaluate_negate, evaluate_multiply,
    evaluate_adjoint _ (letters_star m U), evaluate_dTerms]
  simp [evaluate_cons, evaluate_nil, eval, sub_eq_add_neg, embed_apply]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_localizer2 (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    evaluate (letters m U) localizer2 = (351 : ℂ) • 1 -
      referenceNumerator m U * (referenceNumerator m U)ᴴ := by
  rw [localizer2_polynomial, evaluate_append, evaluate_negate, evaluate_multiply,
    evaluate_adjoint _ (letters_star m U), evaluate_dTerms]
  simp [evaluate_cons, evaluate_nil, eval, sub_eq_add_neg, embed_apply]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def gramPolynomial {n : ℕ} (G : Matrix (Fin n) (Fin n) Coeff)
    (ws : Fin n → Word) (p : Polynomial) : Polynomial :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    p.map fun t => (G i j * t.1, (ws j).reverse ++ t.2 ++ ws i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gram_value {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (X : Letter → Matrix ι ι ℂ) (hX : ∀ x, (X x)ᴴ = X x)
    (τ : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (G : Matrix (Fin n) (Fin n) Coeff)
    (ws : Fin n → Word) (p : Polynomial) :
    value X τ (gramPolynomial G ws p) =
      (complexMatrix G * Matrix.of
        (fun i j => τ ((eval X (ws i))ᴴ * evaluate X p * eval X (ws j)))).trace := by
  unfold gramPolynomial
  rw [value_flatMap]
  simp_rw [value_flatMap, value_expansion X hX τ]
  simp only [← Fin.sum_univ_def]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem moment_nonneg {κ : Type*} (m : ℕ)
    (H : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hH : H.PosSemidef)
    (W : κ → Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    (Matrix.of fun i j => traceFunctional m ((W i)ᴴ * H * W j)).PosSemidef := by
  convert moment_posSemidef ((3 * (m : ℝ))⁻¹) (by positivity) H hH W using 1
  ext i j
  simp [traceFunctional_apply, normalizedTrace, moment]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polynomial_eq : TraceIdentity.polynomial =
    gramPolynomial GramData0.gram (fun i => word i.val) [(169, [])] ++
    gramPolynomial GramData1.gram (fun i => word i.val) localizer1 ++
    gramPolynomial GramData2.gram (fun i => word i.val) localizer2 := by
  have h0 : (List.finRange 61).flatMap row0 =
      gramPolynomial GramData0.gram (fun i => word i.val) [(169, [])] := by
    unfold gramPolynomial
    apply congrArg (fun f : Fin 61 → Polynomial => (List.finRange 61).flatMap f)
    funext i
    rw [TraceInput.row0]
    simp only [List.map_cons, List.map_nil, List.append_nil, ← List.map_eq_flatMap]
  rw [TraceIdentity.polynomial, h0]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def moments (n m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (p : Polynomial) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
  traceFunctional m ((eval (letters m U) (word i.val))ᴴ *
    evaluate (letters m U) p * eval (letters m U) (word j.val))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem moments_posSemidef (n m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (p : Polynomial)
    (hp : (evaluate (letters m U) p).PosSemidef) : (moments n m U p).PosSemidef :=
  moment_nonneg m _ hp _

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem matrix_trace_identity (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) :
    (complexMatrix GramData0.gram * moments 61 m U [(169, [])]).trace +
      (complexMatrix GramData1.gram * moments 29 m U localizer1).trace +
      (complexMatrix GramData2.gram * moments 29 m U localizer2).trace = 0 := by
  have hz := TraceIdentity.trace_identity (letters m U) (letters_multiply m U hU)
    (traceFunctional m) (normalizedTrace_mul_comm m)
    (normalizedTrace_zero m) (normalizedTrace_one m hm) (normalizedTrace_letters m hm U hU)
  rw [polynomial_eq, value_append, value_append,
    gram_value _ (letters_star m U), gram_value _ (letters_star m U),
    gram_value _ (letters_star m U)] at hz
  exact hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rank_one_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (H : Matrix ι ι ℂ) (W : κ → Matrix ι ι ℂ) (q : κ → ℂ) :
    (vecMulVec q (star q) * Matrix.of (fun i j => τ ((W i)ᴴ * H * W j))).trace =
      τ ((∑ i, q i • W i)ᴴ * H * (∑ i, q i • W i)) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.of_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Finset.sum_mul, Finset.mul_sum, map_sum, Matrix.smul_mul, Matrix.mul_smul,
    map_smul, smul_smul, smul_eq_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def distinguishedSum (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ :=
  ∑ i : Fin 29, embed (GramData1.q i) • eval (letters m U) (word i.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem distinguished_trace (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) :
    normalizedTrace m (distinguishedSum m U) = (GramData1.qTrace : ℂ) := by
  have ht : ∀ i : Fin 24, GramData1.q (Fin.natAdd 5 i) = 0 := by
    intro i
    fin_cases i <;> decide +kernel
  change traceFunctional m (distinguishedSum m U) = (GramData1.qTrace : ℂ)
  rw [distinguishedSum, Fin.sum_univ_add (a := 5) (b := 24)]
  simp only [ht, map_zero, zero_smul, Finset.sum_const_zero, add_zero]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  norm_num [Fin.sum_univ_succ, GramData1.q, GramData1.qData, GramData1.qTrace,
    word, KernelData.words, eval, traceFunctional_apply,
    normalizedTrace_one m hm, normalizedTrace_letters m hm U hU, embed_apply]
  ring

end AimeOrbitProof.RigidityCertificate.MomentIdentity
