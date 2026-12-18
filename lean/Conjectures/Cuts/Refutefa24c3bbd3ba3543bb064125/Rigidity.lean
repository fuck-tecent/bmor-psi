import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Defs
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityLowerCertificate
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityOptimizerRelations
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityModel
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityRepresentation
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityMatrixUnits

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rigidity_value_le (m : ℕ) :
    orbitDist (blockRepeat m refA) (blockRepeat m (-refA)) ^ 2 ≤ 27 / 13 := by
  have hU : (blockRepeat m refR)ᴴ * blockRepeat m refR = 1 := by
    rw [blockRepeat_conjTranspose, blockRepeat_mul, refR_unitary, blockRepeat_one]
  have h1 := orbitDist_le (blockRepeat m refA) (blockRepeat m (-refA)) _ hU
  rw [blockRepeat_conjTranspose, blockRepeat_mul, blockRepeat_mul, ← blockRepeat_sub] at h1
  have hg : (blockRepeat m (refA - refRᴴ * (-refA) * refR))ᴴ *
        blockRepeat m (refA - refRᴴ * (-refA) * refR) +
      ((5 / 26 : ℝ) : ℂ) • ((blockRepeat m refN)ᴴ * blockRepeat m refN) =
      ((27 / 13 : ℝ) : ℂ) • 1 := by
    rw [blockRepeat_conjTranspose, blockRepeat_conjTranspose, blockRepeat_mul, blockRepeat_mul,
      ← blockRepeat_smul, ← blockRepeat_add, refD_gram, blockRepeat_smul, blockRepeat_one]
  have h2 := norm_sq_le_of_gram _ _ _ _ (by norm_num) (by norm_num) hg
  calc orbitDist (blockRepeat m refA) (blockRepeat m (-refA)) ^ 2
      ≤ ‖blockRepeat m (refA - refRᴴ * (-refA) * refR)‖ ^ 2 :=
        pow_le_pow_left₀ (orbitDist_nonneg _ _) h1 2
    _ ≤ 27 / 13 := by norm_num at h2 ⊢; exact h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rigidity_value_ge (m : ℕ) (hm : 0 < m) :
    27 / 13 ≤ orbitDist (blockRepeat m refA) (blockRepeat m (-refA)) ^ 2 := by
  obtain ⟨U, hU, hmin⟩ := orbitDist_attained (blockRepeat m refA) (blockRepeat m (-refA))
  rw [← hmin]
  exact RigidityCertificate.Lower.reference_norm_sq_ge m hm U hU

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rigidity_value (m : ℕ) (hm : 0 < m) :
    orbitDist (blockRepeat m refA) (blockRepeat m (-refA)) ^ 2 = 27 / 13 :=
  le_antisymm (rigidity_value_le m) (rigidity_value_ge m hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rigidity_optimizers (m : ℕ) (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ)
    (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13) :
    ∃ V W : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ, Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧
      (∀ p q : Fin m × Fin 3, p.2 ≠ q.2 → V p q = 0) ∧
      (∀ p q : Fin m × Fin 3, p.2 ≠ q.2 → W p q = 0) ∧
      U = V * blockRepeat m refR * W := by
  by_cases hm : 0 < m
  · exact RigidityCertificate.MatrixUnits.classification_positive m hm U hU hopt
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    refine ⟨1, 1, by simp, by simp, ?_, ?_, ?_⟩
    · intro p q _
      exact Fin.elim0 p.1
    · intro p q _
      exact Fin.elim0 p.1
    · exact Subsingleton.elim _ _

end AimeOrbitProof
