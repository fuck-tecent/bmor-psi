import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Main
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Bridge

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

theorem Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125 : ¬ (by
  classical
  exact
    let dist := fun (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) =>
      ⨅ U : Matrix.unitaryGroup I ℂ,
        Matrix.l2OpNormedAddCommGroupAux.norm
          (A - star (U : Matrix I I ℂ) * B * (U : Matrix I I ℂ))
    ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      IsStarNormal A → IsStarNormal B →
      dist (Fin n × Fin k) (Matrix.blockDiagonal (fun _ : Fin k => A))
        (Matrix.blockDiagonal (fun _ : Fin k => B)) = dist (Fin n) A B)  := by
  intro h
  change ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
    IsStarNormal A → IsStarNormal B →
    AimeOrbitBridge.platformDist (Matrix.blockDiagonal (fun _ : Fin k => A))
      (Matrix.blockDiagonal (fun _ : Fin k => B)) = AimeOrbitBridge.platformDist A B at h
  obtain ⟨a, b, hlt⟩ := AimeOrbitProof.main_theorem
  have heq := h 18 2 (by norm_num) (by norm_num)
    (Matrix.diagonal a) (Matrix.diagonal b)
    (AimeOrbitBridge.diagonal_normal a) (AimeOrbitBridge.diagonal_normal b)
  rw [AimeOrbitBridge.platformDist_block, AimeOrbitBridge.platformDist_eq] at heq
  exact hlt.ne heq
