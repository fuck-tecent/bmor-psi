import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Defs
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Reindex

/-
本文件将公开证明使用的酉矩阵子类型及块索引与平台冻结命题对应。
公开证明作者 Ezzeri Esa，Apache-2.0，固定版本
e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
-/

namespace AimeOrbitBridge
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def platformDist {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) : ℝ :=
  ⨅ U : Matrix.unitaryGroup I ℂ,
    Matrix.l2OpNormedAddCommGroupAux.norm
      (A - star (U : Matrix I I ℂ) * B * (U : Matrix I I ℂ))

def unitEquiv (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix.unitaryGroup I ℂ ≃ {U : Matrix I I ℂ // Uᴴ * U = 1} where
  toFun U := ⟨U.val, by
    simpa only [← Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp U.property⟩
  invFun U := ⟨U.val, Matrix.mem_unitaryGroup_iff'.mpr (by
    simpa only [Matrix.star_eq_conjTranspose] using U.property)⟩
  left_inv U := Subtype.ext rfl
  right_inv U := Subtype.ext rfl

theorem platformDist_eq {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) : platformDist A B = AimeOrbitProof.orbitDist A B := by
  unfold platformDist AimeOrbitProof.orbitDist
  exact (unitEquiv I).iInf_congr (fun U => rfl)

noncomputable def unitReindex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) :
    Matrix.unitaryGroup I ℂ ≃ Matrix.unitaryGroup J ℂ := by
  let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
  refine {
    toFun := fun U => ⟨F U.val, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
    invFun := fun U => ⟨F.symm U.val, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff'.mp U.property, map_one]
  · rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff'.mp U.property, map_one]
  · intro U
    apply Subtype.ext
    exact F.symm_apply_apply U.val
  · intro U
    apply Subtype.ext
    exact F.apply_symm_apply U.val

theorem platformDist_reindex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A B : Matrix I I ℂ) :
    platformDist (Matrix.reindex e e A) (Matrix.reindex e e B) = platformDist A B := by
  let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
  unfold platformDist
  symm
  apply (unitReindex e).iInf_congr
  intro U
  change ‖F A - star (F U.val) * F B * F U.val‖ = ‖A - star U.val * B * U.val‖
  rw [← map_star, ← map_mul, ← map_mul, ← map_sub]
  exact StarAlgEquiv.norm_map F _

theorem block_eq_reindex {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.blockDiagonal (fun _ : Fin k => A) =
      Matrix.reindex (Equiv.prodComm (Fin k) (Fin n))
        (Equiv.prodComm (Fin k) (Fin n)) (AimeOrbitProof.blockRepeat k A) := by
  ext p q
  simp [Matrix.reindex_apply, AimeOrbitProof.blockRepeat, Matrix.blockDiagonal_apply]

theorem platformDist_block {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    platformDist (Matrix.blockDiagonal (fun _ : Fin k => A))
      (Matrix.blockDiagonal (fun _ : Fin k => B)) =
      AimeOrbitProof.orbitDist (AimeOrbitProof.blockRepeat k A) (AimeOrbitProof.blockRepeat k B) := by
  rw [block_eq_reindex, block_eq_reindex, platformDist_reindex, platformDist_eq]

theorem diagonal_normal {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℂ) :
    IsStarNormal (Matrix.diagonal a) := by
  constructor
  change star (Matrix.diagonal a) * Matrix.diagonal a =
    Matrix.diagonal a * star (Matrix.diagonal a)
  simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

end AimeOrbitBridge
