import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Matching
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperExpansion
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperGeometry
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperNorm
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperInputs
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperJets
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperWitness
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperResidual
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperAssembly
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.TraceObstruction
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Rigidity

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
open scoped Topology

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kMat : Matrix (Fin 3) (Fin 3) ℚ :=
  (39 / 98 : ℚ) • !![1058, 50, 43; 50, -580, 295; 43, 295, 1058]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kMat_spec (i j : Fin 3) :
    (i = j → kMat i j = kDiag j) ∧ (i ≠ j → kMat i j * bCoeff i * bCoeff j = kappa) := by
  fin_cases i <;> fin_cases j <;> norm_num [kMat, kDiag, bCoeff, kappa]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem order_four_cancel (x : Fin 3 → ℚ) (hx : x 0 + x 1 + x 2 = 0) :
    ∑ i, ∑ j, kMat i j * bCoeff i * bCoeff j * x i ^ 2 * x j ^ 2 + ∑ j, eCoeff j * x j ^ 4 = 0 := by
  have h2 : x 2 = -(x 0 + x 1) := by linear_combination hx
  simp only [Fin.sum_univ_three, eCoeff]
  rw [h2]
  norm_num [kMat, kDiag, bCoeff, kappa]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem doubled_upper_bound : ∃ C₀ : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    orbitDist (blockRepeat 2 (pairA t)) (blockRepeat 2 (pairB t)) ^ 2 ≤ 27 / 13 + C₀ * t ^ 5 := by
  exact UpperAssembly.doubled_bound

end AimeOrbitProof
