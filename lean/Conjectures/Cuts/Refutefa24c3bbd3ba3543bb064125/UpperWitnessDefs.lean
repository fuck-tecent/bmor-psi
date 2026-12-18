import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperWitnessData
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Matching

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.UpperWitness

open Matrix UpperGeometry
open RigidityCertificate.MatrixUnits
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def position (p : Fin 12) : Fin 2 × Fin 6 :=
  (⟨p.val / 6, by omega⟩, ⟨p.val % 6, Nat.mod_lt _ (by decide)⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def triple (p : Fin 12) : Fin 3 → ℤ :=
  ![lists 0 (position p).2, lists 1 (matchY (position p)).2, lists 2 (matchZ (position p)).2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tripleValues : Fin 12 → Fin 3 → ℤ :=
  ![![0, 0, 0],
    ![34, -34, 0],
    ![69, -68, -1],
    ![60, -59, -1],
    ![55, -50, -5],
    ![30, -25, -5],
    ![0, -34, 34],
    ![34, -68, 34],
    ![69, -59, -10],
    ![60, -50, -10],
    ![55, -25, -30],
    ![30, 0, -30]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem triple_values (p : Fin 12) : triple p = tripleValues p := by
  revert p
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem triple_sum (p : Fin 12) : triple p 0 + triple p 1 + triple p 2 = 0 := by
  fin_cases p <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def L2 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  (etaCoeff 0 * (bCoeff 0 : ℂ) * (triple p 0 : ℂ) ^ 2) • unit 0 0 +
  (etaCoeff 1 * (bCoeff 1 : ℂ) * (triple p 1 : ℂ) ^ 2) • unit 1 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def L3 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((triple p 0 : ℂ) / (dCoeff 0 : ℂ)) • unit 0 0 +
  ((triple p 1 : ℂ) / (dCoeff 1 : ℂ)) • unit 1 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def L4 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((eCoeff 0 : ℂ) * (triple p 0 : ℂ) ^ 4 / (dCoeff 0 : ℂ)) • unit 0 0 +
  ((eCoeff 1 : ℂ) * (triple p 1 : ℂ) ^ 4 / (dCoeff 1 : ℂ)) • unit 1 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def N2 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  (etaCoeff 2 * (bCoeff 2 : ℂ) * (triple p 2 : ℂ) ^ 2) • (refRᴴ * unit 0 0 * refR)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def N3 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((triple p 2 : ℂ) / (dCoeff 2 : ℂ)) • (refRᴴ * unit 0 0 * refR)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def N4 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((eCoeff 2 : ℂ) * (triple p 2 : ℂ) ^ 4 / (dCoeff 2 : ℂ)) • (refRᴴ * unit 0 0 * refR)

end AimeOrbitProof.UpperWitness
