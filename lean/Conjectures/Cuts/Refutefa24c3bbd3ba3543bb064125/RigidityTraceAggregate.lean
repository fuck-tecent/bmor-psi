import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceData0
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceData1
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceData2
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTraceRows2

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.RigidityCertificate.TraceAggregate

open RigidityTrace

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hints : Polynomial :=
  (List.finRange 61).flatMap TraceData0.hint ++
  (List.finRange 29).flatMap TraceData1.hint ++
  (List.finRange 29).flatMap TraceData2.hint

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hints_zero : allZero (gather hints) = true := by decide +kernel

end AimeOrbitProof.RigidityCertificate.TraceAggregate
