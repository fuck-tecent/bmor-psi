import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Matching
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Rigidity
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.TraceObstruction
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerContradiction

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
theorem single_lower_bound (C : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    27 / 13 + C * t ^ 5 < orbitDist (pairA t) (pairB t) ^ 2 := by
  classical
  by_contra hfail
  obtain ⟨s⟩ := LowerCompetitors.exists_of_failure C hfail
  exact s.impossible

end AimeOrbitProof
