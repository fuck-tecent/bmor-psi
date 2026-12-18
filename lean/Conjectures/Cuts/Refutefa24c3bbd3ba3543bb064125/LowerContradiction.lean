import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerFourthLimit

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerCompetitors.Competitor
open Filter
open scoped Topology
variable {C₀ : ℝ}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem impossible (s : Competitor C₀) : False := by
  obtain ⟨φ,Y₀,T₀,hφ,hy,hl,ht,hT,hsum⟩ := s.compact_limits
  with_reducible exact (absurd
    (LowerGramPositive.positive Y₀ T₀ hy hT hsum)
    (not_lt_of_ge (LowerFourthLimit.limiting_inequality
      s φ hφ.tendsto_atTop Y₀ hl T₀ ht)))
end AimeOrbitProof.LowerCompetitors.Competitor
