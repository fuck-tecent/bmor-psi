import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingDefs
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.SignedGap

/- Source: KcDeviationGlobalFormV2.Core.PowerSavingGap, goldbach-proofs at b186280b, under the repository license. -/

namespace Goldbach.GlobalDeviation

open Goldbach

theorem ps_signed_gap_of (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ps_signed_gap σ := by
  intro H p
  have hτ : 0 < tau p := tau_pos p
  have hτlt : tau p < 1 / 24 := by
    have hm := p.margin
    unfold rangeGap at hm
    unfold tau ξ s
    linarith only [hm, p.c_pos, p.s_pos]
  obtain ⟨X₀, hX₀, hgap⟩ := signedGap H σ hσ (tau p) hτ hτlt
  refine ⟨X₀, by omega, ?_⟩
  intro X hX n hn
  simpa only [shellScale, x] using hgap X hX n hn

end Goldbach.GlobalDeviation
