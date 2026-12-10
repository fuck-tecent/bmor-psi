import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.SigmaBridge.
Source SHA256 f1cea77a0a09374bb1c209e1dd9fd21c9dd97da99b16a310d1d2743013cff249; Git blob e53b21c13418a6d457dbf461ee6e7f016e6e5722.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! The bridge between Corollary 6.2 with the factor `ς(c) + L⁻¹` and the blockII statement
with the same factor (Defs v4): the two statements differ only in the names of the data,
as `cor62_to_blockII` in the test file of the Defs, with one more parameter `ς`. -/

namespace KcShiftTII

set_option maxHeartbeats 1000000 in
/-- Corollary 6.2 with `ς(c)`, written with the names of the Defs, is the blockII statement with `ς(c)`. -/
theorem cor62Sigma_to_blockIISigma : Cor62SigmaStmt → BlockIISigmaStmt := by
  intro hC θ₂ ζ ι ϱ h1 h2 h3 h4 h5 h6 h7 h8 δ C E hδ hδ2 hC0 hE ζβ hζβ F hF k hk hι
    t A₀ A₁ A₂ B₀ N hN
  have hP : ParamHyp θ₂ ζ ι ϱ δ C E ζβ k :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, hδ, hδ2, hC0, hE, hζβ, hF, hk, hι⟩
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hC θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  refine ⟨C₀, hC₀, x₀, hx₀, fun x hx => ?_⟩
  intro L z lam hl1 hlk hsep P inA V Aset uval M₁ M₂ hM₁ hM₂ hX1 hX2 a b ha hb u v huv β hβ
    hβs c hc ς hς hcs
  have key := hmain x hx lam ⟨hl1, hlk, hsep⟩ M₁ M₂
    ⟨hM₁, hM₂, hX1, hX2, le_rfl, le_rfl, le_rfl, le_rfl⟩ a b ha hb u v huv β hβ hβs c hc
    ς hς hcs
  convert key using 7
  all_goals (try rfl)
  all_goals (ext y; simp only [Aset, KcShiftTII.Aset, inA, InA, P, markSet, uval, Finset.mem_filter])

end KcShiftTII

end SourcePart001

