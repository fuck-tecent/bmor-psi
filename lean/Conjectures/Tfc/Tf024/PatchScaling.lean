import Conjectures.Tfc.Tf001.OuterShell
namespace HardCap
open TfcTf000 MeasureTheory OuterShell SmallSetInteraction
theorem patch_scaling {N : ℕ} (a t : ℝ) (S : Set (Space N)) :
    densitySelfInteraction N a (constantPatch N t S) =
    t^2*densitySelfInteraction N a (constantPatch N 1 S) := by
  have eqn (x : Space N) : constantPatch N t S x=t*constantPatch N 1 S x := by
    by_cases hx : x∈S <;> simp [constantPatch,hx]
  have eqV (x : Space N) : densityPotential N a (constantPatch N t S) x =
      t*densityPotential N a (constantPatch N 1 S) x := by
    unfold densityPotential
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [eqn y]; ring
  unfold densitySelfInteraction
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [eqV,eqn]; ring
end HardCap
