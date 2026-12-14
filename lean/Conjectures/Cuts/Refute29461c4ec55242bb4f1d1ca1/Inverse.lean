import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Recovery

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Inverse.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


namespace IndependentPowerAudit

/-- Every slot of the full rotation law, with the small mean-square test in that slot. -/
theorem inverse_unconditional : InverseGoal :=
  inverse_from_cube Cube.cube_goal Recovery.recovery_goal


end IndependentPowerAudit
