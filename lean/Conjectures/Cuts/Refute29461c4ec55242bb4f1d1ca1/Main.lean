import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Inverse
import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.ModelProof
import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Statement

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Main.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! The fixed-power bound and its consequence for Erdős Problem 773. -/

namespace IndependentPowerAudit

theorem unconditional : Target :=
  power_from_cube Cube.cube_goal Recovery.recovery_goal model_verified

theorem explicit_bound : Explicit773 :=
  target_exact.mp unconditional

theorem no_almost_full : ¬ AlmostFull :=
  negative_answer unconditional




end IndependentPowerAudit
