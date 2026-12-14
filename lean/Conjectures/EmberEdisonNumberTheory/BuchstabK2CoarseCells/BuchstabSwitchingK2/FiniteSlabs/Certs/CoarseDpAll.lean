import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp4Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp8Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp8
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp16Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp32Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp32

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDpAll (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def coarseDpTrajs : List CoarseDpGridTraj := [coarseDpTraj_4, coarseDpTraj_8, coarseDpTraj_16, coarseDpTraj_32]

theorem coarseDpTrajs_valid : ∀ t ∈ coarseDpTrajs, CoarseDpGridTrajValid coarseSharedGrids t := by
  intro t ht
  simp only [coarseDpTrajs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact coarseDpTraj_4_valid
  · exact coarseDpTraj_8_valid
  · exact coarseDpTraj_16_valid
  · exact coarseDpTraj_32_valid

end BuchstabSwitchingK2.FiniteSlabs
