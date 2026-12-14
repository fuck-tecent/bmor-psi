import Main
import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp4Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp4

/-
Coarse DP count trajectory and combined validity, step 4.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp4Traj :
    (∃ (t : BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTraj),
  BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTrajValid BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids t ∧
    t.dpStep = 4 ∧
    t.sz = 960 ∧
    t.gW = 192 ∧
    t.gS = 64 ∧
    t.cW = 256 ∧
    t.cS = 96 ∧
    t.cNum = 21 ∧
    t.cDen = 1147) := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTraj_4, ?_⟩
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTraj_4_valid, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  rfl
