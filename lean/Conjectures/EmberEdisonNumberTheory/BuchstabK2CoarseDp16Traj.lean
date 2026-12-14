import Main
import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp16Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp16

/-
Coarse DP count trajectory and combined validity, step 16.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp16Traj :
    (∃ (t : BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTraj),
  BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTrajValid BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids t ∧
    t.dpStep = 16 ∧
    t.sz = 960 ∧
    t.gW = 192 ∧
    t.gS = 64 ∧
    t.cW = 256 ∧
    t.cS = 96 ∧
    t.cNum = 1 ∧
    t.cDen = 8886111) := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTraj_16, ?_⟩
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTraj_16_valid, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  rfl
