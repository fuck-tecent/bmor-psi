import Conjectures.Cuts.Task847f14d53a396a2f89b41671
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaTileUp

noncomputable section

namespace M69c.Exec3Up

open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec1 M847f.Exec2 M847f.Exec3
open M69c.PsiSubTheta M69c.ThetaCommon M69c.ThetaTileUp

set_option maxHeartbeats 0 in
def okUp00 : PLift (walkStepCheckUpTheta false false 878486 880 cpUp_0 cpUp_1 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okUp01 : PLift (walkStepCheckUpTheta true false 1798104 920 cpUp_1 cpUp_2 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okUp02 : PLift (walkStepCheckUpTheta true false 2718766 920 cpUp_2 cpUp_3 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okUp03 : PLift (walkStepCheckUpTheta true false 3638479 920 cpUp_3 cpUp_4 = true) :=
  ⟨by decide +kernel⟩

private theorem node_jMin_ge_1011 : 10 ^ 11 ≤ M847f.MonotonicityBridge.node jMin := by
  have hsp := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r hr => M847f.MicroAnchor.rowAnchor_bounds hr) (j := jMin) (by decide)
  have hlo : 10 ^ 11 ≤ (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 := by
    decide +kernel
  exact Nat.le_floor ((by exact_mod_cast hlo : ((10 ^ 11 : ℕ) : ℝ) ≤ _).trans hsp.1)

private theorem node_cpUp4_ge : 1872000000000 ≤ M847f.MonotonicityBridge.node (jMin + 2 * 3638479) := by
  have hsp := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r hr => M847f.MicroAnchor.rowAnchor_bounds hr) (j := jMin + 2 * 3638479) (by decide)
  have hlo : 1872000000000 ≤ (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (jMin + 2 * 3638479)).1 := by
    decide +kernel
  exact Nat.le_floor ((by exact_mod_cast hlo : ((1872000000000 : ℕ) : ℝ) ≤ _).trans hsp.1)

theorem theta_upper_grid_0_4 : ∀ r, r < 3638479 → thetaGridIneqUp r := by
  have h0 : cpUp_0.Valid := by
    have hi := initCpUp_valid cachedPowerData_valid
    rwa [cpUpEq_eq ok_cpUp_0] at hi
  have hu00 := walkStepCheckUpTheta_sound (by decide) h0 (by decide)
    (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) okUp00.down
  have hu01 := walkStepCheckUpTheta_sound (by decide) hu00.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okUp01.down
  have hu02 := walkStepCheckUpTheta_sound (by decide) hu01.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okUp02.down
  have hu03 := walkStepCheckUpTheta_sound (by decide) hu02.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okUp03.down
  intro r hr
  by_cases h00 : r < 878486
  · exact hu00.2 r (by dsimp [cpUp_0]; omega) h00
  by_cases h01 : r < 1798104
  · exact hu01.2 r (by dsimp [cpUp_1]; omega) h01
  by_cases h02 : r < 2718766
  · exact hu02.2 r (by dsimp [cpUp_2]; omega) h02
  exact hu03.2 r (by dsimp [cpUp_3]; omega) hr

private theorem find_cell_up (n : ℕ) (hlo : M847f.MonotonicityBridge.node jMin ≤ n)
    (hhi : n ≤ M847f.MonotonicityBridge.node (jMin + 2 * 3638479)) :
    ∃ r < 3638479, M847f.MonotonicityBridge.node (jMin + 2 * r) ≤ n ∧
      n ≤ M847f.MonotonicityBridge.node (jMin + 2 * r + 2) := by
  have hex : ∃ r, r < 3638479 ∧ n ≤ M847f.MonotonicityBridge.node (jMin + 2 * r + 2) := by
    refine ⟨3638478, by omega, ?_⟩
    have hj : jMin + 2 * 3638478 + 2 = jMin + 2 * 3638479 := by omega
    rw [hj]
    exact hhi
  classical
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  have hleft : M847f.MonotonicityBridge.node (jMin + 2 * r) ≤ n := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.mul_zero, Nat.add_zero]
      exact hlo
    · by_contra hgt
      have hmin' := Nat.find_min hex (show r - 1 < r by omega)
      apply hmin'
      refine ⟨by omega, ?_⟩
      have hj : jMin + 2 * (r - 1) + 2 = jMin + 2 * r := by omega
      rw [hj]
      omega
  exact ⟨r, hr.1, hleft, hr.2⟩

theorem theta_upper_all (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    Chebyshev.theta (n : ℝ) - (n : ℝ) ≤ thetaBudget (n : ℝ) := by
  by_cases hlow : n ≤ M847f.MonotonicityBridge.node (jMin + 2 * 3638479)
  · obtain ⟨r, hr_lt, hleft, hright⟩ := find_cell_up n (hnode_min.trans hn) hlow
    have hcell := theta_upper_grid_0_4 r hr_lt
    unfold thetaGridIneqUp at hcell
    have hth_mono : Chebyshev.theta (n : ℝ) ≤
        Chebyshev.theta (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hright)
    have hrhs_mono : (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ) +
          thetaBudget (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ) ≤
        (n : ℝ) + thetaBudget (n : ℝ) := by
      refine rhs_theta_up_mono ?_ (by exact_mod_cast hleft)
      exact_mod_cast (le_trans node_jMin_ge_1011 (M847f.MonotonicityBridge.node_mono (by omega)))
    linarith
  · have hn_ge : 1872000000000 ≤ n := le_trans node_cpUp4_ge (by omega)
    have hpsi := (abs_le.mp (Conjectures.Cuts.Task847f14d53a396a2f89b41671 n hn)).2
    have hsum_eq : ∑ x ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt x = Chebyshev.psi (n : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      have hset : Finset.range (n + 1) = insert 0 (Finset.Ioc 0 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hset, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [hsum_eq] at hpsi
    have hgap := psi_sub_theta_ge (by exact_mod_cast hn : (10 : ℝ) ^ (12 : ℕ) ≤ (n : ℝ))
    have hcross := crossover_up (by exact_mod_cast hn_ge : (1872000000000 : ℝ) ≤ (n : ℝ))
    linarith

end M69c.Exec3Up
end
