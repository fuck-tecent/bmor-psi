import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions.AnalyticNumberTheory.ModularAndPartitions.DedekindModThree
import Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions.AnalyticNumberTheory.ModularAndPartitions.EisensteinConePoles
import Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions.AnalyticNumberTheory.ModularAndPartitions.EisensteinConvergence
import Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions.AnalyticNumberTheory.ModularAndPartitions.EtaNaturalBoundary
import Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions.AnalyticNumberTheory.ModularAndPartitions.PartitionAsymptotic
import Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions.AnalyticNumberTheory.ModularAndPartitions.PartitionAsymptoticError
import Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions.AnalyticNumberTheory.ModularAndPartitions.PartitionModularity
import Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions.AnalyticNumberTheory.ModularAndPartitions.RademacherUniformError

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangModularPartitions :
    (Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ))
      (fun n : ℕ => (1 / (4 * (n : ℝ) * Real.sqrt 3)) *
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)))) := by
  exact LixiangAnalyticNumberTheory.ModularAndPartitions.hardyRamanujanAsymptotic
