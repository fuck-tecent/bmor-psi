import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns.Goldbach.DoubleSieve4SignsR
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns.Goldbach.DoubleSieve4SignsClassesD
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ModelGap.Goldbach.DoubleSieve4Rough
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ModelGap.Goldbach.DoubleSieve4Mean
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticMean
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileRegularity
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileMass
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ModelGap.Goldbach.DoubleSieve4Gap

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/v0.2.0
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4ModelGap :
    (Goldbach.ds4_gap ∧ Goldbach.ds4_mixed_test) := by
  refine ⟨Goldbach.ds4_gap_of Goldbach.ds4_signs_minus_of Goldbach.ds4_signs_plus_of
    Goldbach.ds4_R_basic_of Goldbach.ds4_classes_of
    (Goldbach.ds4_marked_mean_of Goldbach.ds4_rough_count_of Goldbach.ds_delay_of)
    Goldbach.ds4_rho_regular_of Goldbach.ds4_rho_mass2_of Goldbach.ds4_rho_mass5_of
    Goldbach.ds_delay_of Goldbach.ds4_grid_error_of Goldbach.ds4_mean_lower_of,
    Goldbach.ds4_mixed_test_of⟩
