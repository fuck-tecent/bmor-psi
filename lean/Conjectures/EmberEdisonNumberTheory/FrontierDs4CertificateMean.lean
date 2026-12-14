import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateMean.Goldbach.DoubleSieve4MeanData

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateMean :
    (Goldbach.ds4GridOK (Goldbach.DS4Mean.gridF Goldbach.DS4Mean.ds4GridRows) ∧
      ((1961684181916952444205829893506 : ℝ) - 6054818157490179631049809169041) / 10 ^ 30 ≤
        Goldbach.ds4MeanLB Goldbach.dsTau4Minus (Goldbach.DS4Mean.gridF Goldbach.DS4Mean.ds4GridRows) ∧
      ((3141664019552244093258217376680 : ℝ) - 852347853628388215763638225066) / 10 ^ 30 ≤
        Goldbach.ds4MeanLB (Goldbach.dsNeg Goldbach.dsTau4Plus) (Goldbach.DS4Mean.gridF Goldbach.DS4Mean.ds4GridRows)) := by
  refine ⟨Goldbach.DS4Mean.gridOK, ?_, ?_⟩
  · convert Goldbach.DS4Mean.meanM using 1 <;>
      first | rfl | norm_num [Goldbach.DS4Mean.tabN, Goldbach.dsTau4Minus]
  · convert Goldbach.DS4Mean.meanP using 1 <;>
      first | rfl | norm_num [Goldbach.DS4Mean.tabN, Goldbach.dsTau4Plus]
