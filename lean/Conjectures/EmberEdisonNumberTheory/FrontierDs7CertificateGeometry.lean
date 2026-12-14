import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7Data150Assemble
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7FiniteCutCheck
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7FinitePageAssembly
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7FiniteRules

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry :
    ((1 / 8 : ℚ) < 19 / 150 ∧ (19 / 150 : ℚ) < 1 / 7 ∧ (0 : ℚ) < 1 / 34000) := by
  norm_num

namespace Goldbach.DS7.Finite

theorem small150_grid_and_margin : Goldbach.DS7.Finite.small150.exponent = (19 / 150 : ℚ) ∧
      Goldbach.DS7.Grid.Valid Goldbach.DS7.Finite.witness150Grid Goldbach.DS7.Finite.small150.exponent ∧
      (1 / 34000 : ℚ) < Goldbach.DS7.Finite.small150.margin := by
  exact ⟨Goldbach.DS7.Finite.small150_exponent,
    Goldbach.DS7.Finite.witness150Grid_valid, Goldbach.DS7.Finite.small150_margin_gt⟩

end Goldbach.DS7.Finite
