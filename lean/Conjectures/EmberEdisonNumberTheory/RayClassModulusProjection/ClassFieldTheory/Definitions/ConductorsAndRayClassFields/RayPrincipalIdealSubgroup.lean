import Conjectures.EmberEdisonNumberTheory.RayClassModulusProjection.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
import Conjectures.EmberEdisonNumberTheory.RayClassModulusProjection.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassPrimeToIdeals
import Mathlib.RingTheory.ClassGroup.Basic

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Naganori Yamaguchi.
https://github.com/AxiomMath/DedekindZetaZeroFree
Source ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup (vendored in AxiomMath DedekindZetaZeroFree).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

open scoped NumberField
open NumberField

namespace ClassFieldTheory

universe u

def rayPrincipalIdealSubgroup
    {K : Type u} [Field K] [NumberField K]
    (m : RayClassModulus K) :
    Subgroup (NumberFieldFractionalIdealGroup K) :=
  Subgroup.closure
    {I | ∃ x : Kˣ,
      IsRayCongruent m x ∧ toPrincipalIdeal (𝓞 K) K x = I}

def rayPrincipalIdealSubgroupInPrimeTo
    {K : Type u} [Field K] [NumberField K]
    (m : RayClassModulus K) :
    Subgroup (rayClassPrimeToIdeals m) :=
  Subgroup.comap (rayClassPrimeToIdeals m).subtype
    (rayPrincipalIdealSubgroup m)

end ClassFieldTheory
