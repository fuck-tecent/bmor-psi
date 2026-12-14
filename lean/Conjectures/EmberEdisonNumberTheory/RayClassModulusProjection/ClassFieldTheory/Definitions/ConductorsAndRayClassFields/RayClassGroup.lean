import Conjectures.EmberEdisonNumberTheory.RayClassModulusProjection.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassPrimeToIdeals
import Conjectures.EmberEdisonNumberTheory.RayClassModulusProjection.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Naganori Yamaguchi.
https://github.com/AxiomMath/DedekindZetaZeroFree
Source ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup (vendored in AxiomMath DedekindZetaZeroFree).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

namespace ClassFieldTheory

universe u

abbrev RayClassGroup
    {K : Type u} [Field K] [NumberField K]
    (m : RayClassModulus K) :=
  rayClassPrimeToIdeals m ⧸ rayPrincipalIdealSubgroupInPrimeTo m

instance instIsMulCommutativeRayClassGroup
    {K : Type u} [Field K] [NumberField K]
    (m : RayClassModulus K) : IsMulCommutative (RayClassGroup m) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

end ClassFieldTheory
