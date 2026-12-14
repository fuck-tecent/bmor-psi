import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath/DedekindZetaZeroFree.
Copyright (c) 2026 The FLT Project. All rights reserved.
Upstream also credits LeanPool/lean-pool at 68aa6ee63d20ad76bcc15f595adfc72949991f06.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/IdealNormCoefficients.lean
-/

open Ideal

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealNormCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

lemma dedekindZeta_eq_LSeries_idealNormCount (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (fun n ↦ (idealNormCount K n : ℂ)) s :=
  rfl

end DedekindZetaZeroFree.Odlyzko
