import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindPrimeEulerRegroup.LocalFactor

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath/DedekindZetaZeroFree.
Copyright (c) 2026 The FLT Project. All rights reserved.
Upstream also credits LeanPool/lean-pool at 68aa6ee63d20ad76bcc15f595adfc72949991f06.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/PrimeIdealFactor.lean
-/

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeIdealNorm (P : HeightOneSpectrum (𝓞 K)) : ℕ :=
  absNorm P.asIdeal

lemma one_lt_primeIdealNorm (P : HeightOneSpectrum (𝓞 K)) :
    1 < primeIdealNorm K P := by
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  constructor
  · simpa [primeIdealNorm, Ideal.absNorm_eq_zero_iff] using P.ne_bot
  · simpa [primeIdealNorm, Ideal.absNorm_eq_one_iff] using P.isPrime.ne_top

noncomputable def primeIdealFactor (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  localFactor (primeIdealNorm K P) s

end DedekindZetaZeroFree.Odlyzko
