import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4Sign
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables.Goldbach.DoubleSieve4SignDataWords

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4Table (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

noncomputable def dsTau4Minus : DSTable :=
  DS4Sign.ds4TableOf DS4Sign.tabM1 DS4Sign.tabM2 DS4Sign.tabM3 DS4Sign.tabM4

noncomputable def dsTau4Plus : DSTable :=
  DS4Sign.ds4TableOf DS4Sign.tabP1 DS4Sign.tabP2 DS4Sign.tabP3 DS4Sign.tabP4

theorem dsTau4Minus_eq :
    dsTau4Minus = DS4Sign.ds4TableOf DS4Sign.tabM1 DS4Sign.tabM2 DS4Sign.tabM3 DS4Sign.tabM4 := rfl

theorem dsTau4Plus_eq :
    dsTau4Plus = DS4Sign.ds4TableOf DS4Sign.tabP1 DS4Sign.tabP2 DS4Sign.tabP3 DS4Sign.tabP4 := rfl

theorem ds4TableOK_dsTau4Minus : ds4TableOK dsTau4Minus :=
  DS4Sign.ds4TableOK_of_storage _ _ _ _

theorem ds4TableOK_dsTau4Plus : ds4TableOK dsTau4Plus :=
  DS4Sign.ds4TableOK_of_storage _ _ _ _

end Goldbach
