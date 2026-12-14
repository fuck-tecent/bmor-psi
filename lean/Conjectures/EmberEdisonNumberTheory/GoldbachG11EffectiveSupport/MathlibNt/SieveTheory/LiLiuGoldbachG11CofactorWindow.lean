import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuGoldbachG11BuchstabGeometry
import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuGoldbachG11RoughQuotient
import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuPrereqBuchstabCount

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuGoldbachG11CofactorWindow (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open LiLiuPrereqBuchstab

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem goldbachG11_rough_iff_survives (q : ℝ) (m : ℕ) :
    Rough q m ↔ SurvivesSieve 1 q m :=
  (goldbachG11_survives_one_iff q m).symm

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
