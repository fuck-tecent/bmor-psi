import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9LiteralMother
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9MotherSieve
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuGoldbachB9LowPositivePrefixFinite

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.FouvryG9MotherSiftedEquality :
    (∀ (N : ℕ) (e z : ℝ), MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9MotherSifted N e (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9SievePrimes N z) = (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachB9LowPositivePrefixSiftedCount N e z : ℝ)) := by
  exact MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9MotherSifted_eq_original
