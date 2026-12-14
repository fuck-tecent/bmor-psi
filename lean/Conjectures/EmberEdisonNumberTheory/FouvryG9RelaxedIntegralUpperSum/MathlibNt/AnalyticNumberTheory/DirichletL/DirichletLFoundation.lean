import Mathlib.NumberTheory.LSeries.Nonvanishing

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLFoundation (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open Complex
open ArithmeticFunction hiding log

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

lemma LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s = -deriv (LFunction χ) s / LFunction χ s := by
  rw [deriv_LFunction_eq_deriv_LSeries χ hs, LFunction_eq_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs

end DirichletCharacter
