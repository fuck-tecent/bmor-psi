import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuGoldbachG11EffectiveProductSupport
import Conjectures.EmberEdisonNumberTheory.GoldbachG11GoodSwitchedTotal.MathlibNt.SieveTheory.LiuPanPrincipalPNT

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuGoldbachG11PiLiEndpoints (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped BigOperators Topology
open Finset Filter
open MathlibNt.SieveTheory.LiuWeight
open AnalyticNumberTheory.LargeSieve.PanPrincipal

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable def goldbachG11PiLiHi (N m : ℕ) : ℝ :=
  min (m.minFac : ℝ) ((N : ℝ) / m)

noncomputable def goldbachG11PiLiLo (N : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  min (goldbachG11PiLiHi N m) (max ((N : ℝ) ^ (4 / 53 : ℝ)) (ε * N / m))

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
