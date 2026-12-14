import Conjectures.EmberEdisonNumberTheory.LiLiuPanDistributionBounds.MathlibNt.SieveTheory.Distribution.LiuPan_LiuPanConvolutionAPCount
import Conjectures.EmberEdisonNumberTheory.LiLiuPanDistributionBounds.MathlibNt.SieveTheory.Distribution.LiuPan_LiuPanWangDingSource

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanConvolutionSourceCount (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped BigOperators
open Finset
namespace MathlibNt.SieveTheory.LiuWeight

theorem liuMainPanCoprimeIntervalSum_eq_count_sub_main
    (main : ℝ → ℝ) (N z y A₁ A₂ q l : ℕ) :
    liuMainPanCoprimeIntervalSum main N A₁ A₂ q l (liuWeight N z y) =
      liuCoprimeIntervalCount N z y A₁ A₂ q l -
        ∑ a ∈ Ioc A₁ A₂, if a.Coprime q then
          liuWeight N z y a * (main ((N : ℝ) / a) / Nat.totient q) else 0 := by
  unfold liuMainPanCoprimeIntervalSum liuCoprimeIntervalCount liuScaledAPError
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

end MathlibNt.SieveTheory.LiuWeight
