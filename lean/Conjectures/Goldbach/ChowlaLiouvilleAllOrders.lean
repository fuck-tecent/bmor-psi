import Mathlib
import Main
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C076OAI

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

/- Proof outline and provenance

Vlado Vojdanovski directed the original investigation. OpenAI Codex
agents developed the argument and formalized the results. This adaptation
uses only the part of their work proving ordinary shift cancellation.
No logarithmic weight or exceptional set of cutoffs occurs in the limit.

A guide to the argument

Start at Minimax.ordinary_of_intrinsic in C072Direct. It assembles
the following five inputs and applies Wave.ordinary in C060Waves.

* Ladder.theta_of_grh in C042Ladder supplies the prime counts.
* Terminal.terminal_estimate in C075Direct uses the dimension descent
  in C074Vertical to bound the marked correlations. Both prime estimates
  use nonvanishing to the right of the critical line, including
  imprimitive characters and with the pole excluded.
* Minimax.all_comparisons in C075Direct gives the local comparisons
  needed for the two approximation estimates.
* Direct.exists_source in C076OAI fixes the family of tests once
  the order and accuracy are given. The same choice works on every
  positive interval length.
* Direct.exists_intrinsic_inverse in C076OAI transfers the cyclic
  inverse theorem to integer boxes, their translates and then to
  intervals. This supplies the inverse estimates at higher orders.

The contradiction for an ordinary average can be read in
Law.correlation_eq_zero in C040LogWeight. For a putative nonzero
correlation c along any cutoff ultrafilter, take ε = |c| / 4.
Detection fixes K before recovery selects the prime band. With
B = 5 |S| + 18 K + 2 and η = ε / B, the total error is bounded by
2 ε + B η = 3 ε. This is strictly smaller than |c|.

The arithmetic progressions library of OpenAI is used via
Conjectures.Erdos.ProgressionsPort, including its original attribution.
Additional lattice and interval steps adapt
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1

The prime estimates use the modifications in the cited Chowla revision
of the bridge by Rahil Banthia, Copyright 2026, Apache-2.0.
https://github.com/anotb/grh-bridge-lean/tree/ab0e8163e21bc233c03754a61094256d8d1bb962
The definitions of entire and regular L-functions, their analyticity and
growth estimates include adaptations of lsernau/grh-lean at 72fead1,
Copyright 2026 Anthropic, PBC, a rewriting of work by Levent Alpöge.
These also draw on the Mathlib authors' results for Dirichlet series in
SumCoeff, PrimesInAP and DirichletContinuation, under Apache-2.0.
Specifically, the declarations entireL and regularL, analyticAt_entireL,
entireL_ne_zero, LSeriesHasSum_mul_vonMangoldt and the estimates through
norm_regularL_le_linear were adapted from the analytic library of
grh-lean. The namespaces, coercions, names and some estimates changed.
The contour argument for regular terms and translated poles in this
revision derives from Engine and MainTerm of the Banthia bridge.
The source notices and detailed attribution are preserved in the project at
https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/ErdosGRH/NOTICE
-/

namespace Chowla

/-- Direct use of the right half-plane statement at all moduli.
The analytic bridge needs no assertion about the classification of zeros. -/
theorem ordinary_correlations
    (h : ErdosGRH.DirichletLNonvanishingRightOfHalf) : ShiftChowla :=
  Minimax.ordinary_of_intrinsic (Ladder.theta_of_grh h)
    (Terminal.terminal_estimate h) Minimax.all_comparisons
    Direct.exists_source Direct.exists_intrinsic_inverse

end Chowla

/-- Reindex both finite operations. Injectivity is needed for the inner
product. The outer sum is the same interval after shifting the index by one. -/
theorem Chowla.indexed_shifts (hc : Chowla.ShiftChowla)
    (k : ℕ) (hk : 0 < k) (h : Fin k → ℕ) (hi : Function.Injective h) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + h i) : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hs : (Finset.univ.image h).Nonempty :=
    ⟨h ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have he : (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + h i) : ℝ)) / (N : ℝ)) =
      fun N => mean N (fun n => ∏ a ∈ Finset.univ.image h, L (n+a)) := by
    funext N
    unfold mean
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [Finset.prod_image hi.injOn, Nat.add_comm 1 j]
    rfl
  rw [he]
  exact hc _ hs

theorem Conjectures.Goldbach.ChowlaLiouvilleAllOrders : (∀ (k : ℕ), 0 < k → ∀ h : Fin k → ℕ, Function.Injective h →
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + h i) : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0)) := by
  exact Chowla.indexed_shifts (Chowla.ordinary_correlations LFunction_ne_zero_of_half_lt_re)
