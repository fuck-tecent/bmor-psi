import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridCheck
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT10
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT16

import Mathlib
import Conjectures.Cuts.Refute280c13264ade189b489321f9.Disproof
import Conjectures.Cuts.Refute280c13264ade189b489321f9.FrozenFinite

/- The constant imbalance one is allowed. Its second-moment ratio is
unbounded by the one-extra-worker result proved for this same finite
distribution, using Atashbar's argument and the formalization by Leung.
https://hexagonmath.org/abs/2611.01507v1
https://github.com/miraleung/formal-conjectures-proofs/tree/c1c94d8ad5cf4b2b9718d0fc8488249825257322/arxiv-1701-08900-second-moment
-/

theorem Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7 : ¬ (by
  classical
  exact
    ∀ d : ℕ → ℕ, (∀ n, 1 ≤ d n) → Filter.Tendsto (fun n => (d n : ℝ)/n) Filter.atTop (nhds 0) → ∃ C : ℝ, 0  <  C ∧ ∀ᶠ n : ℕ in Filter.atTop, let m := n+d n
    let P := (Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n))
    let S := fun p : P => (Nat.card {f : Fin n ↪ Fin m // ∀ i j, ¬ (f i ≠ j ∧ p.1 i j  <  p.1 i (f i) ∧ ∀ k, f k = j → p.2 j i  <  p.2 j k)} : ℝ)
    (Fintype.card P : ℝ) * (∑ p : P, (S p)^2) ≤ C * (∑ p : P, S p)^2) := by
  intro h
  obtain ⟨C,hC,hh⟩ := h (fun _ => 1) (fun _ => le_rfl) (by
    simpa only [Nat.cast_one] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  apply StableMarketCounterexample.second_moment_one_extra_worker_proof
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with n hn
  exact StableMarketCounterexample.finite_bound (n := n) (m := n+1) hn
