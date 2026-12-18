
import Mathlib
import Conjectures.Cuts.Refute280c13264ade189b489321f9.Disproof
import Conjectures.Cuts.Refute280c13264ade189b489321f9.FrozenFinite

theorem Conjectures.Cuts.Refute280c13264ade189b489321f9 : ¬ (by
  classical
  exact
    ∃ C : ℝ, 0  <  C ∧ ∀ᶠ n : ℕ in Filter.atTop, let m := n+1
    let P := (Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n))
    let S := fun p : P => (Nat.card {f : Fin n ↪ Fin m // ∀ i j, ¬ (f i ≠ j ∧ p.1 i j  <  p.1 i (f i) ∧ ∀ k, f k = j → p.2 j i  <  p.2 j k)} : ℝ)
    (Fintype.card P : ℝ) * (∑ p : P, (S p)^2) ≤ C * (∑ p : P, S p)^2) := by
  rintro ⟨C, hC, h⟩
  apply StableMarketCounterexample.second_moment_one_extra_worker_proof
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n hn
  exact StableMarketCounterexample.finite_bound (n := n) (m := n+1) hn
