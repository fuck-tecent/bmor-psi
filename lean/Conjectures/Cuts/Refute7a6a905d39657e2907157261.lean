import Mathlib

theorem Conjectures.Cuts.Refute7a6a905d39657e2907157261 : ¬ ((
letI := Classical.propDecidable;
let IsIndepSetD (V : Type) (D : Digraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v ∧ ¬ D.Adj v u;
let IsTransTournament (V : Type) (D : Digraph V) (S : Finset V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u)) ∧
  (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, D.Adj u v → D.Adj v w → D.Adj u w);
let HasIndepOrTransTour (V : Type) (D : Digraph V) (n m : ℕ) : Prop :=
  (∃ S : Finset V, S.card = n ∧ IsIndepSetD V D S) ∨
  (∃ T : Finset V, T.card = m ∧ IsTransTournament V D T);
∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ n : ℕ in Filter.atTop,
  ∀ k : ℕ, Nat.floor ((n : ℝ) ^ (2 - c)) ≤ k →
    ∀ D : Digraph (Fin k), (∀ v : Fin k, ¬ D.Adj v v) → HasIndepOrTransTour (Fin k) D n 3
)) := by
  rintro ⟨c, _, _, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N, hN⟩
  let n : ℕ := max N 2
  have hnN : N ≤ n := le_max_left N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  let k : ℕ := max 3 (Nat.floor ((n : ℝ) ^ (2 - c)))
  have hk : Nat.floor ((n : ℝ) ^ (2 - c)) ≤ k := le_max_right 3 _
  let D : Digraph (Fin k) := { Adj := fun u v => u ≠ v }
  have hloopless : ∀ v : Fin k, ¬ D.Adj v v := fun _ h => h rfl
  rcases hN n hnN k hk D hloopless with ⟨S, hScard, hSind⟩ | ⟨T, hTcard, hTtour, _⟩
  · have h1 : 1 < S.card := by omega
    rcases Finset.one_lt_card.mp h1 with ⟨u, hu, v, hv, huv⟩
    exact (hSind u hu v hv huv).1 huv
  · have h1 : 1 < T.card := by omega
    rcases Finset.one_lt_card.mp h1 with ⟨u, hu, v, hv, huv⟩
    exact ((hTtour u hu v hv huv).mp huv) huv.symm
