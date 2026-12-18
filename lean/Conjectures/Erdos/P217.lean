import Mathlib
import Conjectures.Erdos.P98

theorem Conjectures.Erdos.P217 : ((
letI := Classical.propDecidable;
let Plane := EuclideanSpace ℝ (Fin 2);
let noThree (S : Finset Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set Plane);
let noFour (S : Finset Plane) : Prop :=
  ∀ T ⊆ S, T.card = 4 → ¬ ∃ c : Plane, ∃ r : ℝ, ∀ p ∈ T, dist p c = r;
let distanceSet (P : Finset Plane) : Finset ℝ := P.offDiag.image (fun q => dist q.1 q.2);
let mult (P : Finset Plane) (d : ℝ) : ℕ :=
  (P.offDiag.filter (fun q => dist q.1 q.2 = d)).card / 2;
let Good (n : ℕ) : Prop :=
  0 < n ∧ ∃ P : Finset Plane, P.card = n ∧ noThree P ∧ noFour P ∧
    (distanceSet P).card = n - 1 ∧ (distanceSet P).image (mult P) = Finset.Icc 1 (n - 1);
∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ¬ Good n
)) := by
  intro Plane noThree noFour distanceSet mult Good
  obtain ⟨threshold, hlower⟩ := Filter.eventually_atTop.mp (Conjectures.Erdos.P98 1)
  refine ⟨threshold, ?_⟩
  intro size hlarge hgood
  obtain ⟨hpos, points, hcard, hthree, hfour, hdist, _⟩ := hgood
  have hbound : (1 : ℝ) * size ≤ ((distanceSet points).card : ℝ) :=
    hlower size hlarge points hcard hthree hfour
  rw [one_mul, hdist] at hbound
  have : size ≤ size - 1 := by exact_mod_cast hbound
  omega
