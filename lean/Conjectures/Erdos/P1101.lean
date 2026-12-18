import Mathlib
import Conjectures.Erdos.P1101.Part1CodingAndSum
import Conjectures.Erdos.P1101.GeoControl
import Conjectures.Erdos.P1101.Part2Main

theorem Conjectures.Erdos.P1101 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let good (u : ℕ → ℕ) := 1 < u 0 ∧ StrictMono u ∧
  (∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) ∧ Summable (fun i => (1 : ℝ)/u i) ∧
  let a := Nat.nth (fun m : ℕ => 0 < m ∧ ∀ i, ¬ u i ∣ m);
  let t (x : ℕ) := sSup {k : ℕ | (∏ i ∈ Finset.range k, u i) ≤ x};
  ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ j : ℕ, a j < x →
    (a (j+1) : ℝ) - a j < (1+ε) * t x * (∏' i : ℕ, (1 - (1 : ℝ)/u i))⁻¹;
(¬ ∃ u : ℕ → ℕ, good u ∧ ∃ d : ℕ, ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ C*(n : ℝ)^d) ∧
(∃ u : ℕ → ℕ, good u ∧ Tendsto (fun n : ℕ => Real.log (u n)/n) atTop (𝓝 0))
)) := by
  exact ⟨Conjectures.Erdos.P1101.no_polynomial_good Conjectures.Erdos.P1101.geo_control,
    Conjectures.Erdos.P1101.part2_exists_subexp_good⟩
