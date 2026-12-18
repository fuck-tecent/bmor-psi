import Conjectures.ArxivProblems.CrossingPower.CharPPlanePrice
import Conjectures.ArxivProblems.CrossingPower.CrossingPowerGeometry

/-!
# Superlinear Lower Bound for Crossing-Power Bilinear Decompositions

Proves `Conjectures.ArxivProblems.CrossingPower` over every field `F` by combining:
1. `CharPPlanePrice`: unconditional planar Euclidean tensor log-price `q` with
   `q.d = dist` over every field `F` (both prime characteristic and characteristic zero).
2. `CrossingPowerGeometry`: 4-site width bound (`width ≤ 16`), crossing diagonal
   exact log-price (`16 * √2 * log₂ n`), horizontal and vertical relay-network
   upper bounds (`≤ 20 * log₂ n + 2 * log₂ (r + s)`), yielding `ε = 8√2 - 11 > 0`
   and `c = 2^(-8) = 1/256`.
-/

theorem Conjectures.ArxivProblems.CrossingPower : (by
  classical
  exact
    ∀ (F : Type) [Field F], ∃ ε c : ℝ, 0  <  ε ∧ 0  <  c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ r s : ℕ, ∀ (a b : Fin r → Fin n → Fin n → F) (u v : Fin s → Fin n → Fin n → F), (∀ i j k l, (if i=l ∧ j=k then (1 : F) else 0) = (∑ t, a t i j * b t k l) + ∑ t, u t i k * v t j l) → c * (n : ℝ)^(1+ε) ≤ (r : ℝ)+s) :=
  CharPTensorPrice.crossing_power_of_plane_price CharPTensorPrice.plane_all_fields
