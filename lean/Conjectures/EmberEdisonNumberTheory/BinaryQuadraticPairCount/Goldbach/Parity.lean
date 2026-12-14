import Conjectures.EmberEdisonNumberTheory.BinaryQuadraticPairCount.Goldbach.ParityTwoAdic
import Conjectures.EmberEdisonNumberTheory.BinaryQuadraticPairCount.Goldbach.ParityJacobi
import Conjectures.EmberEdisonNumberTheory.BinaryQuadraticPairCount.Goldbach.ParityRho

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the goldbach-frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Parity (cached Goldbach.Parity sources).
Adapted for Goldbach Proofs.
-/

namespace EmberEdison.FrontierParity

theorem parity_pair_count_of : parity_pair_count := parity_pair_count_of_jacobi jacobiOdd

theorem parity_two_shapes_of : parity_two_shapes := parity_two_shapes_of_inputs jacobiOdd rhoFormula

theorem parity_two_p_of : parity_two_p := parity_two_p_of_inputs jacobiOdd rhoFormula

theorem parity_two_pq_of : parity_two_pq := parity_two_pq_of_inputs jacobiOdd rhoFormula

theorem parity_tower_of : parity_tower := parity_tower_of_inputs jacobiOdd rhoFormula

end EmberEdison.FrontierParity
