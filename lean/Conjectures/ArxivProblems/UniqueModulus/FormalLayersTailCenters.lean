import Conjectures.ArxivProblems.UniqueModulus.FormalExchangeData
import Conjectures.ArxivProblems.UniqueModulus.FormalLayersExchangeProfile

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalLayers.TailCenters
namespace FormalLayers
open Finset FormalExchange
noncomputable section

structure TailCenters {M : ℕ} (A : Finset (ZMod M)) (x : Var → ℝ) : Prop where
  triangle : A.card = 7 → 0 < x .tri → 21 * x .tri ≤ 3 ∧
    ∃ c, (domain A c).card = 5 ∧ (triangles A c).card = 3 ∧
      ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c
  six : (A.card = 10 ∨ A.card = 12) → 0 < H6 A.card x →
    ∃ c, (domain A c).card = 6 ∧
      (∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c) ∧
      (((domain A c).filter (fun b => step c b ∈ domain A c)).card:ℝ) =
        (pairs A.card:ℝ) * singleMatch x 4 ∧ H6 A.card x = 1

end
end FormalLayers
end
