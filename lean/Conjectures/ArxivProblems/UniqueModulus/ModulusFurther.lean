import Conjectures.ArxivProblems.UniqueModulus.Research

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- ModulusFurther
namespace Research.Modulus
open Finset

def binaryCoins (r N : ℕ) : Finset (ZMod N) :=
  (range r).image (fun i => (2 : ZMod N) ^ i)

end Research.Modulus
end
