import Conjectures.Erdos.P364.Completed
import Conjectures.Erdos.P364.Residual
import Conjectures.Erdos.P364.Verified

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW bound and check the finite search.
-/

open BealWork.Packed BealWork.Sieve

theorem Conjectures.Erdos.P364 : (
letI := Classical.propDecidable;
open Nat in
let Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^2 ∣ n;
¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)
) := by
  exact viaTable verified (Screened.join (Screened.join swath1536 swath2048)
    (Screened.join swath3072 swath4096))
