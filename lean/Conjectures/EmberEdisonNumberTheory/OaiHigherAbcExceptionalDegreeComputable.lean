import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcExceptionalDegreeComputable.Unbounded_LinearForms_JetCount_Degree

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiHigherAbcExceptionalDegreeComputable :
    (∀ n b : ℕ,
      Computable (fun E : ℕ =>
        let c := (2 * 3^5)^n * 2 + 1
        let k := 10 * E
        let d := (E + 1) * (n * (k + 2)) + 1
        let q := b * (n * (E + 1)^n + 1) * d^n
        let m := 3^(20 + 4*k*((2*q+1)*c))
        let a := n * (k + 2) * (2 * (E + (m + 1)) + m^3)
        let J := fun s : ℕ => (s + 1) * s
        let R := fun s : ℕ => 2 * (n + 1) * J^[n] s
        R^[m] a)) := by
  intro n b
  exact Primrec.to_comp (OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.primrec_exceptionalDegree (X := ℕ)
    (Primrec.const n) (Primrec.const b) Primrec.id)
