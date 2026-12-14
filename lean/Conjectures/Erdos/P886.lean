import Conjectures.Erdos.P886.Part052

/-
Erdős 886. A uniform bound on the number of divisors immediately above the square root.

Peilin Liu, Divisors in intervals of small relative length, December 2026.
Proof and formalization of the application by Peilin Liu with OpenAI Codex.
Source, credits and Apache License, Version 2.0
https://github.com/peilinliu66-dev/jsp-000737-lean/tree/169e1368586f65b0a468dc5e55f40328df5132d7
https://github.com/peilinliu66-dev/jsp-000737-lean/blob/169e1368586f65b0a468dc5e55f40328df5132d7/LICENSE
https://github.com/peilinliu66-dev/number-theory-notes/blob/dce003841dc79c101c60f68a4664398a731421d0/JSP-000737.md

Joint radical theorem and arithmetic foundations by OpenAI.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Part of the arithmetic dependencies uses the 4.36.0 port at
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/4c30c74f242f249bc362662202547678ec81e5d3/lean/Conjectures/Goldbach/OaiDec12B01AbcVariantsLtConstantMul

Copyright 2026 The Formal Conjectures Authors for the formulation.
https://github.com/google-deepmind/formal-conjectures/tree/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjectures/ErdosProblems
Licensed under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS basis, without warranties or conditions of any kind.

Changes in this version include a self-contained regrouping of the proof,
adaptation to 4.36.0, explicit instances, replacing abbreviations
and extensions with ordinary terms and proofs, and applying the
closed multiplicative interval estimate to the exact frozen open interval.
-/

open Nat Filter

theorem Conjectures.Erdos.P886 :
(
open Nat Filter in
let Erdos886Divisors (n : ℕ) (ε : ℝ) (C : ℝ) : Finset ℕ :=
  (divisors n).filter (fun d =>
    (n : ℝ) ^ (1/2 : ℝ) < d ∧ (d : ℝ) < (n : ℝ) ^ (1/2 : ℝ) + C * (n : ℝ) ^ (1/2 - ε));
∀ ε > 0, ∃ K : ℕ, ∀ᶠ n in atTop, (Erdos886Divisors n ε 1).card ≤ K
) := by
  intro Erdos886Divisors ε hε
  obtain ⟨K, hK⟩ := ShortDivisors.short_interval ε hε
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by positivity
  apply hK n hn' ((n : ℝ) ^ (1/2 : ℝ)) (by positivity)
  intro d hd
  obtain ⟨hdiv, hlo, hhi⟩ := Finset.mem_filter.mp hd
  refine ⟨(Nat.mem_divisors.mp hdiv).1, hlo.le, hhi.le.trans ?_⟩
  rw [one_mul, sub_eq_add_neg, Real.rpow_add hnR, mul_add, mul_one]
