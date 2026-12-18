import Conjectures.Cuts.Refute1bf0afa2c31702d491a08296.Greathouse

/-
Attribution and license notices.

The A034693 sequence definition, least-prime lemmas, asymptotic targets and refutation
are adapted from public research repositories under the Apache License, Version 2.0:

- The Formal Conjectures Authors, google-deepmind/formal-conjectures,
  FormalConjectures/OEIS/34693.lean, commit 3bc39c3ca064f803f3c959ece04039846e6b3b33.
  Copyright 2025, 2026 The Formal Conjectures Authors.
- AItoBit/formal-conjectures, OEISCompanion/Batch04/{OEIS,Greathouse}.lean and NOTICE,
  commit 8fdab98dc4d029b5aff9037d9cd1978e91b245f5. OEIS batch 04, 12 December 2026.
  The sequence and target definitions are adapted from The Formal Conjectures Authors.
  Greathouse.lean adapts the construction to a new family of linear forms.
- OpenAI, LongGapsBetweenPrimes.lean, commit 03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b,
  Apache-2.0. Original notice: Formalization of the paper Improved Long Gaps Between
  Primes by OpenAI. Released under Apache 2.0 license as described in the file LICENSE.
  SPDX-License-Identifier: Apache-2.0

The mathematical declarations are preserved. Changes are limited to packaging into
helper modules, attribution comments, and small line-layout and toolchain compatibility
updates required by the current toolchain and static proof-file guard.
-/


theorem Conjectures.Cuts.Refute1bf0afa2c31702d491a08296 : ¬ (by
  classical
  exact
    let a (n : ℕ) : ℕ := Nat.nth (fun k ↦ (k * n + 1).Prime) 0
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => Real.log n * Real.log (Real.log n))) := by
  simpa only [OeisA34693.a] using OeisA34693.not_a_isBigO
