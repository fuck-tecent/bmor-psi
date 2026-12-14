import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part092
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Transfer

/-
Adapted for the field of discriminant 44 from the Apache-2.0 proof
AntZsqrt3HinzTotallyPositiveChenV2 by hengbote, 3b82b896a, Goldbach-Proofs.
The names of internal namespaces have been kept for cross references.
This version uses a piecewise Euclidean division argument, new estimates
for representatives and lattice points, and the character modulo 44.
CosetA and CosetB use the analytic estimates of CosetLograngeAp.

The arithmetic uses the basis 1, 3 + √11. The unit 10 + 3√11 preserves both signs.
Quotient boxes use a reflected second coordinate when the chosen generator
has negative norm. The final factorization only requires primality of the
two factors of a totally positive semiprime.

Adapted from Zsqrt2ChenTypeV2 and the following sources in Conjectures.Goldbach.
AntQgold5HinzObstructionFreeChen by aesisverystrong, 614d6d9b1
AntZsqrt3RademacherMitsuiTernary by jiazhenz026, b14ada532
AntQgold5RademacherMitsuiObstructionFreeTernary by zc635, af7eef370

Sources and notices for the bundled formalization.

The quadratic weighted sieve follows J. G. Hinz, Acta Arith. 58 (1991),
335–361, DOI 10.4064/aa-58-4-335-361; M. D. Coleman, Acta Arith. 65 (1993),
53–83, DOI 10.4064/aa-65-1-53-83; and H. Iwaniec, Acta Arith. 36 (1980),
171–202, DOI 10.4064/aa-36-2-171-202.

The additive large sieve adapts GaussianLargeSieve from
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/95a6ef5d87b420703b407e3c310f3bd72eee5d81
to the golden quadratic order.
The Dedekind zeta auxiliaries are adapted from
https://github.com/LeanPool/lean-pool/tree/68aa6ee63d20ad76bcc15f595adfc72949991f06
with adaptations for the pinned toolchain and Mathlib and the submission file layout.
Copyright (c) 2026 The FLT Project. All rights reserved.
Copyright (c) 2026 Imperial College London. All rights reserved.
The adapted upstream sources are licensed under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem : (by
  classical
  exact ∃ N₀ : ℕ, ∀ z : Zsqrtd 11,
    0 < z.re → 0 < z.norm → Even (z.re + z.im) → (N₀ : ℤ) ≤ z.norm →
    ∃ p q : Zsqrtd 11,
      Prime p ∧ 0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧ p + q = z ∧
      (Prime q ∨ ∃ π₁ π₂ : Zsqrtd 11, Prime π₁ ∧ Prime π₂ ∧ q = π₁ * π₂)) := by
  obtain ⟨N, hN⟩ := Zsqrt3Chen.transfer Zsqrt3Chen.HinzWeightedFinalBridge.hinz_verified
  refine ⟨N, ?_⟩
  intro z hz hn he hlarge
  obtain ⟨p, q, hp, hpr, hpn, hqr, hqn, hq, heq⟩ := hN z hz hn (Int.even_iff.mp he) hlarge
  exact ⟨p, q, hp, hpr, hpn, hqr, hqn, heq, hq⟩
