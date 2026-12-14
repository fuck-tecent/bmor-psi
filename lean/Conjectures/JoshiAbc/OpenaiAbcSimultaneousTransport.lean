import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.JoshiAbc.OpenaiAbcSimultaneousTransport.Fold.SimultaneousTransport

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/SimultaneousTransport.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.JoshiAbc.OpenaiAbcSimultaneousTransport : (by
  classical
  exact ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (OAI.NumberTheory.ABC.Decoder.G p.s ℤ))
      (y : p.Label → Fin p.σ.n → ℤ), P.Strong p.σ.a p.q →
    (∀ j, |(y none j : ℝ)| ≤ Real.exp (3 * p.H / p.k)) →
    (∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ Real.exp (p.X ^ 6)) →
    (∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) →
    ∃ (start hub : ℝ) (D : Type) (fin : Fintype D), letI := fin
      Nonempty D ∧ Real.log (Fintype.card D) ≤ p.H ^ 3 ∧
      Real.log (Fintype.card (OAI.NumberTheory.ABC.Transport.Box p.s start)) ≤ p.σ.B ∧
      Real.log (Fintype.card (OAI.NumberTheory.ABC.Transport.Box p.s hub)) ≤ p.σ.cmask * p.σ.B ∧
      ∃ (minus : D → OAI.NumberTheory.ABC.Transport.Box p.s start) (plus : D → OAI.NumberTheory.ABC.Transport.Box p.s hub),
        OAI.NumberTheory.ABC.Transport.EvenFibers minus ∧ OAI.NumberTheory.ABC.Transport.EvenFibers plus ∧
        ∃ (via : Matrix D D ℤ) (leg : p.Label → Fin p.σ.n → Matrix D D ℤ),
          (∀ i, OAI.NumberTheory.ABC.Transport.Good P (fun x => (minus x).val) (fun x => (plus x).val)
              via (p.σ.zeta * p.height i / (8 * p.σ.n)) (Real.exp (-p.σ.lam * p.σ.B))) ∧
          (∀ i j, OAI.NumberTheory.ABC.Transport.Good P (fun x => (plus x).val)
              (fun x => (plus x).val * OAI.NumberTheory.ABC.Decoder.central p.s (y i j))
              (leg i j) (p.σ.zeta * p.height i / (8 * p.σ.n)) (Real.exp (-p.σ.kappa * p.σ.B))) ∧
          (∀ (ℓ : p.primes) j, OAI.NumberTheory.ABC.Transport.red ℓ (leg (some ℓ) j) =
              OAI.NumberTheory.ABC.Transport.red ℓ (leg none j))) := by
  intro p P y strong hy small cong
  obtain ⟨n⟩ := OAI.NumberTheory.ABC.Effective.Fold.simultaneous_transport p P y strong hy small cong
  exact ⟨n.start, n.hub, n.D, n.fin, n.nonempty, n.size, n.size_minus, n.size_plus,
    n.minus, n.plus, n.minus_even, n.plus_even, n.via, n.leg, n.via_good, n.leg_good, n.leg_cong⟩
