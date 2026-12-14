import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Criterion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcPriceObstruction.Price.Obstruction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldAssembly.Assembly

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Assembly.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldAssembly : (by
  classical
  exact
    (∀ (p : OAI.NumberTheory.ABC.Effective.Params) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (OAI.NumberTheory.ABC.Decoder.G p.s ℤ))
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
                OAI.NumberTheory.ABC.Transport.red ℓ (leg none j))) →
    OAI.NumberTheory.ABC.Effective.Price.Obstruction → OAI.NumberTheory.ABC.Effective.Criterion) := by
  classical
  intro folded hp
  refine OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport ?_ hp
  intro p P y strong hy small cong
  obtain ⟨start, hub, D, fin, nonempty, size, sizeMinus, sizePlus, minus, plus,
    hm, hplus, via, leg, hvia, hleg, hcong⟩ := folded p P y strong hy small cong
  exact ⟨{
    start := start
    hub := hub
    D := D
    fin := fin
    dec := Classical.decEq D
    nonempty := nonempty
    size := size
    size_minus := sizeMinus
    size_plus := sizePlus
    minus := minus
    plus := plus
    minus_even := hm
    plus_even := hplus
    via := via
    leg := leg
    via_good := hvia
    leg_good := hleg
    leg_cong := hcong }⟩
