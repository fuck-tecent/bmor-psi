import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope :
    (∀ (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) {a b wLo wHi α r E w : ℝ} (hwLo :
    0 < wLo) (hwHi : 0 < wHi) (hlo8 : 8 ≤ a - wLo) (hab : a ≤ b) (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 /
    2) (hr : 0 ≤ r) (hE : 1 ≤ E) (hw : 0 < w) (bins : List (ℝ × ℝ × ℝ × ℝ)) (hbins_valid : ∀ b4 ∈
    bins, 0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧ (((α ^ 2 + ((b4.2.1 - b4.1) / 2) ^ 2) / (2 * α) ≤ (b4.2.2.1) ∧
        Real.log (1 + ((b4.1 + b4.2.1) / 2) / 4) ≤ (b4.2.2.2)) ∨ ∃ E : ℝ, 0 < E ∧ 0 < (314 / 100 :
        ℝ) - α / E - α / ((b4.2.1 - b4.1) + E) ∧ ((b4.2.1 - b4.1) + 2 * E) / (2 * ((314 / 100 : ℝ) -
          α / E - α / ((b4.2.1 - b4.1) + E))) ≤ (b4.2.2.1) ∧ Real.log (1 + (((b4.1 + b4.2.1) / 2) +
          (b4.2.1 - b4.1) / 2 + E) / 4) ≤ (b4.2.2.2))) (hbins_cover : ∀ ξ : ℝ, r < ξ → ξ < E + w →
    ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1) {N : ℕ} (hN_pos : 0 < N) {B : ℝ} (hNB : Real.log (N : ℝ) ≤
    B) {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (t :
    ℝ), let lo := a - wLo; let hi := b + wHi; let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 /
    hi) / wHi; let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) + hi *
  (1 / b ^ 2 - 1 / hi ^ 2) / wHi; let second := jumps + variation; let factor := (α ^ 2 + (w / 2) ^
    2) / (2 * α); let tailScale := (2 * factor / w) * second; let A := (Real.log (b / a) + ((b +
        wHi) / wHi) * Real.log ((b + wHi) / b) - ((a - wLo) / wLo) * Real.log (a / (a - wLo))) *
  ((α ^ 2 + r ^ 2) / (2 * α)) + (bins.map fun b4 => (2 * b4.2.2.1) * (let zero := (Real.log (b /
          a) + ((b + wHi) / wHi) * Real.log ((b + wHi) / b) - ((a - wLo) / wLo) * Real.log (a / (
            a - wLo))); if (b4.1) ≤ 0 then zero else let lo := a - wLo; let hi := b + wHi; let first :=
      (2 / a) / (b4.1); let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi; let variation :=
      lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) + hi * (1 / b ^ 2 - 1 / hi ^
        2) / wHi; let second := (jumps + variation) / (b4.1) ^ 2; let pieces := (min (1 / a) ((2 /
            (wLo * lo)) / (b4.1)) + min (1 / b) ((2 * hi / (wHi * b ^ 2)) / (b4.1)) + min (1 / a -
          1 / b) ((2 / a ^ 2) / (b4.1))) / (b4.1); min (min zero (min first second)) pieces)).sum +
  tailScale / E; let B₀ := (bins.map fun b4 => (2 * b4.2.2.1) * (let zero := (Real.log (b / a) +
        ((b + wHi) / wHi) * Real.log ((b + wHi) / b) - ((a - wLo) / wLo) * Real.log (a / (a - wLo)));
      if ( b4.1) ≤ 0 then zero else let lo := a - wLo; let hi := b + wHi; let first := (2 / a) /
      (b4.1); let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi; let variation := lo *
      (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) + hi * (1 / b ^ 2 - 1 / hi ^ 2) /
      wHi; let second := (jumps + variation) / (b4.1) ^ 2; let pieces := (min (1 / a) ((2 / (wLo *
              lo)) / (b4.1)) + min (1 / b) ((2 * hi / (wHi * b ^ 2)) / (b4.1)) + min (1 / a - 1 /
          b) ((2 / a ^ 2) / (b4.1))) / (b4.1); min (min zero (min first second)) pieces) * b4.2.2.2).sum +
  tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)); let trivial := (Real.log (b / a) +
    ((b + wHi) / wHi) * Real.log ((b + wHi) / b) - ((a - wLo) / wLo) * Real.log (a / (a - wLo))) *
  (Real.exp (-lo / 2) / (1 - Real.exp (-2 * lo))); let powers := (1 / 2 : ℝ) * (Finset.sum ((Finset.Icc 2 (
          Nat.floor ( Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p :
          ℝ))) (fun p => ((1 : ℝ) / (p : ℝ)))) + ((Finset.sum (Finset.Icc (3 : ℕ) 24) (fun k => (
          let half : ℝ := (k : ℝ) / 2; let start : ℝ := max (lo / (k : ℝ)) (Real.log 2); (Real.exp (
              -half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ)))) + (1 + 2 /
      ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / (25 * (1 - Real.exp (-Real.log 2 /
          2)))); let omitPerLog := Real.exp (-lo / 2) / lo; let gAlpha := (max 0 (2 * (tsum (fun n :
          ℕ => (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + α)))) + 1 / (3 * (1 / 2 + α) ^
        2) - Real.log (628 / 100))); ‖(Finset.sum ( (Finset.Icc 2 (Nat.floor (Real.exp (b + wHi)))).filter (
        fun p => p.Prime ∧ ¬ p ∣ N)) (fun p => (((((1 - (if 0 < wLo then min 1 (max 0 (((a - wLo) +
                        wLo - (Real.log (p : ℝ))) / wLo)) else if ( Real.log (p : ℝ)) ≤ (a - wLo) then 1 else 0)) *
              (if 0 < wHi then min 1 (max 0 ( (b + wHi - (Real.log (p : ℝ))) / wHi)) else if (Real.log (
                    p : ℝ)) ≤ b then 1 else 0)) : ℝ) : ℂ) * ψ (p : ZMod f) * (p : ℂ) ^ (-((1 / 2 :
              ℂ) + (t : ℂ) * Complex.I)))))‖ ≤ (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
  (A + omitPerLog) * Real.log (f : ℝ) + A * Real.log ( 4 + |t|)) := by
  intro hGRH a b wLo wHi α r E w hwLo hwHi hlo8 hab hα1 hα2 hr hE hw bins hbins_valid hbins_cover N hN_pos B hNB f inst ψ hprim hψ t
  exact BuchstabSwitchingK2.FiniteSlabs.trapezoid_primeSum_envelope_of_binPartition
    hGRH hwLo hwHi hlo8 hab hα1 hα2 hr hE hw bins hbins_valid hbins_cover hN_pos hNB ψ hprim hψ t
