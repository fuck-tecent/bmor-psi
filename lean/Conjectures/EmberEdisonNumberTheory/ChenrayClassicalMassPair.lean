import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.GRay.MassPair
import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.GRay.LabelMass
import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.Rosser.Weights
import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.SieveFunctions.Riemann
import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.SieveFunctions.Defs
import Mathlib

/-!
Source: Visio-Vanitas/buchstab-switching, feat/chenray-gray, commit ac3ddfb89ad29579bfb398e213a45e9999dfe493, file k2/ChenRay/GRay/MassPair.lean (massPair_classical). The auxiliary modules are the upstream files ChenRay.GRay.MassPair, ChenRay.GRay.LabelMass, ChenRay.Rosser.Weights, ChenRay.SieveFunctions.Riemann and ChenRay.SieveFunctions.Defs at the same commit. Adapted for Goldbach Proofs.
-/

open MeasureTheory intervalIntegral

theorem Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair :
    (∀ (A δ : ℝ) (F f : ℝ → ℝ),
  (∀ s : ℝ, 1 ≤ s → s ≤ 3 → F s = A / s) →
  (∀ s : ℝ, s ≤ 2 → f s = 0) →
  (∀ s : ℝ, 3 ≤ s → s * F s = A + ∫ u in (2 : ℝ)..(s - 1), f u) →
  (∀ s : ℝ, 2 ≤ s → s * f s = ∫ u in (1 : ℝ)..(s - 1), F u) →
  AntitoneOn F (Set.Ici 1) →
  MonotoneOn f (Set.Ici 1) →
  (∀ s : ℝ, 3 ≤ s → 1 ≤ F s) →
  (∀ s : ℝ, 2 ≤ s → f s ≤ 1) →
  3 ≤ A → 0 < δ → δ ≤ 1 / 2 →
  let Fu := fun v : ℝ => if v ≤ 3 then A / v else F v
  let fl := fun v : ℝ => if v < 2 then -(A / (1 - δ)) * (2 - v) / v else f v
  0 ≤ A / (1 - δ) * δ / (2 - δ) ∧ δ < 1 ∧
  (∀ a b, 0 < a → a ≤ b → b ≤ 3 → b * Fu b ≤ a * Fu a) ∧
  (∀ a b, 0 < a → a ≤ b → 3 < b → b * Fu b - a * Fu a ≤ (b - a) * fl (b - 1)) ∧
  (∀ a b, 2 - δ < a → a ≤ b → (b - a) * Fu (b - 1) ≤ b * fl b - a * fl a) ∧
  (∀ v, 0 < v → 1 ≤ Fu v) ∧
  (∀ v, 2 - δ < v → fl v ≤ 1) ∧
  (∀ u v, 0 < u → u ≤ v → Fu v ≤ Fu u) ∧
  (∀ u v, 2 - δ < u → u ≤ v → fl u ≤ fl v) ∧
  (∀ v, 2 - δ < v → -(A / (1 - δ) * δ / (2 - δ)) ≤ fl v)) := by
  intro A δ F f hF1 hF2 hF3 hF4 hF5 hF6 hB1 hB2 hA hδ0 hδ
  intro Fu fl
  have hP : ChenrayClassicalMassPair.ChenRay.GRay.MassPair δ (A / (1 - δ) * δ / (2 - δ))
      (ChenrayClassicalMassPair.ChenRay.GRay.Fcl A F)
      (ChenrayClassicalMassPair.ChenRay.GRay.fcl A δ f) :=
    ChenrayClassicalMassPair.ChenRay.GRay.massPair_classical
      ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ ⟨hB1, hB2⟩ hA hδ0 hδ
  exact ⟨hP.eps_nonneg, hP.delta_lt, hP.G_low, hP.G_le, hP.H_ge, hP.one_le, hP.le_one,
    hP.anti, hP.mono, hP.fl_ge⟩
