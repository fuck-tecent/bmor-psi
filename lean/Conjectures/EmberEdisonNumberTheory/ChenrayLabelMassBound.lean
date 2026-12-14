import Conjectures.EmberEdisonNumberTheory.ChenrayLabelMassBound.ChenRay.GRay.LabelMassModel
import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.GRay.LabelMass
import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.Rosser.Weights
import Mathlib

/-!
Source: Visio-Vanitas/buchstab-switching, feat/chenray-gray, commit ac3ddfb89ad29579bfb398e213a45e9999dfe493, file k2/ChenRay/GRay/LabelMass.lean (mass_bound). The auxiliary modules are the upstream files ChenRay.GRay.LabelMass and ChenRay.Rosser.Weights at the same commit plus an adapter module that restates mass_bound with a statement using Mathlib declarations only. Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.ChenrayLabelMassBound :
    (∀ (δ ε η Z : ℝ) (Fu fl : ℝ → ℝ),
  0 ≤ ε → δ < 1 →
  (∀ a b, 0 < a → a ≤ b → b ≤ 3 → b * Fu b ≤ a * Fu a) →
  (∀ a b, 0 < a → a ≤ b → 3 < b → b * Fu b - a * Fu a ≤ (b - a) * fl (b - 1)) →
  (∀ a b, 2 - δ < a → a ≤ b → (b - a) * Fu (b - 1) ≤ b * fl b - a * fl a) →
  (∀ v, 0 < v → 1 ≤ Fu v) →
  (∀ v, 2 - δ < v → fl v ≤ 1) →
  (∀ u v, 0 < u → u ≤ v → Fu v ≤ Fu u) →
  (∀ u v, 2 - δ < u → u ≤ v → fl u ≤ fl v) →
  (∀ v, 2 - δ < v → -ε ≤ fl v) →
  0 < Z → ε ≤ η →
  ∀ (et E : ℝ) (L : List (List (ℕ × ℝ))),
    (∀ (P : ℝ → ℝ → List (List (ℕ × ℝ)) → Prop),
      (∀ (et' E' : ℝ), 0 < et' → 0 ≤ E' → P et' E' []) →
      (∀ (et' E' e' E'' : ℝ) (ss : List (ℕ × ℝ × ℝ)) (L' : List (List (ℕ × ℝ))),
        P e' E'' L' → 0 < e' → e' < et' → 1 ≤ Z * e' * δ →
        (∀ (Q : ℝ → ℝ → List (ℕ × ℝ × ℝ) → Prop),
          (∀ l, Q l l []) →
          (∀ (l e'' : ℝ) (s : ℕ × ℝ × ℝ) (ss' : List (ℕ × ℝ × ℝ)),
            Q s.2.2 e'' ss' → s.2.1 = l → s.2.1 ≤ s.2.2 → Q l e'' (s :: ss')) →
          Q e' et' ss) →
        (∀ s ∈ ss, ((s.1 : ℕ) : ℝ) ≤ Z * s.2.1 ∧ Z * e' - 1 < ((s.1 : ℕ) : ℝ)) →
        (2 - e' / et') * E'' + (1 - e' / et') * η ≤ e' / et' * E' →
        P et' E' (ss.map (fun s => (s.1, e' * (1 / s.2.1 - 1 / s.2.2))) :: L')) →
      (∀ (et' E' e' E'' : ℝ) (L' : List (List (ℕ × ℝ))),
        P e' E'' L' → e' ≤ et' → E'' ≤ E' → P et' E' L') →
      P et E L) →
    ∀ (Wt Wf : ℤ → List (List (ℕ × ℝ)) → ℝ) (Vv : List (List (ℕ × ℝ)) → ℝ),
      (∀ k, Wt k [] = 1) → (∀ k, Wf k [] = 1) →
      (∀ (k : ℤ) (x : List (ℕ × ℝ)) (L' : List (List (ℕ × ℝ))),
        Wt k (x :: L') = Wt k L' -
          (x.map (fun p => if 3 * (p.1 : ℤ) < k then p.2 * Wf (k - p.1) L' else 0)).sum) →
      (∀ (k : ℤ) (x : List (ℕ × ℝ)) (L' : List (List (ℕ × ℝ))),
        Wf k (x :: L') = Wf k L' - (x.map (fun p => p.2 * Wt (k - p.1) L')).sum) →
      Vv [] = 1 →
      (∀ (x : List (ℕ × ℝ)) (L' : List (List (ℕ × ℝ))),
        Vv (x :: L') = (1 - (x.map Prod.snd).sum) * Vv L') →
      0 ≤ Vv L ∧ 0 ≤ E ∧ ∀ k : ℤ,
        (0 < k → Wt k L ≤ Vv L * (Fu ((k : ℝ) / (Z * et)) + E)) ∧
        (2 - δ < (k : ℝ) / (Z * et) → Vv L * (fl ((k : ℝ) / (Z * et)) - E) ≤ Wf k L)) := by
  exact ChenrayLabelMassBound.ChenRay.GRay.Model.mass_bound_model
