import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanFiniteMcdiarmid.JointDickman.Probability.FiniteMcDiarmidDischarge

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FiniteMcDiarmidDischarge.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanFiniteMcdiarmid :
    (by
  classical
  exact
    ∀ (n : ℕ) (A : Type) [Fintype A] [DecidableEq A],
      ∀ (p : Fin n → A → ℝ), (∀ i a, 0 ≤ p i a) →
        (∀ i, Finset.univ.sum (p i) = 1) →
        ∀ (f : (Fin n → A) → ℝ) (c : ℝ), 0 ≤ c →
        (∀ x y, |f x - f y| ≤ c * hammingDist x y) →
        ∀ a : ℝ, 0 < a →
        let mass := fun x : Fin n → A => Finset.univ.prod (fun i => p i (x i))
        let mean := Finset.univ.sum (fun x => mass x * f x)
        (Finset.univ.sum (fun x => if a < f x - mean then mass x else 0)) ≤
          Real.exp (-2 * a ^ 2 / ((n : ℝ) * c ^ 2))) := by
  classical
  intro n A _ _ p hp hmass f c hc hdiff a ha
  have h := OAI.JointDickman.finiteMcDiarmidInput (A := A) n p hp hmass f c hc hdiff a ha
  simp only [OAI.JointDickman.finiteProbability, OAI.JointDickman.finiteExpectation,
    OAI.JointDickman.PublishedInputs.siteProductMass, Fintype.card_fin] at h
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  intro x _
  apply le_of_eq
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
