import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiFiniteRoughSieve.TwoPointCorrelations.FiniteRoughSieve

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiFiniteRoughSieve :
    (by
  classical
  exact
    let prob := fun (α : Type) [Fintype α] (Q : α → Prop) =>
      ∑ x : α, (1 / (Fintype.card α : ℝ)) * (if Q x then 1 else 0)
    ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (s : ι → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (N : ℕ) [NeZero N] (r : ℕ) (Y : ℝ), 0 ≤ Y → (∀ i, (s i : ℝ) ≤ Y) →
        let layer := fun (q : ι → ℝ) (j : ℕ) =>
          ∑ S ∈ (Finset.univ : Finset ι).powersetCard j, ∏ i ∈ S, q i
        (∀ (A : ℕ) (E : ∀ i, ZMod (s i) → Prop),
          let q := fun i => ∑ x : ZMod (s i), (1 / (s i : ℝ)) * (if E i x then 1 else 0)
          prob (Fin N) (fun j => ∀ i, ¬ E i ((A + j.val : ℕ) : ZMod (s i))) ≤
            (∏ i, (1 - q i)) + layer q (2 * r + 1) +
              1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r)) ∧
        (∀ (A : ℕ × ℕ × ℕ) (E : ∀ i, ZMod (s i) × ZMod (s i) × ZMod (s i) → Prop),
          let q := fun i => ∑ x : ZMod (s i) × ZMod (s i) × ZMod (s i),
            (1 / (s i : ℝ) * (1 / (s i : ℝ) * (1 / (s i : ℝ)))) * (if E i x then 1 else 0)
          prob (Fin N × Fin N × Fin N) (fun j => ∀ i, ¬ E i
            (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
              ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i)))) ≤
            (∏ i, (1 - q i)) + layer q (2 * r + 1) +
              3 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r))) := by
  intro prob ι _ _ s _ hcop N _ r Y hY hs layer
  have avoidsUniv {α : Type} (F : ι → α → Prop) :
      OAI.TwoPointCorrelations.avoidsEvents Finset.univ F = (fun x => ∀ i, ¬ F i x) := by
    funext x
    apply propext
    exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩
  have probabilityAvoids {α : Type} [Fintype α] [Nonempty α] (F : ι → α → Prop) :
      (OAI.TwoPointCorrelations.uniformFiniteLaw α).probability (OAI.TwoPointCorrelations.avoidsEvents Finset.univ F) =
        prob α (fun x => ∀ i, ¬ F i x) := by
    rw [avoidsUniv F]
    rfl
  constructor <;> intro A E
  · have h := OAI.TwoPointCorrelations.finite_interval_sieve s hcop A N E r Y hY hs
    rw [probabilityAvoids] at h
    simpa only [prob, layer, OAI.TwoPointCorrelations.FiniteLaw.probability, OAI.TwoPointCorrelations.FiniteLaw.average,
      OAI.TwoPointCorrelations.uniformFiniteLaw, OAI.TwoPointCorrelations.uniformZModLaw, OAI.TwoPointCorrelations.uniformResidueCubeLaw,
      OAI.TwoPointCorrelations.FiniteLaw.product, OAI.TwoPointCorrelations.elementarySymmetric] using h
  · have h := OAI.TwoPointCorrelations.finite_cube_sieve s hcop A N E r Y hY hs
    rw [probabilityAvoids] at h
    simpa only [prob, layer, OAI.TwoPointCorrelations.FiniteLaw.probability, OAI.TwoPointCorrelations.FiniteLaw.average,
      OAI.TwoPointCorrelations.uniformFiniteLaw, OAI.TwoPointCorrelations.uniformZModLaw, OAI.TwoPointCorrelations.uniformResidueCubeLaw,
      OAI.TwoPointCorrelations.FiniteLaw.product, OAI.TwoPointCorrelations.elementarySymmetric] using h
