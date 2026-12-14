import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.WeightedSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/UpperSieveInput.lean
Apache License 2.0.
-/

namespace OAI



namespace JointDickman

open Finset


noncomputable def sieveIntersection {X : Type*} [Fintype X]
    (E : X → Finset ℕ) (w : X → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ x, if D ⊆ E x then w x else 0


noncomputable def sieveRemainder {X : Type*} [Fintype X]
    (E : X → Finset ℕ) (w : X → ℝ) (M : ℝ) (g : ℕ → ℝ)
    (D : Finset ℕ) : ℝ := sieveIntersection E w D - M * ∏ p ∈ D, g p


def SieveDimension (P : Finset ℕ) (g : ℕ → ℝ) (κ A z : ℝ) : Prop :=
  ∀ y v : ℝ, 2 ≤ y → y ≤ v → v ≤ z →
    (∏ p ∈ P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v), (1 - g p)⁻¹) ≤
      (Real.log v / Real.log y) ^ κ * Real.exp (A / Real.log y)

namespace PublishedInputs



def FordUpperSieveInput : Prop :=
  ∀ κ A : ℝ, 0 < κ → 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [Fintype X] (P : Finset ℕ) (E : X → Finset ℕ)
      (w : X → ℝ) (M z : ℝ) (g : ℕ → ℝ),
      2 ≤ z → 0 ≤ M → (∀ x, 0 ≤ w x) →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
      SieveDimension P g κ A z →
      (∑ x, w x * avoidsSelected P (E x)) ≤
        C * M * (∏ p ∈ P, (1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z),
            |sieveRemainder E w M g D|

end PublishedInputs


theorem SieveDimension.mono {P : Finset ℕ} {g h : ℕ → ℝ} {κ A z : ℝ}
    (hd : SieveDimension P g κ A z)
    (hgh : ∀ p ∈ P, h p ≤ g p) (hg : ∀ p ∈ P, g p < 1) :
    SieveDimension P h κ A z := by
  intro y v hy hyv hvz
  apply le_trans _ (hd y v hy hyv hvz)
  apply prod_le_prod₀
  · intro p hp
    have hpg := hg p (mem_filter.mp hp).1
    exact inv_nonneg.mpr (by linarith [hgh p (mem_filter.mp hp).1])
  · intro p hp
    have hpg := hg p (mem_filter.mp hp).1
    exact inv_anti₀ (by linarith) (by linarith [hgh p (mem_filter.mp hp).1])


theorem SieveDimension.subset {P S : Finset ℕ} {g : ℕ → ℝ} {κ A z : ℝ}
    (hd : SieveDimension P g κ A z) (hS : S ⊆ P)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) :
    SieveDimension S g κ A z := by
  intro y v hy hyv hvz
  apply le_trans _ (hd y v hy hyv hvz)
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    exact mem_filter.mpr ⟨hS (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  · intro p hp
    exact inv_nonneg.mpr (by linarith [(hg p (hS (mem_filter.mp hp).1)).2])
  · intro p hp _
    exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hp).1).2])).mpr
      (by linarith [(hg p (mem_filter.mp hp).1).1])

end JointDickman

end OAI
