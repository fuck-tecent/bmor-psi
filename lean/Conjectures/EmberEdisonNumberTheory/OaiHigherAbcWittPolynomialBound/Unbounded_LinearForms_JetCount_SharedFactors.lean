import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Mathlib.Computability.Partrec
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

section
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]

 
def pull (m : Matrix α α (W p s R)) :
    WP α s R →ₐ[R] WP α s R :=
  waeval <| (m.map (W.map C)).mulVec wx

 




structure IsTarget [DecidableEq α] [NeZero s] (E : ℕ)
    (M : β → (Matrix α α (W p s R))ˣ) (ρ D : ℝ)
    (f : WP α s R) : Prop where
  deg : Deg (wt p) D f
  order (b : β) (r : α → ℕ) (hr : ∀ j, r j ≤ E)
    {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial σ R))
    (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G))
    (hΔ : ∀ j, WLow w (E + s) (Δ j)) :
    let t : ℝ := ↑(∑ j, r j)
    Low w (((t - 1) / Fintype.card α - t / E + (E + s) * ρ) * D)
      (waeval (fun j => G ^ r j * Y j + Δ j) (pull (M b).val f))

end

open Filter

 

def Avoids {s p : ℕ} [NeZero s] [Fact p.Prime] {α β : Type}
    [Fintype α] [DecidableEq α] (E T₀ : ℕ)
    (M : β → (Matrix α α (W p s (ZMod p)))ˣ) (ρ : ℝ)
    (P : MvPolynomial α (ZMod p)) : Prop :=
  ∀ x : α → W p s (ZMod p), eval (W.base ∘ x) P ≠ 0 →
    ∀ T : ℕ, T₀ ∣ T →
      ∃ f, IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f ∧ waeval x f ≠ 0

 
def WittPolynomialBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Nontrivial α] [Fintype β],
    let d := deg (Fintype.card α) (Fintype.card β)
    Computable d ∧ ∀ E : ℕ, 10 * Fintype.card α ≤ E →
      ∃ s T₀ : ℕ, ∃ ρ : ℝ,
        10 ^ 6 ≤ s ∧ 0 < T₀ ∧ 0 < ρ ∧ ρ ≤ 1 / (10 * E) ∧
          ∀ [NeZero s], ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
          (M : β → (Matrix α α (W p s (ZMod p)))ˣ),
            ∃ P : MvPolynomial α (ZMod p),
              P ≠ 0 ∧ P.IsHomogeneous (d E) ∧ Avoids E T₀ M ρ P

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
