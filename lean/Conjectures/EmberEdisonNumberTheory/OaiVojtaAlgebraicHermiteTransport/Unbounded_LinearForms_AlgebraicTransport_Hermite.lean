import Conjectures.EmberEdisonNumberTheory.OaiVojtaAlgebraicHermiteTransport.Unbounded_LinearForms_AlgebraicTransport_Basic
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalMaskShape.Unbounded_LinearForms_HorizontalPacket_Transport

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder HorizontalPacket

 
def nodes (σ : ℝ) (D : ℕ) : ℕ := ⌈2 * D / σ ^ 2⌉₊

 
def copies (σ : ℝ) (q : ℕ) : ℕ := ⌊σ * q⌋₊

 
def InterpolationBound : Prop :=
  ∀ {d s : ℕ} [NeZero s] (S : Shape d s) {a σ : ℝ}, 2 ≤ d → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (d : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K]
        {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        {D : ℕ} {g : G d (Polynomial R)},
        Horizontal S g D →
        ∀ (t : R) (H : ℝ), 0 ≤ H →
          (∃ x y : 𝓞 K, y ≠ 0 ∧
            algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x ∧
            ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
          let m := nodes σ D
          let ν := copies σ q
          Ride K P (fun j : Fin m × Fin ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
            (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
            (10 * m * ν * (Real.log (2 + m) + H))
            (10 * (d : ℝ)^3 * σ / a)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
