import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Compatible_Vojta_Geometry_ArithmeticJacobian_MarkedPrimes
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.Algebra.Ring.Action.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter

 

def tests {G I K : Type} [Sub K] (x : G → I → K) :
    G × I ⊕ G × G × I → K
  | .inl (g, j) => x g j
  | .inr (g, h, j) => x g j - x h j

variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]

structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  G : Type
  [group : Group G]
  [fin : Fintype G]
  emb : G → ∀ i, F i →+* N i
  r : ι → ℕ
  r_pos (i) : 0 < r i
  marks (i) : Marks (r i) (tests (fun g j => emb g i (eval (x j) i)))
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  rat (z : L) : ∃ q : ι → ℚ, Ultrafield.mk (fun i => (q i : N i)) = φ (algebraMap L E z)
  t : L
  marker : Ultrafield.mk (fun i => (r i : N i)) = φ (algebraMap L E t)

namespace Witness
variable {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ}
  {I : Type} {x : I → K}
instance fieldNInstance (W : Witness u eval H x) : ∀ i, Field (W.N i) := W.fieldN
instance nfNInstance (W : Witness u eval H x) : ∀ i, NumberField (W.N i) := W.nfN
instance groupInstance (W : Witness u eval H x) : Group W.G := W.group
instance finInstance (W : Witness u eval H x) : Fintype W.G := W.fin
instance fieldEInstance (W : Witness u eval H x) : Field W.E := W.fieldE
instance charEInstance (W : Witness u eval H x) : CharZero W.E := W.charE
instance fgEInstance (W : Witness u eval H x) : Algebra.EssFiniteType ℚ W.E := W.fgE
instance actInstance (W : Witness u eval H x) : MulSemiringAction W.G W.E := W.act
instance fieldLInstance (W : Witness u eval H x) : Field W.L := W.fieldL
instance charLInstance (W : Witness u eval H x) : CharZero W.L := W.charL
instance algInstance (W : Witness u eval H x) : Algebra W.L W.E := W.alg
instance finiteInstance (W : Witness u eval H x) : FiniteDimensional W.L W.E := W.finite

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
