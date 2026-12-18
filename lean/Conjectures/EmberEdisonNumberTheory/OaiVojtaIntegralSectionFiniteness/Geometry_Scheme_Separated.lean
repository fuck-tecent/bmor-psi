import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geo_Point_Basic
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
open CategoryTheory
open AlgebraicGeometry hiding IsReduced

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

lemma sep_of_sep (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from f]
  infer_instance


lemma dominant_Sp (f : A →+* B) (hf : Function.Injective f) : IsDominant (Sp.map f) := by
  constructor
  change DenseRange (PrimeSpectrum.comap f)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

lemma pt_unique [X.IsSeparated] [IsReduced A] {x y : X.pt A}
    (f : A →+* B) (hf : Function.Injective f) (h : x.map f = y.map f) :
    x = y :=
  have := dominant_Sp f hf
  Scheme.pt.ext (ext_of_isDominant (Sp.map f) (congrArg Scheme.pt.hom h))

end OAI.NumberTheory.Vojta.Geometry
